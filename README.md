# Tern

A small, readable compiler from a Rust-flavoured smart-contract language to EVM bytecode, written in Rust.

Tern is a learning project. The goal is a compiler whose every stage fits in your head: about 5,000 lines including unit tests,
no dependencies beyond a Keccak hasher, and an end-to-end test suite that deploys the output on
[revm](https://github.com/bluealloy/revm).

```rust
contract Token {
    event Transfer(indexed from: address, indexed to: address, amount: u256);

    storage total_supply: u256;
    storage balances: mapping(address => u256);

    init(supply: u256) {
        total_supply = supply;
        balances[caller()] = supply;
        emit Transfer(address(0), caller(), supply);
    }

    pub view fn balanceOf(owner: address) -> u256 {
        return balances[owner];
    }

    pub fn transfer(to: address, amount: u256) -> bool {
        require(to != address(0));
        balances[caller()] -= amount; // checked: reverts with Panic(0x11) on underflow
        balances[to] += amount;
        emit Transfer(caller(), to, amount);
        return true;
    }
}
```

The full ERC-20 in [`examples/token.tern`](examples/token.tern) has the same selectors, events and storage
layout as its Solidity equivalent.

## Quick start

```sh
cargo run -- examples/counter.tern            # deployment bytecode (hex)
cargo run -- examples/counter.tern --asm      # runtime assembly with labels and offsets
cargo run -- examples/counter.tern --abi      # selectors
cargo run -- examples/math.tern --ir          # SSA form of every function
cargo run -- examples/counter.tern --ssa      # compile function bodies through the SSA IR
cargo run -- examples/math.tern --ir --opt    # the SSA form after SCCP, DCE and CFG clean-up
cargo run -- examples/counter.tern --opt      # compile through the optimized SSA IR
cargo run -- examples/token.tern --graph > token.svg  # what each entry point may do to state
cargo test                                    # unit tests + revm end-to-end tests, on all three pipelines
```

`--asm` output looks like this:

```text
0077  fn_get:
0078      PUSH0
0079      SLOAD
007a      SWAP1
007b      JUMP
```

## The language

| Feature | Syntax |
|---|---|
| Types | `u256`, `bool`, `address` |
| Storage | `storage name: ty;` (one slot each, in declaration order) |
| Mappings | `storage m: mapping(address => mapping(address => u256));` then `m[a][b] += 1;` |
| Events | `event Transfer(indexed from: address, amount: u256);` then `emit Transfer(a, x);` |
| Constructor | `init { ... }`, `init(supply: u256) { ... }`, `payable init { ... }` |
| External functions | `pub fn name(a: u256, b: bool) -> u256 { ... }` (ABI-compatible with Solidity) |
| Modifiers | `pub payable fn` accepts ETH; `pub view fn` may not write storage, emit or send ETH |
| Internal functions | `fn name(...) { ... }` (recursion supported) |
| Effect declarations | `pub fn withdraw(a: u256) writes(deposits[caller]) sends(caller) emits(Withdrawal) { ... }` |
| Variables | `let x = 1;` `let y: bool = true;` with block scoping and shadowing |
| Assignment | `x = e;` `x += e;` `x -= e;` `x *= e;` |
| Control flow | `if` / `else if` / `else`, `while`, `break`, `continue`, `return` |
| Operators | `+ - * / %` (checked), `<< >> & \| ^ ~`, `== != < > <= >=`, `&& \|\| !` (short-circuit) |
| Conversions | `address(x)` keeps the low 160 bits; `u256(a)` |
| Built-ins | `caller()`, `callvalue()`, `timestamp()`, `number()`, `this()`, `balance(a)`, `send_value(to, amount)`, `require(cond)`, `revert()` |

Semantics follow Solidity 0.8 where it matters for interoperability:

- Selectors are `keccak256("name(uint256,bool)")[..4]`; arguments, constructor arguments and return values
  use the standard ABI.
- Storage layout matches Solidity: value variables take one slot each, and `m[k]` of a mapping at slot `p`
  lives at `keccak256(k . p)`.
- Events log `keccak256(signature)` as topic 0, indexed arguments as topics, and the rest as ABI-encoded data.
- Arithmetic overflow and division by zero revert with `Panic(0x11)` / `Panic(0x12)`.
- Functions and the constructor are non-payable unless marked `payable`.
- Dirty `bool` and `address` arguments, short calldata and unknown selectors revert.

Operator precedence follows Rust: `a & b == c` is `(a & b) == c`, and comparisons cannot be chained.

### Effect declarations

A function may list everything it can do to state after its signature: `writes(...)` names storage
variables, with `[caller]` or `[*]` for each mapping key; `sends(caller)` or `sends(*)` limits who can receive
ETH; `emits(...)` names events. Once a function declares any clause, the declaration is complete, and the
compiler proves that the body, through every internal call, stays inside it:

```text
error: `withdraw` may write `deposits[*]`, but it declares only `writes(deposits[caller])`
 --> bank.tern:4:9
  |
4 |         deposits[from] -= amount;
  |         ^^^^^^^^^^^^^^^^^^^^^^^^^
```

`[caller]` holds only where the key is `caller()` itself, or a parameter that receives `caller()` and is never
reassigned. A declaration is checked without assuming anything about the function's own arguments, so it
holds for every call site. Functions without a declaration are not constrained.

On `--ssa` and `--opt`, the compiler then checks its own work (translation validation): it recomputes every
function's effects from the IR handed to the backend and fails the build if any of them is not an effect of the
source, so a lowering or optimizer bug cannot silently break a proven declaration. The check works from the IR
alone: it recognizes variables by slot, mapping entries by following `mapslot` chains, and events by their
`topic0` hash. Where SCCP hashed a mapping slot at compile time, it leaves a hint, which the check believes
only after hashing it again.

Last, on every pipeline, the compiler checks the bytecode itself, so the stack scheduler and the direct code
generator are covered too. `src/validate_evm.rs` is an abstract interpreter over the assembled runtime and init
code that uses nothing from the compiler but the bytes: it follows every path from the dispatcher, learns which
function a path belongs to from the `selector == s` branch it took, recognizes internal calls by the calling
convention and checks each callee as a frame of its own, and traces each `SSTORE`, `LOG` and `CALL` back to a
variable and keys, an event, or a recipient. An effect the source function cannot have, or code it cannot
explain (a computed jump, an unknown opcode, a store to an untraceable slot), fails the build. Its tests mutate
compiled bytecode (a `CALLER` turned into `ADDRESS`, two selectors swapped in the dispatcher, a wrong event
topic, a wrong slot) and expect each to be caught.

### Checks-effects-interactions

`send_value` forwards all remaining gas, so the recipient can call back in before the sender finishes. Tern
therefore rejects any function that may write storage after it may have sent ETH, on any path and through any
internal call (`src/cei.rs`). Emitting events and reading storage after a send are allowed.

```text
error: `withdraw` may write `deposits` after `send_value`, so a re-entrant call would see storage not yet updated; write storage before sending ETH (checks-effects-interactions)
 --> bank.tern:5:9
  |
5 |         deposits[caller()] -= amount;
  |         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
```

The bytecode validator checks the same rule on its own: no `SSTORE` may follow a `CALL` on any path through the
deployed code, including through internal calls and around loops.

`tern --graph` draws the same analysis as an SVG: each entry point with what it may write, send, emit and
read, and its proven declaration. A missing line means the effect cannot happen.

## How it works

```
source ─▶ lexer ─▶ parser ─▶ checker ─▶ codegen ─▶ assembler ─▶ bytecode
          tokens    AST       types      EVM asm    labels → offsets
```

| Stage | File | What it does |
|---|---|---|
| Lexer | `src/lexer.rs` | Characters to tokens; integer literals become 256-bit values |
| Parser | `src/parser.rs` | Recursive descent; precedence climbing for expressions |
| Checker | `src/check.rs` | Name resolution, type checking, "missing return" analysis |
| Codegen | `src/codegen.rs` | AST to EVM instructions, tracking the stack height at compile time |
| Assembler | `src/asm.rs` | Resolves labels in two passes; prints listings |

With `--ssa`, function bodies take a second route (milestone 3). The dispatcher, ABI wrappers and init
code are shared.

```
checker ─▶ lower ─▶ SSA IR ─▶ opt (--opt only) ─▶ schedule ─▶ assembler
           Braun et al.        SCCP, DCE, CFG      liveness, stack layouts
```

| Stage | File | What it does |
|---|---|---|
| IR | `src/ir.rs` | Basic blocks, φ-nodes, EVM-like operations; printer and verifier (dominance, φ arity) |
| Lowering | `src/lower.rs` | AST to SSA on the fly ([Braun et al. 2013](https://doi.org/10.1007/978-3-642-37051-9_6)), checks become branches |
| Optimizer | `src/opt.rs` | Sparse conditional constant propagation, mark-and-sweep DCE, empty-block and jump clean-up |
| Scheduler | `src/schedule.rs` | SSA to EVM: a stack model per block, shuffles at block edges turn φs into stack moves |

`tern --ir` prints the SSA form. `sum_to` from `examples/math.tern`:

```text
b1:  ; preds b0 b6
    v4 = phi [b0: 0x1], [b6: v11]      ; i
    v8 = phi [b0: 0x0], [b6: v9]       ; total
    v6 = gt v4, v1
    v7 = iszero v6
    branch v7, b2, b3
b2:  ; preds b1
    v9 = add v8, v4
    v10 = lt v9, v8                    ; checked arithmetic is an explicit branch
    branch v10, b4, b5
```

### Locals live on the EVM stack

Like solc's legacy pipeline, codegen gives every local variable a fixed stack position and tracks the
stack height while emitting code. Reading a variable is `DUPn` and writing it is `SWAPn; POP`, where
`n` is the distance from the top. The EVM can only reach 16 slots, so a 17th live value triggers the
familiar **"stack too deep"** error (see the `stack_too_deep` test).

### Calling convention

```text
caller:  PUSH2 ret  <arg0> .. <argN>  PUSH2 callee  JUMP
         ret: JUMPDEST                ; result on top
callee:  stack on entry = [ret, arg0, .., argN]
         return v  =>  (SWAP1 POP)*  SWAP1 JUMP
```

Every call gets a fresh frame on the stack, so recursion works until the EVM's 1024-slot stack runs out.

### Memory

There is no allocator yet; memory has fixed uses. `0x00..0x40` is scratch space for hashing mapping keys
and for return values, and event data and constructor arguments are written from `0x80`.

### Program layout

- **Runtime code** is the selector dispatcher, then one ABI wrapper per `pub fn` (decode, call, encode),
  then every function reachable from the wrappers, then shared revert and panic stubs.
- **Init code** checks `callvalue`, copies constructor arguments from the end of the deployment data, runs
  `init`, then `CODECOPY`s the runtime code that is appended after it and `RETURN`s it.

## Roadmap

Tern is built in milestones, so each stage can be compared against the previous one.

- [x] **M1: direct codegen.** Everything above, with no optimizer. Output is correct but naive. For example,
  `while true` still tests the constant `1` on every iteration.
- [x] **M2: more language.** Mappings (Solidity storage layout), events, constructor arguments, `payable`,
  `view`, conversions, ETH transfers. Enough for a standard ERC-20.
- [ ] **M3: an SSA IR.** Lower to basic blocks with φ-nodes, then add constant propagation (SCCP), dead-code
  elimination, CSE, small-loop unrolling, and a real stack scheduler in place of fixed variable slots.
  - [x] **M3a: SSA construction and a naive backend.** `--ssa` passes the whole end-to-end suite. It is
    slower than M1 so far (`sum_to(100)`: 25,363 gas vs 14,218): every block edge copies the live values
    and every last use is still a `DUP`. The optimizations below are what should close that gap.
  - [x] **M3b: SCCP and DCE.** `--opt` folds `while true`, checks on constant operands and mapping slots
    with constant keys, removes dead code and empty blocks. It wins back part of M3a's loss
    (`sum_to(100)`: 22,063 gas; `math` runtime: 960 bytes), but stays behind M1 until the scheduler
    improves: most of the remaining cost is stack traffic, not instructions.
  - [ ] **M3c: CSE.**
  - [ ] **M3d: a real stack scheduler.** Consume operands at their last use; shuffle with the fewest moves.
  - [ ] **M3e: small-loop unrolling.**
- [ ] **M4: measure.** Differential tests against solc and Solar with revm, and a run of
  [evm-compiler-bench](https://github.com/banteg/evm-compiler-bench)-style gas and size comparisons.

## Non-goals

Tern is not Solidity, and it is not meant to hold real funds. It has no inheritance, no Yul and no
production hardening. If you need a Rust Solidity compiler, use [Solar](https://github.com/paradigmxyz/solar).

## License

Licensed under either of [Apache License, Version 2.0](LICENSE-APACHE) or [MIT license](LICENSE-MIT), at your option.
