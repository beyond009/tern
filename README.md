# Tern

A small, readable compiler from a Rust-flavoured smart-contract language to EVM bytecode, written in Rust.

Tern is a learning project. The goal is a compiler whose every stage fits in your head: about 2,500 lines including unit tests,
no dependencies beyond a Keccak hasher, and an end-to-end test suite that deploys the output on
[revm](https://github.com/bluealloy/revm).

```rust
contract Vault {
    storage owner: address;
    storage total: u256;

    init {
        owner = caller();
    }

    pub fn record(amount: u256) -> u256 {
        require(caller() == owner && amount > 0);
        total += amount; // checked: reverts with Panic(0x11) on overflow
        return total;
    }
}
```

## Quick start

```sh
cargo run -- examples/counter.tern            # deployment bytecode (hex)
cargo run -- examples/counter.tern --asm      # runtime assembly with labels and offsets
cargo run -- examples/counter.tern --abi      # selectors
cargo test                                    # unit tests + revm end-to-end tests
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
| Constructor | `init { ... }` |
| External functions | `pub fn name(a: u256, b: bool) -> u256 { ... }` (ABI-compatible with Solidity) |
| Internal functions | `fn name(...) { ... }` (recursion supported) |
| Variables | `let x = 1;` `let y: bool = true;` with block scoping and shadowing |
| Assignment | `x = e;` `x += e;` `x -= e;` `x *= e;` |
| Control flow | `if` / `else if` / `else`, `while`, `break`, `continue`, `return` |
| Operators | `+ - * / %` (checked), `<< >> & \| ^ ~`, `== != < > <= >=`, `&& \|\| !` (short-circuit) |
| Built-ins | `caller()`, `callvalue()`, `timestamp()`, `number()`, `require(cond)`, `revert()` |

Semantics follow Solidity 0.8 where it matters for interoperability:

- Selectors are `keccak256("name(uint256,bool)")[..4]`; arguments and return values use the standard ABI.
- Arithmetic overflow and division by zero revert with `Panic(0x11)` / `Panic(0x12)`.
- Functions and the constructor are non-payable.
- Dirty `bool` and `address` arguments, short calldata and unknown selectors revert.

Operator precedence follows Rust: `a & b == c` is `(a & b) == c`, and comparisons cannot be chained.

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

### Program layout

- **Runtime code** is the selector dispatcher, then one ABI wrapper per `pub fn` (decode, call, encode),
  then every function reachable from the wrappers, then shared revert and panic stubs.
- **Init code** checks `callvalue`, runs `init`, then `CODECOPY`s the runtime code that is appended after it
  and `RETURN`s it.

## Roadmap

Tern is built in milestones, so each stage can be compared against the previous one.

- [x] **M1: direct codegen.** Everything above, with no optimizer. Output is correct but naive. For example,
  `while true` still tests the constant `1` on every iteration.
- [ ] **M2: more language.** `mapping`, events, `emit`, constructor arguments, `view` functions, payable.
- [ ] **M3: an SSA IR.** Lower to basic blocks with φ-nodes, then add constant propagation (SCCP), dead-code
  elimination, CSE, small-loop unrolling, and a real stack scheduler in place of fixed variable slots.
- [ ] **M4: measure.** Differential tests against solc and Solar with revm, and a run of
  [evm-compiler-bench](https://github.com/banteg/evm-compiler-bench)-style gas and size comparisons.

## Non-goals

Tern is not Solidity, and it is not meant to hold real funds. It has no inheritance, no Yul and no
production hardening. If you need a Rust Solidity compiler, use [Solar](https://github.com/paradigmxyz/solar).

## License

Licensed under either of [Apache License, Version 2.0](LICENSE-APACHE) or [MIT license](LICENSE-MIT), at your option.
