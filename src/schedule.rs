//! SSA to EVM: liveness and stack layouts (scheduler v0).
//!
//! The EVM has no registers, so an SSA value lives in a stack slot. This backend
//! keeps a model of the stack (which value sits in which slot) while it emits code:
//!
//! - **Block boundaries.** Every block starts with a fixed *entry layout*: the
//!   values live into it, in ascending id order, bottom first. The function's
//!   entry block starts with the calling convention's `[ret, arg0, .., argN]`.
//!   At the end of a block, the stack is *shuffled* into the successor's entry
//!   layout, with each φ replaced by the value it takes along that edge. That is
//!   where φ-nodes turn into stack moves.
//! - **Inside a block.** Operands are copied to the top with `DUPn` and consumed
//!   by the opcode. After each instruction every value that is dead (no use left
//!   in the block, not live out) is popped, so the stack holds only what is still
//!   needed.
//! - **Branches.** `JUMPI` leaves the same stack on both edges, but the two
//!   successors may want different layouts. When the taken edge needs a shuffle,
//!   it jumps to a small trampoline that shuffles and then jumps on. Edges to a
//!   block that only reverts or panics need no layout at all.
//! - **Constants** are never kept on the stack; each use is a fresh `PUSH`.
//!
//! The shuffle is deliberately naive: it copies the whole target layout to the
//! top, then removes the old slots underneath. It is always correct and easy to
//! check, and a smarter scheduler is a later step of milestone 3.

use std::collections::{HashMap, HashSet};

use crate::asm::{Asm, Item, Label, op};
use crate::error::{Error, Result, Span};
use crate::ir::{BlockId, Function, InstKind, Op, Terminator, ValueId};
use crate::u256;

/// Start of the memory region for event data, shared with the direct code generator.
pub const DATA_START: u64 = 0x80;

/// What the backend needs from the program-level code generator.
pub trait Target {
    fn asm(&mut self) -> &mut Asm;
    fn fn_label(&self, name: &str) -> Label;
    fn revert_label(&mut self) -> Label;
    fn panic_label(&mut self, code: u8) -> Label;
}

/// Emit `f` under the calling convention of `codegen`, at its function label.
pub fn emit_function(t: &mut impl Target, f: &Function) -> Result<()> {
    let live = Liveness::new(f);
    let order: Vec<BlockId> = f.reverse_postorder().into_iter().filter(|&b| !is_stub(f, b)).collect();
    let labels: Vec<Label> =
        (0..f.blocks.len()).map(|i| t.asm().new_label(format!("{}_b{i}", f.name))).collect();
    let entry = t.fn_label(&f.name);
    t.asm().items.push(Item::JumpDest(entry));
    let mut s = Sched { t, f, live: &live, labels, stack: vec![], span: f.span };
    for (i, &b) in order.iter().enumerate() {
        s.block(b, order.get(i + 1).copied())?;
    }
    Ok(())
}

/// A block that only reverts or panics: it needs no stack layout, so edges to it
/// jump straight to the program's shared stub.
fn is_stub(f: &Function, b: BlockId) -> bool {
    let block = &f.blocks[b.index()];
    b != BlockId::ENTRY
        && block.phis.is_empty()
        && block.insts.is_empty()
        && matches!(block.term, Some(Terminator::Revert | Terminator::Panic(_)))
}

/// The values a terminator reads. `return` also needs the return address.
fn term_uses(f: &Function, term: Option<&Terminator>) -> Vec<ValueId> {
    match term {
        Some(Terminator::Return(v)) => std::iter::once(f.ret_addr).chain(*v).collect(),
        Some(t) => t.operand().into_iter().collect(),
        None => vec![],
    }
}

fn on_stack(f: &Function, v: ValueId) -> bool {
    f.as_const(v).is_none()
}

/// Which values are live into and out of each block.
struct Liveness {
    /// The stack at the start of each block, bottom first.
    entry_layout: Vec<Vec<ValueId>>,
    live_out: Vec<HashSet<ValueId>>,
}

impl Liveness {
    fn new(f: &Function) -> Self {
        let n = f.blocks.len();
        // Upward-exposed uses and definitions of each block.
        let mut uses = vec![HashSet::new(); n];
        let mut defs = vec![HashSet::new(); n];
        for (i, b) in f.blocks.iter().enumerate() {
            defs[i].extend(b.phis.iter().chain(&b.insts).copied());
            for v in
                b.insts.iter().flat_map(|&v| f.inst(v).kind.operands()).chain(term_uses(f, b.term.as_ref()))
            {
                if on_stack(f, v) {
                    uses[i].insert(v);
                }
            }
        }
        let gen_: Vec<HashSet<ValueId>> =
            (0..n).map(|i| uses[i].iter().filter(|v| !defs[i].contains(v)).copied().collect()).collect();

        let mut live_in = vec![HashSet::new(); n]; // without the block's own φs
        let mut live_phis = vec![HashSet::new(); n];
        let mut live_out: Vec<HashSet<ValueId>> = vec![HashSet::new(); n];
        let rpo = f.reverse_postorder();
        let mut changed = true;
        while changed {
            changed = false;
            for &b in rpo.iter().rev() {
                let i = b.index();
                let mut out = HashSet::new();
                for s in f.blocks[i].term.as_ref().map_or(vec![], |t| t.successors()) {
                    out.extend(live_in[s.index()].iter().copied());
                    for &p in &live_phis[s.index()] {
                        let InstKind::Phi(args) = &f.inst(p).kind else { unreachable!() };
                        for &(pred, v) in args {
                            if pred == b && on_stack(f, v) {
                                out.insert(v);
                            }
                        }
                    }
                }
                let mut inn: HashSet<ValueId> = gen_[i].clone();
                inn.extend(out.iter().filter(|v| !defs[i].contains(v)));
                let phis: HashSet<ValueId> = f.blocks[i]
                    .phis
                    .iter()
                    .filter(|p| uses[i].contains(p) || out.contains(p))
                    .copied()
                    .collect();
                if out != live_out[i] || inn != live_in[i] || phis != live_phis[i] {
                    live_out[i] = out;
                    live_in[i] = inn;
                    live_phis[i] = phis;
                    changed = true;
                }
            }
        }
        let entry_layout = (0..n)
            .map(|i| {
                if i == 0 {
                    std::iter::once(f.ret_addr).chain(f.params.iter().copied()).collect()
                } else {
                    let mut l: Vec<ValueId> = live_in[i].iter().chain(&live_phis[i]).copied().collect();
                    l.sort();
                    l
                }
            })
            .collect();
        Liveness { entry_layout, live_out }
    }
}

struct Sched<'a, T: Target> {
    t: &'a mut T,
    f: &'a Function,
    live: &'a Liveness,
    labels: Vec<Label>,
    /// The stack, bottom first. `None` is a temporary: an operand about to be consumed.
    stack: Vec<Option<ValueId>>,
    /// Source of the code being emitted, for "stack too deep" errors.
    span: Span,
}

impl<T: Target> Sched<'_, T> {
    fn item(&mut self, item: Item) {
        self.t.asm().items.push(item);
    }

    /// An opcode; the stack model is updated by the caller.
    fn op(&mut self, o: u8) {
        self.item(Item::Op(o));
    }

    fn push_const(&mut self, n: &u256::U256) {
        self.item(Item::Push(u256::minimal_bytes(n).to_vec()));
        self.stack.push(None);
    }

    fn push_u64(&mut self, n: u64) {
        self.push_const(&u256::from_u64(n));
    }

    fn push_label(&mut self, l: Label) {
        self.item(Item::PushLabel(l));
        self.stack.push(None);
    }

    /// Consume the top `n` slots.
    fn consume(&mut self, n: usize) {
        let len = self.stack.len();
        self.stack.truncate(len.checked_sub(n).expect("scheduler bug: stack underflow"));
    }

    /// Copy `v` to the top of the stack.
    fn load(&mut self, v: ValueId) -> Result<()> {
        if let Some(n) = self.f.as_const(v) {
            let n = *n;
            self.push_const(&n);
            return Ok(());
        }
        let depth = self
            .stack
            .iter()
            .rev()
            .position(|&s| s == Some(v))
            .unwrap_or_else(|| panic!("scheduler bug: v{} is not on the stack in {}", v.0, self.f.name));
        if depth >= 16 {
            return Err(stack_too_deep(depth + 1, self.span));
        }
        self.item(Item::Dup(depth as u8 + 1));
        self.stack.push(None);
        Ok(())
    }

    /// Remove the slot `depth` below the top (0 is the top): `SWAPn POP`.
    fn drop_at(&mut self, depth: usize) -> Result<()> {
        if depth > 16 {
            return Err(stack_too_deep(depth + 1, self.span));
        }
        let top = self.stack.len() - 1;
        if depth > 0 {
            self.item(Item::Swap(depth as u8));
            self.stack.swap(top - depth, top);
        }
        self.op(op::POP);
        self.stack.pop();
        Ok(())
    }

    /// Pop every value that `keep` rejects, topmost first.
    fn drop_dead(&mut self, keep: impl Fn(ValueId) -> bool) -> Result<()> {
        while let Some(depth) = self.stack.iter().rev().position(|s| s.is_some_and(|v| !keep(v))) {
            self.drop_at(depth)?;
        }
        Ok(())
    }

    fn block(&mut self, b: BlockId, next: Option<BlockId>) -> Result<()> {
        let f = self.f;
        let block = &f.blocks[b.index()];
        self.stack = self.live.entry_layout[b.index()].iter().map(|&v| Some(v)).collect();
        if b != BlockId::ENTRY {
            self.item(Item::JumpDest(self.labels[b.index()]));
        }
        let live_out = &self.live.live_out[b.index()];
        let mut remaining: HashMap<ValueId, usize> = HashMap::new();
        let term_uses = term_uses(f, block.term.as_ref());
        for v in block.insts.iter().flat_map(|&v| f.inst(v).kind.operands()).chain(term_uses.iter().copied())
        {
            *remaining.entry(v).or_default() += 1;
        }
        let keep = |remaining: &HashMap<ValueId, usize>, v: ValueId| {
            live_out.contains(&v) || remaining.get(&v).is_some_and(|&n| n > 0)
        };
        self.span = f.span;
        self.drop_dead(|v| keep(&remaining, v))?;

        for &v in &block.insts {
            let inst = f.inst(v);
            if matches!(inst.kind, InstKind::RetAddr | InstKind::Param(_)) {
                continue; // already on the stack, by the calling convention
            }
            self.span = inst.span;
            self.inst(v)?;
            for o in inst.kind.operands() {
                if let Some(n) = remaining.get_mut(&o) {
                    *n -= 1;
                }
            }
            self.drop_dead(|v| keep(&remaining, v))?;
        }

        self.span = block.term_span;
        for o in &term_uses {
            if let Some(n) = remaining.get_mut(o) {
                *n -= 1;
            }
        }
        self.terminator(b, block.term.as_ref().expect("live blocks are terminated"), next)
    }

    fn inst(&mut self, v: ValueId) -> Result<()> {
        let f = self.f;
        match &f.inst(v).kind {
            InstKind::Op(o, args) => {
                // The first operand goes on top.
                for &a in args.iter().rev() {
                    self.load(a)?;
                }
                if *o == Op::MapSlot {
                    // [key, slot] -> mstore(0, key); mstore(0x20, slot); keccak256(0, 0x40)
                    self.push_u64(0);
                    self.op(op::MSTORE);
                    self.consume(2);
                    self.push_u64(0x20);
                    self.op(op::MSTORE);
                    self.consume(2);
                    self.push_u64(0x40);
                    self.push_u64(0);
                    self.op(op::KECCAK256);
                    self.consume(2);
                } else {
                    self.op(opcode(*o));
                    self.consume(args.len());
                }
            }
            InstKind::Call { func, args, .. } => {
                // PUSH2 ret  <arg0> .. <argN>  PUSH2 callee  JUMP  ret: JUMPDEST
                let ret = self.t.asm().new_label(format!("ret_{func}"));
                self.push_label(ret);
                for &a in args {
                    self.load(a)?;
                }
                let callee = self.t.fn_label(func);
                self.push_label(callee);
                self.op(op::JUMP);
                self.item(Item::JumpDest(ret));
                self.consume(args.len() + 2);
            }
            InstKind::Log { topic0, topics, data } => {
                for (i, &d) in data.iter().enumerate() {
                    self.load(d)?;
                    self.push_u64(DATA_START + 32 * i as u64);
                    self.op(op::MSTORE);
                    self.consume(2);
                }
                // LOGn takes, top first: offset, size, topic0, topic1, ..
                for &t in topics.iter().rev() {
                    self.load(t)?;
                }
                self.push_const(topic0);
                self.push_u64(32 * data.len() as u64);
                self.push_u64(DATA_START);
                self.op(op::LOG0 + 1 + topics.len() as u8);
                self.consume(topics.len() + 3);
            }
            InstKind::SendValue { to, amount } => {
                // call(gas, to, amount, 0, 0, 0, 0)
                for _ in 0..4 {
                    self.push_u64(0);
                }
                self.load(*amount)?;
                self.load(*to)?;
                self.op(op::GAS);
                self.stack.push(None);
                self.op(op::CALL);
                self.consume(7);
            }
            InstKind::RetAddr | InstKind::Param(_) | InstKind::Const(_) | InstKind::Phi(_) => {
                unreachable!("not scheduled as an instruction")
            }
        }
        if f.inst(v).kind.has_result() {
            self.stack.push(Some(v));
        }
        Ok(())
    }

    fn terminator(&mut self, b: BlockId, term: &Terminator, next: Option<BlockId>) -> Result<()> {
        match *term {
            Terminator::Jump(s) => self.edge(b, s, next),
            Terminator::Branch { cond, then, els } => {
                self.load(cond)?;
                if let Some(stub) = self.stub_label(then) {
                    self.push_label(stub);
                    self.op(op::JUMPI);
                    self.consume(2);
                    return self.edge(b, els, next);
                }
                if let Some(stub) = self.stub_label(els) {
                    self.op(op::ISZERO);
                    self.push_label(stub);
                    self.op(op::JUMPI);
                    self.consume(2);
                    return self.edge(b, then, next);
                }
                // JUMPI leaves the same stack on both edges. If the taken edge needs
                // another layout, it goes through a trampoline that shuffles first.
                let below: Vec<Option<ValueId>> = self.stack[..self.stack.len() - 1].to_vec();
                let direct = below == self.target(b, then).into_iter().map(Some).collect::<Vec<_>>();
                let tramp = (!direct).then(|| self.t.asm().new_label("tramp"));
                self.push_label(tramp.unwrap_or(self.labels[then.index()]));
                self.op(op::JUMPI);
                self.consume(2);
                let saved = self.stack.clone();
                // With a trampoline after it, the not-taken edge cannot fall through.
                self.edge(b, els, if tramp.is_some() { None } else { next })?;
                if let Some(tramp) = tramp {
                    self.stack = saved;
                    self.item(Item::JumpDest(tramp));
                    self.edge(b, then, next)?;
                }
                Ok(())
            }
            Terminator::Return(v) => {
                // [.., ret, .., v] -> [ret, v]; SWAP1 JUMP
                let mut target = vec![self.f.ret_addr];
                target.extend(v);
                self.shuffle(&target)?;
                if v.is_some() {
                    self.item(Item::Swap(1));
                }
                self.op(op::JUMP);
                Ok(())
            }
            Terminator::Revert => {
                let l = self.t.revert_label();
                self.push_label(l);
                self.op(op::JUMP);
                Ok(())
            }
            Terminator::Panic(code) => {
                let l = self.t.panic_label(code);
                self.push_label(l);
                self.op(op::JUMP);
                Ok(())
            }
        }
    }

    fn stub_label(&mut self, b: BlockId) -> Option<Label> {
        if !is_stub(self.f, b) {
            return None;
        }
        Some(match self.f.blocks[b.index()].term {
            Some(Terminator::Panic(code)) => self.t.panic_label(code),
            _ => self.t.revert_label(),
        })
    }

    /// The layout `s` expects when entered from `b`: its entry layout with each φ
    /// replaced by the value that flows in along this edge.
    fn target(&self, b: BlockId, s: BlockId) -> Vec<ValueId> {
        self.live.entry_layout[s.index()]
            .iter()
            .map(|&v| match &self.f.inst(v).kind {
                InstKind::Phi(args) if self.f.inst(v).block == s => {
                    args.iter().find(|&&(p, _)| p == b).expect("a phi has a value for every edge").1
                }
                _ => v,
            })
            .collect()
    }

    /// Leave `b` for `s`: shuffle into its layout and jump, unless `s` comes next.
    fn edge(&mut self, b: BlockId, s: BlockId, next: Option<BlockId>) -> Result<()> {
        if let Some(stub) = self.stub_label(s) {
            self.push_label(stub);
            self.op(op::JUMP);
            return Ok(());
        }
        let target = self.target(b, s);
        self.shuffle(&target)?;
        if next != Some(s) {
            self.push_label(self.labels[s.index()]);
            self.op(op::JUMP);
        }
        Ok(())
    }

    /// Rearrange the stack into `target` (bottom first; constants are pushed).
    fn shuffle(&mut self, target: &[ValueId]) -> Result<()> {
        // First pop values from the top that the target does not need.
        while let Some(&Some(top)) = self.stack.last() {
            let have = self.stack.iter().filter(|&&s| s == Some(top)).count();
            let want = target.iter().filter(|&&v| v == top).count();
            if have <= want {
                break;
            }
            self.drop_at(0)?;
        }
        if self.stack.iter().copied().eq(target.iter().map(|&v| Some(v))) {
            return Ok(());
        }
        // Copy the target to the top, then remove the m old slots under it. Each
        // `SWAPk POP` moves the top of the k copies to the bottom of them, so the
        // copies are pushed rotated by m to come out in order.
        let (k, m) = (target.len(), self.stack.len());
        if k == 0 {
            for _ in 0..m {
                self.drop_at(0)?;
            }
            return Ok(());
        }
        let top_first: Vec<ValueId> = target.iter().rev().copied().collect();
        for j in (0..k).rev() {
            let v = top_first[(j + k - m % k) % k];
            self.load(v)?;
            *self.stack.last_mut().unwrap() = Some(v);
        }
        for _ in 0..m {
            self.drop_at(k)?;
        }
        debug_assert!(self.stack.iter().copied().eq(target.iter().map(|&v| Some(v))), "shuffle bug");
        Ok(())
    }
}

fn opcode(o: Op) -> u8 {
    match o {
        Op::Add => op::ADD,
        Op::Sub => op::SUB,
        Op::Mul => op::MUL,
        Op::Div => op::DIV,
        Op::Mod => op::MOD,
        Op::Lt => op::LT,
        Op::Gt => op::GT,
        Op::Eq => op::EQ,
        Op::IsZero => op::ISZERO,
        Op::And => op::AND,
        Op::Or => op::OR,
        Op::Xor => op::XOR,
        Op::Not => op::NOT,
        Op::Shl => op::SHL,
        Op::Shr => op::SHR,
        Op::Caller => op::CALLER,
        Op::CallValue => op::CALLVALUE,
        Op::Timestamp => op::TIMESTAMP,
        Op::Number => op::NUMBER,
        Op::Address => op::ADDRESS,
        Op::Balance => op::BALANCE,
        Op::Sload => op::SLOAD,
        Op::Sstore => op::SSTORE,
        Op::MapSlot => unreachable!("expanded by the scheduler"),
    }
}

pub fn stack_too_deep(n: usize, span: Span) -> Error {
    Error::new(span, format!("stack too deep: this value is {n} slots down, but the EVM can only reach 16"))
}
