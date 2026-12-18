//! The SSA intermediate representation.
//!
//! A [`Function`] is a control-flow graph of basic blocks. Every value is defined
//! exactly once, by an [`Inst`]; where control flow merges, a φ-node ([`InstKind::Phi`])
//! picks the value that arrived along the edge that was taken. Local variables are
//! gone: `lower` turns each assignment into a new value.
//!
//! Operations mirror EVM opcodes and take their operands in EVM order, as in Yul:
//! the first operand is the one on top of the stack. So `sub a, b` is `a - b`,
//! `lt a, b` is `a < b`, and `shl shift, value` is `value << shift`.
//!
//! Constants are values too, but they belong to no block: the backend pushes them
//! where they are used instead of keeping them on the stack.
//!
//! A printed function looks like this:
//!
//! ```text
//! fn sum_to(n) -> u256 {
//! b0:
//!     v0 = retaddr
//!     v1 = param 0
//!     jump b1
//! b1:  ; preds b0 b3
//!     v4 = phi [b0: 0x0], [b3: v8]
//!     ...
//! }
//! ```

use std::collections::HashMap;
use std::fmt::{self, Write};

use crate::error::{Error, Result, Span};
use crate::u256::{self, U256};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ValueId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct BlockId(pub u32);

impl ValueId {
    pub fn index(self) -> usize {
        self.0 as usize
    }
}

impl BlockId {
    pub const ENTRY: BlockId = BlockId(0);

    pub fn index(self) -> usize {
        self.0 as usize
    }
}

/// EVM operations with one result (or none, for `sstore`), in EVM operand order.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Op {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Lt,
    Gt,
    Eq,
    IsZero,
    And,
    Or,
    Xor,
    Not,
    Shl,
    Shr,
    Caller,
    CallValue,
    Timestamp,
    Number,
    Address,
    Balance,
    Sload,
    /// `sstore slot, value`. Produces no value.
    Sstore,
    /// `mapslot key, slot` is `keccak256(key . slot)`, the storage slot of `m[key]`
    /// when `m` lives at `slot`. The backend hashes through scratch memory.
    MapSlot,
}

impl Op {
    pub fn name(self) -> &'static str {
        match self {
            Op::Add => "add",
            Op::Sub => "sub",
            Op::Mul => "mul",
            Op::Div => "div",
            Op::Mod => "mod",
            Op::Lt => "lt",
            Op::Gt => "gt",
            Op::Eq => "eq",
            Op::IsZero => "iszero",
            Op::And => "and",
            Op::Or => "or",
            Op::Xor => "xor",
            Op::Not => "not",
            Op::Shl => "shl",
            Op::Shr => "shr",
            Op::Caller => "caller",
            Op::CallValue => "callvalue",
            Op::Timestamp => "timestamp",
            Op::Number => "number",
            Op::Address => "address",
            Op::Balance => "balance",
            Op::Sload => "sload",
            Op::Sstore => "sstore",
            Op::MapSlot => "mapslot",
        }
    }

    pub fn arity(self) -> usize {
        match self {
            Op::Caller | Op::CallValue | Op::Timestamp | Op::Number | Op::Address => 0,
            Op::IsZero | Op::Not | Op::Balance | Op::Sload => 1,
            _ => 2,
        }
    }

    pub fn has_result(self) -> bool {
        self != Op::Sstore
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InstKind {
    /// The return address the caller pushed, at the bottom of the frame.
    RetAddr,
    /// The n-th argument.
    Param(usize),
    Const(U256),
    /// One `(predecessor, value)` pair per incoming edge.
    Phi(Vec<(BlockId, ValueId)>),
    Op(Op, Vec<ValueId>),
    /// A call to an internal function.
    Call {
        func: String,
        args: Vec<ValueId>,
        returns: bool,
    },
    /// `LOG(1 + topics.len())` with `topic0` first and `data` ABI-encoded as log data.
    Log {
        topic0: U256,
        topics: Vec<ValueId>,
        data: Vec<ValueId>,
    },
    /// `call(gas, to, amount, 0, 0, 0, 0)`: produces 1 on success, 0 on failure.
    SendValue {
        to: ValueId,
        amount: ValueId,
    },
}

impl InstKind {
    /// The values this instruction reads (for a φ, the incoming values).
    pub fn operands(&self) -> Vec<ValueId> {
        match self {
            InstKind::RetAddr | InstKind::Param(_) | InstKind::Const(_) => vec![],
            InstKind::Phi(args) => args.iter().map(|&(_, v)| v).collect(),
            InstKind::Op(_, args) | InstKind::Call { args, .. } => args.clone(),
            InstKind::Log { topics, data, .. } => topics.iter().chain(data).copied().collect(),
            InstKind::SendValue { to, amount } => vec![*to, *amount],
        }
    }

    pub fn operands_mut(&mut self) -> Vec<&mut ValueId> {
        match self {
            InstKind::RetAddr | InstKind::Param(_) | InstKind::Const(_) => vec![],
            InstKind::Phi(args) => args.iter_mut().map(|(_, v)| v).collect(),
            InstKind::Op(_, args) | InstKind::Call { args, .. } => args.iter_mut().collect(),
            InstKind::Log { topics, data, .. } => topics.iter_mut().chain(data.iter_mut()).collect(),
            InstKind::SendValue { to, amount } => vec![to, amount],
        }
    }

    /// Whether the instruction leaves a value on the stack.
    pub fn has_result(&self) -> bool {
        match self {
            InstKind::Op(op, _) => op.has_result(),
            InstKind::Call { returns, .. } => *returns,
            InstKind::Log { .. } => false,
            _ => true,
        }
    }
}

#[derive(Debug, Clone)]
pub struct Inst {
    pub kind: InstKind,
    /// The block the instruction sits in; constants nominally sit in the entry block.
    pub block: BlockId,
    /// The source the instruction came from, for errors such as "stack too deep".
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Terminator {
    Jump(BlockId),
    /// Go to `then` if `cond` is non-zero, else to `els`.
    Branch {
        cond: ValueId,
        then: BlockId,
        els: BlockId,
    },
    Return(Option<ValueId>),
    /// `revert(0, 0)`.
    Revert,
    /// Solidity's `Panic(code)`.
    Panic(u8),
}

impl Terminator {
    pub fn successors(&self) -> Vec<BlockId> {
        match *self {
            Terminator::Jump(b) => vec![b],
            Terminator::Branch { then, els, .. } => vec![then, els],
            _ => vec![],
        }
    }

    pub fn operand(&self) -> Option<ValueId> {
        match *self {
            Terminator::Branch { cond, .. } => Some(cond),
            Terminator::Return(v) => v,
            _ => None,
        }
    }

    pub fn operand_mut(&mut self) -> Option<&mut ValueId> {
        match self {
            Terminator::Branch { cond, .. } => Some(cond),
            Terminator::Return(v) => v.as_mut(),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, Default)]
pub struct Block {
    /// φ-nodes come first and all take effect on entry to the block.
    pub phis: Vec<ValueId>,
    pub insts: Vec<ValueId>,
    /// `None` only for a block that is unreachable and therefore empty.
    pub term: Option<Terminator>,
    pub term_span: Span,
    pub preds: Vec<BlockId>,
}

#[derive(Debug, Clone)]
pub struct Function {
    pub name: String,
    pub span: Span,
    pub param_names: Vec<String>,
    pub returns: bool,
    pub ret_addr: ValueId,
    pub params: Vec<ValueId>,
    pub blocks: Vec<Block>,
    pub insts: Vec<Inst>,
    consts: HashMap<U256, ValueId>,
    /// Mapping slots that SCCP computed at compile time. They let
    /// [`crate::validate`] tell which mapping a constant slot belongs to, and are
    /// only evidence: it recomputes each hash before believing it.
    pub slot_hints: Vec<SlotHint>,
}

/// `hash` is `keccak256(key . slot)`: what `mapslot key, slot` folded to.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SlotHint {
    pub hash: U256,
    pub key: U256,
    pub slot: U256,
}

impl Function {
    /// A function with an entry block that defines the return address and parameters.
    pub fn new(name: &str, span: Span, param_names: Vec<String>, returns: bool) -> Self {
        let mut f = Function {
            name: name.to_string(),
            span,
            returns,
            ret_addr: ValueId(0),
            params: vec![],
            blocks: vec![Block::default()],
            insts: vec![],
            consts: HashMap::new(),
            slot_hints: vec![],
            param_names: vec![],
        };
        f.ret_addr = f.append(BlockId::ENTRY, InstKind::RetAddr, span);
        f.params =
            (0..param_names.len()).map(|i| f.append(BlockId::ENTRY, InstKind::Param(i), span)).collect();
        f.param_names = param_names;
        f
    }

    pub fn inst(&self, v: ValueId) -> &Inst {
        &self.insts[v.index()]
    }

    pub fn new_block(&mut self) -> BlockId {
        self.blocks.push(Block::default());
        BlockId(self.blocks.len() as u32 - 1)
    }

    fn new_value(&mut self, block: BlockId, kind: InstKind, span: Span) -> ValueId {
        self.insts.push(Inst { kind, block, span });
        ValueId(self.insts.len() as u32 - 1)
    }

    /// Append an instruction to the end of `block`.
    pub fn append(&mut self, block: BlockId, kind: InstKind, span: Span) -> ValueId {
        let v = self.new_value(block, kind, span);
        self.blocks[block.index()].insts.push(v);
        v
    }

    /// Add an empty φ to the top of `block`.
    pub fn add_phi(&mut self, block: BlockId, span: Span) -> ValueId {
        let v = self.new_value(block, InstKind::Phi(vec![]), span);
        self.blocks[block.index()].phis.push(v);
        v
    }

    /// The value for a constant, shared by every use.
    pub fn konst(&mut self, n: U256) -> ValueId {
        if let Some(&v) = self.consts.get(&n) {
            return v;
        }
        let v = self.new_value(BlockId::ENTRY, InstKind::Const(n), Span::default());
        self.consts.insert(n, v);
        v
    }

    pub fn as_const(&self, v: ValueId) -> Option<&U256> {
        match &self.inst(v).kind {
            InstKind::Const(n) => Some(n),
            _ => None,
        }
    }

    /// End `block` with `term`, recording it as a predecessor of each successor.
    pub fn terminate(&mut self, block: BlockId, term: Terminator, span: Span) {
        assert!(self.blocks[block.index()].term.is_none(), "block b{} terminated twice", block.0);
        for s in term.successors() {
            self.blocks[s.index()].preds.push(block);
        }
        let b = &mut self.blocks[block.index()];
        b.term = Some(term);
        b.term_span = span;
    }

    /// Remove one edge `p -> s` from `s`'s side: its predecessor entry and the φ
    /// operands that came along it. The caller updates `p`'s terminator.
    pub fn remove_edge(&mut self, p: BlockId, s: BlockId) {
        let block = &mut self.blocks[s.index()];
        let at = block.preds.iter().position(|&q| q == p).expect("no such edge");
        block.preds.remove(at);
        for phi in block.phis.clone() {
            let InstKind::Phi(args) = &mut self.insts[phi.index()].kind else { unreachable!() };
            let at = args.iter().position(|&(q, _)| q == p).expect("a phi has a value for every edge");
            args.remove(at);
        }
    }

    /// Replace every use of `from`, in instructions and terminators, by `to`.
    pub fn replace_uses(&mut self, from: ValueId, to: ValueId) {
        for inst in &mut self.insts {
            for o in inst.kind.operands_mut() {
                if *o == from {
                    *o = to;
                }
            }
        }
        for b in &mut self.blocks {
            if let Some(o) = b.term.as_mut().and_then(|t| t.operand_mut())
                && *o == from
            {
                *o = to;
            }
        }
    }

    /// Empty a block that nothing reaches any more.
    pub fn clear_block(&mut self, b: BlockId) {
        self.blocks[b.index()] = Block::default();
    }

    /// Whether a block is live, that is, reachable from the entry block.
    pub fn is_live(&self, b: BlockId) -> bool {
        b == BlockId::ENTRY || !self.blocks[b.index()].preds.is_empty()
    }

    /// Live blocks in reverse postorder: every block comes after its dominator.
    pub fn reverse_postorder(&self) -> Vec<BlockId> {
        let mut seen = vec![false; self.blocks.len()];
        let mut post = Vec::new();
        // Iterative DFS: (block, index of the next successor to visit).
        let mut stack = vec![(BlockId::ENTRY, 0)];
        seen[0] = true;
        while let Some((b, i)) = stack.last_mut() {
            let succs = self.blocks[b.index()].term.as_ref().map_or(vec![], |t| t.successors());
            if let Some(&s) = succs.get(*i) {
                *i += 1;
                if !seen[s.index()] {
                    seen[s.index()] = true;
                    stack.push((s, 0));
                }
            } else {
                post.push(*b);
                stack.pop();
            }
        }
        post.reverse();
        post
    }

    /// The immediate dominator of every live block (`idom[entry] == entry`), by the
    /// iterative algorithm of Cooper, Harvey and Kennedy.
    pub fn dominators(&self) -> Vec<Option<BlockId>> {
        let rpo = self.reverse_postorder();
        let mut order = vec![usize::MAX; self.blocks.len()];
        for (i, b) in rpo.iter().enumerate() {
            order[b.index()] = i;
        }
        let mut idom: Vec<Option<BlockId>> = vec![None; self.blocks.len()];
        idom[0] = Some(BlockId::ENTRY);
        let intersect = |idom: &[Option<BlockId>], mut a: BlockId, mut b: BlockId| {
            while a != b {
                while order[a.index()] > order[b.index()] {
                    a = idom[a.index()].unwrap();
                }
                while order[b.index()] > order[a.index()] {
                    b = idom[b.index()].unwrap();
                }
            }
            a
        };
        let mut changed = true;
        while changed {
            changed = false;
            for &b in rpo.iter().skip(1) {
                let mut new = None;
                for &p in &self.blocks[b.index()].preds {
                    if idom[p.index()].is_some() {
                        new = Some(new.map_or(p, |n| intersect(&idom, p, n)));
                    }
                }
                if new.is_some() && idom[b.index()] != new {
                    idom[b.index()] = new;
                    changed = true;
                }
            }
        }
        idom
    }

    /// Check the SSA invariants. A failure is a compiler bug, reported with the IR.
    pub fn verify(&self) -> Result<()> {
        let fail =
            |msg: String| Err(Error::new(self.span, format!("internal error: invalid IR: {msg}\n{self}")));
        let idom = self.dominators();
        let dominates = |a: BlockId, mut b: BlockId| loop {
            if a == b {
                return true;
            }
            if b == BlockId::ENTRY {
                return false;
            }
            b = idom[b.index()].unwrap();
        };
        // Position of each value inside its block, to order definitions and uses.
        let mut pos = vec![usize::MAX; self.insts.len()];
        for (i, b) in self.blocks.iter().enumerate() {
            if !self.is_live(BlockId(i as u32)) {
                continue;
            }
            for (j, &v) in b.phis.iter().chain(&b.insts).enumerate() {
                pos[v.index()] = j;
            }
        }
        // A non-φ use at position `at` in `block` (usize::MAX for the terminator).
        let check_use = |v: ValueId, block: BlockId, at: usize| -> std::result::Result<(), String> {
            let def = self.inst(v);
            if matches!(def.kind, InstKind::Const(_)) {
                return Ok(());
            }
            if pos[v.index()] == usize::MAX {
                return Err(format!("v{} is used in b{} but defined in no live block", v.0, block.0));
            }
            if !def.kind.has_result() {
                return Err(format!("v{} is used in b{} but produces no value", v.0, block.0));
            }
            let ok = if def.block == block { pos[v.index()] < at } else { dominates(def.block, block) };
            if !ok {
                return Err(format!("the definition of v{} does not dominate its use in b{}", v.0, block.0));
            }
            Ok(())
        };

        for (i, b) in self.blocks.iter().enumerate() {
            let id = BlockId(i as u32);
            if !self.is_live(id) {
                continue;
            }
            let Some(term) = &b.term else { return fail(format!("b{i} has no terminator")) };
            for s in term.successors() {
                if !self.blocks[s.index()].preds.contains(&id) {
                    return fail(format!("b{i} jumps to b{} but is not among its predecessors", s.0));
                }
            }
            for &p in &b.phis {
                let InstKind::Phi(args) = &self.inst(p).kind else {
                    return fail(format!("v{} is not a phi", p.0));
                };
                let mut from: Vec<_> = args.iter().map(|&(pred, _)| pred).collect();
                from.sort();
                let mut preds = b.preds.clone();
                preds.sort();
                if from != preds {
                    return fail(format!(
                        "phi v{} has incoming blocks {from:?}, but b{i} has {preds:?}",
                        p.0
                    ));
                }
                for &(pred, v) in args {
                    // The incoming value must be available at the end of the predecessor.
                    if let Err(e) = check_use(v, pred, usize::MAX) {
                        return fail(e);
                    }
                }
            }
            for &v in &b.insts {
                if self.inst(v).block != id {
                    return fail(format!(
                        "v{} sits in b{i} but says it is in b{}",
                        v.0,
                        self.inst(v).block.0
                    ));
                }
                for o in self.inst(v).kind.operands() {
                    if let Err(e) = check_use(o, id, pos[v.index()]) {
                        return fail(e);
                    }
                }
            }
            if let Some(o) = term.operand()
                && let Err(e) = check_use(o, id, usize::MAX)
            {
                return fail(e);
            }
        }
        Ok(())
    }

    fn operand(&self, v: ValueId) -> String {
        match self.as_const(v) {
            Some(n) => format!("0x{}", hex_trimmed(n)),
            None => format!("v{}", v.0),
        }
    }
}

fn hex_trimmed(n: &U256) -> String {
    let bytes = u256::minimal_bytes(n);
    if bytes.is_empty() {
        return "0".into();
    }
    let s = crate::abi::hex(bytes);
    s.trim_start_matches('0').to_string()
}

impl fmt::Display for Function {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let ret = if self.returns { " -> u256" } else { "" };
        writeln!(f, "fn {}({}){ret} {{", self.name, self.param_names.join(", "))?;
        for (i, b) in self.blocks.iter().enumerate() {
            if !self.is_live(BlockId(i as u32)) {
                continue;
            }
            let mut head = format!("b{i}:");
            if !b.preds.is_empty() {
                let preds: Vec<_> = b.preds.iter().map(|p| format!("b{}", p.0)).collect();
                write!(head, "  ; preds {}", preds.join(" ")).unwrap();
            }
            writeln!(f, "{head}")?;
            for &v in b.phis.iter().chain(&b.insts) {
                let inst = self.inst(v);
                let ops = |vs: &[ValueId]| vs.iter().map(|&o| self.operand(o)).collect::<Vec<_>>().join(", ");
                let body = match &inst.kind {
                    InstKind::RetAddr => "retaddr".to_string(),
                    InstKind::Param(n) => format!("param {n}"),
                    InstKind::Const(_) => unreachable!("constants are in no block"),
                    InstKind::Phi(args) => {
                        let args: Vec<_> =
                            args.iter().map(|&(p, v)| format!("[b{}: {}]", p.0, self.operand(v))).collect();
                        format!("phi {}", args.join(", "))
                    }
                    InstKind::Op(op, args) => format!("{} {}", op.name(), ops(args)).trim_end().to_string(),
                    InstKind::Call { func, args, .. } => format!("call {func}({})", ops(args)),
                    InstKind::Log { topic0, topics, data } => {
                        let mut s = format!("log topic0=0x{}", &crate::abi::hex(topic0)[..8]);
                        if !topics.is_empty() {
                            write!(s, " topics=[{}]", ops(topics)).unwrap();
                        }
                        if !data.is_empty() {
                            write!(s, " data=[{}]", ops(data)).unwrap();
                        }
                        s
                    }
                    InstKind::SendValue { to, amount } => {
                        format!("send_value {}, {}", self.operand(*to), self.operand(*amount))
                    }
                };
                if inst.kind.has_result() {
                    writeln!(f, "    v{} = {body}", v.0)?;
                } else {
                    writeln!(f, "    {body}")?;
                }
            }
            let term = match b.term.as_ref() {
                None => "<no terminator>".to_string(),
                Some(Terminator::Jump(t)) => format!("jump b{}", t.0),
                Some(Terminator::Branch { cond, then, els }) => {
                    format!("branch {}, b{}, b{}", self.operand(*cond), then.0, els.0)
                }
                Some(Terminator::Return(Some(v))) => format!("return {}", self.operand(*v)),
                Some(Terminator::Return(None)) => "return".to_string(),
                Some(Terminator::Revert) => "revert".to_string(),
                Some(Terminator::Panic(code)) => format!("panic {code:#04x}"),
            };
            writeln!(f, "    {term}")?;
        }
        writeln!(f, "}}")
    }
}
