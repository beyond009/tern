//! Optimizations on the SSA IR (milestone 3b).
//!
//! - [`sccp`]: sparse conditional constant propagation (Wegman and Zadeck, 1991).
//!   It finds the values that are constant on every path that can actually run, and
//!   the branches that can only go one way, in one combined analysis. Neither half
//!   alone handles `let x = 1; while c { if x != 1 { x = 2; } }`: constant
//!   propagation sees `x = 2` flowing round the loop, and dead-branch removal
//!   cannot decide `x != 1` without knowing `x`. SCCP assumes the best (the branch
//!   never runs) and only gives up on what it sees happen. What it cannot do is
//!   follow a loop counter: `i` enters as 0 and comes back as 1, so it is not a
//!   constant, even if the loop runs once. That needs unrolling.
//! - [`dce`]: dead-code elimination by mark and sweep. Starting from what has an
//!   effect (stores, calls, logs, branches, returns), it keeps only what those
//!   need, so a loop counter nobody reads disappears along with its φ cycle.
//! - [`simplify_cfg`]: removes the empty blocks and jumps the other passes leave
//!   behind, so the backend has fewer edges to shuffle the stack on.
//!
//! [`optimize`] runs SCCP once, then the clean-up passes until nothing changes.

use std::collections::HashSet;

use crate::abi;
use crate::error::Result;
use crate::ir::{BlockId, Function, InstKind, Op, SlotHint, Terminator, ValueId};
use crate::u256::{self, U256};

pub fn optimize(f: &mut Function) -> Result<()> {
    sccp(f);
    while simplify_phis(f) | dce(f) | simplify_cfg(f) {}
    f.verify()
}

// ---- SCCP ------------------------------------------------------------------------

/// The lattice of what a value can be: not known yet (`Top`), one constant, or
/// more than one (`Bottom`). Values only ever move down.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Lat {
    Top,
    Const(U256),
    Bottom,
}

impl Lat {
    fn meet(self, other: Lat) -> Lat {
        match (self, other) {
            (Lat::Top, x) | (x, Lat::Top) => x,
            (Lat::Const(a), Lat::Const(b)) if a == b => self,
            _ => Lat::Bottom,
        }
    }
}

struct Sccp<'a> {
    f: &'a Function,
    lat: Vec<Lat>,
    exec_block: Vec<bool>,
    exec_edge: HashSet<(BlockId, BlockId)>,
    /// The instructions that use each value, and the blocks whose terminator does.
    users: Vec<Vec<ValueId>>,
    term_users: Vec<Vec<BlockId>>,
    flow_work: Vec<(BlockId, BlockId)>,
    ssa_work: Vec<ValueId>,
}

/// Fold constants and remove the branches and blocks that can never run.
pub fn sccp(f: &mut Function) -> bool {
    let n = f.insts.len();
    let mut s = Sccp {
        f,
        lat: vec![Lat::Top; n],
        exec_block: vec![false; f.blocks.len()],
        exec_edge: HashSet::new(),
        users: vec![vec![]; n],
        term_users: vec![vec![]; n],
        flow_work: vec![],
        ssa_work: vec![],
    };
    for (i, inst) in f.insts.iter().enumerate() {
        if let InstKind::Const(c) = inst.kind {
            s.lat[i] = Lat::Const(c);
        }
    }
    for (i, b) in f.blocks.iter().enumerate() {
        for &v in b.phis.iter().chain(&b.insts) {
            for o in f.inst(v).kind.operands() {
                s.users[o.index()].push(v);
            }
        }
        if let Some(o) = b.term.as_ref().and_then(|t| t.operand()) {
            s.term_users[o.index()].push(BlockId(i as u32));
        }
    }
    s.run();
    let Sccp { lat, exec_block, .. } = s;
    rewrite(f, &lat, &exec_block)
}

impl Sccp<'_> {
    fn run(&mut self) {
        self.exec_block[0] = true;
        self.visit_block(BlockId::ENTRY);
        loop {
            if let Some((p, b)) = self.flow_work.pop() {
                if !self.exec_edge.insert((p, b)) {
                    continue;
                }
                if !self.exec_block[b.index()] {
                    self.exec_block[b.index()] = true;
                    self.visit_block(b);
                } else {
                    // A new way in: only the φs can change.
                    for &phi in &self.f.blocks[b.index()].phis {
                        self.eval(phi);
                    }
                }
            } else if let Some(v) = self.ssa_work.pop() {
                for i in 0..self.users[v.index()].len() {
                    let u = self.users[v.index()][i];
                    if self.exec_block[self.f.inst(u).block.index()] {
                        self.eval(u);
                    }
                }
                for i in 0..self.term_users[v.index()].len() {
                    let b = self.term_users[v.index()][i];
                    if self.exec_block[b.index()] {
                        self.eval_term(b);
                    }
                }
            } else {
                break;
            }
        }
    }

    fn visit_block(&mut self, b: BlockId) {
        let block = &self.f.blocks[b.index()];
        for &v in block.phis.iter().chain(&block.insts) {
            self.eval(v);
        }
        self.eval_term(b);
    }

    fn eval(&mut self, v: ValueId) {
        let new = self.compute(v);
        let old = self.lat[v.index()];
        let new = old.meet(new); // never move back up
        if new != old {
            self.lat[v.index()] = new;
            self.ssa_work.push(v);
        }
    }

    fn compute(&self, v: ValueId) -> Lat {
        let inst = self.f.inst(v);
        match &inst.kind {
            InstKind::Const(c) => Lat::Const(*c),
            InstKind::Phi(args) => args
                .iter()
                .filter(|&&(p, _)| self.exec_edge.contains(&(p, inst.block)))
                .fold(Lat::Top, |acc, &(_, a)| acc.meet(self.lat[a.index()])),
            InstKind::Op(op, args) => {
                let lats: Vec<Lat> = args.iter().map(|a| self.lat[a.index()]).collect();
                fold_op(*op, args, &lats)
            }
            // Parameters, storage, the environment and calls are only known at run time.
            _ => Lat::Bottom,
        }
    }

    fn eval_term(&mut self, b: BlockId) {
        let succs: Vec<BlockId> = match self.f.blocks[b.index()].term {
            Some(Terminator::Jump(s)) => vec![s],
            Some(Terminator::Branch { cond, then, els }) => match self.lat[cond.index()] {
                Lat::Top => vec![],
                Lat::Const(c) if u256::is_zero(&c) => vec![els],
                Lat::Const(_) => vec![then],
                Lat::Bottom => vec![then, els],
            },
            _ => vec![],
        };
        self.flow_work.extend(succs.into_iter().map(|s| (b, s)));
    }
}

/// The constant `op` produces, if its operands decide it.
fn fold_op(op: Op, args: &[ValueId], lats: &[Lat]) -> Lat {
    let consts: Option<Vec<U256>> =
        lats.iter().map(|l| if let Lat::Const(c) = l { Some(*c) } else { None }).collect();
    let zero = |i: usize| lats[i] == Lat::Const([0; 32]);
    let same = args.len() == 2 && args[0] == args[1];
    let k = |n: u64| Lat::Const(u256::from_u64(n));
    // Rules that hold whatever the unknown operand is.
    match op {
        Op::And | Op::Mul if zero(0) || zero(1) => return k(0),
        Op::Lt if zero(1) => return k(0), // nothing is below 0
        Op::Gt if zero(0) => return k(0),
        Op::Sub | Op::Xor | Op::Lt | Op::Gt if same => return k(0),
        Op::Eq if same => return k(1),
        _ => {}
    }
    let Some(c) = consts else {
        return if lats.contains(&Lat::Top) { Lat::Top } else { Lat::Bottom };
    };
    let b = |x: bool| u256::from_bool(x);
    Lat::Const(match op {
        Op::Add => u256::add(&c[0], &c[1]),
        Op::Sub => u256::sub(&c[0], &c[1]),
        Op::Mul => u256::mul(&c[0], &c[1]),
        Op::Div => u256::divmod(&c[0], &c[1]).0,
        Op::Mod => u256::divmod(&c[0], &c[1]).1,
        Op::Lt => b(u256::lt(&c[0], &c[1])),
        Op::Gt => b(u256::lt(&c[1], &c[0])),
        Op::Eq => b(c[0] == c[1]),
        Op::IsZero => b(u256::is_zero(&c[0])),
        Op::And => u256::and(&c[0], &c[1]),
        Op::Or => u256::or(&c[0], &c[1]),
        Op::Xor => u256::xor(&c[0], &c[1]),
        Op::Not => u256::not(&c[0]),
        Op::Shl => u256::shl(u256::shift_amount(&c[0]), &c[1]),
        Op::Shr => u256::shr(u256::shift_amount(&c[0]), &c[1]),
        Op::MapSlot => abi::keccak256(&[c[0], c[1]].concat()),
        // Not pure: these read state.
        Op::Caller
        | Op::CallValue
        | Op::Timestamp
        | Op::Number
        | Op::Address
        | Op::Balance
        | Op::Sload
        | Op::Sstore => return Lat::Bottom,
    })
}

/// Apply what SCCP found: constants replace values, decided branches become jumps,
/// and blocks that never run are removed.
fn rewrite(f: &mut Function, lat: &[Lat], exec_block: &[bool]) -> bool {
    let mut changed = false;
    for b in 0..f.blocks.len() {
        if !exec_block[b] {
            continue;
        }
        let vals: Vec<ValueId> = f.blocks[b].phis.iter().chain(&f.blocks[b].insts).copied().collect();
        for v in vals {
            if let Lat::Const(c) = lat[v.index()]
                && f.inst(v).kind.has_result()
            {
                if let InstKind::Op(Op::MapSlot, args) = &f.inst(v).kind {
                    // An operand may be a constant this loop just created, past `lat`.
                    let known = |a: ValueId| match lat.get(a.index()) {
                        Some(Lat::Const(c)) => *c,
                        _ => *f.as_const(a).expect("a constant mapslot has constant operands"),
                    };
                    let hint = SlotHint { hash: c, key: known(args[0]), slot: known(args[1]) };
                    f.slot_hints.push(hint);
                }
                let k = f.konst(c);
                f.replace_uses(v, k);
                changed = true;
            }
        }
        if let Some(Terminator::Branch { cond, then, els }) = f.blocks[b].term {
            // The condition may already be a constant created above, which SCCP never saw.
            let known = f.as_const(cond).copied().or(match lat.get(cond.index()) {
                Some(Lat::Const(c)) => Some(*c),
                _ => None,
            });
            if let Some(c) = known {
                let (taken, dropped) = if u256::is_zero(&c) { (els, then) } else { (then, els) };
                f.blocks[b].term = Some(Terminator::Jump(taken));
                f.remove_edge(BlockId(b as u32), dropped);
                changed = true;
            }
        }
    }
    for b in 0..f.blocks.len() {
        let block = &f.blocks[b];
        if exec_block[b] || (block.term.is_none() && block.preds.is_empty()) {
            continue;
        }
        // Blocks that never run are cleared; only edges into running blocks need undoing.
        for s in block.term.as_ref().map_or(vec![], |t| t.successors()) {
            if exec_block[s.index()] {
                f.remove_edge(BlockId(b as u32), s);
            }
        }
        f.clear_block(BlockId(b as u32));
        changed = true;
    }
    changed
}

// ---- φ simplification and DCE ----------------------------------------------------

/// Replace each φ that merges one value (ignoring itself) by that value.
pub fn simplify_phis(f: &mut Function) -> bool {
    let mut changed = false;
    let mut again = true;
    while again {
        again = false;
        for b in 0..f.blocks.len() {
            for phi in f.blocks[b].phis.clone() {
                let InstKind::Phi(args) = &f.inst(phi).kind else { unreachable!() };
                let mut vals = args.iter().map(|&(_, v)| v).filter(|&v| v != phi);
                let Some(first) = vals.next() else { continue };
                if vals.all(|v| v == first) {
                    f.blocks[b].phis.retain(|&p| p != phi);
                    f.replace_uses(phi, first);
                    again = true;
                    changed = true;
                }
            }
        }
    }
    changed
}

/// Whether an instruction must stay even if nothing uses its value.
fn has_effect(kind: &InstKind) -> bool {
    match kind {
        InstKind::Op(op, _) => *op == Op::Sstore,
        InstKind::Call { .. } | InstKind::Log { .. } | InstKind::SendValue { .. } => true,
        // The calling convention puts these on the stack whether used or not.
        InstKind::RetAddr | InstKind::Param(_) => true,
        InstKind::Const(_) | InstKind::Phi(_) => false,
    }
}

/// Remove every instruction and φ that no effect, branch or return depends on.
pub fn dce(f: &mut Function) -> bool {
    let mut live = vec![false; f.insts.len()];
    let mut work = vec![];
    for b in &f.blocks {
        for &v in b.phis.iter().chain(&b.insts) {
            if has_effect(&f.inst(v).kind) {
                work.push(v);
            }
        }
        work.extend(b.term.as_ref().and_then(|t| t.operand()));
    }
    while let Some(v) = work.pop() {
        if !std::mem::replace(&mut live[v.index()], true) {
            work.extend(f.inst(v).kind.operands());
        }
    }
    let mut changed = false;
    for b in &mut f.blocks {
        let before = b.phis.len() + b.insts.len();
        b.phis.retain(|v| live[v.index()]);
        b.insts.retain(|v| live[v.index()]);
        changed |= b.phis.len() + b.insts.len() != before;
    }
    changed
}

// ---- CFG simplification ----------------------------------------------------------

/// Point `b`'s terminator at `to` wherever it went to `from`.
fn retarget(f: &mut Function, b: BlockId, from: BlockId, to: BlockId) {
    match f.blocks[b.index()].term.as_mut() {
        Some(Terminator::Jump(t)) if *t == from => *t = to,
        Some(Terminator::Branch { then, els, .. }) => {
            if *then == from {
                *then = to;
            }
            if *els == from {
                *els = to;
            }
        }
        _ => unreachable!("b{} does not go to b{}", b.0, from.0),
    }
}

/// Fold branches with equal targets, skip empty blocks, and merge straight-line chains.
pub fn simplify_cfg(f: &mut Function) -> bool {
    let mut changed = false;
    for i in 0..f.blocks.len() {
        let b = BlockId(i as u32);
        if !f.is_live(b) {
            continue;
        }

        // branch c, s, s  =>  jump s
        if let Some(Terminator::Branch { then, els, .. }) = f.blocks[i].term
            && then == els
        {
            f.blocks[i].term = Some(Terminator::Jump(then));
            f.remove_edge(b, then);
            changed = true;
        }

        // An empty block that only jumps on: send its predecessors straight there.
        // A value flowing through it is available in every predecessor, because its
        // definition dominates the empty block and so each way into it.
        if let Some(Terminator::Jump(to)) = f.blocks[i].term
            && b != BlockId::ENTRY
            && to != b
            && f.blocks[i].phis.is_empty()
            && f.blocks[i].insts.is_empty()
        {
            let preds = f.blocks[i].preds.clone();
            // A predecessor that already reaches `to` directly would need two φ operands.
            if !preds.iter().any(|p| f.blocks[to.index()].preds.contains(p)) {
                for &p in &preds {
                    retarget(f, p, b, to);
                    f.blocks[to.index()].preds.push(p);
                    for phi in f.blocks[to.index()].phis.clone() {
                        let InstKind::Phi(args) = &mut f.insts[phi.index()].kind else { unreachable!() };
                        let v = args.iter().find(|&&(q, _)| q == b).unwrap().1;
                        args.push((p, v));
                    }
                }
                f.remove_edge(b, to);
                f.clear_block(b);
                changed = true;
                continue;
            }
        }

        // b jumps to s and is its only predecessor: append s to b.
        if let Some(Terminator::Jump(s)) = f.blocks[i].term
            && s != b
            && s != BlockId::ENTRY
            && f.blocks[s.index()].preds == [b]
        {
            simplify_phis(f); // a φ with one predecessor is trivial
            let succ = std::mem::take(&mut f.blocks[s.index()]);
            debug_assert!(succ.phis.is_empty());
            for &v in &succ.insts {
                f.insts[v.index()].block = b;
            }
            for t in succ.term.as_ref().map_or(vec![], |t| t.successors()) {
                for p in f.blocks[t.index()].preds.iter_mut().filter(|p| **p == s) {
                    *p = b;
                }
                for phi in f.blocks[t.index()].phis.clone() {
                    let InstKind::Phi(args) = &mut f.insts[phi.index()].kind else { unreachable!() };
                    for (p, _) in args.iter_mut().filter(|(p, _)| *p == s) {
                        *p = b;
                    }
                }
            }
            let block = &mut f.blocks[i];
            block.insts.extend(succ.insts);
            block.term = succ.term;
            block.term_span = succ.term_span;
            changed = true;
        }
    }
    changed
}

#[cfg(test)]
mod tests {
    use crate::ir::Function;

    fn opt(body: &str) -> Function {
        let src = format!("contract C {{ storage s: u256; {body} }}");
        let mut f = crate::ir(&src).unwrap_or_else(|e| panic!("{}", e.render("test.tern", &src))).remove(0);
        super::optimize(&mut f).unwrap();
        f
    }

    fn body(f: &Function) -> String {
        f.to_string().lines().skip(1).collect::<Vec<_>>().join("\n")
    }

    #[test]
    fn folds_constants_and_decided_branches() {
        let f = opt("fn f() -> u256 { let x = 2 * 3; if x == 6 { return x + 1; } return 0; }");
        assert_eq!(body(&f), "b0:\n    v0 = retaddr\n    return 0x7\n}");
    }

    #[test]
    fn branches_that_never_run_do_not_spoil_constants() {
        // Constant propagation alone sees `x = 2` reach the loop header.
        let f = opt(
            "fn f(n: u256) -> u256 { let x = 1; let i = 0; while i < n { if x != 1 { x = 2; } i += 1; } return x; }",
        );
        let s = body(&f);
        assert!(s.contains("return 0x1"), "{s}");
        assert!(!s.contains("0x2"), "{s}");
    }

    #[test]
    fn loop_counters_are_not_constants() {
        // `i` reaches the header as 0 and as 1: SCCP cannot tell the loop runs once.
        let f = opt("fn f() -> u256 { let i = 0; while i < 1 { i += 1; } return i; }");
        assert!(body(&f).contains("phi"), "{}", body(&f));
    }

    #[test]
    fn while_true_loses_its_test() {
        let f =
            opt("fn f(n: u256) -> u256 { let i = 0; while true { i += 1; if i == n { break; } } return i; }");
        let s = body(&f);
        assert!(!s.contains("0x1, b"), "the constant branch is gone: {s}");
        assert!(s.contains("phi"), "{s}");
    }

    #[test]
    fn removes_dead_code_and_unused_loop_counters() {
        let f = opt("fn f(n: u256) { let i = 0; let j = 0; while i < n { j = j ^ i; i = i | 1; } s = 1; }");
        let s = body(&f);
        assert!(!s.contains("xor"), "j is never read: {s}");
        assert!(s.contains("sstore 0x0, 0x1"), "{s}");
    }

    #[test]
    fn division_by_a_constant_skips_the_zero_check() {
        let f = opt("fn f(a: u256) -> u256 { return a / 2 + a % 3; }");
        let s = body(&f);
        assert!(!s.contains("panic 0x12"), "{s}");
        assert!(s.contains("panic 0x11"), "the addition is still checked: {s}");
    }

    #[test]
    fn mapping_slots_of_constant_keys_are_hashed_at_compile_time() {
        let src = "contract C { storage m: mapping(u256 => u256); fn f() -> u256 { return m[7]; } }";
        let mut f = crate::ir(src).unwrap().remove(0);
        super::optimize(&mut f).unwrap();
        assert!(!f.to_string().contains("mapslot"), "{f}");
    }
}
