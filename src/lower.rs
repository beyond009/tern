//! Lowering: AST to SSA, built on the fly.
//!
//! This follows Braun et al., "Simple and Efficient Construction of Static Single
//! Assignment Form" (CC 2013). Each block remembers the current value of every
//! variable written in it. Reading a variable in a block that did not write it
//! asks the predecessors:
//!
//! - one predecessor: its value, recursively;
//! - several: a new φ whose operands are the values read in each predecessor;
//! - predecessors not all known yet (a loop header before its back edges are
//!   lowered): an operandless φ, completed when the block is *sealed*.
//!
//! A φ whose operands are all the same value (or the φ itself) is *trivial*: it is
//! removed and every use is redirected to that value. Variables that a loop never
//! changes thus get no φ at all, without any liveness or dominance-frontier
//! computation.
//!
//! Checked arithmetic and `require` become explicit branches to a block that
//! panics or reverts, so later passes can see, and remove, the checks.

use std::collections::HashMap;

use crate::abi;
use crate::ast::*;
use crate::error::{Result, Span};
use crate::ir::{BlockId, Function, InstKind, Op, Terminator, ValueId};
use crate::u256;

/// Solidity's `Panic(uint256)` codes.
pub const PANIC_OVERFLOW: u8 = 0x11;
pub const PANIC_DIV_ZERO: u8 = 0x12;

/// What lowering needs to know about the contract around a function.
pub struct Ctx<'a> {
    pub storage: HashMap<&'a str, u64>,
    pub events: HashMap<&'a str, &'a EventDecl>,
    pub fns: HashMap<&'a str, &'a FnDecl>,
}

impl<'a> Ctx<'a> {
    pub fn new(c: &'a Contract) -> Self {
        Ctx {
            storage: c.storage.iter().enumerate().map(|(i, s)| (s.name.name.as_str(), i as u64)).collect(),
            events: c.events.iter().map(|e| (e.name.name.as_str(), e)).collect(),
            fns: c.fns.iter().chain(&c.init).map(|f| (f.name.name.as_str(), f)).collect(),
        }
    }
}

/// Lower one function to SSA and verify the result.
pub fn lower_fn(ctx: &Ctx, f: &FnDecl) -> Result<Function> {
    let names = f.params.iter().map(|p| p.name.name.clone()).collect();
    let mut b = Builder {
        ctx,
        f: Function::new(&f.name.name, f.name.span, names, f.ret.is_some()),
        cur: Some(BlockId::ENTRY),
        defs: vec![HashMap::new()],
        sealed: vec![true],
        incomplete: vec![vec![]],
        scopes: vec![vec![]],
        nvars: 0,
        loops: vec![],
        replaced: HashMap::new(),
        revert: None,
        panics: vec![],
    };
    for (i, p) in f.params.iter().enumerate() {
        let var = b.declare(&p.name.name);
        let v = b.f.params[i];
        b.write(var, BlockId::ENTRY, v);
    }
    b.block(&f.body)?;
    if let Some(cur) = b.cur {
        // Falling off the end; the checker guarantees this only for functions without a value.
        b.f.terminate(cur, Terminator::Return(None), f.body.span);
    }
    let func = b.finish();
    func.verify()?;
    Ok(func)
}

/// A source-level variable. Shadowing declares a new one.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
struct Var(u32);

#[derive(Clone, Copy)]
struct Loop {
    header: BlockId,
    exit: BlockId,
}

struct Builder<'c, 'a> {
    ctx: &'c Ctx<'a>,
    f: Function,
    /// The block being filled, or `None` after `return`, `break` and the like.
    cur: Option<BlockId>,
    /// Per block: the value each variable has at the end of what was lowered so far.
    defs: Vec<HashMap<Var, ValueId>>,
    /// A sealed block has all its predecessors.
    sealed: Vec<bool>,
    /// Operandless φs of unsealed blocks, filled in when the block is sealed.
    incomplete: Vec<Vec<(Var, ValueId)>>,
    scopes: Vec<Vec<(String, Var)>>,
    nvars: u32,
    loops: Vec<Loop>,
    /// Trivial φs that were removed, and the value that replaces each.
    replaced: HashMap<ValueId, ValueId>,
    revert: Option<BlockId>,
    panics: Vec<(u8, BlockId)>,
}

impl Builder<'_, '_> {
    // ---- blocks and SSA construction ---------------------------------------------

    fn new_block(&mut self) -> BlockId {
        self.defs.push(HashMap::new());
        self.sealed.push(false);
        self.incomplete.push(vec![]);
        self.f.new_block()
    }

    fn cur(&self) -> BlockId {
        self.cur.expect("lowering into unreachable code")
    }

    fn emit(&mut self, kind: InstKind, span: Span) -> ValueId {
        let cur = self.cur();
        self.f.append(cur, kind, span)
    }

    fn op(&mut self, op: Op, args: Vec<ValueId>, span: Span) -> ValueId {
        debug_assert_eq!(op.arity(), args.len(), "{op:?}");
        self.emit(InstKind::Op(op, args), span)
    }

    fn konst(&mut self, n: u64) -> ValueId {
        self.f.konst(u256::from_u64(n))
    }

    /// End the current block with `term`; code after it is unreachable.
    fn terminate(&mut self, term: Terminator, span: Span) {
        let cur = self.cur();
        self.f.terminate(cur, term, span);
        self.cur = None;
    }

    fn jump(&mut self, to: BlockId, span: Span) {
        self.terminate(Terminator::Jump(to), span);
    }

    /// Branch on `cond`; on to `then`, the current block continues in a new block.
    fn branch_out(&mut self, cond: ValueId, then: BlockId, span: Span) {
        let next = self.new_block();
        self.terminate(Terminator::Branch { cond, then, els: next }, span);
        self.seal(next);
        self.cur = Some(next);
    }

    /// Continue in a new block if `cond` is non-zero, else go to `els`.
    fn continue_if(&mut self, cond: ValueId, els: BlockId, span: Span) {
        let next = self.new_block();
        self.terminate(Terminator::Branch { cond, then: next, els }, span);
        self.seal(next);
        self.cur = Some(next);
    }

    /// A block ending in `term`, shared by the whole function.
    fn stub(&mut self, term: Terminator) -> BlockId {
        let b = self.new_block();
        self.f.terminate(b, term, Span::default());
        self.seal(b);
        b
    }

    fn revert_block(&mut self) -> BlockId {
        if self.revert.is_none() {
            self.revert = Some(self.stub(Terminator::Revert));
        }
        self.revert.unwrap()
    }

    fn panic_block(&mut self, code: u8) -> BlockId {
        if let Some(&(_, b)) = self.panics.iter().find(|(c, _)| *c == code) {
            return b;
        }
        let b = self.stub(Terminator::Panic(code));
        self.panics.push((code, b));
        b
    }

    fn resolve(&self, mut v: ValueId) -> ValueId {
        while let Some(&r) = self.replaced.get(&v) {
            v = r;
        }
        v
    }

    fn write(&mut self, var: Var, block: BlockId, v: ValueId) {
        self.defs[block.index()].insert(var, v);
    }

    fn read(&mut self, var: Var, block: BlockId, span: Span) -> ValueId {
        if let Some(&v) = self.defs[block.index()].get(&var) {
            return self.resolve(v);
        }
        let v = if !self.sealed[block.index()] {
            // Not all predecessors are known yet: complete this φ when sealing.
            let phi = self.f.add_phi(block, span);
            self.incomplete[block.index()].push((var, phi));
            phi
        } else if let [pred] = self.f.blocks[block.index()].preds[..] {
            self.read(var, pred, span)
        } else {
            // Write the φ first, so a read through a loop finds it and stops.
            let phi = self.f.add_phi(block, span);
            self.write(var, block, phi);
            self.add_phi_operands(var, phi, span)
        };
        self.write(var, block, v);
        v
    }

    fn add_phi_operands(&mut self, var: Var, phi: ValueId, span: Span) -> ValueId {
        let block = self.f.inst(phi).block;
        let preds = self.f.blocks[block.index()].preds.clone();
        let mut args = Vec::with_capacity(preds.len());
        for p in preds {
            args.push((p, self.read(var, p, span)));
        }
        self.f.insts[phi.index()].kind = InstKind::Phi(args);
        self.remove_trivial_phi(phi)
    }

    /// If `phi` merges a single value, replace it by that value everywhere.
    fn remove_trivial_phi(&mut self, phi: ValueId) -> ValueId {
        let InstKind::Phi(args) = &self.f.inst(phi).kind else { unreachable!() };
        let mut same = None;
        for &(_, v) in args {
            let v = self.resolve(v);
            if Some(v) == same || v == phi {
                continue;
            }
            if same.is_some() {
                return phi; // merges at least two values: not trivial
            }
            same = Some(v);
        }
        // No operand but itself: the variable is read where it was never written,
        // which only unreachable code can do. Any value will do.
        let same = same.unwrap_or_else(|| self.konst(0));
        self.replaced.insert(phi, same);
        let block = self.f.inst(phi).block;
        self.f.blocks[block.index()].phis.retain(|&p| p != phi);
        // Removing this φ may make φs that used it trivial too.
        let users: Vec<ValueId> = (0..self.f.blocks.len())
            .flat_map(|b| self.f.blocks[b].phis.clone())
            .filter(|&p| self.f.inst(p).kind.operands().contains(&phi))
            .collect();
        for u in users {
            if self.f.blocks[self.f.inst(u).block.index()].phis.contains(&u) {
                self.remove_trivial_phi(u);
            }
        }
        self.resolve(same)
    }

    /// All predecessors of `block` are known: complete its pending φs.
    fn seal(&mut self, block: BlockId) {
        for (var, phi) in std::mem::take(&mut self.incomplete[block.index()]) {
            self.add_phi_operands(var, phi, Span::default());
        }
        self.sealed[block.index()] = true;
    }

    /// Point every use of a removed φ at its replacement, and drop dead blocks' edges.
    fn finish(mut self) -> Function {
        for i in 0..self.f.insts.len() {
            let mut kind = std::mem::replace(&mut self.f.insts[i].kind, InstKind::RetAddr);
            for o in kind.operands_mut() {
                *o = self.resolve(*o);
            }
            self.f.insts[i].kind = kind;
        }
        for b in 0..self.f.blocks.len() {
            let resolved = self.f.blocks[b].term.as_ref().and_then(|t| t.operand()).map(|o| self.resolve(o));
            if let Some(o) = self.f.blocks[b].term.as_mut().and_then(|t| t.operand_mut()) {
                *o = resolved.unwrap();
            }
        }
        // Stubs that no branch uses ended up with no predecessors; nothing to do,
        // `is_live` already treats them as dead.
        self.f
    }

    // ---- variables and scopes ----------------------------------------------------

    fn declare(&mut self, name: &str) -> Var {
        let var = Var(self.nvars);
        self.nvars += 1;
        self.scopes.last_mut().unwrap().push((name.to_string(), var));
        var
    }

    fn local(&self, name: &str) -> Option<Var> {
        self.scopes.iter().rev().flat_map(|s| s.iter().rev()).find(|(n, _)| n == name).map(|&(_, v)| v)
    }

    // ---- statements --------------------------------------------------------------

    fn block(&mut self, b: &Block) -> Result<()> {
        self.scopes.push(vec![]);
        for s in &b.stmts {
            if self.cur.is_none() {
                break; // unreachable: don't lower it
            }
            self.stmt(s)?;
        }
        self.scopes.pop();
        Ok(())
    }

    fn stmt(&mut self, s: &Stmt) -> Result<()> {
        match &s.kind {
            StmtKind::Let { name, value, .. } => {
                let v = self.value(value)?;
                let var = self.declare(&name.name);
                let cur = self.cur();
                self.write(var, cur, v);
            }
            StmtKind::Assign { target, op: bin, value } => match self.local(&target.name.name) {
                Some(var) if target.keys.is_empty() => {
                    let v = match bin {
                        Some(bin) => {
                            let cur = self.cur();
                            let old = self.read(var, cur, target.span);
                            let rhs = self.value(value)?;
                            self.binop(*bin, old, rhs, s.span)
                        }
                        None => self.value(value)?,
                    };
                    let cur = self.cur();
                    self.write(var, cur, v);
                }
                _ => {
                    // Same evaluation order as the direct code generator.
                    if let Some(bin) = bin {
                        let slot = self.slot(&target.name.name, &target.keys)?;
                        let old = self.op(Op::Sload, vec![slot], target.span);
                        let rhs = self.value(value)?;
                        let new = self.binop(*bin, old, rhs, s.span);
                        self.op(Op::Sstore, vec![slot, new], s.span);
                    } else {
                        let v = self.value(value)?;
                        let slot = self.slot(&target.name.name, &target.keys)?;
                        self.op(Op::Sstore, vec![slot, v], s.span);
                    }
                }
            },
            StmtKind::Emit { event, args } => {
                let decl = self.ctx.events[event.name.as_str()];
                let mut vals = vec![];
                for a in args {
                    vals.push(self.value(a)?);
                }
                let pick = |indexed: bool| -> Vec<ValueId> {
                    decl.params
                        .iter()
                        .zip(&vals)
                        .filter(|(p, _)| p.indexed == indexed)
                        .map(|(_, &v)| v)
                        .collect()
                };
                let (topics, data) = (pick(true), pick(false));
                let topic0 = abi::keccak256(decl.signature().as_bytes());
                self.emit(InstKind::Log { topic0, topics, data }, s.span);
            }
            StmtKind::If { cond, then, els } => {
                let c = self.value(cond)?;
                let then_b = self.new_block();
                let join = self.new_block();
                let else_b = if els.is_some() { self.new_block() } else { join };
                self.terminate(Terminator::Branch { cond: c, then: then_b, els: else_b }, cond.span);
                self.seal(then_b);
                self.cur = Some(then_b);
                self.block(then)?;
                if self.cur.is_some() {
                    self.jump(join, then.span);
                }
                if let Some(els) = els {
                    self.seal(else_b);
                    self.cur = Some(else_b);
                    self.block(els)?;
                    if self.cur.is_some() {
                        self.jump(join, els.span);
                    }
                }
                self.seal(join);
                // Both arms may have returned; then nothing follows.
                self.cur = (!self.f.blocks[join.index()].preds.is_empty()).then_some(join);
            }
            StmtKind::While { cond, body } => {
                let header = self.new_block();
                let body_b = self.new_block();
                let exit = self.new_block();
                self.jump(header, s.span);
                self.cur = Some(header); // not sealed: the back edges are still to come
                let c = self.value(cond)?;
                self.terminate(Terminator::Branch { cond: c, then: body_b, els: exit }, cond.span);
                self.seal(body_b);
                self.cur = Some(body_b);
                self.loops.push(Loop { header, exit });
                self.block(body)?;
                self.loops.pop();
                if self.cur.is_some() {
                    self.jump(header, body.span);
                }
                self.seal(header);
                self.seal(exit);
                self.cur = Some(exit);
            }
            StmtKind::Break | StmtKind::Continue => {
                let l = *self.loops.last().expect("checked: inside a loop");
                let to = if matches!(s.kind, StmtKind::Break) { l.exit } else { l.header };
                self.jump(to, s.span);
            }
            StmtKind::Return(value) => {
                let v = value.as_ref().map(|v| self.value(v)).transpose()?;
                self.terminate(Terminator::Return(v), s.span);
            }
            StmtKind::Expr(e) => {
                self.expr(e)?;
            }
        }
        Ok(())
    }

    /// The storage slot of `name[keys...]` (or of the plain variable `name`).
    fn slot(&mut self, name: &str, keys: &[Expr]) -> Result<ValueId> {
        let mut slot = self.konst(self.ctx.storage[name]);
        for key in keys {
            let k = self.value(key)?;
            slot = self.op(Op::MapSlot, vec![k, slot], key.span);
        }
        Ok(slot)
    }

    // ---- expressions -------------------------------------------------------------

    fn value(&mut self, e: &Expr) -> Result<ValueId> {
        Ok(self.expr(e)?.expect("checked: the expression has a value"))
    }

    fn expr(&mut self, e: &Expr) -> Result<Option<ValueId>> {
        let v = match &e.kind {
            ExprKind::Int(n) => self.f.konst(*n),
            ExprKind::Bool(b) => self.konst(*b as u64),
            ExprKind::Var(name) => match self.local(name) {
                Some(var) => {
                    let cur = self.cur();
                    self.read(var, cur, e.span)
                }
                None => {
                    let slot = self.konst(self.ctx.storage[name.as_str()]);
                    self.op(Op::Sload, vec![slot], e.span)
                }
            },
            ExprKind::Index { name, keys } => {
                let slot = self.slot(&name.name, keys)?;
                self.op(Op::Sload, vec![slot], e.span)
            }
            ExprKind::Cast { ty, expr } => {
                let v = self.value(expr)?;
                if *ty == Type::Address {
                    let mask = self.f.konst(address_mask());
                    self.op(Op::And, vec![v, mask], e.span)
                } else {
                    v
                }
            }
            ExprKind::Unary { op: un, expr } => {
                let v = self.value(expr)?;
                let op = if *un == UnOp::Not { Op::IsZero } else { Op::Not };
                self.op(op, vec![v], e.span)
            }
            ExprKind::Binary { op: bin @ (BinOp::And | BinOp::Or), lhs, rhs } => {
                // a && b: if a is false the result is a, else b. a || b: if a is true, a.
                let a = self.value(lhs)?;
                let a_end = self.cur();
                let rhs_b = self.new_block();
                let join = self.new_block();
                let (then, els) = if *bin == BinOp::And { (rhs_b, join) } else { (join, rhs_b) };
                self.terminate(Terminator::Branch { cond: a, then, els }, lhs.span);
                self.seal(rhs_b);
                self.cur = Some(rhs_b);
                let b = self.value(rhs)?;
                let b_end = self.cur();
                self.jump(join, rhs.span);
                self.seal(join);
                self.cur = Some(join);
                let phi = self.f.add_phi(join, e.span);
                self.f.insts[phi.index()].kind = InstKind::Phi(vec![(a_end, a), (b_end, b)]);
                self.remove_trivial_phi(phi)
            }
            ExprKind::Binary { op: bin, lhs, rhs } => {
                let a = self.value(lhs)?;
                let b = self.value(rhs)?;
                self.binop(*bin, a, b, e.span)
            }
            ExprKind::Call { name, args } => return self.call(name, args, e.span),
        };
        Ok(Some(v))
    }

    fn call(&mut self, name: &Ident, args: &[Expr], span: Span) -> Result<Option<ValueId>> {
        let mut vals = vec![];
        for a in args {
            vals.push(self.value(a)?);
        }
        let env = |op| Some(InstKind::Op(op, vec![]));
        let kind = match name.name.as_str() {
            "caller" => env(Op::Caller),
            "callvalue" => env(Op::CallValue),
            "timestamp" => env(Op::Timestamp),
            "number" => env(Op::Number),
            "this" => env(Op::Address),
            "balance" => Some(InstKind::Op(Op::Balance, vals.clone())),
            "require" => {
                let revert = self.revert_block();
                self.continue_if(vals[0], revert, span);
                None
            }
            "revert" => {
                self.terminate(Terminator::Revert, span);
                None
            }
            "send_value" => {
                let ok = self.emit(InstKind::SendValue { to: vals[0], amount: vals[1] }, span);
                let revert = self.revert_block();
                self.continue_if(ok, revert, span);
                None
            }
            _ => {
                let returns = self.ctx.fns[name.name.as_str()].ret.is_some();
                let v = self.emit(InstKind::Call { func: name.name.clone(), args: vals, returns }, span);
                return Ok(returns.then_some(v));
            }
        };
        Ok(kind.map(|k| self.emit(k, span)))
    }

    /// `a op b`, with Solidity 0.8's overflow and division-by-zero checks as branches.
    fn binop(&mut self, bin: BinOp, a: ValueId, b: ValueId, span: Span) -> ValueId {
        match bin {
            BinOp::Add => {
                // s = a + b; overflow iff s < a
                let s = self.op(Op::Add, vec![a, b], span);
                let ovf = self.op(Op::Lt, vec![s, a], span);
                let panic = self.panic_block(PANIC_OVERFLOW);
                self.branch_out(ovf, panic, span);
                s
            }
            BinOp::Sub => {
                // underflow iff a < b
                let ovf = self.op(Op::Lt, vec![a, b], span);
                let panic = self.panic_block(PANIC_OVERFLOW);
                self.branch_out(ovf, panic, span);
                self.op(Op::Sub, vec![a, b], span)
            }
            BinOp::Mul => {
                // p = a * b; fine iff a == 0 || p / a == b
                let p = self.op(Op::Mul, vec![a, b], span);
                let q = self.op(Op::Div, vec![p, a], span);
                let same = self.op(Op::Eq, vec![q, b], span);
                let a_zero = self.op(Op::IsZero, vec![a], span);
                let ok = self.op(Op::Or, vec![same, a_zero], span);
                let panic = self.panic_block(PANIC_OVERFLOW);
                self.continue_if(ok, panic, span);
                p
            }
            BinOp::Div | BinOp::Mod => {
                let zero = self.op(Op::IsZero, vec![b], span);
                let panic = self.panic_block(PANIC_DIV_ZERO);
                self.branch_out(zero, panic, span);
                let op = if bin == BinOp::Div { Op::Div } else { Op::Mod };
                self.op(op, vec![a, b], span)
            }
            BinOp::Shl => self.op(Op::Shl, vec![b, a], span),
            BinOp::Shr => self.op(Op::Shr, vec![b, a], span),
            BinOp::BitAnd => self.op(Op::And, vec![a, b], span),
            BinOp::BitOr => self.op(Op::Or, vec![a, b], span),
            BinOp::BitXor => self.op(Op::Xor, vec![a, b], span),
            BinOp::Eq => self.op(Op::Eq, vec![a, b], span),
            BinOp::Ne => {
                let eq = self.op(Op::Eq, vec![a, b], span);
                self.op(Op::IsZero, vec![eq], span)
            }
            BinOp::Lt => self.op(Op::Lt, vec![a, b], span),
            BinOp::Gt => self.op(Op::Gt, vec![a, b], span),
            BinOp::Le => {
                let gt = self.op(Op::Gt, vec![a, b], span);
                self.op(Op::IsZero, vec![gt], span)
            }
            BinOp::Ge => {
                let lt = self.op(Op::Lt, vec![a, b], span);
                self.op(Op::IsZero, vec![lt], span)
            }
            BinOp::And | BinOp::Or => unreachable!("short-circuit operators are lowered in expr"),
        }
    }
}

fn address_mask() -> u256::U256 {
    let mut m = [0u8; 32];
    m[12..].fill(0xff);
    m
}

/// Lower every function of a checked contract, for `tern --ir`.
pub fn lower_all(c: &Contract) -> Result<Vec<Function>> {
    let ctx = Ctx::new(c);
    c.fns.iter().chain(&c.init).map(|f| lower_fn(&ctx, f)).collect()
}

#[cfg(test)]
mod tests {
    use crate::ir::{Function, InstKind};

    fn ir(body: &str) -> Function {
        let src = format!("contract C {{ storage s: u256; {body} }}");
        crate::ir(&src).unwrap_or_else(|e| panic!("{}", e.render("test.tern", &src))).remove(0)
    }

    fn phis(f: &Function) -> usize {
        f.insts
            .iter()
            .enumerate()
            .filter(|(i, inst)| {
                matches!(inst.kind, InstKind::Phi(_))
                    && f.blocks[inst.block.index()].phis.iter().any(|p| p.index() == *i)
            })
            .count()
    }

    #[test]
    fn straight_line_code_has_no_phis() {
        let f = ir("fn f(a: u256) -> u256 { let x = a; x = x ^ 1; let y = x; return y; }");
        assert_eq!(f.blocks.len(), 1);
        assert_eq!(phis(&f), 0);
        assert_eq!(
            f.to_string(),
            "fn f(a) -> u256 {\nb0:\n    v0 = retaddr\n    v1 = param 0\n    v3 = xor v1, 0x1\n    return v3\n}\n"
        );
    }

    #[test]
    fn loop_carried_variables_get_phis() {
        // `i` and `t` change in the loop; `n` does not, so its φ is trivial and removed.
        let f = ir(
            "fn f(n: u256) -> u256 { let i = 0; let t = 0; while i < n { t = t ^ i; i = i | 1; } return t; }",
        );
        assert_eq!(phis(&f), 2);
        let header = &f.blocks[1];
        assert_eq!(header.preds.len(), 2);
        assert_eq!(header.phis.len(), 2);
    }

    #[test]
    fn merge_points_get_phis_only_for_changed_variables() {
        let f = ir("fn f(c: bool, a: u256) -> u256 { let x = 1; let y = 2; if c { x = a; } return x ^ y; }");
        assert_eq!(phis(&f), 1);
        let f = ir("fn f(c: bool) -> u256 { let x = 1; if c { x = 1; } return x; }");
        assert_eq!(phis(&f), 0, "both edges bring the constant 1");
    }

    #[test]
    fn short_circuit_is_a_branch_and_a_phi() {
        let f = ir("fn f(a: bool, b: bool) -> bool { return a && b; }");
        assert_eq!(phis(&f), 1);
        let s = f.to_string();
        assert!(s.contains("branch v1, b1, b2"), "{s}");
        assert!(s.contains("phi [b0: v1], [b1: v2]"), "{s}");
    }

    #[test]
    fn checks_are_branches_to_shared_stubs() {
        let f = ir("fn f(a: u256, b: u256) -> u256 { return (a + b) - (a * b); }");
        let s = f.to_string();
        assert_eq!(s.matches("panic 0x11").count(), 1, "{s}");
        assert_eq!(s.matches("branch").count(), 3, "{s}");
    }

    #[test]
    fn verifier_rejects_a_use_that_is_not_dominated() {
        let mut f = ir("fn f(c: bool) -> u256 { let x = 0; if c { x = s; } return x; }");
        // Make the return read the value defined in only one arm.
        let sload =
            f.insts.iter().position(|i| matches!(i.kind, InstKind::Op(crate::ir::Op::Sload, _))).unwrap();
        let ret =
            f.blocks.iter_mut().find(|b| matches!(b.term, Some(crate::ir::Terminator::Return(_)))).unwrap();
        ret.term = Some(crate::ir::Terminator::Return(Some(crate::ir::ValueId(sload as u32))));
        let err = f.verify().unwrap_err();
        assert!(err.msg.contains("does not dominate"), "{}", err.msg);
    }
}
