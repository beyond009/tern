//! Code generation: AST straight to EVM assembly.
//!
//! # Stack discipline
//!
//! Local variables live on the EVM stack, as in solc's legacy pipeline. The
//! generator tracks the stack *height* at compile time, so every variable has a
//! fixed position and is reached with `DUPn` (read) or `SWAPn; POP` (write).
//! The EVM can only reach 16 items deep; past that we report "stack too deep",
//! the same error Solidity developers know.
//!
//! # Calling convention
//!
//! An internal call pushes a return label, then the arguments, then jumps:
//!
//! ```text
//! caller:  PUSH2 ret  <arg0> .. <argN>  PUSH2 callee  JUMP
//!          ret: JUMPDEST                     ; result (if any) is on top
//! callee:  stack on entry = [ret, arg0, .., argN]
//! ```
//!
//! `return v` shuffles `v` down over the frame (`SWAP1 POP` per slot), leaving
//! `[ret, v]`, then `SWAP1 JUMP`. Recursion works because each call gets a
//! fresh frame on the stack.
//!
//! # Program layout
//!
//! runtime: dispatcher -> ABI wrappers -> reachable functions -> shared revert/panic stubs
//! init:    callvalue check -> `init` block -> copy runtime into memory and RETURN it

use std::collections::{HashMap, HashSet};

use crate::abi;
use crate::asm::{Asm, Item, Label, op};
use crate::ast::*;
use crate::check::stmt_diverges;
use crate::error::{Error, Result, Span};
use crate::u256;

/// Solidity's `Panic(uint256)` codes.
const PANIC_OVERFLOW: u8 = 0x11;
const PANIC_DIV_ZERO: u8 = 0x12;
const PANIC_SELECTOR: u64 = 0x4e48_7b71;

pub struct AbiEntry {
    pub signature: String,
    pub selector: [u8; 4],
    pub returns: Option<Type>,
}

pub struct Compiled {
    /// Deployment (creation) code: runs `init`, then returns the runtime code.
    pub initcode: Vec<u8>,
    /// The code stored on chain.
    pub runtime: Vec<u8>,
    pub init_asm: Asm,
    pub runtime_asm: Asm,
    pub abi: Vec<AbiEntry>,
}

pub fn generate(c: &Contract) -> Result<Compiled> {
    let public: Vec<&FnDecl> = c.fns.iter().filter(|f| f.public).collect();

    let mut rt = Gen::new(c);
    rt.dispatcher(&public)?;
    rt.functions(public.iter().map(|f| f.name.name.as_str()).collect())?;
    rt.helpers();
    let runtime_asm = rt.asm;
    let runtime = runtime_asm.assemble();

    let mut init = Gen::new(c);
    init.init_entry(runtime.len())?;
    init.functions(c.init.iter().map(|f| f.name.name.as_str()).collect())?;
    init.helpers();
    let init_end = init.init_end;
    init.asm.items.push(Item::Mark(init_end));
    let init_asm = init.asm;
    let mut initcode = init_asm.assemble();
    initcode.extend_from_slice(&runtime);

    let abi = public
        .iter()
        .map(|f| {
            let signature = f.abi_signature();
            AbiEntry { selector: abi::selector(&signature), signature, returns: f.ret }
        })
        .collect();
    Ok(Compiled { initcode, runtime, init_asm, runtime_asm, abi })
}

#[derive(Clone, Copy)]
struct Loop {
    cont: Label,
    brk: Label,
    /// Stack height when the loop was entered; `break`/`continue` pop back to it.
    height: usize,
}

struct Gen<'a> {
    asm: Asm,
    storage: HashMap<&'a str, u64>,
    fns: HashMap<&'a str, &'a FnDecl>,
    fn_labels: HashMap<&'a str, Label>,
    /// Current stack height, relative to the start of the current function frame.
    height: usize,
    /// Local variables per lexical scope: name -> stack position (0 = bottom of frame).
    scopes: Vec<Vec<(&'a str, usize)>>,
    loops: Vec<Loop>,
    revert: Option<Label>,
    panics: Vec<(u8, Label)>,
    init_end: Label,
}

impl<'a> Gen<'a> {
    fn new(c: &'a Contract) -> Self {
        let mut asm = Asm::default();
        let mut fns = HashMap::new();
        let mut fn_labels = HashMap::new();
        for f in c.fns.iter().chain(&c.init) {
            fns.insert(f.name.name.as_str(), f);
            fn_labels.insert(f.name.name.as_str(), asm.new_label(format!("fn_{}", f.name.name)));
        }
        let storage = c.storage.iter().enumerate().map(|(i, s)| (s.name.name.as_str(), i as u64)).collect();
        let init_end = asm.new_label("init_end");
        Gen {
            asm,
            storage,
            fns,
            fn_labels,
            height: 0,
            scopes: vec![],
            loops: vec![],
            revert: None,
            panics: vec![],
            init_end,
        }
    }

    // ---- emission primitives (they keep `height` in sync) -------------------

    fn op(&mut self, o: u8) {
        let (name, pops, pushes) = op::info(o);
        self.height =
            self.height.checked_sub(pops).unwrap_or_else(|| panic!("codegen bug: stack underflow at {name}"));
        self.height += pushes;
        self.asm.items.push(Item::Op(o));
    }

    fn push(&mut self, bytes: &[u8]) {
        self.height += 1;
        self.asm.items.push(Item::Push(bytes.to_vec()));
    }

    fn push_u64(&mut self, v: u64) {
        self.push(u256::minimal_bytes(&u256::from_u64(v)));
    }

    fn push_label(&mut self, l: Label) {
        self.height += 1;
        self.asm.items.push(Item::PushLabel(l));
    }

    fn dup(&mut self, n: usize, span: Span) -> Result<()> {
        if !(1..=16).contains(&n) {
            return Err(stack_too_deep(n, span));
        }
        self.height += 1;
        self.asm.items.push(Item::Dup(n as u8));
        Ok(())
    }

    fn swap(&mut self, n: usize, span: Span) -> Result<()> {
        if !(1..=16).contains(&n) {
            return Err(stack_too_deep(n, span));
        }
        self.asm.items.push(Item::Swap(n as u8));
        Ok(())
    }

    fn label(&mut self, l: Label) {
        self.asm.items.push(Item::JumpDest(l));
    }

    fn jump(&mut self, l: Label) {
        self.push_label(l);
        self.op(op::JUMP);
    }

    /// Jump to `l` if the value on top of the stack is non-zero (consumes it).
    fn jump_if(&mut self, l: Label) {
        self.push_label(l);
        self.op(op::JUMPI);
    }

    fn revert_label(&mut self) -> Label {
        if self.revert.is_none() {
            self.revert = Some(self.asm.new_label("revert"));
        }
        self.revert.unwrap()
    }

    fn panic_label(&mut self, code: u8) -> Label {
        if let Some(&(_, l)) = self.panics.iter().find(|(c, _)| *c == code) {
            return l;
        }
        let l = self.asm.new_label(format!("panic_{code:#04x}"));
        self.panics.push((code, l));
        l
    }

    // ---- program structure ---------------------------------------------------

    /// Route the call by its 4-byte selector to an ABI wrapper; revert on no match.
    fn dispatcher(&mut self, public: &[&'a FnDecl]) -> Result<()> {
        self.height = 0;
        let revert = self.revert_label();
        if public.is_empty() {
            self.jump(revert);
            return Ok(());
        }
        // calldatasize < 4 -> revert
        self.push_u64(4);
        self.op(op::CALLDATASIZE);
        self.op(op::LT);
        self.jump_if(revert);
        // selector = calldataload(0) >> 224
        self.push(&[]);
        self.op(op::CALLDATALOAD);
        self.push_u64(0xe0);
        self.op(op::SHR);

        let mut wrappers = Vec::new();
        for f in public {
            let sig = f.abi_signature();
            let sel = abi::selector(&sig);
            let w = self.asm.new_label(format!("abi_{}", f.name.name));
            self.dup(1, f.name.span)?;
            self.push(u256::minimal_bytes(&u256::from_u64(u32::from_be_bytes(sel) as u64)));
            self.op(op::EQ);
            self.jump_if(w);
            wrappers.push((f, w));
        }
        self.jump(revert);

        for (f, w) in wrappers {
            self.wrapper(f, w)?;
        }
        Ok(())
    }

    /// Decode calldata arguments, call the function, encode its return value.
    fn wrapper(&mut self, f: &'a FnDecl, label: Label) -> Result<()> {
        let revert = self.revert_label();
        self.height = 1; // the selector, left over from the dispatcher
        self.label(label);
        self.op(op::POP);

        // Functions are non-payable: reject ETH.
        self.op(op::CALLVALUE);
        self.jump_if(revert);

        if !f.params.is_empty() {
            // calldatasize < 4 + 32 * n -> revert
            self.push_u64(4 + 32 * f.params.len() as u64);
            self.op(op::CALLDATASIZE);
            self.op(op::LT);
            self.jump_if(revert);
        }

        let ret = self.asm.new_label(format!("abi_{}_ret", f.name.name));
        self.push_label(ret);
        for (i, p) in f.params.iter().enumerate() {
            self.push_u64(4 + 32 * i as u64);
            self.op(op::CALLDATALOAD);
            // Reject dirty values, as solc does.
            match p.ty {
                Type::U256 => {}
                Type::Bool => {
                    // 1 < v -> revert
                    self.dup(1, p.name.span)?;
                    self.push_u64(1);
                    self.op(op::LT);
                    self.jump_if(revert);
                }
                Type::Address => {
                    // v >> 160 != 0 -> revert
                    self.dup(1, p.name.span)?;
                    self.push_u64(0xa0);
                    self.op(op::SHR);
                    self.jump_if(revert);
                }
            }
        }
        let target = self.fn_labels[f.name.name.as_str()];
        self.jump(target);
        self.label(ret);

        if f.ret.is_some() {
            self.height = 1;
            // mstore(0, v); return(0, 32)
            self.push(&[]);
            self.op(op::MSTORE);
            self.push_u64(32);
            self.push(&[]);
            self.op(op::RETURN);
        } else {
            self.op(op::STOP);
        }
        Ok(())
    }

    /// Creation code: run `init` (if any), then return the runtime code that follows the init code.
    fn init_entry(&mut self, runtime_len: usize) -> Result<()> {
        self.height = 0;
        let revert = self.revert_label();
        self.op(op::CALLVALUE);
        self.jump_if(revert);

        if self.fns.contains_key("init") {
            let ret = self.asm.new_label("init_ret");
            self.push_label(ret);
            self.jump(self.fn_labels["init"]);
            self.label(ret);
            self.height = 0;
        }

        // codecopy(0, init_end, len); return(0, len)
        self.push_u64(runtime_len as u64);
        self.dup(1, Span::default())?;
        self.push_label(self.init_end);
        self.push(&[]);
        self.op(op::CODECOPY);
        self.push(&[]);
        self.op(op::RETURN);
        Ok(())
    }

    /// Emit every function reachable from `roots`, in source order.
    fn functions(&mut self, roots: Vec<&'a str>) -> Result<()> {
        let mut reachable: HashSet<&str> = HashSet::new();
        let mut work = roots;
        while let Some(name) = work.pop() {
            if reachable.insert(name) {
                let mut calls = Vec::new();
                calls_in_block(&self.fns[name].body, &mut calls);
                work.extend(calls.into_iter().filter(|c| self.fns.contains_key(c)));
            }
        }
        let mut order: Vec<&'a FnDecl> =
            self.fns.values().copied().filter(|f| reachable.contains(f.name.name.as_str())).collect();
        order.sort_by_key(|f| f.name.span.start);
        for f in order {
            self.function(f)?;
        }
        Ok(())
    }

    fn function(&mut self, f: &'a FnDecl) -> Result<()> {
        self.label(self.fn_labels[f.name.name.as_str()]);
        // Frame on entry: [ret, arg0, .., argN].
        self.height = 1 + f.params.len();
        self.scopes = vec![f.params.iter().enumerate().map(|(i, p)| (p.name.name.as_str(), i + 1)).collect()];
        self.loops.clear();
        let diverges = self.block(&f.body)?;
        if !diverges {
            // Falling off the end of a function with no return value (the checker
            // guarantees value-returning functions always diverge).
            self.ret(None)?;
        }
        Ok(())
    }

    /// Shared revert and panic stubs, emitted once per program.
    fn helpers(&mut self) {
        if let Some(l) = self.revert {
            self.height = 0;
            self.label(l);
            self.push(&[]);
            self.push(&[]);
            self.op(op::REVERT);
        }
        for (code, l) in self.panics.clone() {
            // mstore(0, 0x4e487b71 << 224); mstore(4, code); revert(0, 0x24)
            self.height = 0;
            self.label(l);
            self.push_u64(PANIC_SELECTOR);
            self.push_u64(0xe0);
            self.op(op::SHL);
            self.push(&[]);
            self.op(op::MSTORE);
            self.push_u64(code as u64);
            self.push_u64(4);
            self.op(op::MSTORE);
            self.push_u64(0x24);
            self.push(&[]);
            self.op(op::REVERT);
        }
    }

    // ---- statements ------------------------------------------------------------

    /// Returns whether the block diverges (never falls through).
    fn block(&mut self, b: &'a Block) -> Result<bool> {
        let base = self.height;
        self.scopes.push(vec![]);
        let mut diverged = false;
        for s in &b.stmts {
            self.stmt(s)?;
            if stmt_diverges(s) {
                // Anything after this point is unreachable; don't emit it.
                diverged = true;
                break;
            }
        }
        self.scopes.pop();
        if diverged {
            self.height = base;
        } else {
            while self.height > base {
                self.op(op::POP);
            }
        }
        Ok(diverged)
    }

    fn stmt(&mut self, s: &'a Stmt) -> Result<()> {
        match &s.kind {
            StmtKind::Let { name, value, .. } => {
                self.expr(value)?;
                let pos = self.height - 1;
                self.scopes.last_mut().unwrap().push((name.name.as_str(), pos));
            }
            StmtKind::Assign { target, op: bin, value } => match self.local(&target.name) {
                Some(pos) => {
                    if let Some(bin) = bin {
                        self.dup(self.height - pos, target.span)?;
                        self.expr(value)?;
                        self.binop(*bin);
                    } else {
                        self.expr(value)?;
                    }
                    // Overwrite the variable's slot with the new value on top.
                    self.swap(self.height - 1 - pos, target.span)?;
                    self.op(op::POP);
                }
                None => {
                    let slot = self.storage[target.name.as_str()];
                    if let Some(bin) = bin {
                        self.push_u64(slot);
                        self.op(op::SLOAD);
                        self.expr(value)?;
                        self.binop(*bin);
                    } else {
                        self.expr(value)?;
                    }
                    self.push_u64(slot);
                    self.op(op::SSTORE);
                }
            },
            StmtKind::If { cond, then, els } => {
                let else_l = self.asm.new_label("else");
                self.expr(cond)?;
                self.op(op::ISZERO);
                self.jump_if(else_l);
                let then_div = self.block(then)?;
                match els {
                    None => self.label(else_l),
                    Some(els) => {
                        let end = self.asm.new_label("end_if");
                        if !then_div {
                            self.jump(end);
                        }
                        self.label(else_l);
                        self.block(els)?;
                        self.label(end);
                    }
                }
            }
            StmtKind::While { cond, body } => {
                let cont = self.asm.new_label("while");
                let brk = self.asm.new_label("end_while");
                self.label(cont);
                self.expr(cond)?;
                self.op(op::ISZERO);
                self.jump_if(brk);
                self.loops.push(Loop { cont, brk, height: self.height });
                let diverges = self.block(body)?;
                self.loops.pop();
                if !diverges {
                    self.jump(cont);
                }
                self.label(brk);
            }
            StmtKind::Break | StmtKind::Continue => {
                let l = *self.loops.last().expect("checked: inside a loop");
                let target = if matches!(s.kind, StmtKind::Break) { l.brk } else { l.cont };
                let saved = self.height;
                while self.height > l.height {
                    self.op(op::POP);
                }
                self.jump(target);
                self.height = saved;
            }
            StmtKind::Return(value) => self.ret(value.as_ref())?,
            StmtKind::Expr(e) => {
                let before = self.height;
                self.expr(e)?;
                if self.height > before {
                    self.op(op::POP);
                }
            }
        }
        Ok(())
    }

    fn ret(&mut self, value: Option<&'a Expr>) -> Result<()> {
        let saved = self.height;
        match value {
            Some(v) => {
                self.expr(v)?;
                // [ret, ..frame.., v] -> [ret, v]
                while self.height > 2 {
                    self.swap(1, v.span)?;
                    self.op(op::POP);
                }
                self.swap(1, v.span)?;
                self.op(op::JUMP);
            }
            None => {
                while self.height > 1 {
                    self.op(op::POP);
                }
                self.op(op::JUMP);
            }
        }
        self.height = saved;
        Ok(())
    }

    fn local(&self, name: &str) -> Option<usize> {
        self.scopes.iter().rev().flat_map(|s| s.iter().rev()).find(|(n, _)| *n == name).map(|&(_, pos)| pos)
    }

    // ---- expressions -------------------------------------------------------------

    /// Evaluate `e`, leaving its value (if any) on top of the stack.
    fn expr(&mut self, e: &'a Expr) -> Result<()> {
        match &e.kind {
            ExprKind::Int(v) => self.push(u256::minimal_bytes(v)),
            ExprKind::Bool(b) => self.push_u64(*b as u64),
            ExprKind::Var(name) => match self.local(name) {
                Some(pos) => self.dup(self.height - pos, e.span)?,
                None => {
                    self.push_u64(self.storage[name.as_str()]);
                    self.op(op::SLOAD);
                }
            },
            ExprKind::Unary { op: un, expr } => {
                self.expr(expr)?;
                self.op(match un {
                    UnOp::Not => op::ISZERO,
                    UnOp::BitNot => op::NOT,
                });
            }
            ExprKind::Binary { op: BinOp::And, lhs, rhs } => {
                // lhs is false -> result is lhs, skip rhs
                let end = self.asm.new_label("and_end");
                self.expr(lhs)?;
                self.dup(1, e.span)?;
                self.op(op::ISZERO);
                self.jump_if(end);
                self.op(op::POP);
                self.expr(rhs)?;
                self.label(end);
            }
            ExprKind::Binary { op: BinOp::Or, lhs, rhs } => {
                // lhs is true -> result is lhs, skip rhs
                let end = self.asm.new_label("or_end");
                self.expr(lhs)?;
                self.dup(1, e.span)?;
                self.jump_if(end);
                self.op(op::POP);
                self.expr(rhs)?;
                self.label(end);
            }
            ExprKind::Binary { op: bin, lhs, rhs } => {
                self.expr(lhs)?;
                self.expr(rhs)?;
                self.binop(*bin);
            }
            ExprKind::Call { name, args } => self.call(name, args)?,
        }
        Ok(())
    }

    fn call(&mut self, name: &'a Ident, args: &'a [Expr]) -> Result<()> {
        match name.name.as_str() {
            "caller" => self.op(op::CALLER),
            "callvalue" => self.op(op::CALLVALUE),
            "timestamp" => self.op(op::TIMESTAMP),
            "number" => self.op(op::NUMBER),
            "require" => {
                let revert = self.revert_label();
                self.expr(&args[0])?;
                self.op(op::ISZERO);
                self.jump_if(revert);
            }
            "revert" => {
                let revert = self.revert_label();
                let saved = self.height;
                self.jump(revert);
                self.height = saved;
            }
            _ => {
                let f = self.fns[name.name.as_str()];
                let base = self.height;
                let ret = self.asm.new_label(format!("ret_{}", name.name));
                self.push_label(ret);
                for a in args {
                    self.expr(a)?;
                }
                self.jump(self.fn_labels[name.name.as_str()]);
                self.label(ret);
                self.height = base + f.ret.is_some() as usize;
            }
        }
        Ok(())
    }

    /// Apply a binary operator to `[.., a, b]` (b on top), leaving `[.., a op b]`.
    fn binop(&mut self, bin: BinOp) {
        let s = Span::default(); // DUP/SWAP depths here are constant and always valid
        match bin {
            BinOp::Add => {
                // s = a + b; overflow iff s < a
                let panic = self.panic_label(PANIC_OVERFLOW);
                self.dup(2, s).unwrap();
                self.dup(2, s).unwrap();
                self.op(op::ADD); // [a, b, s]
                self.dup(3, s).unwrap();
                self.dup(2, s).unwrap();
                self.op(op::LT); // s < a
                self.jump_if(panic);
                self.swap(2, s).unwrap();
                self.op(op::POP);
                self.op(op::POP);
            }
            BinOp::Sub => {
                // underflow iff a < b
                let panic = self.panic_label(PANIC_OVERFLOW);
                self.dup(1, s).unwrap();
                self.dup(3, s).unwrap();
                self.op(op::LT); // a < b
                self.jump_if(panic);
                self.swap(1, s).unwrap();
                self.op(op::SUB);
            }
            BinOp::Mul => {
                // p = a * b; overflow iff a != 0 && p / a != b
                let panic = self.panic_label(PANIC_OVERFLOW);
                self.dup(2, s).unwrap();
                self.dup(2, s).unwrap();
                self.op(op::MUL); // [a, b, p]
                self.dup(3, s).unwrap();
                self.dup(2, s).unwrap();
                self.op(op::DIV); // p / a  (0 when a == 0)
                self.dup(3, s).unwrap();
                self.op(op::EQ);
                self.dup(4, s).unwrap();
                self.op(op::ISZERO);
                self.op(op::OR); // ok = (p / a == b) || a == 0
                self.op(op::ISZERO);
                self.jump_if(panic);
                self.swap(2, s).unwrap();
                self.op(op::POP);
                self.op(op::POP);
            }
            BinOp::Div | BinOp::Mod => {
                let panic = self.panic_label(PANIC_DIV_ZERO);
                self.dup(1, s).unwrap();
                self.op(op::ISZERO);
                self.jump_if(panic);
                self.swap(1, s).unwrap();
                self.op(if bin == BinOp::Div { op::DIV } else { op::MOD });
            }
            // SHL/SHR take the shift amount on top: [a, b] -> a << b.
            BinOp::Shl => self.op(op::SHL),
            BinOp::Shr => self.op(op::SHR),
            BinOp::BitAnd => self.op(op::AND),
            BinOp::BitOr => self.op(op::OR),
            BinOp::BitXor => self.op(op::XOR),
            BinOp::Eq => self.op(op::EQ),
            BinOp::Ne => {
                self.op(op::EQ);
                self.op(op::ISZERO);
            }
            // With b on top, GT computes b > a, i.e. a < b.
            BinOp::Lt => self.op(op::GT),
            BinOp::Gt => self.op(op::LT),
            BinOp::Le => {
                self.op(op::LT); // b < a, i.e. a > b
                self.op(op::ISZERO);
            }
            BinOp::Ge => {
                self.op(op::GT); // b > a, i.e. a < b
                self.op(op::ISZERO);
            }
            BinOp::And | BinOp::Or => unreachable!("short-circuit operators are handled in expr"),
        }
    }
}

fn stack_too_deep(n: usize, span: Span) -> Error {
    Error::new(span, format!("stack too deep: this value is {n} slots down, but the EVM can only reach 16"))
}

fn calls_in_block<'a>(b: &'a Block, out: &mut Vec<&'a str>) {
    for s in &b.stmts {
        match &s.kind {
            StmtKind::Let { value, .. } | StmtKind::Assign { value, .. } | StmtKind::Expr(value) => {
                calls_in_expr(value, out)
            }
            StmtKind::Return(v) => v.iter().for_each(|v| calls_in_expr(v, out)),
            StmtKind::If { cond, then, els } => {
                calls_in_expr(cond, out);
                calls_in_block(then, out);
                els.iter().for_each(|b| calls_in_block(b, out));
            }
            StmtKind::While { cond, body } => {
                calls_in_expr(cond, out);
                calls_in_block(body, out);
            }
            StmtKind::Break | StmtKind::Continue => {}
        }
    }
}

fn calls_in_expr<'a>(e: &'a Expr, out: &mut Vec<&'a str>) {
    match &e.kind {
        ExprKind::Call { name, args } => {
            out.push(&name.name);
            args.iter().for_each(|a| calls_in_expr(a, out));
        }
        ExprKind::Unary { expr, .. } => calls_in_expr(expr, out),
        ExprKind::Binary { lhs, rhs, .. } => {
            calls_in_expr(lhs, out);
            calls_in_expr(rhs, out);
        }
        ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Var(_) => {}
    }
}
