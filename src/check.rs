//! Semantic analysis: name resolution, type checking and control-flow rules.
//!
//! The checker only validates. Code generation runs afterwards and can assume a
//! well-typed program, which keeps both passes simple.

use std::collections::{HashMap, HashSet};

use crate::ast::*;
use crate::error::{Error, Result, Span};

/// Built-in functions: name, parameter types, return type.
pub const BUILTINS: &[(&str, &[Type], Option<Type>)] = &[
    ("caller", &[], Some(Type::Address)),
    ("callvalue", &[], Some(Type::U256)),
    ("timestamp", &[], Some(Type::U256)),
    ("number", &[], Some(Type::U256)),
    ("this", &[], Some(Type::Address)),
    ("balance", &[Type::Address], Some(Type::U256)),
    ("require", &[Type::Bool], None),
    ("revert", &[], None),
    ("send_value", &[Type::Address, Type::U256], None),
];

/// Built-ins that change state and so are not allowed in `view` functions.
const STATE_CHANGING_BUILTINS: &[&str] = &["send_value"];

pub fn builtin(name: &str) -> Option<(&'static [Type], Option<Type>)> {
    BUILTINS.iter().find(|(n, ..)| *n == name).map(|&(_, params, ret)| (params, ret))
}

/// The EVM's LOG4 has room for topic 0 (the signature hash) plus three indexed values.
const MAX_INDEXED: usize = 3;

pub fn check(c: &Contract) -> Result<()> {
    let mut storage = HashMap::new();
    for s in &c.storage {
        if storage.insert(s.name.name.as_str(), &s.ty).is_some() {
            return Err(Error::new(
                s.name.span,
                format!("storage variable `{}` is declared twice", s.name.name),
            ));
        }
    }

    let mut events = HashMap::new();
    for e in &c.events {
        if events.insert(e.name.name.as_str(), e).is_some() {
            return Err(Error::new(e.name.span, format!("event `{}` is declared twice", e.name.name)));
        }
        unique_names(e.params.iter().map(|p| &p.name))?;
        if let Some(p) = e.params.iter().filter(|p| p.indexed).nth(MAX_INDEXED) {
            return Err(Error::new(p.name.span, "an event can have at most 3 indexed parameters"));
        }
    }

    let mut fns = HashMap::new();
    let mut selectors = HashMap::new();
    for f in &c.fns {
        let name = &f.name;
        if builtin(&name.name).is_some() || name.name == "init" {
            return Err(Error::new(name.span, format!("`{}` is a reserved name", name.name)));
        }
        if storage.contains_key(name.name.as_str()) {
            return Err(Error::new(name.span, format!("`{}` is already a storage variable", name.name)));
        }
        if fns.insert(name.name.as_str(), f).is_some() {
            return Err(Error::new(name.span, format!("function `{}` is defined twice", name.name)));
        }
        if f.payable && !f.public {
            return Err(Error::new(name.span, "only `pub` functions and `init` can be `payable`"));
        }
        if f.public {
            let sig = f.abi_signature();
            let sel = crate::abi::selector(&sig);
            if let Some(other) = selectors.insert(sel, sig.clone()) {
                return Err(Error::new(name.span, format!("selector of `{sig}` collides with `{other}`")));
            }
        }
    }
    for f in c.fns.iter().chain(&c.init) {
        unique_names(f.params.iter().map(|p| &p.name))?;
        if let Some(d) = &f.effects {
            effect_decl(f, d, &storage, &events)?;
        }
    }

    let mut checker = Checker { storage, events, fns, scopes: vec![], ret: None, loops: 0, view: None };
    for f in c.fns.iter().chain(&c.init) {
        checker.function(f)?;
    }
    Ok(())
}

/// An effect declaration must name real storage and events, with one key per
/// mapping level. Whether the body keeps to it is [`crate::effects::verify`]'s job.
fn effect_decl(
    f: &FnDecl,
    d: &EffectDecl,
    storage: &HashMap<&str, &StorageTy>,
    events: &HashMap<&str, &EventDecl>,
) -> Result<()> {
    if f.view {
        return Err(Error::new(d.span, "`view` functions have no effects to declare"));
    }
    for w in &d.writes {
        let n = &w.name.name;
        let want = match storage.get(n.as_str()) {
            None => return Err(Error::new(w.name.span, format!("cannot find storage variable `{n}`"))),
            Some(StorageTy::Value(_)) => 0,
            Some(StorageTy::Mapping { keys, .. }) => keys.len(),
        };
        if w.keys.len() != want {
            let msg = format!("`{n}` needs {want} key(s) here, found {}", w.keys.len());
            return Err(Error::new(w.span, msg));
        }
    }
    for e in &d.emits {
        if !events.contains_key(e.name.as_str()) {
            return Err(Error::new(e.span, format!("cannot find event `{}`", e.name)));
        }
    }
    Ok(())
}

fn unique_names<'a>(names: impl Iterator<Item = &'a Ident>) -> Result<()> {
    let mut seen = HashSet::new();
    for n in names {
        if !seen.insert(n.name.as_str()) {
            return Err(Error::new(n.span, format!("parameter `{}` is declared twice", n.name)));
        }
    }
    Ok(())
}

struct Checker<'a> {
    storage: HashMap<&'a str, &'a StorageTy>,
    events: HashMap<&'a str, &'a EventDecl>,
    fns: HashMap<&'a str, &'a FnDecl>,
    scopes: Vec<HashMap<String, Type>>,
    ret: Option<Type>,
    loops: usize,
    /// Name of the current function if it is `view`.
    view: Option<&'a str>,
}

impl<'a> Checker<'a> {
    fn function(&mut self, f: &'a FnDecl) -> Result<()> {
        self.ret = f.ret;
        self.loops = 0;
        self.view = f.view.then_some(f.name.name.as_str());
        self.scopes = vec![HashMap::new()];
        for p in &f.params {
            self.declare(&p.name, p.ty)?;
        }
        self.block(&f.body)?;
        if f.ret.is_some() && !block_diverges(&f.body) {
            let end = Span::new(f.body.span.end - 1, f.body.span.end);
            return Err(Error::new(
                end,
                format!("function `{}` may end without returning a value", f.name.name),
            ));
        }
        Ok(())
    }

    /// Error if the current function is `view` and `what` would modify state.
    fn not_in_view(&self, span: Span, what: &str) -> Result<()> {
        match self.view {
            Some(f) => Err(Error::new(span, format!("view function `{f}` cannot {what}"))),
            None => Ok(()),
        }
    }

    fn declare(&mut self, name: &Ident, ty: Type) -> Result<()> {
        if self.storage.contains_key(name.name.as_str()) {
            return Err(Error::new(name.span, format!("`{}` shadows a storage variable", name.name)));
        }
        let scope = self.scopes.last_mut().unwrap();
        if scope.contains_key(&name.name) {
            return Err(Error::new(name.span, format!("`{}` is already declared in this scope", name.name)));
        }
        scope.insert(name.name.clone(), ty);
        Ok(())
    }

    fn local(&self, name: &str) -> Option<Type> {
        self.scopes.iter().rev().find_map(|s| s.get(name).copied())
    }

    /// The type of `name[keys...]` (no keys: a plain variable), and whether it lives in storage.
    fn place(&mut self, name: &Ident, keys: &[Expr], span: Span) -> Result<(Type, bool)> {
        if keys.is_empty()
            && let Some(ty) = self.local(&name.name)
        {
            return Ok((ty, false));
        }
        let n = &name.name;
        match (self.storage.get(n.as_str()), keys.len()) {
            (None, _) => Err(Error::new(name.span, format!("cannot find variable `{n}`"))),
            (Some(StorageTy::Value(ty)), 0) => Ok((*ty, true)),
            (Some(StorageTy::Value(_)), _) => Err(Error::new(span, format!("`{n}` is not a mapping"))),
            (Some(StorageTy::Mapping { keys: want, value }), _) => {
                let (want, value) = (want.clone(), *value);
                if keys.len() != want.len() {
                    let msg = format!("mapping `{n}` needs {} key(s), found {}", want.len(), keys.len());
                    return Err(Error::new(span, msg));
                }
                for (key, want) in keys.iter().zip(want) {
                    let ty = self.value(key)?;
                    expect_type(key, want, ty)?;
                }
                Ok((value, true))
            }
        }
    }

    fn block(&mut self, b: &'a Block) -> Result<()> {
        self.scopes.push(HashMap::new());
        for s in &b.stmts {
            self.stmt(s)?;
        }
        self.scopes.pop();
        Ok(())
    }

    fn stmt(&mut self, s: &'a Stmt) -> Result<()> {
        match &s.kind {
            StmtKind::Let { name, ty, value } => {
                let actual = self.value(value)?;
                if let Some(ty) = ty {
                    expect_type(value, *ty, actual)?;
                }
                self.declare(name, actual)
            }
            StmtKind::Assign { target, op, value } => {
                let (ty, in_storage) = self.place(&target.name, &target.keys, target.span)?;
                if in_storage {
                    self.not_in_view(target.span, "write to storage")?;
                }
                let actual = self.value(value)?;
                if op.is_some() && ty != Type::U256 {
                    return Err(Error::new(
                        target.span,
                        format!("compound assignment needs a `u256`, found `{}`", ty.name()),
                    ));
                }
                expect_type(value, ty, actual)
            }
            StmtKind::If { cond, then, els } => {
                let ty = self.value(cond)?;
                expect_type(cond, Type::Bool, ty)?;
                self.block(then)?;
                if let Some(els) = els {
                    self.block(els)?;
                }
                Ok(())
            }
            StmtKind::While { cond, body } => {
                let ty = self.value(cond)?;
                expect_type(cond, Type::Bool, ty)?;
                self.loops += 1;
                self.block(body)?;
                self.loops -= 1;
                Ok(())
            }
            StmtKind::Break | StmtKind::Continue => {
                if self.loops == 0 {
                    return Err(Error::new(s.span, "`break` and `continue` must be inside a loop"));
                }
                Ok(())
            }
            StmtKind::Return(value) => match (value, self.ret) {
                (None, None) => Ok(()),
                (Some(v), Some(ty)) => {
                    let actual = self.value(v)?;
                    expect_type(v, ty, actual)
                }
                (None, Some(ty)) => {
                    Err(Error::new(s.span, format!("this function must return a `{}`", ty.name())))
                }
                (Some(v), None) => Err(Error::new(v.span, "this function does not return a value")),
            },
            StmtKind::Emit { event, args } => {
                self.not_in_view(s.span, "emit events")?;
                let decl = self
                    .events
                    .get(event.name.as_str())
                    .ok_or_else(|| Error::new(event.span, format!("cannot find event `{}`", event.name)))?;
                let params: Vec<Type> = decl.params.iter().map(|p| p.ty).collect();
                self.args(&event.name, s.span, args, &params)
            }
            StmtKind::Expr(e) => self.expr(e).map(|_| ()),
        }
    }

    fn args(&mut self, name: &str, span: Span, args: &[Expr], params: &[Type]) -> Result<()> {
        if args.len() != params.len() {
            return Err(Error::new(
                span,
                format!("`{name}` takes {} argument(s) but {} were given", params.len(), args.len()),
            ));
        }
        for (arg, want) in args.iter().zip(params) {
            let ty = self.value(arg)?;
            expect_type(arg, *want, ty)?;
        }
        Ok(())
    }

    /// Type of an expression that must produce a value.
    fn value(&mut self, e: &Expr) -> Result<Type> {
        self.expr(e)?.ok_or_else(|| Error::new(e.span, "this expression does not produce a value"))
    }

    /// Type of an expression; `None` for calls to functions without a return value.
    fn expr(&mut self, e: &Expr) -> Result<Option<Type>> {
        Ok(Some(match &e.kind {
            ExprKind::Int(_) => Type::U256,
            ExprKind::Bool(_) => Type::Bool,
            ExprKind::Var(name) => {
                let ident = Ident { name: name.clone(), span: e.span };
                match self.place(&ident, &[], e.span) {
                    Err(_) if matches!(self.storage.get(name.as_str()), Some(StorageTy::Mapping { .. })) => {
                        let msg = format!("mapping `{name}` can only be used with keys, as in `{name}[key]`");
                        return Err(Error::new(e.span, msg));
                    }
                    other => other?.0,
                }
            }
            ExprKind::Index { name, keys } => self.place(name, keys, e.span)?.0,
            ExprKind::Cast { ty, expr } => {
                let from = self.value(expr)?;
                let ok = match ty {
                    Type::Address => matches!(from, Type::U256 | Type::Address),
                    Type::U256 => true,
                    Type::Bool => false,
                };
                if !ok {
                    let msg = format!("cannot convert `{}` to `{}`", from.name(), ty.name());
                    return Err(Error::new(e.span, msg));
                }
                *ty
            }
            ExprKind::Unary { op, expr } => {
                let ty = self.value(expr)?;
                let want = match op {
                    UnOp::Not => Type::Bool,
                    UnOp::BitNot => Type::U256,
                };
                expect_type(expr, want, ty)?;
                want
            }
            ExprKind::Binary { op, lhs, rhs } => {
                let l = self.value(lhs)?;
                let r = self.value(rhs)?;
                match op {
                    BinOp::Eq | BinOp::Ne => {
                        if l != r {
                            return Err(Error::new(
                                e.span,
                                format!("cannot compare `{}` with `{}`", l.name(), r.name()),
                            ));
                        }
                        Type::Bool
                    }
                    BinOp::And | BinOp::Or => {
                        expect_type(lhs, Type::Bool, l)?;
                        expect_type(rhs, Type::Bool, r)?;
                        Type::Bool
                    }
                    BinOp::Lt | BinOp::Gt | BinOp::Le | BinOp::Ge => {
                        expect_type(lhs, Type::U256, l)?;
                        expect_type(rhs, Type::U256, r)?;
                        Type::Bool
                    }
                    _ => {
                        expect_type(lhs, Type::U256, l)?;
                        expect_type(rhs, Type::U256, r)?;
                        Type::U256
                    }
                }
            }
            ExprKind::Call { name, args } => {
                let (params, ret): (Vec<Type>, Option<Type>) =
                    if let Some((params, ret)) = builtin(&name.name) {
                        if STATE_CHANGING_BUILTINS.contains(&name.name.as_str()) {
                            self.not_in_view(e.span, &format!("call `{}`", name.name))?;
                        }
                        (params.to_vec(), ret)
                    } else if let Some(f) = self.fns.get(name.name.as_str()) {
                        if !f.view {
                            self.not_in_view(e.span, &format!("call non-view function `{}`", name.name))?;
                        }
                        (f.params.iter().map(|p| p.ty).collect(), f.ret)
                    } else {
                        return Err(Error::new(name.span, format!("cannot find function `{}`", name.name)));
                    };
                self.args(&name.name, e.span, args, &params)?;
                return Ok(ret);
            }
        }))
    }
}

fn expect_type(e: &Expr, want: Type, got: Type) -> Result<()> {
    if want == got {
        Ok(())
    } else {
        Err(Error::new(e.span, format!("expected `{}`, found `{}`", want.name(), got.name())))
    }
}

/// Whether control can never fall off the end of this block.
pub fn block_diverges(b: &Block) -> bool {
    b.stmts.iter().any(stmt_diverges)
}

pub fn stmt_diverges(s: &Stmt) -> bool {
    match &s.kind {
        StmtKind::Return(_) | StmtKind::Break | StmtKind::Continue => true,
        StmtKind::Expr(Expr { kind: ExprKind::Call { name, .. }, .. }) => name.name == "revert",
        StmtKind::If { then, els: Some(els), .. } => block_diverges(then) && block_diverges(els),
        // `while true` without a `break` never exits.
        StmtKind::While { cond: Expr { kind: ExprKind::Bool(true), .. }, body } => !contains_break(body),
        _ => false,
    }
}

/// Whether a loop body contains a `break` that targets this loop.
fn contains_break(b: &Block) -> bool {
    b.stmts.iter().any(|s| match &s.kind {
        StmtKind::Break => true,
        StmtKind::If { then, els, .. } => contains_break(then) || els.as_ref().is_some_and(contains_break),
        _ => false, // nested loops own their breaks
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn check_src(body: &str) -> Result<()> {
        let src = format!("contract C {{ storage s: u256; fn g() {{}} {body} }}");
        let c = crate::parser::parse(crate::lexer::lex(&src)?)?;
        check(&c)
    }

    fn err(body: &str) -> String {
        check_src(body).unwrap_err().msg
    }

    #[test]
    fn accepts_valid_programs() {
        check_src(
            "pub fn f(a: u256, b: bool) -> u256 { if b && a > 1 { return a; } let x = a + s; return x; }",
        )
        .unwrap();
        check_src("fn f(x: u256) -> u256 { while true { x += 1; } }").unwrap();
        check_src("fn f() -> u256 { revert(); }").unwrap();
    }

    #[test]
    fn type_errors() {
        assert_eq!(err("fn f() { let x: bool = 1; }"), "expected `bool`, found `u256`");
        assert_eq!(err("fn f() { if 1 {} }"), "expected `bool`, found `u256`");
        assert_eq!(err("fn f() { let a = caller() == 1; }"), "cannot compare `address` with `u256`");
        assert_eq!(err("fn f() { let x = g(); }"), "this expression does not produce a value");
        assert_eq!(err("fn f() { require(true, 1); }"), "`require` takes 1 argument(s) but 2 were given");
    }

    #[test]
    fn name_errors() {
        assert_eq!(err("fn f() { x = 1; }"), "cannot find variable `x`");
        assert_eq!(err("fn f() { h(); }"), "cannot find function `h`");
        assert_eq!(err("fn f() { let s = 1; }"), "`s` shadows a storage variable");
        assert_eq!(err("fn f() { let a = 1; let a = 2; }"), "`a` is already declared in this scope");
        assert_eq!(err("fn caller() {}"), "`caller` is a reserved name");
    }

    #[test]
    fn mappings_events_and_view() {
        let ok = "storage m: mapping(address => mapping(u256 => bool));
            event E(indexed a: address, b: u256);
            pub view fn get(a: address) -> bool { return m[a][1]; }
            pub fn set(a: address) { m[a][2] = true; emit E(a, 1); }
            pub payable fn pay() { send_value(caller(), u256(caller()) + callvalue()); }
            fn cast() -> address { return address(1); }";
        check_src(ok).unwrap();

        let m = "storage m: mapping(address => mapping(u256 => bool)); event E(indexed a: address);";
        let e = |body: &str| err(&format!("{m} {body}"));
        assert_eq!(e("fn f() { let x = m; }"), "mapping `m` can only be used with keys, as in `m[key]`");
        assert_eq!(e("fn f() { let x = m[caller()]; }"), "mapping `m` needs 2 key(s), found 1");
        assert_eq!(e("fn f() { let x = m[1][1]; }"), "expected `address`, found `u256`");
        assert_eq!(e("fn f() { let x = s[1]; }"), "`s` is not a mapping");
        assert_eq!(e("fn f() { m[caller()][0] += 1; }"), "compound assignment needs a `u256`, found `bool`");
        assert_eq!(e("fn f() { emit E(1); }"), "expected `address`, found `u256`");
        assert_eq!(e("fn f() { emit F(); }"), "cannot find event `F`");
        assert_eq!(e("view fn f() { s = 1; }"), "view function `f` cannot write to storage");
        assert_eq!(e("view fn f() { m[caller()][0] = true; }"), "view function `f` cannot write to storage");
        assert_eq!(e("view fn f() { emit E(caller()); }"), "view function `f` cannot emit events");
        assert_eq!(e("view fn f() { g(); }"), "view function `f` cannot call non-view function `g`");
        assert_eq!(
            e("view fn f() { send_value(caller(), 1); }"),
            "view function `f` cannot call `send_value`"
        );
        assert_eq!(e("payable fn f() {}"), "only `pub` functions and `init` can be `payable`");
        assert_eq!(e("fn f() { let a = address(true); }"), "cannot convert `bool` to `address`");
        assert_eq!(
            err("event E(indexed a: u256, indexed b: u256, indexed c: u256, indexed d: u256);"),
            "an event can have at most 3 indexed parameters"
        );
    }

    #[test]
    fn control_flow_errors() {
        assert_eq!(
            err("fn f() -> u256 { if true { return 1; } }"),
            "function `f` may end without returning a value"
        );
        assert_eq!(
            err("fn f() -> u256 { while true { break; } }"),
            "function `f` may end without returning a value"
        );
        assert_eq!(err("fn f() { break; }"), "`break` and `continue` must be inside a loop");
        assert_eq!(err("fn f() { return 1; }"), "this function does not return a value");
    }
}
