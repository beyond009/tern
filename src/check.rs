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
    ("require", &[Type::Bool], None),
    ("revert", &[], None),
];

pub fn builtin(name: &str) -> Option<(&'static [Type], Option<Type>)> {
    BUILTINS.iter().find(|(n, ..)| *n == name).map(|&(_, params, ret)| (params, ret))
}

pub fn check(c: &Contract) -> Result<()> {
    let mut storage = HashMap::new();
    for s in &c.storage {
        if storage.insert(s.name.name.as_str(), s.ty).is_some() {
            return Err(Error::new(
                s.name.span,
                format!("storage variable `{}` is declared twice", s.name.name),
            ));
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
        if f.public {
            let sig = f.abi_signature();
            let sel = crate::abi::selector(&sig);
            if let Some(other) = selectors.insert(sel, sig.clone()) {
                return Err(Error::new(name.span, format!("selector of `{sig}` collides with `{other}`")));
            }
        }
        let mut seen = HashSet::new();
        for p in &f.params {
            if !seen.insert(p.name.name.as_str()) {
                return Err(Error::new(
                    p.name.span,
                    format!("parameter `{}` is declared twice", p.name.name),
                ));
            }
        }
    }

    let mut checker = Checker { storage, fns, scopes: vec![], ret: None, loops: 0 };
    for f in c.fns.iter().chain(&c.init) {
        checker.function(f)?;
    }
    Ok(())
}

struct Checker<'a> {
    storage: HashMap<&'a str, Type>,
    fns: HashMap<&'a str, &'a FnDecl>,
    scopes: Vec<HashMap<String, Type>>,
    ret: Option<Type>,
    loops: usize,
}

impl<'a> Checker<'a> {
    fn function(&mut self, f: &FnDecl) -> Result<()> {
        self.ret = f.ret;
        self.loops = 0;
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

    fn lookup(&self, name: &str) -> Option<Type> {
        self.scopes
            .iter()
            .rev()
            .find_map(|s| s.get(name).copied())
            .or_else(|| self.storage.get(name).copied())
    }

    fn block(&mut self, b: &Block) -> Result<()> {
        self.scopes.push(HashMap::new());
        for s in &b.stmts {
            self.stmt(s)?;
        }
        self.scopes.pop();
        Ok(())
    }

    fn stmt(&mut self, s: &Stmt) -> Result<()> {
        match &s.kind {
            StmtKind::Let { name, ty, value } => {
                let actual = self.value(value)?;
                if let Some(ty) = ty {
                    expect_type(value, *ty, actual)?;
                }
                self.declare(name, actual)
            }
            StmtKind::Assign { target, op, value } => {
                let ty = self.lookup(&target.name).ok_or_else(|| {
                    Error::new(target.span, format!("cannot find variable `{}`", target.name))
                })?;
                let actual = self.value(value)?;
                if op.is_some() && ty != Type::U256 {
                    return Err(Error::new(
                        target.span,
                        format!("compound assignment needs a `u256`, `{}` is `{}`", target.name, ty.name()),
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
            StmtKind::Expr(e) => self.expr(e).map(|_| ()),
        }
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
            ExprKind::Var(name) => self
                .lookup(name)
                .ok_or_else(|| Error::new(e.span, format!("cannot find variable `{name}`")))?,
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
                        (params.to_vec(), ret)
                    } else if let Some(f) = self.fns.get(name.name.as_str()) {
                        (f.params.iter().map(|p| p.ty).collect(), f.ret)
                    } else {
                        return Err(Error::new(name.span, format!("cannot find function `{}`", name.name)));
                    };
                if args.len() != params.len() {
                    return Err(Error::new(
                        e.span,
                        format!(
                            "`{}` takes {} argument(s) but {} were given",
                            name.name,
                            params.len(),
                            args.len()
                        ),
                    ));
                }
                for (arg, want) in args.iter().zip(params) {
                    let ty = self.value(arg)?;
                    expect_type(arg, want, ty)?;
                }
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
