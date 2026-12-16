//! Recursive-descent parser. Expressions use precedence climbing.
//!
//! Grammar (informal):
//!
//! ```text
//! contract  := "contract" IDENT "{" item* "}"
//! item      := "storage" IDENT ":" type ";"
//!            | "init" block
//!            | "pub"? "fn" IDENT "(" params? ")" ("->" type)? block
//! stmt      := "let" IDENT (":" type)? "=" expr ";"
//!            | IDENT ("=" | "+=" | "-=" | "*=") expr ";"
//!            | "if" expr block ("else" (if-stmt | block))?
//!            | "while" expr block
//!            | "break" ";" | "continue" ";" | "return" expr? ";"
//!            | expr ";"
//! ```
//!
//! Operator precedence follows Rust: bitwise operators bind tighter than
//! comparisons, and comparisons cannot be chained.

use crate::ast::*;
use crate::error::{Error, Result, Span};
use crate::lexer::{Tok, Token};

pub fn parse(tokens: Vec<Token>) -> Result<Contract> {
    let mut p = Parser { tokens, pos: 0 };
    let contract = p.contract()?;
    p.expect(Tok::Eof)?;
    Ok(contract)
}

struct Parser {
    tokens: Vec<Token>,
    pos: usize,
}

/// Binary operator precedence: higher binds tighter.
fn binop(tok: &Tok) -> Option<(BinOp, u8)> {
    Some(match tok {
        Tok::OrOr => (BinOp::Or, 1),
        Tok::AndAnd => (BinOp::And, 2),
        Tok::EqEq => (BinOp::Eq, 3),
        Tok::NotEq => (BinOp::Ne, 3),
        Tok::Lt => (BinOp::Lt, 3),
        Tok::Gt => (BinOp::Gt, 3),
        Tok::Le => (BinOp::Le, 3),
        Tok::Ge => (BinOp::Ge, 3),
        Tok::Pipe => (BinOp::BitOr, 4),
        Tok::Caret => (BinOp::BitXor, 5),
        Tok::Amp => (BinOp::BitAnd, 6),
        Tok::Shl => (BinOp::Shl, 7),
        Tok::Shr => (BinOp::Shr, 7),
        Tok::Plus => (BinOp::Add, 8),
        Tok::Minus => (BinOp::Sub, 8),
        Tok::Star => (BinOp::Mul, 9),
        Tok::Slash => (BinOp::Div, 9),
        Tok::Percent => (BinOp::Mod, 9),
        _ => return None,
    })
}

const COMPARISON_PREC: u8 = 3;

impl Parser {
    fn peek(&self) -> &Tok {
        &self.tokens[self.pos].tok
    }

    fn peek_at(&self, n: usize) -> &Tok {
        &self.tokens[(self.pos + n).min(self.tokens.len() - 1)].tok
    }

    fn span(&self) -> Span {
        self.tokens[self.pos].span
    }

    fn prev_span(&self) -> Span {
        self.tokens[self.pos.saturating_sub(1)].span
    }

    fn bump(&mut self) -> Token {
        let t = self.tokens[self.pos].clone();
        if self.pos < self.tokens.len() - 1 {
            self.pos += 1;
        }
        t
    }

    fn eat(&mut self, tok: Tok) -> bool {
        if *self.peek() == tok {
            self.bump();
            true
        } else {
            false
        }
    }

    fn unexpected(&self, what: &str) -> Error {
        Error::new(self.span(), format!("expected {what}, found {}", self.peek().describe()))
    }

    fn expect(&mut self, tok: Tok) -> Result<Span> {
        if *self.peek() == tok { Ok(self.bump().span) } else { Err(self.unexpected(&tok.describe())) }
    }

    fn ident(&mut self) -> Result<Ident> {
        match self.peek().clone() {
            Tok::Ident(name) => {
                let span = self.bump().span;
                Ok(Ident { name, span })
            }
            _ => Err(self.unexpected("identifier")),
        }
    }

    fn ty(&mut self) -> Result<Type> {
        let ty = match self.peek() {
            Tok::U256 => Type::U256,
            Tok::Bool => Type::Bool,
            Tok::Address => Type::Address,
            _ => return Err(self.unexpected("type (`u256`, `bool` or `address`)")),
        };
        self.bump();
        Ok(ty)
    }

    fn contract(&mut self) -> Result<Contract> {
        self.expect(Tok::Contract)?;
        let name = self.ident()?;
        self.expect(Tok::LBrace)?;
        let mut contract = Contract { name, storage: vec![], init: None, fns: vec![] };

        loop {
            match self.peek() {
                Tok::RBrace => {
                    self.bump();
                    break;
                }
                Tok::Storage => {
                    self.bump();
                    let name = self.ident()?;
                    self.expect(Tok::Colon)?;
                    let ty = self.ty()?;
                    self.expect(Tok::Semi)?;
                    contract.storage.push(StorageDecl { name, ty });
                }
                Tok::Init => {
                    let span = self.bump().span;
                    if contract.init.is_some() {
                        return Err(Error::new(span, "a contract can only have one `init` block"));
                    }
                    let body = self.block()?;
                    let name = Ident { name: "init".into(), span };
                    contract.init = Some(FnDecl { name, public: false, params: vec![], ret: None, body });
                }
                Tok::Pub | Tok::Fn => contract.fns.push(self.function()?),
                _ => return Err(self.unexpected("`storage`, `init`, `fn` or `}`")),
            }
        }
        Ok(contract)
    }

    fn function(&mut self) -> Result<FnDecl> {
        let public = self.eat(Tok::Pub);
        self.expect(Tok::Fn)?;
        let name = self.ident()?;
        self.expect(Tok::LParen)?;
        let mut params = Vec::new();
        while *self.peek() != Tok::RParen {
            let name = self.ident()?;
            self.expect(Tok::Colon)?;
            let ty = self.ty()?;
            params.push(Param { name, ty });
            if !self.eat(Tok::Comma) {
                break;
            }
        }
        self.expect(Tok::RParen)?;
        let ret = if self.eat(Tok::Arrow) { Some(self.ty()?) } else { None };
        let body = self.block()?;
        Ok(FnDecl { name, public, params, ret, body })
    }

    fn block(&mut self) -> Result<Block> {
        let start = self.expect(Tok::LBrace)?;
        let mut stmts = Vec::new();
        while *self.peek() != Tok::RBrace {
            if *self.peek() == Tok::Eof {
                return Err(self.unexpected("`}`"));
            }
            stmts.push(self.stmt()?);
        }
        let end = self.expect(Tok::RBrace)?;
        Ok(Block { stmts, span: start.to(end) })
    }

    fn stmt(&mut self) -> Result<Stmt> {
        let start = self.span();
        let kind = match self.peek() {
            Tok::Let => {
                self.bump();
                let name = self.ident()?;
                let ty = if self.eat(Tok::Colon) { Some(self.ty()?) } else { None };
                self.expect(Tok::Eq)?;
                let value = self.expr()?;
                self.expect(Tok::Semi)?;
                StmtKind::Let { name, ty, value }
            }
            Tok::If => return self.if_stmt(),
            Tok::While => {
                self.bump();
                let cond = self.expr()?;
                let body = self.block()?;
                StmtKind::While { cond, body }
            }
            Tok::Break => {
                self.bump();
                self.expect(Tok::Semi)?;
                StmtKind::Break
            }
            Tok::Continue => {
                self.bump();
                self.expect(Tok::Semi)?;
                StmtKind::Continue
            }
            Tok::Return => {
                self.bump();
                let value = if *self.peek() == Tok::Semi { None } else { Some(self.expr()?) };
                self.expect(Tok::Semi)?;
                StmtKind::Return(value)
            }
            Tok::Ident(_)
                if matches!(self.peek_at(1), Tok::Eq | Tok::PlusEq | Tok::MinusEq | Tok::StarEq) =>
            {
                let target = self.ident()?;
                let op = match self.bump().tok {
                    Tok::PlusEq => Some(BinOp::Add),
                    Tok::MinusEq => Some(BinOp::Sub),
                    Tok::StarEq => Some(BinOp::Mul),
                    _ => None,
                };
                let value = self.expr()?;
                self.expect(Tok::Semi)?;
                StmtKind::Assign { target, op, value }
            }
            _ => {
                let expr = self.expr()?;
                self.expect(Tok::Semi)?;
                StmtKind::Expr(expr)
            }
        };
        Ok(Stmt { kind, span: start.to(self.prev_span()) })
    }

    /// `if` statements; `else if` becomes an `else` block holding a single `if`.
    fn if_stmt(&mut self) -> Result<Stmt> {
        let start = self.expect(Tok::If)?;
        let cond = self.expr()?;
        let then = self.block()?;
        let els = if self.eat(Tok::Else) {
            if *self.peek() == Tok::If {
                let nested = self.if_stmt()?;
                Some(Block { span: nested.span, stmts: vec![nested] })
            } else {
                Some(self.block()?)
            }
        } else {
            None
        };
        Ok(Stmt { kind: StmtKind::If { cond, then, els }, span: start.to(self.prev_span()) })
    }

    fn expr(&mut self) -> Result<Expr> {
        self.binary(0)
    }

    /// Precedence climbing: parse operators that bind tighter than `min_prec`.
    fn binary(&mut self, min_prec: u8) -> Result<Expr> {
        let mut lhs = self.unary()?;
        while let Some((op, prec)) = binop(self.peek()) {
            if prec <= min_prec {
                break;
            }
            self.bump();
            let rhs = self.binary(prec)?;
            if prec == COMPARISON_PREC && matches!(binop(self.peek()), Some((_, COMPARISON_PREC))) {
                return Err(Error::new(
                    self.span(),
                    "comparison operators cannot be chained; use parentheses",
                ));
            }
            let span = lhs.span.to(rhs.span);
            lhs = Expr { kind: ExprKind::Binary { op, lhs: Box::new(lhs), rhs: Box::new(rhs) }, span };
        }
        Ok(lhs)
    }

    fn unary(&mut self) -> Result<Expr> {
        let op = match self.peek() {
            Tok::Bang => UnOp::Not,
            Tok::Tilde => UnOp::BitNot,
            _ => return self.primary(),
        };
        let start = self.bump().span;
        let expr = self.unary()?;
        let span = start.to(expr.span);
        Ok(Expr { kind: ExprKind::Unary { op, expr: Box::new(expr) }, span })
    }

    fn primary(&mut self) -> Result<Expr> {
        let span = self.span();
        let kind = match self.peek().clone() {
            Tok::Int(v) => {
                self.bump();
                ExprKind::Int(v)
            }
            Tok::True => {
                self.bump();
                ExprKind::Bool(true)
            }
            Tok::False => {
                self.bump();
                ExprKind::Bool(false)
            }
            Tok::LParen => {
                self.bump();
                let inner = self.expr()?;
                let end = self.expect(Tok::RParen)?;
                return Ok(Expr { kind: inner.kind, span: span.to(end) });
            }
            Tok::Ident(_) => {
                let name = self.ident()?;
                if self.eat(Tok::LParen) {
                    let mut args = Vec::new();
                    while *self.peek() != Tok::RParen {
                        args.push(self.expr()?);
                        if !self.eat(Tok::Comma) {
                            break;
                        }
                    }
                    let end = self.expect(Tok::RParen)?;
                    return Ok(Expr { kind: ExprKind::Call { name, args }, span: span.to(end) });
                }
                ExprKind::Var(name.name)
            }
            _ => return Err(self.unexpected("expression")),
        };
        Ok(Expr { kind, span })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lexer::lex;

    fn parse_src(src: &str) -> Result<Contract> {
        parse(lex(src)?)
    }

    fn body_expr(src: &str) -> Expr {
        let c = parse_src(&format!("contract C {{ fn f() {{ {src}; }} }}")).unwrap();
        match &c.fns[0].body.stmts[0].kind {
            StmtKind::Expr(e) => e.clone(),
            other => panic!("not an expression: {other:?}"),
        }
    }

    /// Fully parenthesize an expression to make precedence visible.
    fn show(e: &Expr) -> String {
        match &e.kind {
            ExprKind::Int(v) => crate::u256::minimal_bytes(v).last().copied().unwrap_or(0).to_string(),
            ExprKind::Bool(b) => b.to_string(),
            ExprKind::Var(n) => n.clone(),
            ExprKind::Call { name, args } => {
                format!("{}({})", name.name, args.iter().map(show).collect::<Vec<_>>().join(","))
            }
            ExprKind::Unary { op: UnOp::Not, expr } => format!("!{}", show(expr)),
            ExprKind::Unary { op: UnOp::BitNot, expr } => format!("~{}", show(expr)),
            ExprKind::Binary { op, lhs, rhs } => format!("({} {} {})", show(lhs), op.symbol(), show(rhs)),
        }
    }

    #[test]
    fn precedence() {
        assert_eq!(show(&body_expr("1 + 2 * 3")), "(1 + (2 * 3))");
        assert_eq!(show(&body_expr("1 - 2 - 3")), "((1 - 2) - 3)");
        assert_eq!(show(&body_expr("a & b == c")), "((a & b) == c)");
        assert_eq!(show(&body_expr("a || b && !c")), "(a || (b && !c))");
        assert_eq!(show(&body_expr("f(1, x + 1) << 2")), "(f(1,(x + 1)) << 2)");
    }

    #[test]
    fn chained_comparison_is_an_error() {
        let err = parse_src("contract C { fn f() { a < b < c; } }").unwrap_err();
        assert!(err.msg.contains("cannot be chained"));
    }

    #[test]
    fn items_and_statements() {
        let c = parse_src(
            "contract C {
                storage x: u256;
                init { x = 1; }
                pub fn get(a: u256, b: bool) -> u256 {
                    if b { return a; } else if a > 1 { x += 1; } else { }
                    while true { break; }
                    return x;
                }
            }",
        )
        .unwrap();
        assert_eq!(c.storage.len(), 1);
        assert!(c.init.is_some());
        assert_eq!(c.fns[0].abi_signature(), "get(uint256,bool)");
    }

    #[test]
    fn helpful_errors() {
        let err = parse_src("contract C { fn f() { let x = 1 } }").unwrap_err();
        assert_eq!(err.msg, "expected `;`, found `}`");
    }
}
