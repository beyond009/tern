//! Recursive-descent parser. Expressions use precedence climbing.
//!
//! Grammar (informal):
//!
//! ```text
//! contract  := "contract" IDENT "{" item* "}"
//! item      := "storage" IDENT ":" storage-type ";"
//!            | "event" IDENT "(" ("indexed"? IDENT ":" type),* ")" ";"
//!            | "payable"? "init" ("(" params ")")? block
//!            | "pub"? ("payable" | "view")? "fn" IDENT "(" params ")" ("->" type)? block
//! storage-type := type | "mapping" "(" type "=>" storage-type ")"
//! stmt      := "let" IDENT (":" type)? "=" expr ";"
//!            | place ("=" | "+=" | "-=" | "*=") expr ";"
//!            | "if" expr block ("else" (if-stmt | block))?
//!            | "while" expr block
//!            | "break" ";" | "continue" ";" | "return" expr? ";"
//!            | "emit" IDENT "(" args ")" ";"
//!            | expr ";"
//! place     := IDENT ("[" expr "]")*
//! primary   := INT | "true" | "false" | "(" expr ")"
//!            | IDENT | IDENT "(" args ")" | IDENT ("[" expr "]")+
//!            | ("address" | "u256") "(" expr ")"
//! ```
//!
//! Operator precedence follows Rust: bitwise operators bind tighter than
//! comparisons, and comparisons cannot be chained.

use crate::ast::*;
use crate::error::{Error, Result, Span};
use crate::lexer::{Tok, Token};

pub fn parse(tokens: Vec<Token>) -> Result<Contract> {
    let mut p = Parser { tokens, pos: 0, depth: 0 };
    let contract = p.contract()?;
    p.expect(Tok::Eof)?;
    Ok(contract)
}

struct Parser {
    tokens: Vec<Token>,
    pos: usize,
    /// How many nested expressions and blocks enclose the current token.
    depth: usize,
}

/// The deepest nesting of expressions and blocks the parser accepts. The parser
/// and every later pass recurse over the tree, so without a limit a deeply nested
/// input would overflow the stack and abort instead of returning an error.
const MAX_DEPTH: usize = 128;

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

    /// Run `f` one nesting level deeper, failing once the nesting passes `MAX_DEPTH`.
    fn nested<T>(&mut self, f: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        if self.depth >= MAX_DEPTH {
            return Err(Error::new(self.span(), format!("nesting is too deep (limit {MAX_DEPTH})")));
        }
        self.depth += 1;
        let result = f(self);
        self.depth -= 1;
        result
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

    /// `mapping(K => V)`, possibly nested, or a plain value type.
    fn storage_ty(&mut self) -> Result<StorageTy> {
        if !self.eat(Tok::Mapping) {
            return Ok(StorageTy::Value(self.ty()?));
        }
        self.expect(Tok::LParen)?;
        let key = self.ty()?;
        self.expect(Tok::FatArrow)?;
        let inner = self.storage_ty()?;
        self.expect(Tok::RParen)?;
        Ok(match inner {
            StorageTy::Value(value) => StorageTy::Mapping { keys: vec![key], value },
            StorageTy::Mapping { mut keys, value } => {
                keys.insert(0, key);
                StorageTy::Mapping { keys, value }
            }
        })
    }

    /// A comma-separated list between `(` and `)`.
    fn list<T>(&mut self, mut item: impl FnMut(&mut Self) -> Result<T>) -> Result<(Vec<T>, Span)> {
        self.expect(Tok::LParen)?;
        let mut items = Vec::new();
        while *self.peek() != Tok::RParen {
            items.push(item(self)?);
            if !self.eat(Tok::Comma) {
                break;
            }
        }
        let end = self.expect(Tok::RParen)?;
        Ok((items, end))
    }

    fn param(&mut self) -> Result<Param> {
        let name = self.ident()?;
        self.expect(Tok::Colon)?;
        let ty = self.ty()?;
        Ok(Param { name, ty })
    }

    fn contract(&mut self) -> Result<Contract> {
        self.expect(Tok::Contract)?;
        let name = self.ident()?;
        self.expect(Tok::LBrace)?;
        let mut contract = Contract { name, storage: vec![], events: vec![], init: None, fns: vec![] };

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
                    let ty = self.storage_ty()?;
                    self.expect(Tok::Semi)?;
                    contract.storage.push(StorageDecl { name, ty });
                }
                Tok::Event => {
                    self.bump();
                    let name = self.ident()?;
                    let (params, _) = self.list(|p| {
                        let indexed = p.eat(Tok::Indexed);
                        let Param { name, ty } = p.param()?;
                        Ok(EventParam { name, ty, indexed })
                    })?;
                    self.expect(Tok::Semi)?;
                    contract.events.push(EventDecl { name, params });
                }
                Tok::Init => self.init(&mut contract, false)?,
                Tok::Payable if *self.peek_next() == Tok::Init => {
                    self.bump();
                    self.init(&mut contract, true)?;
                }
                Tok::Pub | Tok::Fn | Tok::Payable | Tok::View => contract.fns.push(self.function()?),
                _ => return Err(self.unexpected("`storage`, `event`, `init`, `fn` or `}`")),
            }
        }
        Ok(contract)
    }

    fn peek_next(&self) -> &Tok {
        &self.tokens[(self.pos + 1).min(self.tokens.len() - 1)].tok
    }

    fn init(&mut self, contract: &mut Contract, payable: bool) -> Result<()> {
        let span = self.expect(Tok::Init)?;
        if contract.init.is_some() {
            return Err(Error::new(span, "a contract can only have one `init` block"));
        }
        let params = if *self.peek() == Tok::LParen { self.list(Self::param)?.0 } else { vec![] };
        let effects = self.effects()?;
        let body = self.block()?;
        let name = Ident { name: "init".into(), span };
        contract.init =
            Some(FnDecl { name, public: false, payable, view: false, params, ret: None, effects, body });
        Ok(())
    }

    fn function(&mut self) -> Result<FnDecl> {
        let public = self.eat(Tok::Pub);
        let payable = self.eat(Tok::Payable);
        let view = !payable && self.eat(Tok::View);
        self.expect(Tok::Fn)?;
        let name = self.ident()?;
        let (params, _) = self.list(Self::param)?;
        let ret = if self.eat(Tok::Arrow) { Some(self.ty()?) } else { None };
        let effects = self.effects()?;
        let body = self.block()?;
        Ok(FnDecl { name, public, payable, view, params, ret, effects, body })
    }

    /// Effect clauses between a signature and its body. `writes`, `sends` and
    /// `emits` are keywords only here, followed by `(`.
    fn effects(&mut self) -> Result<Option<EffectDecl>> {
        let mut decl: Option<EffectDecl> = None;
        let mut seen: Vec<String> = vec![];
        while let Tok::Ident(word) = self.peek().clone() {
            if !matches!(word.as_str(), "writes" | "sends" | "emits") || *self.peek_next() != Tok::LParen {
                break;
            }
            let start = self.bump().span;
            if seen.contains(&word) {
                return Err(Error::new(start, format!("`{word}` is declared twice")));
            }
            seen.push(word.clone());
            let d = decl.get_or_insert_with(|| EffectDecl { span: start, ..Default::default() });
            let end = match word.as_str() {
                "writes" => {
                    let (writes, end) = self.list(|p| {
                        let name = p.ident()?;
                        let mut keys = vec![];
                        while p.eat(Tok::LBracket) {
                            keys.push(p.key()?);
                            p.expect(Tok::RBracket)?;
                        }
                        Ok(WriteDecl { span: name.span.to(p.prev_span()), name, keys })
                    })?;
                    d.writes = writes;
                    end
                }
                "sends" => {
                    let (sends, end) = self.list(Self::key)?;
                    d.sends = sends;
                    end
                }
                _ => {
                    let (emits, end) = self.list(Self::ident)?;
                    d.emits = emits;
                    end
                }
            };
            d.span = d.span.to(end);
        }
        Ok(decl)
    }

    /// `caller` or `*` in an effect clause.
    fn key(&mut self) -> Result<Key> {
        match self.peek() {
            Tok::Star => {
                self.bump();
                Ok(Key::Any)
            }
            Tok::Ident(n) if n == "caller" => {
                self.bump();
                Ok(Key::Caller)
            }
            _ => Err(self.unexpected("`caller` or `*`")),
        }
    }

    fn block(&mut self) -> Result<Block> {
        self.nested(Self::block_inner)
    }

    fn block_inner(&mut self) -> Result<Block> {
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
            Tok::Emit => {
                self.bump();
                let event = self.ident()?;
                let (args, _) = self.list(Self::expr)?;
                self.expect(Tok::Semi)?;
                StmtKind::Emit { event, args }
            }
            _ => {
                // Parse an expression; if an assignment operator follows, it was a place.
                let expr = self.expr()?;
                let op = match self.peek() {
                    Tok::Eq => None,
                    Tok::PlusEq => Some(BinOp::Add),
                    Tok::MinusEq => Some(BinOp::Sub),
                    Tok::StarEq => Some(BinOp::Mul),
                    _ => {
                        self.expect(Tok::Semi)?;
                        return Ok(Stmt { kind: StmtKind::Expr(expr), span: start.to(self.prev_span()) });
                    }
                };
                let target = match expr.kind {
                    ExprKind::Var(name) => {
                        Place { name: Ident { name, span: expr.span }, keys: vec![], span: expr.span }
                    }
                    ExprKind::Index { name, keys } => Place { name, keys, span: expr.span },
                    _ => return Err(Error::new(expr.span, "cannot assign to this expression")),
                };
                self.bump();
                let value = self.expr()?;
                self.expect(Tok::Semi)?;
                StmtKind::Assign { target, op, value }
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
                let nested = self.nested(Self::if_stmt)?;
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
        self.nested(|p| p.binary(0))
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
        let expr = self.nested(Self::unary)?;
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
            Tok::Address | Tok::U256 if *self.peek_next() == Tok::LParen => {
                let ty = self.ty()?;
                self.expect(Tok::LParen)?;
                let expr = self.expr()?;
                let end = self.expect(Tok::RParen)?;
                return Ok(Expr { kind: ExprKind::Cast { ty, expr: Box::new(expr) }, span: span.to(end) });
            }
            Tok::Ident(_) => {
                let name = self.ident()?;
                if *self.peek() == Tok::LParen {
                    let (args, end) = self.list(Self::expr)?;
                    return Ok(Expr { kind: ExprKind::Call { name, args }, span: span.to(end) });
                }
                if *self.peek() == Tok::LBracket {
                    let mut keys = Vec::new();
                    while self.eat(Tok::LBracket) {
                        keys.push(self.expr()?);
                        self.expect(Tok::RBracket)?;
                    }
                    return Ok(Expr {
                        kind: ExprKind::Index { name, keys },
                        span: span.to(self.prev_span()),
                    });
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
            ExprKind::Index { name, keys } => {
                format!("{}{}", name.name, keys.iter().map(|k| format!("[{}]", show(k))).collect::<String>())
            }
            ExprKind::Cast { ty, expr } => format!("{}({})", ty.name(), show(expr)),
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
    fn m2_syntax() {
        let c = parse_src(
            "contract C {
                event Transfer(indexed from: address, indexed to: address, amount: u256);
                storage allowance: mapping(address => mapping(address => u256));
                payable init(supply: u256) {}
                pub view fn get(a: address) -> u256 { return allowance[a][caller()]; }
                pub payable fn pay() { allowance[caller()][this()] += callvalue(); emit Transfer(address(0), caller(), 1); }
            }",
        )
        .unwrap();
        assert_eq!(c.events[0].signature(), "Transfer(address,address,uint256)");
        assert!(c.events[0].params[0].indexed && !c.events[0].params[2].indexed);
        assert_eq!(
            c.storage[0].ty,
            StorageTy::Mapping { keys: vec![Type::Address, Type::Address], value: Type::U256 }
        );
        let init = c.init.as_ref().unwrap();
        assert!(init.payable && init.params.len() == 1);
        assert!(c.fns[0].view && !c.fns[0].payable);
        assert!(c.fns[1].payable && c.fns[1].public);
        assert_eq!(
            show(&body_expr("m[a + 1][b] + address(0) + u256(x)")),
            "((m[(a + 1)][b] + address(0)) + u256(x))"
        );
        assert_eq!(
            parse_src("contract C { fn f() { f() = 1; } }").unwrap_err().msg,
            "cannot assign to this expression"
        );
    }

    #[test]
    fn helpful_errors() {
        let err = parse_src("contract C { fn f() { let x = 1 } }").unwrap_err();
        assert_eq!(err.msg, "expected `;`, found `}`");
    }

    /// Deep nesting used to overflow the parser's stack and abort the process
    /// (found while fuzzing); it must be a plain error instead.
    #[test]
    fn deep_nesting_is_an_error() {
        let n = 100_000;
        let cases = [
            format!("contract C {{ fn f() {{ return {}x{}; }} }}", "(".repeat(n), ")".repeat(n)),
            format!("contract C {{ fn f() {{ return {}x; }} }}", "!".repeat(n)),
            format!("contract C {{ fn f() {{ return u256({}x{}); }} }}", "u256(".repeat(n), ")".repeat(n)),
            format!("contract C {{ fn f() {{ {}{} }} }}", "if x {".repeat(n), "}".repeat(n)),
            format!("contract C {{ fn f() {{ if x {{}}{} }} }}", " else if x {}".repeat(n)),
        ];
        for src in &cases {
            let err = parse_src(src).unwrap_err();
            assert_eq!(err.msg, format!("nesting is too deep (limit {MAX_DEPTH})"));
        }
    }

    /// Nesting just under the limit still compiles, and every later pass copes
    /// with it on a test thread's stack (2 MiB) in a debug build.
    #[test]
    fn nesting_under_the_limit_compiles() {
        let n = MAX_DEPTH - 8;
        let cases = [
            format!(
                "contract C {{ pub fn f(a: u256) -> u256 {{ return {}a{}; }} }}",
                "(a + ".repeat(n),
                ")".repeat(n)
            ),
            format!("contract C {{ pub fn f() -> bool {{ return {}true; }} }}", "!".repeat(n)),
            format!("contract C {{ pub fn f(a: u256) {{ {}{} }} }}", "if a > 0 {".repeat(n), "}".repeat(n)),
            format!(
                "contract C {{ pub fn f(a: u256) -> u256 {{ if a == 0 {{ return 0; }}{} return 1; }} }}",
                " else if a == 1 { return 1; }".repeat(n)
            ),
        ];
        for src in &cases {
            for pipeline in [crate::Pipeline::Direct, crate::Pipeline::Ssa, crate::Pipeline::Optimized] {
                // The unoptimized pipeline keeps every pending `a` on the EVM stack, so
                // the parenthesized chain runs into the EVM's own 16-slot reach there.
                if let Err(e) = crate::compile_with(src, pipeline) {
                    assert!(e.msg.starts_with("stack too deep"), "{pipeline:?}: {}", e.msg);
                }
            }
        }
    }
}
