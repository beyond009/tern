//! Checks-effects-interactions: no function may write storage after it may
//! have sent ETH.
//!
//! `send_value` forwards all remaining gas, so the recipient can call back into
//! the contract before the sending function finishes. If the function then
//! writes storage, the re-entrant call saw the old value: the bug behind most
//! reentrancy exploits. Tern rules it out: on every path through every
//! function, including through internal calls, no storage write may follow a
//! `send_value`. Events may: a re-entrant call cannot read them.
//!
//! The analysis is flow-sensitive over the AST. A path state is "may have
//! sent", and which `send_value` it was; branches join, loops are iterated to a
//! fixpoint, and paths that `return` or `revert` end. Each function is
//! summarized as whether it may write storage at all, whether it can return,
//! and whether it may return having sent; summaries are iterated to a fixpoint
//! across all functions, so recursion needs no special case.
//!
//! [`crate::validate_evm`] checks the same rule again on the bytecode.

use std::collections::{HashMap, HashSet};

use crate::ast::{BinOp, Block, Contract, Expr, ExprKind, FnDecl, Stmt, StmtKind};
use crate::error::{Error, Result, Span};

/// What a function can do, as far as its callers' ordering is concerned.
#[derive(Debug, Clone, Copy, Default, PartialEq)]
struct Summary {
    /// Some storage write it, or a function it calls, may perform.
    writes: Option<Span>,
    /// Whether some path returns to the caller.
    returns: bool,
    /// The `send_value` that may have run when it returns.
    sent_on_return: Option<Span>,
}

/// A path's state: `None` if no path reaches here, else the `send_value`
/// that may have run on some path to here, if any.
type Flow = Option<Option<Span>>;

fn join(a: Flow, b: Flow) -> Flow {
    match (a, b) {
        (None, x) | (x, None) => x,
        (Some(x), Some(y)) => Some(x.or(y)),
    }
}

/// Check every function of a contract that has passed [`crate::check::check`].
pub fn verify(c: &Contract) -> Result<()> {
    let fns: Vec<&FnDecl> = c.init.iter().chain(&c.fns).collect();
    let by_name: HashMap<&str, &FnDecl> = c.fns.iter().map(|f| (f.name.name.as_str(), f)).collect();
    let storage: HashSet<&str> = c.storage.iter().map(|s| s.name.name.as_str()).collect();

    // Summaries start at "does nothing, never returns" and only grow.
    let mut sums: HashMap<&str, Summary> = HashMap::new();
    loop {
        let mut changed = false;
        for f in &fns {
            let mut w = Walker::new(&by_name, &storage, &sums);
            let s = w.function(f);
            if sums.get(f.name.name.as_str()) != Some(&s) {
                sums.insert(&f.name.name, s);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    for f in &fns {
        let mut w = Walker::new(&by_name, &storage, &sums);
        w.function(f);
        if let Some(e) = w.error {
            return Err(Error::new(e.span, format!("`{}` {}", f.name.name, e.msg)));
        }
    }
    Ok(())
}

/// Where a loop's `break` and `continue` paths go.
#[derive(Default)]
struct Loop {
    breaks: Flow,
    continues: Flow,
}

struct Walker<'a> {
    fns: &'a HashMap<&'a str, &'a FnDecl>,
    storage: &'a HashSet<&'a str>,
    sums: &'a HashMap<&'a str, Summary>,
    sum: Summary,
    loops: Vec<Loop>,
    /// The first violation, without the function's name.
    error: Option<Error>,
}

impl<'a> Walker<'a> {
    fn new(
        fns: &'a HashMap<&'a str, &'a FnDecl>,
        storage: &'a HashSet<&'a str>,
        sums: &'a HashMap<&'a str, Summary>,
    ) -> Self {
        Walker { fns, storage, sums, sum: Summary::default(), loops: vec![], error: None }
    }

    fn function(&mut self, f: &FnDecl) -> Summary {
        let end = self.block(&f.body, Some(None));
        self.ret(end);
        self.sum
    }

    fn ret(&mut self, flow: Flow) {
        if let Some(sent) = flow {
            self.sum.returns = true;
            self.sum.sent_on_return = self.sum.sent_on_return.or(sent);
        }
    }

    fn violation(&mut self, span: Span, what: String) {
        if self.error.is_none() {
            let msg = format!(
                "may {what} after `send_value`, so a re-entrant call would see storage not yet \
                 updated; write storage before sending ETH (checks-effects-interactions)"
            );
            self.error = Some(Error::new(span, msg));
        }
    }

    fn block(&mut self, b: &Block, mut flow: Flow) -> Flow {
        for s in &b.stmts {
            if flow.is_none() {
                break;
            }
            flow = self.stmt(s, flow);
        }
        flow
    }

    fn stmt(&mut self, s: &Stmt, flow: Flow) -> Flow {
        match &s.kind {
            StmtKind::Let { value, .. } | StmtKind::Expr(value) => self.expr(value, flow),
            StmtKind::Assign { target, value, .. } => {
                let mut flow = flow;
                for k in &target.keys {
                    flow = self.expr(k, flow);
                }
                flow = self.expr(value, flow);
                if self.storage.contains(target.name.name.as_str()) {
                    self.sum.writes = self.sum.writes.or(Some(s.span));
                    if let Some(Some(_)) = flow {
                        self.violation(s.span, format!("write `{}`", target.name.name));
                    }
                }
                flow
            }
            StmtKind::If { cond, then, els } => {
                let flow = self.expr(cond, flow);
                let a = self.block(then, flow);
                let b = match els {
                    Some(els) => self.block(els, flow),
                    None => flow,
                };
                join(a, b)
            }
            StmtKind::While { cond, body } => {
                // The loop head: entry, the end of the body, and `continue`s,
                // until "may have sent" stops growing.
                let mut head = flow;
                loop {
                    let test = self.expr(cond, head);
                    self.loops.push(Loop::default());
                    let end = self.block(body, test);
                    let l = self.loops.pop().unwrap();
                    let next = join(head, join(end, l.continues));
                    if next == head {
                        // The loop exits when the condition is false, or by `break`.
                        return join(test, l.breaks);
                    }
                    head = next;
                }
            }
            StmtKind::Break => {
                let l = self.loops.last_mut().expect("`break` outside a loop passed the checker");
                l.breaks = join(l.breaks, flow);
                None
            }
            StmtKind::Continue => {
                let l = self.loops.last_mut().expect("`continue` outside a loop passed the checker");
                l.continues = join(l.continues, flow);
                None
            }
            StmtKind::Return(e) => {
                let flow = match e {
                    Some(e) => self.expr(e, flow),
                    None => flow,
                };
                self.ret(flow);
                None
            }
            StmtKind::Emit { args, .. } => args.iter().fold(flow, |f, a| self.expr(a, f)),
        }
    }

    fn expr(&mut self, e: &Expr, flow: Flow) -> Flow {
        flow?;
        match &e.kind {
            ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Var(_) => flow,
            ExprKind::Index { keys, .. } => keys.iter().fold(flow, |f, k| self.expr(k, f)),
            ExprKind::Cast { expr, .. } | ExprKind::Unary { expr, .. } => self.expr(expr, flow),
            ExprKind::Binary { op, lhs, rhs } => {
                let after_lhs = self.expr(lhs, flow);
                let after_rhs = self.expr(rhs, after_lhs);
                // `&&` and `||` may skip the right-hand side.
                if matches!(op, BinOp::And | BinOp::Or) { join(after_lhs, after_rhs) } else { after_rhs }
            }
            ExprKind::Call { name, args } => {
                let flow = args.iter().fold(flow, |f, a| self.expr(a, f));
                let sent = flow?;
                match name.name.as_str() {
                    "send_value" => Some(sent.or(Some(e.span))),
                    "revert" => None,
                    callee => match self.fns.get(callee) {
                        Some(f) => {
                            let s = self.sums.get(f.name.name.as_str()).copied().unwrap_or_default();
                            if let Some(w) = s.writes {
                                self.sum.writes = self.sum.writes.or(Some(w));
                                if sent.is_some() {
                                    self.violation(e.span, format!("write storage through `{callee}`"));
                                }
                            }
                            // Inside the callee, a write after its own send is
                            // reported when the callee itself is checked.
                            s.returns.then_some(sent.or(s.sent_on_return))
                        }
                        // Other built-ins neither send nor write.
                        None => flow,
                    },
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    fn check(src: &str) -> Result<(), String> {
        let c = crate::parser::parse(crate::lexer::lex(src).unwrap()).unwrap();
        crate::check::check(&c).unwrap();
        super::verify(&c).map_err(|e| e.msg)
    }

    fn contract(body: &str) -> String {
        format!(
            "contract C {{ storage total: u256; storage m: mapping(address => u256); event E(v: u256); {body} }}"
        )
    }

    #[test]
    fn accepts_effects_before_interactions() {
        for body in [
            "pub fn f() { total = 1; send_value(caller(), 1); }",
            // Events after sending are fine: a re-entrant call cannot read them.
            "pub fn f() { send_value(caller(), 1); emit E(1); }",
            // Reading after sending is not a write.
            "pub fn f() -> u256 { send_value(caller(), 1); return total; }",
            // The send and the write are on different paths.
            "pub fn f(b: bool) { if b { send_value(caller(), 1); } else { total = 1; } }",
            "pub fn f(b: bool) { if b { send_value(caller(), 1); return; } total = 1; }",
            "pub fn f(b: bool) { if b { send_value(caller(), 1); revert(); } total = 1; }",
            // A callee that sends, called last; one that writes, called first.
            "pub fn f() { g(); h(); } fn g() { total = 1; } fn h() { send_value(caller(), 1); }",
            // A callee that never returns ends the path.
            "pub fn f() { send_value(caller(), 1); g(); } fn g() { revert(); total = 1; }",
            "pub fn f(n: u256) { if n > 0 { f(n - 1); } total = n; }",
            // Local variables are not storage.
            "pub fn f() { send_value(caller(), 1); let x = 1; x = 2; }",
        ] {
            assert_eq!(check(&contract(body)), Ok(()), "{body}");
        }
        assert_eq!(check(include_str!("../examples/bank.tern")), Ok(()));
    }

    #[test]
    fn rejects_writes_after_sends() {
        for (body, what) in [
            ("pub fn f() { send_value(caller(), 1); total = 1; }", "write `total`"),
            ("pub fn f() { send_value(caller(), 1); m[caller()] -= 1; }", "write `m`"),
            ("pub fn f(b: bool) { if b { send_value(caller(), 1); } total = 1; }", "write `total`"),
            // The send in one iteration comes before the write in the next.
            (
                "pub fn f(n: u256) { while n > 0 { total = n; send_value(caller(), 1); n -= 1; } }",
                "write `total`",
            ),
            (
                "pub fn f(n: u256) { while n > 0 { n -= 1; if n == 5 { total = n; continue; } send_value(caller(), 1); } }",
                "write `total`",
            ),
            (
                "pub fn f(n: u256) { while true { send_value(caller(), 1); break; } total = 1; }",
                "write `total`",
            ),
            // A send inside a condition.
            (
                "pub fn f() { if g() && true { total = 1; } } fn g() -> bool { send_value(caller(), 1); return true; }",
                "write `total`",
            ),
            // Through calls, in either direction.
            (
                "pub fn f() { h(); g(); } fn g() { total = 1; } fn h() { send_value(caller(), 1); }",
                "write storage through `g`",
            ),
            (
                "pub fn f() { send_value(caller(), 1); g(); } fn g() { h(); } fn h() { total = 1; }",
                "write storage through `g`",
            ),
            // A function that is only called after a send is checked on its own too.
            ("fn g() { send_value(caller(), 1); total = 1; }", "write `total`"),
            // Recursion: the send of one call precedes the write of the caller.
            (
                "pub fn f(n: u256) { if n > 0 { f(n - 1); } total = n; send_value(caller(), 1); }",
                "write `total`",
            ),
        ] {
            let err = check(&contract(body)).expect_err(body);
            assert!(err.contains(&format!("may {what} after `send_value`")), "{body}: {err}");
        }
    }

    #[test]
    fn init_is_checked_too() {
        let err = check(&contract("init { send_value(caller(), 0); total = 1; }")).unwrap_err();
        assert!(err.starts_with("`init` may write `total`"), "{err}");
    }
}
