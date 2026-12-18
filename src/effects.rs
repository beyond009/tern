//! What each entry point of a contract can do to state, as `tern --graph` draws it.
//!
//! The analysis walks the checked AST and follows internal calls, so an entry
//! point's effects include those of every function it can reach. Every effect is
//! a *may*: a path that can perform it exists in the source, even if a `require`
//! would revert it at run time. The useful direction is the converse: an effect
//! that is not listed cannot happen.
//!
//! Mapping keys and ETH recipients are classified as [`Key::Caller`] only when
//! the value is `caller()` itself, or a parameter that every call site in this
//! context passes `caller()` and that the callee never rebinds. Anything else is
//! [`Key::Any`]. So `deposits[caller]` means "only the sender's own entry".
//!
//! [`verify`] holds a function with an effect declaration to it: every effect
//! its body may have, through any chain of calls, must be one it declares.

use crate::ast::*;
use crate::error::{Error, Result, Span};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

/// Which keys of a variable a write can reach: empty for a plain variable.
pub type KeyPattern = Vec<Key>;

/// The effects of one function, including everything it calls.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Effects {
    pub reads: BTreeSet<String>,
    /// Storage variable -> the key patterns it can be written at. A pattern
    /// covered by a broader one (`[caller]` by `[*]`) is dropped.
    pub writes: BTreeMap<String, BTreeSet<KeyPattern>>,
    pub emits: BTreeSet<String>,
    /// Recipients of `send_value`, if it can be called at all.
    pub sends: BTreeSet<Key>,
    /// Internal functions reached through calls.
    pub via: BTreeSet<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EntryKind {
    Init,
    Public,
}

/// One way into the contract: the constructor or a `pub` function.
#[derive(Debug, Clone)]
pub struct Entry {
    pub kind: EntryKind,
    pub name: String,
    pub params: Vec<String>,
    pub view: bool,
    pub payable: bool,
    /// `Some(v)`: the first thing this entry does is `require(caller() == v)`,
    /// directly or through the first statement of an internal function, so
    /// nothing below runs for any other sender.
    pub gate: Option<String>,
    /// The effect declaration, which [`verify`] has proved the body keeps to.
    pub declared: Option<String>,
    pub effects: Effects,
}

/// The storage, events and entry points of a contract.
#[derive(Debug, Clone)]
pub struct Summary {
    pub contract: String,
    /// Name, type as written, and slot.
    pub storage: Vec<(String, String, usize)>,
    pub events: Vec<String>,
    pub entries: Vec<Entry>,
}

/// Summarize a contract that has passed [`crate::check::check`].
pub fn summarize(c: &Contract) -> Summary {
    let fns: HashMap<&str, &FnDecl> = c.fns.iter().map(|f| (f.name.name.as_str(), f)).collect();
    let storage: HashSet<&str> = c.storage.iter().map(|s| s.name.name.as_str()).collect();
    let analyze = |f: &FnDecl, kind| {
        let mut w = Walker::new(&fns, &storage, f, None);
        w.function(f, vec![false; f.params.len()]);
        w.out.via.remove(&f.name.name);
        for patterns in w.out.writes.values_mut() {
            let all = patterns.clone();
            patterns.retain(|p| !all.iter().any(|q| q != p && covers(q, p)));
        }
        Entry {
            kind,
            name: f.name.name.clone(),
            params: f.params.iter().map(|p| p.name.name.clone()).collect(),
            view: f.view,
            payable: f.payable,
            gate: gate(f, &fns, &storage, 0),
            declared: f.effects.as_ref().map(|d| d.to_string()),
            effects: w.out,
        }
    };
    let mut entries: Vec<Entry> = c.init.iter().map(|f| analyze(f, EntryKind::Init)).collect();
    entries.extend(c.fns.iter().filter(|f| f.public).map(|f| analyze(f, EntryKind::Public)));
    Summary {
        contract: c.name.name.clone(),
        storage: c
            .storage
            .iter()
            .enumerate()
            .map(|(slot, s)| (s.name.name.clone(), storage_ty(&s.ty), slot))
            .collect(),
        events: c.events.iter().map(|e| e.name.name.clone()).collect(),
        entries,
    }
}

/// Check every function that declares its effects against what its body, and
/// everything it calls, may do. Parameters are not assumed to hold `caller()`,
/// so a declaration holds for every call site.
pub fn verify(c: &Contract) -> Result<()> {
    let fns: HashMap<&str, &FnDecl> = c.fns.iter().map(|f| (f.name.name.as_str(), f)).collect();
    let storage: HashSet<&str> = c.storage.iter().map(|s| s.name.name.as_str()).collect();
    for f in c.init.iter().chain(&c.fns) {
        let Some(decl) = &f.effects else { continue };
        let mut w = Walker::new(&fns, &storage, f, Some(decl));
        w.function(f, vec![false; f.params.len()]);
        if let Some(e) = w.error {
            return Err(e);
        }
    }
    Ok(())
}

/// What `f` may do, through everything it calls, for arguments about which
/// nothing is known: the effects [`crate::validate`] holds the IR to.
pub fn function_effects(c: &Contract, f: &FnDecl) -> Effects {
    let fns: HashMap<&str, &FnDecl> = c.fns.iter().map(|f| (f.name.name.as_str(), f)).collect();
    let storage: HashSet<&str> = c.storage.iter().map(|s| s.name.name.as_str()).collect();
    let mut w = Walker::new(&fns, &storage, f, None);
    w.function(f, vec![false; f.params.len()]);
    w.out
}

/// Whether every key `p` can reach is also reachable through `q`.
pub fn covers(q: &KeyPattern, p: &KeyPattern) -> bool {
    q.len() == p.len() && q.iter().zip(p).all(|(q, p)| *q == Key::Any || q == p)
}

fn storage_ty(ty: &StorageTy) -> String {
    match ty {
        StorageTy::Value(t) => t.name().to_string(),
        StorageTy::Mapping { keys, value } => keys
            .iter()
            .rev()
            .fold(value.name().to_string(), |acc, k| format!("mapping({} => {acc})", k.name())),
    }
}

struct Walker<'a> {
    fns: &'a HashMap<&'a str, &'a FnDecl>,
    storage: &'a HashSet<&'a str>,
    out: Effects,
    /// Functions already walked, with which parameters were bound to `caller()`.
    seen: HashSet<(String, Vec<bool>)>,
    /// The function being analyzed, and its declaration when verifying it.
    root: &'a str,
    decl: Option<&'a EffectDecl>,
    /// While inside a callee: the call in `root` that led there, and the callee.
    site: Option<(Span, String)>,
    /// The first effect found outside `decl`.
    error: Option<Error>,
}

/// The parameters of the function being walked that hold `caller()`.
struct Ctx {
    caller_params: HashSet<String>,
}

impl<'a> Walker<'a> {
    fn new(
        fns: &'a HashMap<&'a str, &'a FnDecl>,
        storage: &'a HashSet<&'a str>,
        root: &'a FnDecl,
        decl: Option<&'a EffectDecl>,
    ) -> Self {
        Walker {
            fns,
            storage,
            out: Effects::default(),
            seen: HashSet::new(),
            root: &root.name.name,
            decl,
            site: None,
            error: None,
        }
    }

    fn write(&mut self, var: &str, pattern: KeyPattern, span: Span) {
        if let Some(d) = self.decl
            && !d.writes.iter().any(|w| w.name.name == var && covers(&w.keys, &pattern))
        {
            let keys: String = pattern.iter().map(|k| format!("[{k}]")).collect();
            let allowed = d.writes.iter().map(|w| w.to_string()).collect::<Vec<_>>();
            self.violation(format!("write `{var}{keys}`"), "writes", &allowed, span);
        }
        self.out.writes.entry(var.to_string()).or_default().insert(pattern);
    }

    fn send(&mut self, to: Key, span: Span) {
        if let Some(d) = self.decl
            && !d.sends.iter().any(|k| *k == Key::Any || *k == to)
        {
            let allowed = d.sends.iter().map(|k| k.to_string()).collect::<Vec<_>>();
            self.violation(format!("send ETH to `{to}`"), "sends", &allowed, span);
        }
        self.out.sends.insert(to);
    }

    fn emit(&mut self, event: &str, span: Span) {
        if let Some(d) = self.decl
            && !d.emits.iter().any(|e| e.name == event)
        {
            let allowed = d.emits.iter().map(|e| e.name.clone()).collect::<Vec<_>>();
            self.violation(format!("emit `{event}`"), "emits", &allowed, span);
        }
        self.out.emits.insert(event.to_string());
    }

    /// Record the first undeclared effect, at the call that leads to it if it
    /// happens inside a callee.
    fn violation(&mut self, what: String, clause: &str, allowed: &[String], span: Span) {
        if self.error.is_some() {
            return;
        }
        let (span, through) = match &self.site {
            Some((call, callee)) => (*call, format!(" through `{callee}`")),
            None => (span, String::new()),
        };
        let declared = if allowed.is_empty() {
            format!("declares no `{clause}`")
        } else {
            format!("declares only `{clause}({})`", allowed.join(", "))
        };
        let msg = format!("`{}` may {what}{through}, but it {declared}", self.root);
        self.error = Some(Error::new(span, msg));
    }

    /// Walk `f` with `env[i]` telling whether argument `i` is `caller()`. A context
    /// already walked adds nothing new, which also ends recursion.
    fn function(&mut self, f: &FnDecl, env: Vec<bool>) {
        if !self.seen.insert((f.name.name.clone(), env.clone())) {
            return;
        }
        let mut rebound = HashSet::new();
        rebinds(&f.body, &mut rebound);
        let caller_params = f
            .params
            .iter()
            .zip(&env)
            .filter(|(p, is_caller)| **is_caller && !rebound.contains(p.name.name.as_str()))
            .map(|(p, _)| p.name.name.clone())
            .collect();
        self.block(&f.body, &Ctx { caller_params });
    }

    fn block(&mut self, b: &Block, cx: &Ctx) {
        for s in &b.stmts {
            self.stmt(s, cx);
        }
    }

    fn stmt(&mut self, s: &Stmt, cx: &Ctx) {
        match &s.kind {
            StmtKind::Let { value, .. } => self.expr(value, cx),
            StmtKind::Assign { target, op, value } => {
                for k in &target.keys {
                    self.expr(k, cx);
                }
                if self.storage.contains(target.name.name.as_str()) {
                    if op.is_some() {
                        self.out.reads.insert(target.name.name.clone());
                    }
                    let pattern = target.keys.iter().map(|k| key(k, cx)).collect();
                    self.write(&target.name.name, pattern, s.span);
                }
                self.expr(value, cx);
            }
            StmtKind::If { cond, then, els } => {
                self.expr(cond, cx);
                self.block(then, cx);
                if let Some(els) = els {
                    self.block(els, cx);
                }
            }
            StmtKind::While { cond, body } => {
                self.expr(cond, cx);
                self.block(body, cx);
            }
            StmtKind::Break | StmtKind::Continue | StmtKind::Return(None) => {}
            StmtKind::Return(Some(e)) | StmtKind::Expr(e) => self.expr(e, cx),
            StmtKind::Emit { event, args } => {
                for a in args {
                    self.expr(a, cx);
                }
                self.emit(&event.name, s.span);
            }
        }
    }

    fn expr(&mut self, e: &Expr, cx: &Ctx) {
        match &e.kind {
            ExprKind::Int(_) | ExprKind::Bool(_) => {}
            ExprKind::Var(name) => {
                if self.storage.contains(name.as_str()) {
                    self.out.reads.insert(name.clone());
                }
            }
            ExprKind::Index { name, keys } => {
                self.out.reads.insert(name.name.clone());
                for k in keys {
                    self.expr(k, cx);
                }
            }
            ExprKind::Cast { expr, .. } | ExprKind::Unary { expr, .. } => self.expr(expr, cx),
            ExprKind::Binary { lhs, rhs, .. } => {
                self.expr(lhs, cx);
                self.expr(rhs, cx);
            }
            ExprKind::Call { name, args } => {
                for a in args {
                    self.expr(a, cx);
                }
                if name.name == "send_value" {
                    self.send(key(&args[0], cx), e.span);
                } else if let Some(f) = self.fns.get(name.name.as_str()) {
                    self.out.via.insert(name.name.clone());
                    let env = args.iter().map(|a| key(a, cx) == Key::Caller).collect();
                    let outermost = self.site.is_none();
                    if outermost {
                        self.site = Some((e.span, name.name.clone()));
                    }
                    self.function(f, env);
                    if outermost {
                        self.site = None;
                    }
                }
            }
        }
    }
}

/// `Key::Caller` only for `caller()` or a parameter known to hold it.
fn key(e: &Expr, cx: &Ctx) -> Key {
    match &e.kind {
        ExprKind::Call { name, args } if name.name == "caller" && args.is_empty() => Key::Caller,
        ExprKind::Var(v) if cx.caller_params.contains(v) => Key::Caller,
        _ => Key::Any,
    }
}

/// Names the block assigns to or declares with `let` (which may shadow a parameter).
fn rebinds<'a>(b: &'a Block, out: &mut HashSet<&'a str>) {
    for s in &b.stmts {
        match &s.kind {
            StmtKind::Let { name, .. } => {
                out.insert(&name.name);
            }
            StmtKind::Assign { target, .. } if target.keys.is_empty() => {
                out.insert(&target.name.name);
            }
            StmtKind::If { then, els, .. } => {
                rebinds(then, out);
                if let Some(els) = els {
                    rebinds(els, out);
                }
            }
            StmtKind::While { body, .. } => rebinds(body, out),
            _ => {}
        }
    }
}

/// The storage variable `v` if `f` starts with `require(caller() == v)`, either
/// itself or by first calling a function that does. Arguments to that call must
/// not call anything that could act before the check.
fn gate(f: &FnDecl, fns: &HashMap<&str, &FnDecl>, storage: &HashSet<&str>, depth: usize) -> Option<String> {
    let StmtKind::Expr(Expr { kind: ExprKind::Call { name, args }, .. }) = &f.body.stmts.first()?.kind else {
        return None;
    };
    if name.name == "require" {
        let ExprKind::Binary { op: BinOp::Eq, lhs, rhs } = &args[0].kind else { return None };
        let is_caller = |e: &Expr| matches!(&e.kind, ExprKind::Call { name, args } if name.name == "caller" && args.is_empty());
        let other = match (is_caller(lhs), is_caller(rhs)) {
            (true, false) => rhs,
            (false, true) => lhs,
            _ => return None,
        };
        return match &other.kind {
            ExprKind::Var(v) if storage.contains(v.as_str()) => Some(v.clone()),
            _ => None,
        };
    }
    let callee = fns.get(name.name.as_str())?;
    if depth >= 8 || !args.iter().all(calls_nothing) {
        return None;
    }
    gate(callee, fns, storage, depth + 1)
}

/// Whether evaluating `e` calls no function other than read-only built-ins.
fn calls_nothing(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Var(_) => true,
        ExprKind::Index { keys, .. } => keys.iter().all(calls_nothing),
        ExprKind::Cast { expr, .. } | ExprKind::Unary { expr, .. } => calls_nothing(expr),
        ExprKind::Binary { lhs, rhs, .. } => calls_nothing(lhs) && calls_nothing(rhs),
        ExprKind::Call { name, args } => {
            matches!(name.name.as_str(), "caller" | "callvalue" | "timestamp" | "number" | "this" | "balance")
                && args.iter().all(calls_nothing)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn summary(src: &str) -> Summary {
        let c = crate::parser::parse(crate::lexer::lex(src).unwrap()).unwrap();
        crate::check::check(&c).unwrap();
        summarize(&c)
    }

    fn entry<'a>(s: &'a Summary, name: &str) -> &'a Entry {
        s.entries.iter().find(|e| e.name == name).unwrap()
    }

    /// `writes` rendered as `var[k1][k2]` strings, for compact assertions.
    fn writes(e: &Entry) -> Vec<String> {
        let mut out = vec![];
        for (var, patterns) in &e.effects.writes {
            for p in patterns {
                out.push(format!("{var}{}", p.iter().map(|k| format!("[{k}]")).collect::<String>()));
            }
        }
        out
    }

    #[test]
    fn token_isolation() {
        let s = summary(include_str!("../examples/token.tern"));
        assert_eq!(writes(entry(&s, "approve")), ["allowances[caller][*]"]);
        // `move(caller(), to, ..)` writes `balances[caller]` and `balances[to]`; the
        // second covers the first.
        assert_eq!(writes(entry(&s, "transfer")), ["balances[*]"]);
        assert_eq!(writes(entry(&s, "transferFrom")), ["allowances[*][caller]", "balances[*]"]);
        assert_eq!(entry(&s, "transfer").effects.via, BTreeSet::from(["move".to_string()]));
        assert!(writes(entry(&s, "balanceOf")).is_empty());
    }

    #[test]
    fn bank_sends_only_to_caller() {
        let s = summary(include_str!("../examples/bank.tern"));
        let w = entry(&s, "withdraw");
        assert_eq!(writes(w), ["deposits[caller]"]);
        assert_eq!(w.effects.sends, BTreeSet::from([Key::Caller]));
        assert!(entry(&s, "deposit").payable);
    }

    #[test]
    fn vault_gates() {
        let s = summary(include_str!("../examples/vault.tern"));
        assert_eq!(entry(&s, "set_owner").gate.as_deref(), Some("owner"));
        assert_eq!(entry(&s, "set_locked").gate.as_deref(), Some("owner"));
        assert_eq!(entry(&s, "record").gate, None);
        assert_eq!(writes(entry(&s, "record")), ["total"]);
    }

    #[test]
    fn conservative_cases() {
        let s = summary(
            "contract C {
                storage m: mapping(address => u256);
                storage owner: address;
                pub fn rebound(who: address) { inner(caller()); }
                fn inner(who: address) { who = address(1); m[who] = 1; }
                pub fn shadowed() { shadow(caller()); }
                fn shadow(who: address) { if true { let who = address(2); m[who] = 1; } }
                pub fn late() { m[caller()] = 1; require(caller() == owner); }
                pub fn effect_first() { check(bump()); }
                fn bump() -> u256 { m[address(3)] = 1; return 1; }
                fn check(x: u256) { require(caller() == owner); }
                pub fn rec(n: u256) { if n > 0 { rec(n - 1); } }
            }",
        );
        // A parameter that is reassigned or shadowed no longer counts as `caller()`.
        assert_eq!(writes(entry(&s, "rebound")), ["m[*]"]);
        assert_eq!(writes(entry(&s, "shadowed")), ["m[*]"]);
        // A check that is not the first thing done is not a gate.
        assert_eq!(entry(&s, "late").gate, None);
        assert_eq!(entry(&s, "effect_first").gate, None);
        // Recursion terminates.
        assert!(entry(&s, "rec").effects.writes.is_empty());
    }

    /// The error `verify` reports for a contract whose declarations do not hold.
    fn violation(body: &str) -> (String, String) {
        let src = format!(
            "contract C {{
                event E(a: u256);
                event F(a: u256);
                storage total: u256;
                storage m: mapping(address => u256);
                storage a: mapping(address => mapping(address => u256));
                {body}
            }}"
        );
        let err = crate::compile(&src).err().expect("compiles, but should not");
        (err.msg, src[err.span.start..err.span.end].to_string())
    }

    #[test]
    fn declarations_that_hold() {
        for body in [
            "pub fn f() writes(m[caller]) { m[caller()] = 1; }",
            "pub fn f() writes(m[*]) { m[caller()] = 1; m[address(1)] = 2; }",
            "pub fn f() writes(a[caller][*]) { a[caller()][address(1)] = 1; }",
            "pub fn f() writes(total) emits(E) { total += 1; emit E(total); }",
            "pub fn f() sends(caller) { send_value(caller(), 1); }",
            "pub fn f() sends(*) { send_value(address(1), 1); }",
            // An empty clause is a complete declaration of nothing.
            "pub fn f() -> u256 writes() { return total; }",
            // Effects through calls count, and caller() flows into parameters.
            "pub fn f() writes(m[caller]) { g(caller()); } fn g(who: address) { m[who] = 1; }",
            // Internal functions are checked with unknown arguments.
            "fn g(who: address) writes(m[*]) { m[who] = 1; } pub fn f() { g(caller()); }",
            "pub fn f(n: u256) writes(total) { if n > 0 { f(n - 1); } total = n; }",
            "init writes(total) { total = 1; }",
        ] {
            let src = format!(
                "contract C {{ event E(a: u256); storage total: u256; storage m: mapping(address => u256);
                   storage a: mapping(address => mapping(address => u256)); {body} }}"
            );
            if let Err(e) = crate::compile(&src) {
                panic!("{body}\n{}", e.msg);
            }
        }
    }

    #[test]
    fn declarations_that_do_not_hold() {
        assert_eq!(
            violation("pub fn f(who: address) writes(m[caller]) { m[who] = 1; }"),
            ("`f` may write `m[*]`, but it declares only `writes(m[caller])`".into(), "m[who] = 1;".into())
        );
        assert_eq!(
            violation("pub fn f() writes(a[*][caller]) { a[caller()][address(1)] = 1; }"),
            (
                "`f` may write `a[caller][*]`, but it declares only `writes(a[*][caller])`".into(),
                "a[caller()][address(1)] = 1;".into()
            )
        );
        assert_eq!(
            violation("pub fn f() emits(E) { total = 1; }"),
            ("`f` may write `total`, but it declares no `writes`".into(), "total = 1;".into())
        );
        assert_eq!(
            violation("pub fn f() writes(total) { emit F(1); }"),
            ("`f` may emit `F`, but it declares no `emits`".into(), "emit F(1);".into())
        );
        assert_eq!(
            violation("pub fn f() sends(caller) { send_value(address(1), 1); }"),
            (
                "`f` may send ETH to `*`, but it declares only `sends(caller)`".into(),
                "send_value(address(1), 1)".into()
            )
        );
        // Reported at the call in `f` that leads to the effect.
        assert_eq!(
            violation("pub fn f() writes() { g(); } fn g() { h(); } fn h() { total = 1; }"),
            ("`f` may write `total` through `g`, but it declares no `writes`".into(), "g()".into())
        );
        // A declared parameter is not assumed to be caller().
        assert_eq!(
            violation("fn g(who: address) writes(m[caller]) { m[who] = 1; } pub fn f() { g(caller()); }"),
            ("`g` may write `m[*]`, but it declares only `writes(m[caller])`".into(), "m[who] = 1;".into())
        );
        assert_eq!(
            violation("init writes() { total = 1; }"),
            ("`init` may write `total`, but it declares no `writes`".into(), "total = 1;".into())
        );
    }

    #[test]
    fn malformed_declarations() {
        let err = |body: &str| violation(body).0;
        assert_eq!(err("pub fn f() writes(m) {}"), "`m` needs 1 key(s) here, found 0");
        assert_eq!(err("pub fn f() writes(total[caller]) {}"), "`total` needs 0 key(s) here, found 1");
        assert_eq!(err("pub fn f() writes(nope) {}"), "cannot find storage variable `nope`");
        assert_eq!(err("pub fn f() emits(Nope) {}"), "cannot find event `Nope`");
        assert_eq!(err("pub view fn f() writes() {}"), "`view` functions have no effects to declare");
        assert_eq!(err("pub fn f() writes() writes() {}"), "`writes` is declared twice");
        assert_eq!(err("pub fn f() sends(owner) {}"), "expected `caller` or `*`, found identifier `owner`");
    }

    #[test]
    fn effect_words_are_still_identifiers() {
        let src = "contract C { storage writes: u256;
            pub fn emits(sends: u256) -> u256 { writes = sends; return writes; } }";
        assert!(crate::compile(src).is_ok());
    }
}
