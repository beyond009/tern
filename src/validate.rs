//! Translation validation: the SSA IR handed to the backend may do no more to
//! state than its source.
//!
//! [`crate::effects`] proves effect declarations on the AST. Lowering and the
//! optimizer could still break them: a wrong key in a mapping slot, a store moved
//! to the wrong variable, an event with the wrong topic. So for every function the
//! IR backend compiles, this module recomputes the effects from the IR alone and
//! checks that each one is also an effect of the source. Declarations cover the
//! source's effects, so they cover the IR's too.
//!
//! The IR has no names left, and this module does not reuse the compiler's tables
//! to put them back: storage variables are recognized by slot number, mapping
//! entries by following `mapslot` chains to a base slot, and events by hashing each
//! declared signature here and matching `topic0`. Where SCCP folded a `mapslot` to
//! a constant, the function carries a [`SlotHint`], which is believed only after
//! hashing its key and slot again. Anything that cannot be traced back to the
//! source is an error, so a compiler bug shows up as a failed build rather than
//! as bytecode that breaks a proven declaration.
//!
//! The direct pipeline has no IR and is not validated.

use std::collections::{HashMap, HashSet};

use crate::abi;
use crate::ast::{Contract, Key, StorageTy};
use crate::effects::{self, Effects, covers};
use crate::error::{Error, Result, Span};
use crate::ir::{Function, InstKind, Op, SlotHint, ValueId};
use crate::u256::U256;

/// Check every function in `fns`, which must hold each callee of each function.
pub fn validate(c: &Contract, fns: &[Function]) -> Result<()> {
    let v = Validator::new(c, fns);
    for f in fns {
        let decl = c.fns.iter().chain(&c.init).find(|d| d.name.name == f.name);
        let decl = decl.ok_or_else(|| internal(f.span, format!("no source for the IR of `{}`", f.name)))?;
        let source = effects::function_effects(c, decl);
        let mut w = Walk { v: &v, seen: HashSet::new(), site: None, found: vec![] };
        w.function(f, vec![false; f.params.len()])?;
        for (effect, span) in w.found {
            if !allowed(&effect.kind, &source) {
                let msg = format!("the IR of `{}` may {}, which its source cannot", f.name, effect.text);
                return Err(internal(span, msg));
            }
        }
    }
    Ok(())
}

fn internal(span: Span, msg: String) -> Error {
    Error::new(span, format!("internal compiler error: translation validation failed: {msg}"))
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(crate) enum EffectKind {
    Write(String, Vec<Key>),
    Send(Key),
    Emit(String),
}

impl EffectKind {
    pub(crate) fn describe(&self) -> String {
        match self {
            EffectKind::Write(var, keys) => {
                let keys: String = keys.iter().map(|k| format!("[{k}]")).collect();
                format!("write `{var}{keys}`")
            }
            EffectKind::Send(to) => format!("send ETH to `{to}`"),
            EffectKind::Emit(ev) => format!("emit `{ev}`"),
        }
    }
}

struct Effect {
    kind: EffectKind,
    /// How the error message describes it, including the call it came through.
    text: String,
}

pub(crate) fn allowed(kind: &EffectKind, source: &Effects) -> bool {
    match kind {
        EffectKind::Write(var, keys) => {
            source.writes.get(var).is_some_and(|ps| ps.iter().any(|p| covers(p, keys)))
        }
        EffectKind::Send(to) => source.sends.iter().any(|k| *k == Key::Any || k == to),
        EffectKind::Emit(ev) => source.emits.contains(ev),
    }
}

struct Validator<'a> {
    fns: HashMap<&'a str, &'a Function>,
    facts: Facts<'a>,
}

impl<'a> Validator<'a> {
    fn new(c: &'a Contract, fns: &'a [Function]) -> Self {
        Validator { fns: fns.iter().map(|f| (f.name.as_str(), f)).collect(), facts: Facts::new(c) }
    }
}

/// Facts about the contract, computed from the AST independently of code
/// generation. Shared with [`crate::validate_evm`].
pub(crate) struct Facts<'a> {
    /// Storage slot -> name and number of mapping keys.
    pub storage: Vec<(&'a str, usize)>,
    /// `keccak256(signature)` -> event name.
    pub events: HashMap<U256, &'a str>,
}

impl<'a> Facts<'a> {
    pub fn new(c: &'a Contract) -> Self {
        Facts {
            storage: c
                .storage
                .iter()
                .map(|s| {
                    let arity = match &s.ty {
                        StorageTy::Value(_) => 0,
                        StorageTy::Mapping { keys, .. } => keys.len(),
                    };
                    (s.name.name.as_str(), arity)
                })
                .collect(),
            events: c
                .events
                .iter()
                .map(|e| (abi::keccak256(e.signature().as_bytes()), e.name.name.as_str()))
                .collect(),
        }
    }

    /// The variable and keys a constant slot stands for: a declared slot number,
    /// or a hint whose hash checks out, applied to such a slot.
    pub fn const_slot(&self, c: &U256, hints: &[SlotHint], depth: usize) -> Option<(usize, Vec<Key>)> {
        if c[..24].iter().all(|&b| b == 0) {
            let n = u64::from_be_bytes(c[24..].try_into().unwrap()) as usize;
            if n < self.storage.len() {
                return Some((n, vec![]));
            }
        }
        if depth > 8 {
            return None;
        }
        let h = hints.iter().find(|h| h.hash == *c && abi::keccak256(&[h.key, h.slot].concat()) == *c)?;
        let (var, mut keys) = self.const_slot(&h.slot, hints, depth + 1)?;
        if keys.len() >= self.storage[var].1 {
            return None;
        }
        // A key known at compile time is some fixed value, never the caller.
        keys.push(Key::Any);
        Some((var, keys))
    }
}

/// What a value is, as far as effects are concerned.
#[derive(Debug, Clone, PartialEq)]
enum Abs {
    /// Not computed yet.
    Unknown,
    Caller,
    Const(U256),
    /// The slot of `var[keys..]`, possibly not fully indexed yet.
    Slot(usize, Vec<Key>),
    Other,
}

fn join(a: &Abs, b: &Abs) -> Abs {
    match (a, b) {
        (Abs::Unknown, x) | (x, Abs::Unknown) => x.clone(),
        _ if a == b => a.clone(),
        (Abs::Slot(v, k1), Abs::Slot(w, k2)) if v == w && k1.len() == k2.len() => {
            let keys = k1.iter().zip(k2).map(|(x, y)| if x == y { *x } else { Key::Any }).collect();
            Abs::Slot(*v, keys)
        }
        _ => Abs::Other,
    }
}

/// The variable and keys of `var[keys..][key]`, if `var` has a level left.
pub(crate) fn index(facts: &Facts, base: Option<(usize, Vec<Key>)>, key: Key) -> Option<(usize, Vec<Key>)> {
    let (var, mut keys) = base?;
    if keys.len() >= facts.storage[var].1 {
        return None;
    }
    keys.push(key);
    Some((var, keys))
}

fn key(a: &Abs) -> Key {
    if *a == Abs::Caller { Key::Caller } else { Key::Any }
}

struct Walk<'a, 'v> {
    v: &'v Validator<'a>,
    /// Functions already walked, with which arguments were `caller()`.
    seen: HashSet<(String, Vec<bool>)>,
    /// While inside a callee: the call in `root` that led there, and the callee.
    site: Option<(Span, String)>,
    found: Vec<(Effect, Span)>,
}

impl Walk<'_, '_> {
    fn function(&mut self, f: &Function, env: Vec<bool>) -> Result<()> {
        if !self.seen.insert((f.name.clone(), env.clone())) {
            return Ok(());
        }
        let abs = self.values(f, &env);
        let slot = |v: ValueId| match &abs[v.index()] {
            Abs::Slot(var, keys) => Some((*var, keys.clone())),
            Abs::Const(c) => self.v.facts.const_slot(c, &f.slot_hints, 0),
            _ => None,
        };
        for b in &f.blocks {
            for &id in &b.insts {
                let inst = f.inst(id);
                let kind = match &inst.kind {
                    InstKind::Op(Op::Sstore, args) => {
                        let (var, keys) = slot(args[0])
                            .filter(|(var, keys)| keys.len() == self.v.facts.storage[*var].1)
                            .ok_or_else(|| {
                                internal(
                                    inst.span,
                                    format!("cannot tell which variable a store in `{}` writes", f.name),
                                )
                            })?;
                        EffectKind::Write(self.v.facts.storage[var].0.to_string(), keys)
                    }
                    InstKind::Log { topic0, .. } => {
                        let ev = self.v.facts.events.get(topic0).ok_or_else(|| {
                            internal(inst.span, format!("a log in `{}` has a topic no event has", f.name))
                        })?;
                        EffectKind::Emit(ev.to_string())
                    }
                    InstKind::SendValue { to, .. } => EffectKind::Send(key(&abs[to.index()])),
                    InstKind::Call { func, args, .. } => {
                        let callee = self.v.fns.get(func.as_str()).ok_or_else(|| {
                            internal(inst.span, format!("`{}` calls `{func}`, which has no IR", f.name))
                        })?;
                        let env = args.iter().map(|a| abs[a.index()] == Abs::Caller).collect();
                        let outermost = self.site.is_none();
                        if outermost {
                            self.site = Some((inst.span, func.clone()));
                        }
                        self.function(callee, env)?;
                        if outermost {
                            self.site = None;
                        }
                        continue;
                    }
                    _ => continue,
                };
                self.note(kind, inst.span);
            }
        }
        Ok(())
    }

    fn note(&mut self, kind: EffectKind, span: Span) {
        let mut text = kind.describe();
        let span = match &self.site {
            Some((call, callee)) => {
                text.push_str(&format!(" through `{callee}`"));
                *call
            }
            None => span,
        };
        self.found.push((Effect { kind, text }, span));
    }

    /// What every value of `f` is, by iterating to a fixpoint (φs can refer to
    /// values defined later). Joins only lose precision, so this terminates.
    fn values(&self, f: &Function, env: &[bool]) -> Vec<Abs> {
        let mut abs = vec![Abs::Unknown; f.insts.len()];
        let mut changed = true;
        while changed {
            changed = false;
            for (i, inst) in f.insts.iter().enumerate() {
                let new = match &inst.kind {
                    InstKind::Param(n) if env.get(*n) == Some(&true) => Abs::Caller,
                    InstKind::Const(c) => Abs::Const(*c),
                    InstKind::Phi(args) => {
                        args.iter().fold(Abs::Unknown, |acc, (_, v)| join(&acc, &abs[v.index()]))
                    }
                    InstKind::Op(Op::Caller, _) => Abs::Caller,
                    // Wait for both operands, or an early guess would stick.
                    InstKind::Op(Op::MapSlot, args)
                        if args.iter().any(|a| abs[a.index()] == Abs::Unknown) =>
                    {
                        Abs::Unknown
                    }
                    InstKind::Op(Op::MapSlot, args) => {
                        let base = match &abs[args[1].index()] {
                            Abs::Slot(var, keys) => Some((*var, keys.clone())),
                            Abs::Const(c) => self.v.facts.const_slot(c, &f.slot_hints, 0),
                            _ => None,
                        };
                        match base {
                            Some((var, mut keys)) if keys.len() < self.v.facts.storage[var].1 => {
                                keys.push(key(&abs[args[0].index()]));
                                Abs::Slot(var, keys)
                            }
                            _ => Abs::Other,
                        }
                    }
                    _ => Abs::Other,
                };
                let new = join(&abs[i], &new);
                if new != abs[i] {
                    abs[i] = new;
                    changed = true;
                }
            }
        }
        abs
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::Function;

    fn contract(src: &str) -> Contract {
        let c = crate::parser::parse(crate::lexer::lex(src).unwrap()).unwrap();
        crate::check::check(&c).unwrap();
        crate::effects::verify(&c).unwrap();
        c
    }

    fn optimized(c: &Contract) -> Vec<Function> {
        let mut fns = crate::lower::lower_all(c).unwrap();
        for f in &mut fns {
            crate::opt::optimize(f).unwrap();
        }
        fns
    }

    fn func<'a>(fns: &'a mut [Function], name: &str) -> &'a mut Function {
        fns.iter_mut().find(|f| f.name == name).unwrap()
    }

    /// The first instruction of `f` matching `pick`.
    fn find(f: &Function, pick: impl Fn(&InstKind) -> bool) -> ValueId {
        ValueId(f.insts.iter().position(|i| pick(&i.kind)).expect("no such instruction") as u32)
    }

    /// Validate after `mutate` broke the IR, returning the error message.
    fn broken(src: &str, mutate: impl FnOnce(&mut Vec<Function>)) -> String {
        let c = contract(src);
        let mut fns = optimized(&c);
        validate(&c, &fns).expect("the unbroken IR validates");
        mutate(&mut fns);
        let msg = validate(&c, &fns).expect_err("the broken IR must not validate").msg;
        msg.trim_start_matches("internal compiler error: translation validation failed: ").to_string()
    }

    const BANK: &str = include_str!("../examples/bank.tern");

    #[test]
    fn every_example_validates_on_both_ir_pipelines() {
        for src in [
            BANK,
            include_str!("../examples/counter.tern"),
            include_str!("../examples/math.tern"),
            include_str!("../examples/token.tern"),
            include_str!("../examples/vault.tern"),
        ] {
            let c = contract(src);
            validate(&c, &crate::lower::lower_all(&c).unwrap()).unwrap();
            validate(&c, &optimized(&c)).unwrap();
        }
    }

    #[test]
    fn a_key_that_is_no_longer_the_caller() {
        let msg = broken(BANK, |fns| {
            let f = func(fns, "withdraw");
            let slot = find(f, |k| matches!(k, InstKind::Op(Op::MapSlot, _)));
            let InstKind::Op(_, args) = &mut f.insts[slot.index()].kind else { unreachable!() };
            args[0] = f.params[0]; // `amount` instead of `caller()`
        });
        assert_eq!(msg, "the IR of `withdraw` may write `deposits[*]`, which its source cannot");
    }

    #[test]
    fn eth_sent_to_someone_else() {
        let msg = broken(BANK, |fns| {
            let f = func(fns, "withdraw");
            let amount = f.params[0];
            let send = find(f, |k| matches!(k, InstKind::SendValue { .. }));
            let InstKind::SendValue { to, .. } = &mut f.insts[send.index()].kind else { unreachable!() };
            *to = amount;
        });
        assert_eq!(msg, "the IR of `withdraw` may send ETH to `*`, which its source cannot");
    }

    #[test]
    fn the_wrong_event() {
        let msg = broken(BANK, |fns| {
            let f = func(fns, "withdraw");
            let log = find(f, |k| matches!(k, InstKind::Log { .. }));
            let InstKind::Log { topic0, .. } = &mut f.insts[log.index()].kind else { unreachable!() };
            *topic0 = abi::keccak256(b"Deposit(address,uint256)");
        });
        assert_eq!(msg, "the IR of `withdraw` may emit `Deposit`, which its source cannot");
    }

    #[test]
    fn a_store_to_the_wrong_variable() {
        let msg = broken(include_str!("../examples/vault.tern"), |fns| {
            let f = func(fns, "set_locked");
            let owner_slot = f.konst(crate::u256::from_u64(0));
            let store = find(f, |k| matches!(k, InstKind::Op(Op::Sstore, _)));
            let InstKind::Op(_, args) = &mut f.insts[store.index()].kind else { unreachable!() };
            args[0] = owner_slot;
        });
        assert_eq!(msg, "the IR of `set_locked` may write `owner`, which its source cannot");
    }

    #[test]
    fn a_wrong_argument_to_an_internal_call() {
        let src = "contract C {
            storage m: mapping(address => u256);
            pub fn f() writes(m[caller]) { g(caller()); }
            fn g(who: address) { m[who] = 1; }
        }";
        let msg = broken(src, |fns| {
            let f = func(fns, "f");
            let other = f.konst(crate::u256::from_u64(7));
            let call = find(f, |k| matches!(k, InstKind::Call { .. }));
            let InstKind::Call { args, .. } = &mut f.insts[call.index()].kind else { unreachable!() };
            args[0] = other;
        });
        assert_eq!(msg, "the IR of `f` may write `m[*]` through `g`, which its source cannot");
    }

    #[test]
    fn folded_slots_need_a_hint_that_checks_out() {
        let src = "contract C {
            storage m: mapping(address => mapping(address => u256));
            pub fn f() writes(m[*][*]) { m[address(1)][address(2)] = 1; }
        }";
        let c = contract(src);
        let fns = optimized(&c);
        assert!(!fns[0].to_string().contains("mapslot"), "SCCP folds both levels: {}", fns[0]);
        assert_eq!(fns[0].slot_hints.len(), 2);
        validate(&c, &fns).unwrap();

        let msg = broken(src, |fns| fns[0].slot_hints[0].key[31] ^= 1);
        assert_eq!(msg, "cannot tell which variable a store in `f` writes");
    }
}
