//! Bytecode validation: the deployed code may do no more to state than its source.
//!
//! [`crate::validate`] checks the SSA IR, so it cannot see the scheduler, nor the
//! direct pipeline, which has no IR. This module checks what actually ships: it
//! takes the assembled bytes, the source and nothing else from the compiler (no
//! labels, no symbol tables), works out which entry point every path through the
//! code belongs to, and checks that each effect it finds is an effect the source
//! function behind that entry point can have.
//!
//! It is an abstract interpreter over EVM bytecode. A value on the stack is
//! tracked as `caller()`, a constant, the storage slot of `var[keys..]`, the
//! function selector (and comparisons with it), a return address, or "something
//! else". Memory is modelled only for the two scratch words at 0x00 and 0x20
//! that mapping slots are hashed from. Paths are followed from the start of the
//! code; a `JUMPI` on `selector == s` decides that the path entered through the
//! function with selector `s`.
//!
//! Internal calls are recognized by Tern's calling convention, not trusted: a
//! `JUMP` with the address right after it on the stack is a call, and the callee
//! is analyzed as a frame of its own (start address and which arguments are
//! `caller()`), whose code may not touch the stack below its return address and
//! must return with the same number of values on every path. Recursion is solved
//! by iterating a frame's summary to a fixpoint.
//!
//! It also checks [`crate::cei`]'s rule independently: no `SSTORE` may follow a
//! `CALL` on any path, within a frame or across calls. Each state records the
//! first `CALL` that may have run on a path to it; a callee's summary says
//! whether it may store at all and whether it may return having called.
//!
//! Anything the analysis cannot explain fails validation: an opcode Tern never
//! emits, a jump to a computed address, a store to a slot it cannot trace to a
//! variable, a log whose topic is no event's.

use std::collections::{HashMap, HashSet, VecDeque};

use crate::abi;
use crate::asm::op;
use crate::ast::{Contract, FnDecl, Key};
use crate::effects;
use crate::error::{Error, Result, Span};
use crate::ir::SlotHint;
use crate::u256::{self, U256};
use crate::validate::{EffectKind, Facts, allowed, index};

/// Check runtime code: every path must belong to a `pub` function's selector.
pub fn validate_runtime(c: &Contract, code: &[u8], hints: &[SlotHint]) -> Result<()> {
    check(c, code, hints, None)
}

/// Check deployment code: everything it does belongs to `init`.
pub fn validate_init(c: &Contract, code: &[u8], hints: &[SlotHint]) -> Result<()> {
    check(c, code, hints, Some(Entry::Init))
}

/// How a path entered the contract.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum Entry {
    Init,
    Selector(u32),
}

fn fail(span: Span, msg: String) -> Error {
    Error::new(span, format!("internal compiler error: bytecode validation failed: {msg}"))
}

fn check(c: &Contract, code: &[u8], hints: &[SlotHint], start: Option<Entry>) -> Result<()> {
    let facts = Facts::new(c);
    let mut engine = Engine::new(code, &facts, hints, c.name.span);
    let top = engine.frame(0, None, start)?;

    let mut sources: HashMap<Entry, (&FnDecl, effects::Effects)> = HashMap::new();
    let mut effects: Vec<_> = top.effects.into_iter().collect();
    effects.sort_by_key(|(_, pc)| *pc);
    for ((kind, entry), pc) in effects {
        let what = kind.describe();
        let Some(entry) = entry else {
            return Err(fail(c.name.span, format!("code at {pc:#06x} may {what} outside any entry point")));
        };
        if let std::collections::hash_map::Entry::Vacant(slot) = sources.entry(entry) {
            let f = match entry {
                Entry::Init => c.init.as_ref(),
                Entry::Selector(s) => c
                    .fns
                    .iter()
                    .find(|f| f.public && u32::from_be_bytes(abi::selector(&f.abi_signature())) == s),
            };
            let f = f.ok_or_else(|| {
                fail(c.name.span, format!("code at {pc:#06x} may {what} for an entry point with no source"))
            })?;
            slot.insert((f, effects::function_effects(c, f)));
        }
        let (f, source) = &sources[&entry];
        if !allowed(&kind, source) {
            let msg = format!("`{}` may {what} at {pc:#06x}, which its source cannot", f.name.name);
            return Err(fail(f.name.span, msg));
        }
    }
    Ok(())
}

/// What a stack or scratch-memory value is, as far as effects are concerned.
#[derive(Debug, Clone, PartialEq)]
enum Abs {
    Caller,
    Const(U256),
    /// The slot of `var[keys..]`, possibly not fully indexed yet.
    Slot(usize, Vec<Key>),
    /// `calldataload(0)`, and that shifted right by 224 bits.
    CallData0,
    Selector,
    /// `selector == s`.
    IsSel(u32),
    /// The return address of the frame being analyzed.
    Ret,
    Other,
}

fn first(a: Option<usize>, b: Option<usize>) -> Option<usize> {
    match (a, b) {
        (Some(x), Some(y)) => Some(x.min(y)),
        _ => a.or(b),
    }
}

fn join(a: &Abs, b: &Abs) -> Abs {
    match (a, b) {
        _ if a == b => a.clone(),
        (Abs::Slot(v, k1), Abs::Slot(w, k2)) if v == w && k1.len() == k2.len() => {
            Abs::Slot(*v, k1.iter().zip(k2).map(|(x, y)| if x == y { *x } else { Key::Any }).collect())
        }
        _ => Abs::Other,
    }
}

fn key(a: &Abs) -> Key {
    if *a == Abs::Caller { Key::Caller } else { Key::Any }
}

fn small(c: &U256) -> Option<usize> {
    c[..24].iter().all(|&b| b == 0).then(|| u64::from_be_bytes(c[24..].try_into().unwrap()) as usize)
}

#[derive(Debug, Clone, PartialEq)]
struct State {
    stack: Vec<Abs>,
    /// The scratch words at 0x00 and 0x20.
    mem: [Abs; 2],
    /// The first `CALL` that may have run on some path to here.
    sent: Option<usize>,
}

/// A callee frame: start address, and which arguments are `caller()`.
type FrameKey = (usize, Vec<bool>);

#[derive(Debug, Clone, Default, PartialEq)]
struct Summary {
    /// Each effect with the entry it happened under (always `None` inside a
    /// callee, whose caller supplies it) and the first address it was seen at.
    effects: HashMap<(EffectKind, Option<Entry>), usize>,
    /// How many values the frame returns, and the value if there is one. `None`
    /// if no path returns.
    ret: Option<(usize, Abs)>,
    /// The first `SSTORE` the frame, or a frame it calls, may run.
    stores: Option<usize>,
    /// The first `CALL` that may have run when the frame returns.
    sent_on_return: Option<usize>,
}

/// Whether two summaries agree on everything but where effects were first seen,
/// which can shift while a recursive frame is iterated.
fn same(a: &Summary, b: &Summary) -> bool {
    a.ret == b.ret
        && a.stores.is_some() == b.stores.is_some()
        && a.sent_on_return.is_some() == b.sent_on_return.is_some()
        && a.effects.len() == b.effects.len()
        && a.effects.keys().all(|k| b.effects.contains_key(k))
}

/// Give up on code this complex rather than run for long.
const MAX_FRAMES: usize = 20_000;
const MAX_STATES: usize = 200_000;

struct Engine<'a> {
    code: &'a [u8],
    jumpdest: Vec<bool>,
    facts: &'a Facts<'a>,
    hints: &'a [SlotHint],
    span: Span,
    memo: HashMap<FrameKey, Summary>,
    /// Frames being analyzed, with their summary so far (used by recursive calls).
    active: HashMap<FrameKey, Summary>,
    /// For each frame being analyzed: the active frames its result depends on.
    deps: Vec<HashSet<FrameKey>>,
    frames: usize,
}

impl<'a> Engine<'a> {
    fn new(code: &'a [u8], facts: &'a Facts<'a>, hints: &'a [SlotHint], span: Span) -> Self {
        let mut jumpdest = vec![false; code.len()];
        let mut pc = 0;
        while pc < code.len() {
            let o = code[pc];
            jumpdest[pc] = o == op::JUMPDEST;
            pc += 1 + if (op::PUSH1..=op::PUSH1 + 31).contains(&o) { (o - op::PUSH0) as usize } else { 0 };
        }
        Engine {
            code,
            jumpdest,
            facts,
            hints,
            span,
            memo: HashMap::new(),
            active: HashMap::new(),
            deps: vec![],
            frames: 0,
        }
    }

    fn fail(&self, pc: usize, msg: &str) -> Error {
        fail(self.span, format!("{msg} at {pc:#06x}"))
    }

    /// A store (at `store`, reached from `pc`) after the call at `call`.
    fn cei(&self, pc: usize, store: usize, call: usize) -> Error {
        let via = if pc == store { String::new() } else { format!(" through the call at {pc:#06x}") };
        fail(self.span, format!("SSTORE at {store:#06x}{via} may run after the CALL at {call:#06x}"))
    }

    fn slot(&self, a: &Abs) -> Option<(usize, Vec<Key>)> {
        match a {
            Abs::Slot(var, keys) => Some((*var, keys.clone())),
            Abs::Const(c) => self.facts.const_slot(c, self.hints, 0),
            _ => None,
        }
    }

    /// The summary of calling the frame at `start` with `env`.
    fn call(&mut self, start: usize, env: Vec<bool>) -> Result<Summary> {
        let key = (start, env);
        if let Some(s) = self.memo.get(&key) {
            return Ok(s.clone());
        }
        if let Some(s) = self.active.get(&key) {
            // Recursion: use the summary so far; the outer analysis iterates.
            let s = s.clone();
            self.deps.last_mut().expect("called from a frame").insert(key);
            return Ok(s);
        }
        self.active.insert(key.clone(), Summary::default());
        loop {
            self.deps.push(HashSet::new());
            let result = self.frame(start, Some(&key.1), None);
            let mut deps = self.deps.pop().unwrap();
            let summary = result?;
            let recursive = deps.remove(&key);
            if recursive && !same(&self.active[&key], &summary) {
                // Our own recursive calls saw an older summary: go again.
                self.active.insert(key.clone(), summary);
                continue;
            }
            self.active.remove(&key);
            if deps.is_empty() {
                self.memo.insert(key, summary.clone());
            } else if let Some(outer) = self.deps.last_mut() {
                // Depends on a caller still in progress: not final, so not memoized.
                outer.extend(deps);
            }
            return Ok(summary);
        }
    }

    /// Analyze one frame: the top level (`env` is `None`) or a callee.
    fn frame(&mut self, start: usize, env: Option<&[bool]>, entry: Option<Entry>) -> Result<Summary> {
        self.frames += 1;
        if self.frames > MAX_FRAMES {
            return Err(self.fail(start, "too many call contexts to analyze, starting"));
        }
        let mut stack = vec![];
        if let Some(env) = env {
            stack.push(Abs::Ret);
            stack.extend(env.iter().map(|&c| if c { Abs::Caller } else { Abs::Other }));
        }
        let top = env.is_none();
        // Keyed by stack height too: shared stubs (revert, panic) are entered at
        // different heights, and only paths of one height can be joined.
        let mut states: HashMap<(usize, Option<Entry>, usize), State> = HashMap::new();
        let mut work = VecDeque::new();
        let height = stack.len();
        states.insert((start, entry, height), State { stack, mem: [Abs::Other, Abs::Other], sent: None });
        work.push_back((start, entry, height));
        let mut sum = Summary::default();
        while let Some(k) = work.pop_front() {
            let (pc, entry, _) = k;
            if work.len() + states.len() > MAX_STATES {
                return Err(self.fail(pc, "too many states to analyze, reached"));
            }
            let st = states[&k].clone();
            for (next, nst, nentry) in self.step(pc, st, entry, top, &mut sum)? {
                let nk = (next, nentry, nst.stack.len());
                match states.get_mut(&nk) {
                    None => {
                        states.insert(nk, nst);
                        work.push_back(nk);
                    }
                    Some(old) => {
                        let joined = State {
                            stack: old.stack.iter().zip(&nst.stack).map(|(a, b)| join(a, b)).collect(),
                            mem: [join(&old.mem[0], &nst.mem[0]), join(&old.mem[1], &nst.mem[1])],
                            sent: first(old.sent, nst.sent),
                        };
                        if joined != *old {
                            *old = joined;
                            work.push_back(nk);
                        }
                    }
                }
            }
        }
        Ok(sum)
    }

    fn effect(sum: &mut Summary, kind: EffectKind, entry: Option<Entry>, pc: usize) {
        sum.effects.entry((kind, entry)).or_insert(pc);
    }

    /// Execute the instruction at `pc`; return the states it can continue with.
    fn step(
        &mut self,
        pc: usize,
        mut st: State,
        entry: Option<Entry>,
        top: bool,
        sum: &mut Summary,
    ) -> Result<Vec<(usize, State, Option<Entry>)>> {
        let Some(&o) = self.code.get(pc) else { return Ok(vec![]) }; // past the end: STOP
        macro_rules! pop {
            () => {
                st.stack.pop().ok_or_else(|| self.fail(pc, "reads below its frame"))?
            };
        }
        let next = |st: State| Ok(vec![(pc + 1, st, entry)]);
        match o {
            op::PUSH0..=0x7f => {
                let n = (o - op::PUSH0) as usize;
                let mut c = [0u8; 32];
                for i in 0..n {
                    c[32 - n + i] = self.code.get(pc + 1 + i).copied().unwrap_or(0);
                }
                st.stack.push(Abs::Const(c));
                Ok(vec![(pc + 1 + n, st, entry)])
            }
            0x80..=0x8f => {
                let n = (o - 0x7f) as usize;
                let len = st.stack.len();
                if len < n {
                    return Err(self.fail(pc, "reads below its frame"));
                }
                st.stack.push(st.stack[len - n].clone());
                next(st)
            }
            0x90..=0x9f => {
                let n = (o - 0x8f) as usize;
                let len = st.stack.len();
                if len < n + 1 {
                    return Err(self.fail(pc, "reads below its frame"));
                }
                st.stack.swap(len - 1, len - 1 - n);
                next(st)
            }
            op::JUMPDEST => next(st),
            op::STOP | 0xfe => Ok(vec![]),
            op::RETURN | op::REVERT => {
                pop!();
                pop!();
                Ok(vec![])
            }
            op::JUMP => {
                let target = pop!();
                match target {
                    Abs::Ret if !top => {
                        let (n, v) = (st.stack.len(), st.stack.first().cloned().unwrap_or(Abs::Other));
                        let v = if n == 1 { v } else { Abs::Other };
                        sum.ret = match sum.ret.take() {
                            None => Some((n, v)),
                            Some((m, _)) if m != n => {
                                return Err(self.fail(pc, "returns different numbers of values"));
                            }
                            Some((m, w)) => Some((m, join(&w, &v))),
                        };
                        sum.sent_on_return = first(sum.sent_on_return, st.sent);
                        Ok(vec![])
                    }
                    Abs::Const(t) => {
                        let t = self.target(pc, &t)?;
                        let ret = pc + 1;
                        let call = self
                            .jumpdest
                            .get(ret)
                            .copied()
                            .unwrap_or(false)
                            .then(|| {
                                st.stack.iter().rposition(|a| *a == Abs::Const(u256::from_u64(ret as u64)))
                            })
                            .flatten();
                        let Some(i) = call else { return Ok(vec![(t, st, entry)]) };
                        let env = st.stack[i + 1..].iter().map(|a| *a == Abs::Caller).collect();
                        let callee = self.call(t, env)?;
                        for ((kind, _), at) in callee.effects {
                            Self::effect(sum, kind, entry, at);
                        }
                        if let Some(store) = callee.stores {
                            sum.stores = first(sum.stores, Some(store));
                            if let Some(call) = st.sent {
                                return Err(self.cei(pc, store, call));
                            }
                        }
                        st.sent = first(st.sent, callee.sent_on_return);
                        let Some((n, v)) = callee.ret else { return Ok(vec![]) };
                        st.stack.truncate(i);
                        for _ in 0..n {
                            st.stack.push(if n == 1 { v.clone() } else { Abs::Other });
                        }
                        st.mem = [Abs::Other, Abs::Other];
                        Ok(vec![(ret, st, entry)])
                    }
                    _ => Err(self.fail(pc, "jumps to an address it cannot determine")),
                }
            }
            op::JUMPI => {
                let target = pop!();
                let cond = pop!();
                let Abs::Const(t) = target else {
                    return Err(self.fail(pc, "jumps to an address it cannot determine"));
                };
                let t = self.target(pc, &t)?;
                // A constant condition (`while true` tests 1 unless optimized) has
                // one way to go; the other path may not even be well formed.
                if let Abs::Const(c) = cond {
                    let next = if c == [0; 32] { pc + 1 } else { t };
                    return Ok(vec![(next, st, entry)]);
                }
                let taken = match cond {
                    Abs::IsSel(s) if top => Some(Entry::Selector(s)),
                    _ => entry,
                };
                Ok(vec![(t, st.clone(), taken), (pc + 1, st, entry)])
            }
            op::CALLER => {
                st.stack.push(Abs::Caller);
                next(st)
            }
            op::CALLDATALOAD => {
                let at = pop!();
                st.stack.push(if at == Abs::Const([0; 32]) { Abs::CallData0 } else { Abs::Other });
                next(st)
            }
            op::SHR => {
                let shift = pop!();
                let v = pop!();
                let sel = v == Abs::CallData0 && shift == Abs::Const(u256::from_u64(224));
                st.stack.push(if sel { Abs::Selector } else { Abs::Other });
                next(st)
            }
            op::EQ => {
                let a = pop!();
                let b = pop!();
                let r = match (&a, &b) {
                    (Abs::Selector, Abs::Const(c)) | (Abs::Const(c), Abs::Selector) => {
                        small(c).and_then(|s| u32::try_from(s).ok()).map_or(Abs::Other, Abs::IsSel)
                    }
                    _ => Abs::Other,
                };
                st.stack.push(r);
                next(st)
            }
            op::MSTORE => {
                let at = pop!();
                let v = pop!();
                match &at {
                    Abs::Const(c) if small(c) == Some(0) => st.mem[0] = v,
                    Abs::Const(c) if small(c) == Some(0x20) => st.mem[1] = v,
                    Abs::Const(c) if small(c).is_some_and(|o| o >= 0x40) => {}
                    _ => st.mem = [Abs::Other, Abs::Other],
                }
                next(st)
            }
            op::KECCAK256 => {
                let at = pop!();
                let len = pop!();
                let mapping = at == Abs::Const([0; 32]) && len == Abs::Const(u256::from_u64(0x40));
                let slot =
                    mapping.then(|| index(self.facts, self.slot(&st.mem[1]), key(&st.mem[0]))).flatten();
                st.stack.push(slot.map_or(Abs::Other, |(var, keys)| Abs::Slot(var, keys)));
                next(st)
            }
            op::SSTORE => {
                let slot = pop!();
                pop!();
                let (var, keys) = self
                    .slot(&slot)
                    .filter(|(var, keys)| keys.len() == self.facts.storage[*var].1)
                    .ok_or_else(|| self.fail(pc, "stores to a slot it cannot trace to a variable"))?;
                sum.stores = first(sum.stores, Some(pc));
                if let Some(call) = st.sent {
                    return Err(self.cei(pc, pc, call));
                }
                Self::effect(sum, EffectKind::Write(self.facts.storage[var].0.to_string(), keys), entry, pc);
                next(st)
            }
            0xa0..=0xa4 => {
                pop!();
                pop!();
                let n = (o - 0xa0) as usize;
                if n == 0 {
                    return Err(self.fail(pc, "logs without a topic"));
                }
                let topic0 = pop!();
                for _ in 1..n {
                    pop!();
                }
                let event = match &topic0 {
                    Abs::Const(t) => self.facts.events.get(t).copied(),
                    _ => None,
                };
                let event = event.ok_or_else(|| self.fail(pc, "logs a topic that is no event's"))?;
                Self::effect(sum, EffectKind::Emit(event.to_string()), entry, pc);
                next(st)
            }
            op::CALL => {
                pop!(); // gas
                let to = pop!();
                for _ in 0..3 {
                    pop!(); // value, argument offset and size
                }
                pop!(); // return data offset
                let out_len = pop!();
                if out_len != Abs::Const([0; 32]) {
                    st.mem = [Abs::Other, Abs::Other];
                }
                Self::effect(sum, EffectKind::Send(key(&to)), entry, pc);
                st.sent = first(st.sent, Some(pc));
                st.stack.push(Abs::Other);
                next(st)
            }
            op::CODECOPY => {
                let dest = pop!();
                pop!();
                pop!();
                if !matches!(&dest, Abs::Const(c) if small(c).is_some_and(|o| o >= 0x40)) {
                    st.mem = [Abs::Other, Abs::Other];
                }
                next(st)
            }
            // Fold pure operations on constants, so branches on constants such as
            // `iszero(1)` (the direct pipeline's `while true`) are decided.
            op::ISZERO | op::NOT => {
                let a = pop!();
                st.stack.push(match a {
                    Abs::Const(c) if o == op::ISZERO => Abs::Const(u256::from_bool(u256::is_zero(&c))),
                    Abs::Const(c) => Abs::Const(u256::not(&c)),
                    _ => Abs::Other,
                });
                next(st)
            }
            op::ADD | op::SUB | op::LT | op::GT | op::AND | op::OR | op::XOR => {
                let a = pop!();
                let b = pop!();
                st.stack.push(match (a, b) {
                    (Abs::Const(a), Abs::Const(b)) => Abs::Const(match o {
                        op::ADD => u256::add(&a, &b),
                        op::SUB => u256::sub(&a, &b),
                        op::LT => u256::from_bool(u256::lt(&a, &b)),
                        op::GT => u256::from_bool(u256::lt(&b, &a)),
                        op::AND => u256::and(&a, &b),
                        op::OR => u256::or(&a, &b),
                        _ => u256::xor(&a, &b),
                    }),
                    _ => Abs::Other,
                });
                next(st)
            }
            _ => {
                let (_, pops, pushes) = op::try_info(o)
                    .ok_or_else(|| self.fail(pc, &format!("has opcode {o:#04x}, which Tern never emits")))?;
                for _ in 0..pops {
                    pop!();
                }
                for _ in 0..pushes {
                    st.stack.push(Abs::Other);
                }
                next(st)
            }
        }
    }

    fn target(&self, pc: usize, t: &U256) -> Result<usize> {
        small(t)
            .filter(|&t| self.jumpdest.get(t).copied().unwrap_or(false))
            .ok_or_else(|| self.fail(pc, "jumps to something that is not a JUMPDEST"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Pipeline;

    const PIPELINES: [Pipeline; 3] = [Pipeline::Direct, Pipeline::Ssa, Pipeline::Optimized];
    const BANK: &str = include_str!("../examples/bank.tern");

    fn contract(src: &str) -> Contract {
        let c = crate::parser::parse(crate::lexer::lex(src).unwrap()).unwrap();
        crate::check::check(&c).unwrap();
        c
    }

    fn runtime(src: &str, pipeline: Pipeline) -> Vec<u8> {
        crate::compile_with(src, pipeline).unwrap().runtime
    }

    /// What the analysis finds per entry point, as `name: effect` lines.
    fn found(src: &str, code: &[u8]) -> Vec<String> {
        let c = contract(src);
        let facts = Facts::new(&c);
        let mut e = Engine::new(code, &facts, &[], c.name.span);
        let top = e.frame(0, None, None).unwrap();
        let name = |entry: Option<Entry>| match entry {
            Some(Entry::Selector(s)) => {
                let f = c.fns.iter().find(|f| u32::from_be_bytes(abi::selector(&f.abi_signature())) == s);
                f.map_or(format!("{s:#010x}"), |f| f.name.name.clone())
            }
            other => format!("{other:?}"),
        };
        let mut out: Vec<_> =
            top.effects.keys().map(|(k, entry)| format!("{}: {}", name(*entry), k.describe())).collect();
        out.sort();
        out
    }

    /// Opcode positions, skipping push data.
    fn ops(code: &[u8]) -> Vec<(usize, u8)> {
        let mut out = vec![];
        let mut pc = 0;
        while pc < code.len() {
            let o = code[pc];
            out.push((pc, o));
            pc += 1 + if (op::PUSH1..=op::PUSH1 + 31).contains(&o) { (o - op::PUSH0) as usize } else { 0 };
        }
        out
    }

    fn find(code: &[u8], needle: &[u8]) -> usize {
        code.windows(needle.len()).position(|w| w == needle).expect("pattern not in the code")
    }

    fn error(src: &str, code: &[u8]) -> String {
        let msg = validate_runtime(&contract(src), code, &[]).expect_err("must not validate").msg;
        msg.trim_start_matches("internal compiler error: bytecode validation failed: ").to_string()
    }

    /// Analyze hand-written code against a contract whose slot 0 is `total`.
    fn analyze(code: &[u8]) -> std::result::Result<(), String> {
        let c = contract("contract C { storage total: u256; }");
        let facts = Facts::new(&c);
        let mut e = Engine::new(code, &facts, &[], c.name.span);
        e.frame(0, None, None).map(|_| ()).map_err(|e| e.msg)
    }

    // send_value(caller(), 1): call(gas, caller, 1, 0, 0, 0, 0), result dropped.
    const SEND: [u8; 10] = [0x5f, 0x5f, 0x5f, 0x5f, 0x60, 0x01, 0x33, 0x5a, 0xf1, 0x50];
    // total = 1
    const STORE: [u8; 4] = [0x60, 0x01, 0x5f, 0x55];

    #[test]
    fn a_store_after_a_call() {
        let code = |a: &[u8], b: &[u8]| [a, b, &[op::STOP]].concat();
        assert_eq!(analyze(&code(&STORE, &SEND)), Ok(()));
        let err = analyze(&code(&SEND, &STORE)).unwrap_err();
        assert!(err.ends_with("SSTORE at 0x000d may run after the CALL at 0x0008"), "{err}");
    }

    #[test]
    fn a_store_after_a_call_through_internal_calls() {
        // Call the frame at `first`, then the one at `second`, by the calling
        // convention; the frames send (at 13) and store (at 25).
        let code = |first: u8, second: u8| {
            let mut c = vec![0x60, 5, 0x60, first, 0x56, 0x5b, 0x60, 11, 0x60, second, 0x56, 0x5b, op::STOP];
            c.push(0x5b);
            c.extend(SEND);
            c.push(0x56);
            c.push(0x5b);
            c.extend(STORE);
            c.push(0x56);
            c
        };
        assert_eq!(analyze(&code(25, 13)), Ok(()));
        let err = analyze(&code(13, 25)).unwrap_err();
        assert!(
            err.ends_with("SSTORE at 0x001d through the call at 0x000a may run after the CALL at 0x0016"),
            "{err}"
        );
    }

    #[test]
    fn a_store_after_a_call_in_a_loop() {
        // loop: total = 1; send; goto loop. The store of the second iteration
        // follows the call of the first.
        let mut code = vec![0x5b];
        code.extend(STORE);
        code.extend(SEND);
        code.extend([0x5f, 0x56]); // jump 0
        let err = analyze(&code).unwrap_err();
        assert!(err.ends_with("SSTORE at 0x0004 may run after the CALL at 0x000d"), "{err}");
    }

    #[test]
    fn recovers_isolation_from_bytecode() {
        for p in PIPELINES {
            assert_eq!(
                found(BANK, &runtime(BANK, p)),
                [
                    "deposit: emit `Deposit`",
                    "deposit: write `deposits[caller]`",
                    "withdraw: emit `Withdrawal`",
                    "withdraw: send ETH to `caller`",
                    "withdraw: write `deposits[caller]`",
                ],
                "{p:?}"
            );
            // `transfer` reaches `move(caller(), to, ..)` through the calling convention.
            let token = include_str!("../examples/token.tern");
            let f = found(token, &runtime(token, p));
            for line in [
                "approve: write `allowances[caller][*]`",
                "transfer: write `balances[caller]`",
                "transfer: write `balances[*]`",
                "transferFrom: write `allowances[*][caller]`",
            ] {
                assert!(f.contains(&line.to_string()), "{p:?}: {line} not in {f:#?}");
            }
            assert!(!f.iter().any(|l| l.starts_with("balanceOf") || l.starts_with("allowance:")), "{f:#?}");
        }
    }

    #[test]
    fn every_example_validates() {
        for src in [
            BANK,
            include_str!("../examples/counter.tern"),
            include_str!("../examples/math.tern"),
            include_str!("../examples/token.tern"),
            include_str!("../examples/vault.tern"),
        ] {
            for p in PIPELINES {
                // compile_with runs both validators; a failure is an Err.
                crate::compile_with(src, p).unwrap_or_else(|e| panic!("{p:?}: {}", e.msg));
            }
        }
    }

    #[test]
    fn a_caller_that_becomes_another_address() {
        // Replace each CALLER with ADDRESS (same stack effect) in turn.
        for p in PIPELINES {
            let code = runtime(BANK, p);
            let mut caught = HashSet::new();
            for (pc, o) in ops(&code) {
                if o == op::CALLER {
                    let mut bad = code.clone();
                    bad[pc] = op::ADDRESS;
                    if validate_runtime(&contract(BANK), &bad, &[]).is_err() {
                        caught.insert(error(BANK, &bad));
                    }
                }
            }
            let mut caught: Vec<_> =
                caught.into_iter().map(|m| m.split(" at 0x").next().unwrap().to_string()).collect();
            caught.sort();
            // The keys and the recipient matter; `caller()` as an event argument does not.
            assert_eq!(
                caught,
                [
                    "`deposit` may write `deposits[*]`",
                    "`withdraw` may send ETH to `*`",
                    "`withdraw` may write `deposits[*]`",
                ],
                "{p:?}"
            );
        }
    }

    #[test]
    fn a_dispatcher_that_mixes_up_selectors() {
        let deposit = abi::selector("deposit()");
        let withdraw = abi::selector("withdraw(uint256)");
        for p in PIPELINES {
            let mut code = runtime(BANK, p);
            let (a, b) = (find(&code, &deposit), find(&code, &withdraw));
            code[a..a + 4].copy_from_slice(&withdraw);
            code[b..b + 4].copy_from_slice(&deposit);
            // Each function's code now runs under the other's selector; the first
            // effect found either way breaks the source.
            let msg = error(BANK, &code);
            let ok = [
                "`deposit` may send ETH to `caller`",
                "`deposit` may emit `Withdrawal`",
                "`withdraw` may emit `Deposit`",
            ];
            assert!(ok.iter().any(|m| msg.starts_with(m)), "{p:?}: {msg}");
        }
    }

    #[test]
    fn the_wrong_event_topic() {
        let deposit = abi::keccak256(b"Deposit(address,uint256)");
        let withdrawal = abi::keccak256(b"Withdrawal(address,uint256)");
        for p in PIPELINES {
            let mut code = runtime(BANK, p);
            let at = find(&code, &withdrawal);
            code[at..at + 32].copy_from_slice(&deposit);
            let msg = error(BANK, &code);
            assert!(msg.starts_with("`withdraw` may emit `Deposit`"), "{p:?}: {msg}");
        }
    }

    #[test]
    fn a_store_to_the_wrong_variable() {
        // In `set_locked`, `PUSH1 1` (slot of `locked`) becomes `PUSH1 3` (`total`).
        let vault = include_str!("../examples/vault.tern");
        let c = contract(vault);
        for p in PIPELINES {
            let code = runtime(vault, p);
            let mut caught = vec![];
            for (pc, o) in ops(&code) {
                if o == op::PUSH1 && code[pc + 1] == 1 {
                    let mut bad = code.clone();
                    bad[pc + 1] = 3;
                    if let Err(e) = validate_runtime(&c, &bad, &[]) {
                        caught.push(e.msg);
                    }
                }
            }
            assert!(
                caught.iter().any(|m| m.contains("`set_locked` may write `total`")),
                "{p:?}: {caught:#?}"
            );
        }
    }

    #[test]
    fn code_it_cannot_explain() {
        let code = runtime(BANK, Pipeline::Direct);
        // A jump into the middle of nowhere.
        let (pc, _) = ops(&code).into_iter().find(|&(_, o)| o == op::PUSH2).unwrap();
        let mut bad = code.clone();
        bad[pc + 1..pc + 3].copy_from_slice(&[0xff, 0xff]);
        assert!(error(BANK, &bad).starts_with("jumps to something that is not a JUMPDEST"));
        // An opcode Tern never emits.
        let mut bad = code.clone();
        let (pc, _) = ops(&code).into_iter().find(|&(_, o)| o == op::CALL).unwrap();
        bad[pc] = 0xf4; // DELEGATECALL
        assert!(error(BANK, &bad).starts_with("has opcode 0xf4"));
    }

    #[test]
    fn effects_after_a_recursive_call_are_found() {
        // Every write happens only after a recursive call returns: if the analysis
        // took a frame in progress to never return, it would miss them all.
        let src = "contract C {
            storage total: u256;
            storage m: mapping(address => u256);
            pub fn down(n: u256) { if n > 0 { down(n - 1); total = n; } }
            pub fn ping(n: u256) { if n > 0 { pong(n - 1, caller()); pong(n - 1, address(7)); } }
            fn pong(n: u256, who: address) { if n > 0 { ping(n - 1); m[who] = 1; } }
        }";
        for p in PIPELINES {
            assert_eq!(
                found(src, &runtime(src, p)),
                ["down: write `total`", "ping: write `m[*]`", "ping: write `m[caller]`"],
                "{p:?}"
            );
        }
    }

    #[test]
    fn a_function_that_never_returns() {
        // Found by fuzzing: unoptimized, `while true` still branches on the constant 1,
        // and the exit path it never takes returns no value from a `-> u256` function.
        // The direct pipeline tests `iszero(1)`, and its exit path falls into the next
        // function's code.
        for src in [
            "contract C { pub fn f(n: u256) -> u256 { while true { n; } } }",
            "contract C { pub fn f() -> u256 { let i = 0; while true { i += 5; } return i; } pub fn g() {} }",
        ] {
            for p in PIPELINES {
                crate::compile_with(src, p).unwrap_or_else(|e| panic!("{p:?}: {}", e.msg));
            }
        }
    }
}
