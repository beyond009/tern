//! Differential execution: the three pipelines must compile a contract to code
//! that behaves the same.
//!
//! The input is source text, optionally followed by a NUL byte and a call script.
//! If every pipeline compiles the source, each result is deployed to a fresh
//! revm chain and sent the same transactions. Deployment, every call's outcome
//! (return data, revert data, or halt), every call's logs, and the final state
//! of every account (balance, nonce, non-zero storage) must agree.
//!
//! Effect validation proves the optimized code does no *more* than its source;
//! this checks that it does the *same*. Direct is the reference: it has no IR
//! and no optimizer, so it shares none of their bugs.
//!
//! Gas is the one thing allowed to differ, so outcomes that depend on it
//! (running out of gas, overflowing the 1024-word stack, exceeding the code size
//! limit) end the comparison at that transaction instead of failing it.
//!
//! Run from `fuzz/`, with the `compile` corpus as extra seeds:
//!
//!     cargo +nightly fuzz run -s none diff corpus/diff seeds/diff corpus/compile
//!
//! `-s none` because nothing here is unsafe, and because AddressSanitizer from
//! some nightlies deadlocks at start-up on recent macOS.

#![no_main]

use std::collections::{BTreeMap, HashMap};

use libfuzzer_sys::fuzz_target;
use revm::context::{Context, TxEnv};
use revm::context_interface::result::ExecutionResult;
use revm::database::InMemoryDB;
use revm::primitives::{Address, Bytes, Log, TxKind, U256};
use revm::state::AccountInfo;
use revm::{ExecuteCommitEvm, MainBuilder, MainContext};
use tern::{Compiled, Pipeline};

const ALICE: Address = Address::with_last_byte(0xa1);
const BOB: Address = Address::with_last_byte(0xb0);
const GAS_LIMIT: u64 = 1_000_000;
const MAX_CALLS: usize = 32;
/// Words appended to the init code as constructor arguments. Init code checks
/// only that there are enough, so extra words are harmless.
const CTOR_WORDS: usize = 8;

const PIPELINES: [Pipeline; 3] = [Pipeline::Direct, Pipeline::Ssa, Pipeline::Optimized];

#[derive(Debug, Clone, PartialEq, Eq)]
enum Outcome {
    Success(Vec<u8>),
    Revert(Vec<u8>),
    Halt(String),
    /// Rejected before execution, e.g. a sender who cannot pay the value.
    Invalid(String),
}

impl Outcome {
    /// Whether this outcome may legitimately differ between pipelines, because
    /// it depends on gas use or stack depth.
    fn gas_dependent(&self) -> bool {
        match self {
            Outcome::Halt(r) => ["OutOfGas", "StackOverflow", "CreateContractSizeLimit", "MemoryLimit"]
                .iter()
                .any(|k| r.contains(k)),
            _ => false,
        }
    }
}

/// What one transaction did, as far as anyone outside the contract can tell.
#[derive(Debug, PartialEq, Eq)]
struct Step {
    outcome: Outcome,
    logs: Vec<Log>,
}

/// One transaction of the script, the same for every pipeline.
#[derive(Debug, Clone)]
struct Tx {
    from: Address,
    /// `None` deploys; `Some(i)` calls the `i`-th ABI entry.
    func: Option<usize>,
    args: Vec<U256>,
    value: U256,
}

struct Chain {
    db: InMemoryDB,
    nonces: HashMap<Address, u64>,
}

impl Chain {
    fn new() -> Self {
        let mut db = InMemoryDB::default();
        for who in [ALICE, BOB] {
            db.insert_account_info(who, AccountInfo { balance: U256::from(10u128.pow(20)), ..Default::default() });
        }
        Chain { db, nonces: HashMap::new() }
    }

    fn exec(&mut self, from: Address, kind: TxKind, data: Vec<u8>, value: U256) -> (Outcome, Vec<Log>, Option<Address>) {
        let nonce = self.nonces.entry(from).or_insert(0);
        // Gas price is zero, so balances do not depend on gas use.
        let tx = TxEnv::builder()
            .caller(from)
            .kind(kind)
            .data(Bytes::from(data))
            .value(value)
            .nonce(*nonce)
            .gas_limit(GAS_LIMIT)
            .build()
            .unwrap();
        let mut evm = Context::mainnet().with_db(&mut self.db).build_mainnet();
        match evm.transact_commit(tx) {
            Ok(r) => {
                *nonce += 1;
                outcome(r)
            }
            Err(e) => (Outcome::Invalid(format!("{e:?}")), vec![], None),
        }
    }

    /// Balance, nonce and non-zero storage of every account that is not empty.
    /// Code is left out: it is what differs between pipelines.
    fn state(&self) -> BTreeMap<Address, (U256, u64, BTreeMap<U256, U256>)> {
        self.db
            .cache
            .accounts
            .iter()
            .map(|(addr, acc)| {
                let storage: BTreeMap<U256, U256> = acc.storage.iter().filter(|(_, v)| !v.is_zero()).map(|(k, v)| (*k, *v)).collect();
                (*addr, (acc.info.balance, acc.info.nonce, storage))
            })
            .filter(|(_, (balance, nonce, storage))| !balance.is_zero() || *nonce != 0 || !storage.is_empty())
            .collect()
    }
}

fn outcome(r: ExecutionResult) -> (Outcome, Vec<Log>, Option<Address>) {
    let logs = r.logs().to_vec();
    let created = r.created_address().filter(|_| r.is_success());
    let o = match r {
        ExecutionResult::Success { output, .. } => Outcome::Success(output.into_data().to_vec()),
        ExecutionResult::Revert { output, .. } => Outcome::Revert(output.to_vec()),
        ExecutionResult::Halt { reason, .. } => Outcome::Halt(format!("{reason:?}")),
    };
    (o, logs, created)
}

/// Reads the script a byte at a time; past its end every byte is zero.
struct Script<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl Script<'_> {
    fn byte(&mut self) -> u8 {
        let b = self.bytes.get(self.pos).copied().unwrap_or(0);
        self.pos += 1;
        b
    }

    fn done(&self) -> bool {
        self.pos >= self.bytes.len()
    }

    /// An argument word. Small indices name values that tend to matter: zero,
    /// one, the senders, the contract itself, and the edges of `u256`.
    fn word(&mut self, contract: Address) -> U256 {
        let addr = |a: Address| U256::from_be_slice(a.as_slice());
        match self.byte() {
            0 => U256::ZERO,
            1 => U256::from(1),
            2 => U256::from(2),
            3 => addr(ALICE),
            4 => addr(BOB),
            5 => addr(contract),
            6 => U256::MAX,
            7 => U256::MAX - U256::from(1),
            8 => U256::from(1) << 255,
            9 => U256::from(1) << 128,
            10 => U256::from(1000),
            11 => U256::from(10u128.pow(18)),
            // Any 32 bytes.
            12 => U256::from_be_bytes::<32>(std::array::from_fn(|_| self.byte())),
            b => U256::from(b),
        }
    }

    fn value(&mut self) -> U256 {
        match self.byte() % 4 {
            0 => U256::ZERO,
            1 => U256::from(1),
            2 => U256::from(10u128.pow(18)),
            _ => U256::from(10u128.pow(19)),
        }
    }
}

fn arity(signature: &str) -> usize {
    let inner = &signature[signature.find('(').unwrap() + 1..signature.len() - 1];
    if inner.is_empty() { 0 } else { inner.split(',').count() }
}

/// The transactions to send: a deployment, then calls. Without a script, call
/// every function twice, once with each argument 1 and once with each `ALICE`.
fn script(bytes: &[u8], arities: &[usize], contract: Address) -> Vec<Tx> {
    let mut s = Script { bytes, pos: 0 };
    let mut txs = vec![];

    let deploy_value = if bytes.is_empty() { U256::ZERO } else { s.value() };
    let ctor = (0..CTOR_WORDS).map(|_| if bytes.is_empty() { U256::from(1) } else { s.word(contract) }).collect();
    txs.push(Tx { from: ALICE, func: None, args: ctor, value: deploy_value });

    if arities.is_empty() {
        return txs;
    }
    if bytes.is_empty() {
        for fill in [U256::from(1), U256::from_be_slice(ALICE.as_slice())] {
            for (i, &n) in arities.iter().enumerate() {
                txs.push(Tx { from: ALICE, func: Some(i), args: vec![fill; n], value: U256::ZERO });
            }
        }
        return txs;
    }
    while !s.done() && txs.len() <= MAX_CALLS {
        let op = s.byte();
        let func = op as usize % arities.len();
        let from = if op & 0x80 != 0 { BOB } else { ALICE };
        let value = if op & 0x40 != 0 { s.value() } else { U256::ZERO };
        let args = (0..arities[func]).map(|_| s.word(contract)).collect();
        txs.push(Tx { from, func: Some(func), args, value });
    }
    txs
}

/// Run the script against one pipeline's code. Stops after the first
/// transaction whose outcome depends on gas.
fn run(compiled: &Compiled, txs: &[Tx]) -> (Vec<Step>, Chain) {
    let mut chain = Chain::new();
    let mut steps = vec![];
    let mut contract = None;
    for tx in txs {
        let (o, logs, created) = match tx.func {
            None => {
                let mut data = compiled.initcode.clone();
                for a in &tx.args {
                    data.extend_from_slice(&a.to_be_bytes::<32>());
                }
                chain.exec(tx.from, TxKind::Create, data, tx.value)
            }
            Some(i) => {
                let mut data = compiled.abi[i].selector.to_vec();
                for a in &tx.args {
                    data.extend_from_slice(&a.to_be_bytes::<32>());
                }
                chain.exec(tx.from, TxKind::Call(contract.unwrap()), data, tx.value)
            }
        };
        let mut o = o;
        if tx.func.is_none() {
            contract = created;
            // A successful deployment returns the runtime code, which is meant to differ.
            if let Outcome::Success(code) = &mut o {
                code.clear();
            }
        }
        let stop = o.gas_dependent() || contract.is_none();
        steps.push(Step { outcome: o, logs });
        if stop {
            break;
        }
    }
    (steps, chain)
}

fuzz_target!(|data: &[u8]| {
    let (src, script_bytes) = match data.iter().position(|&b| b == 0) {
        Some(i) => (&data[..i], &data[i + 1..]),
        None => (data, &[][..]),
    };
    let Ok(src) = std::str::from_utf8(src) else { return };
    let Ok(compiled) = PIPELINES.iter().map(|&p| tern::compile_with(src, p)).collect::<Result<Vec<_>, _>>() else {
        return;
    };

    let sigs: Vec<_> = compiled[0].abi.iter().map(|e| e.signature.clone()).collect();
    for (c, p) in compiled.iter().zip(PIPELINES) {
        let other: Vec<_> = c.abi.iter().map(|e| e.signature.clone()).collect();
        assert_eq!(sigs, other, "{p:?}: ABI differs from Direct");
    }
    let arities: Vec<_> = sigs.iter().map(|s| arity(s)).collect();

    // Every chain deploys from ALICE's first nonce, so the address is the same.
    let contract = ALICE.create(0);
    let txs = script(script_bytes, &arities, contract);

    let (ref_steps, ref_chain) = run(&compiled[0], &txs);
    for (c, p) in compiled.iter().zip(PIPELINES).skip(1) {
        let (steps, chain) = run(c, &txs);
        // Compare up to the first transaction where either run hit a gas limit;
        // after that, state may legitimately differ.
        let n = steps.len().min(ref_steps.len());
        let cut = (0..n).find(|&i| steps[i].outcome.gas_dependent() || ref_steps[i].outcome.gas_dependent());
        for i in 0..cut.unwrap_or(n) {
            let what = match txs[i].func {
                None => "deploy".to_string(),
                Some(f) => format!("{} {:?} from {} value {}", sigs[f], txs[i].args, txs[i].from, txs[i].value),
            };
            assert_eq!(ref_steps[i], steps[i], "{p:?} differs from Direct at tx {i}: {what}");
        }
        if cut.is_none() {
            assert_eq!(steps.len(), ref_steps.len(), "{p:?}: runs stopped at different transactions");
            assert_eq!(ref_chain.state(), chain.state(), "{p:?}: final state differs from Direct");
        }
    }
});
