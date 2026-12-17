//! A minimal in-memory chain on top of revm for end-to-end tests.

#![allow(dead_code)]

use std::collections::HashMap;

use revm::context::{Context, TxEnv};
use revm::context_interface::result::ExecutionResult;
use revm::database::InMemoryDB;
use revm::primitives::{Address, Bytes, Log, TxKind, U256};
use revm::state::AccountInfo;
use revm::{ExecuteCommitEvm, MainBuilder, MainContext};

pub const ALICE: Address = Address::with_last_byte(0xa1);
pub const BOB: Address = Address::with_last_byte(0xb0);

#[derive(Debug, PartialEq, Eq)]
pub enum Outcome {
    Success(Vec<u8>),
    Revert(Vec<u8>),
    Halt(String),
}

impl Outcome {
    /// The return data as a single 32-byte word.
    pub fn word(&self) -> U256 {
        match self {
            Outcome::Success(data) if data.len() == 32 => U256::from_be_slice(data),
            other => panic!("expected a 32-byte return value, got {other:?}"),
        }
    }

    pub fn ok(&self) {
        assert!(matches!(self, Outcome::Success(_)), "expected success, got {self:?}");
    }

    pub fn reverted(&self) -> bool {
        matches!(self, Outcome::Revert(_))
    }

    /// Whether this is a Solidity-style `Panic(code)` revert.
    pub fn is_panic(&self, code: u8) -> bool {
        let mut want = vec![0x4e, 0x48, 0x7b, 0x71];
        want.extend_from_slice(&[0; 31]);
        want.push(code);
        *self == Outcome::Revert(want)
    }
}

pub struct Chain {
    db: InMemoryDB,
    nonces: HashMap<Address, u64>,
    pub last_gas: u64,
    /// Logs emitted by the most recent transaction.
    pub logs: Vec<Log>,
}

impl Chain {
    pub fn new() -> Self {
        let mut db = InMemoryDB::default();
        for who in [ALICE, BOB] {
            let info = AccountInfo { balance: U256::from(10u128.pow(20)), ..Default::default() };
            db.insert_account_info(who, info);
        }
        Chain { db, nonces: HashMap::new(), last_gas: 0, logs: vec![] }
    }

    fn exec(&mut self, from: Address, kind: TxKind, data: Vec<u8>, value: U256) -> ExecutionResult {
        let nonce = self.nonces.entry(from).or_insert(0);
        let tx = TxEnv::builder()
            .caller(from)
            .kind(kind)
            .data(Bytes::from(data))
            .value(value)
            .nonce(*nonce)
            .gas_limit(10_000_000)
            .build()
            .unwrap();
        *nonce += 1;
        let mut evm = Context::mainnet().with_db(&mut self.db).build_mainnet();
        let result = evm.transact_commit(tx).expect("transaction is valid");
        self.last_gas = result.tx_gas_used();
        self.logs = result.logs().to_vec();
        result
    }

    /// Compile and deploy a contract, returning its address.
    pub fn deploy(&mut self, src: &str) -> Address {
        self.try_deploy(src, ALICE, U256::ZERO).expect("deployment succeeds")
    }

    pub fn try_deploy(&mut self, src: &str, from: Address, value: U256) -> Result<Address, ExecutionResult> {
        self.deploy_with(src, from, value, &[])
    }

    /// Deploy with ABI-encoded constructor arguments appended to the init code.
    pub fn deploy_with(
        &mut self,
        src: &str,
        from: Address,
        value: U256,
        args: &[U256],
    ) -> Result<Address, ExecutionResult> {
        let compiled = compile(src).unwrap_or_else(|e| panic!("{}", e.render("test.tern", src)));
        let mut data = compiled.initcode;
        for a in args {
            data.extend_from_slice(&a.to_be_bytes::<32>());
        }
        self.deploy_raw(from, data, value)
    }

    pub fn deploy_raw(
        &mut self,
        from: Address,
        data: Vec<u8>,
        value: U256,
    ) -> Result<Address, ExecutionResult> {
        let result = self.exec(from, TxKind::Create, data, value);
        match result.created_address() {
            Some(addr) if result.is_success() => Ok(addr),
            _ => Err(result),
        }
    }

    pub fn storage(&mut self, addr: Address, slot: U256) -> U256 {
        use revm::Database;
        self.db.storage(addr, slot).unwrap()
    }

    pub fn balance(&mut self, addr: Address) -> U256 {
        use revm::Database;
        self.db.basic(addr).unwrap().map(|a| a.balance).unwrap_or_default()
    }

    pub fn code(&mut self, addr: Address) -> Vec<u8> {
        use revm::Database;
        self.db
            .basic(addr)
            .unwrap()
            .and_then(|a| a.code)
            .map(|c| c.original_bytes().to_vec())
            .unwrap_or_default()
    }

    /// Call `sig` (e.g. `"add(uint256)"`) with already-encoded 32-byte argument words.
    pub fn call(&mut self, to: Address, sig: &str, args: &[U256]) -> Outcome {
        self.call_from(ALICE, to, sig, args)
    }

    pub fn call_from(&mut self, from: Address, to: Address, sig: &str, args: &[U256]) -> Outcome {
        let mut data = tern::abi::selector(sig).to_vec();
        for a in args {
            data.extend_from_slice(&a.to_be_bytes::<32>());
        }
        self.call_raw(from, to, data, U256::ZERO)
    }

    pub fn call_value(&mut self, from: Address, to: Address, sig: &str, value: U256) -> Outcome {
        self.call_raw(from, to, tern::abi::selector(sig).to_vec(), value)
    }

    pub fn call_raw(&mut self, from: Address, to: Address, data: Vec<u8>, value: U256) -> Outcome {
        match self.exec(from, TxKind::Call(to), data, value) {
            ExecutionResult::Success { output, .. } => Outcome::Success(output.into_data().to_vec()),
            ExecutionResult::Revert { output, .. } => Outcome::Revert(output.to_vec()),
            ExecutionResult::Halt { reason, .. } => Outcome::Halt(format!("{reason:?}")),
        }
    }
}

pub use crate::PIPELINE;

/// Compile with the pipeline of the test binary.
pub fn compile(src: &str) -> tern::Result<tern::Compiled> {
    tern::compile_with(src, PIPELINE)
}

pub fn u(v: u64) -> U256 {
    U256::from(v)
}

pub fn addr_word(a: Address) -> U256 {
    U256::from_be_slice(a.as_slice())
}

pub fn example(name: &str) -> String {
    std::fs::read_to_string(format!("{}/examples/{name}.tern", env!("CARGO_MANIFEST_DIR"))).unwrap()
}

/// Solidity's mapping slot: `keccak256(key . slot)`.
pub fn mapping_slot(key: U256, slot: U256) -> U256 {
    let mut buf = key.to_be_bytes::<32>().to_vec();
    buf.extend_from_slice(&slot.to_be_bytes::<32>());
    U256::from_be_bytes(tern::abi::keccak256(&buf))
}

pub fn topic(sig: &str) -> revm::primitives::B256 {
    tern::abi::keccak256(sig.as_bytes()).into()
}

pub fn word_topic(v: U256) -> revm::primitives::B256 {
    v.to_be_bytes::<32>().into()
}
