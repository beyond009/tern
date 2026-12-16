//! End-to-end tests for M2: mappings, events, constructor arguments, payable, ETH transfers.

mod common;

use common::*;
use revm::primitives::{Address, U256};

fn ether(n: u64) -> U256 {
    U256::from(n) * U256::from(10u64.pow(18))
}

fn deploy_token(chain: &mut Chain, supply: u64) -> Address {
    chain.deploy_with(&example("token"), ALICE, U256::ZERO, &[u(supply)]).expect("token deploys")
}

#[test]
fn erc20_transfers_and_allowances() {
    let mut chain = Chain::new();
    let t = deploy_token(&mut chain, 1000);
    let (a, b) = (addr_word(ALICE), addr_word(BOB));

    assert_eq!(chain.call(t, "totalSupply()", &[]).word(), u(1000));
    assert_eq!(chain.call(t, "balanceOf(address)", &[a]).word(), u(1000));

    assert_eq!(chain.call(t, "transfer(address,uint256)", &[b, u(300)]).word(), u(1));
    assert_eq!(chain.call(t, "balanceOf(address)", &[a]).word(), u(700));
    assert_eq!(chain.call(t, "balanceOf(address)", &[b]).word(), u(300));

    // Overspending is a checked-arithmetic panic; sending to the zero address is refused.
    assert!(chain.call(t, "transfer(address,uint256)", &[b, u(701)]).is_panic(0x11));
    assert!(chain.call(t, "transfer(address,uint256)", &[u(0), u(1)]).reverted());

    assert_eq!(chain.call(t, "approve(address,uint256)", &[b, u(200)]).word(), u(1));
    assert_eq!(chain.call(t, "allowance(address,address)", &[a, b]).word(), u(200));
    assert_eq!(chain.call(t, "allowance(address,address)", &[b, a]).word(), u(0));

    let from = "transferFrom(address,address,uint256)";
    assert_eq!(chain.call_from(BOB, t, from, &[a, b, u(150)]).word(), u(1));
    assert_eq!(chain.call(t, "allowance(address,address)", &[a, b]).word(), u(50));
    assert!(chain.call_from(BOB, t, from, &[a, b, u(51)]).is_panic(0x11));
    assert_eq!(chain.call(t, "balanceOf(address)", &[a]).word(), u(550));
    assert_eq!(chain.call(t, "balanceOf(address)", &[b]).word(), u(450));
    assert_eq!(chain.call(t, "totalSupply()", &[]).word(), u(1000));
}

#[test]
fn erc20_storage_layout_matches_solidity() {
    let mut chain = Chain::new();
    let t = deploy_token(&mut chain, 1000);
    let (a, b) = (addr_word(ALICE), addr_word(BOB));
    chain.call(t, "transfer(address,uint256)", &[b, u(1)]).ok();
    chain.call(t, "approve(address,uint256)", &[b, u(77)]).ok();

    // slot 0: total_supply; slot 1: balances; slot 2: allowances[owner][spender]
    assert_eq!(chain.storage(t, u(0)), u(1000));
    assert_eq!(chain.storage(t, mapping_slot(a, u(1))), u(999));
    assert_eq!(chain.storage(t, mapping_slot(b, u(1))), u(1));
    assert_eq!(chain.storage(t, mapping_slot(b, mapping_slot(a, u(2)))), u(77));
}

#[test]
fn erc20_events() {
    let mut chain = Chain::new();
    let t = deploy_token(&mut chain, 1000);
    let transfer = topic("Transfer(address,address,uint256)");

    // The constructor mints with a Transfer from the zero address.
    assert_eq!(chain.logs.len(), 1);
    let log = &chain.logs[0];
    assert_eq!(log.address, t);
    assert_eq!(log.topics(), &[transfer, word_topic(u(0)), word_topic(addr_word(ALICE))]);
    assert_eq!(log.data.data.to_vec(), u(1000).to_be_bytes::<32>().to_vec());

    chain.call(t, "approve(address,uint256)", &[addr_word(BOB), u(5)]).ok();
    let log = &chain.logs[0];
    assert_eq!(
        log.topics(),
        &[
            topic("Approval(address,address,uint256)"),
            word_topic(addr_word(ALICE)),
            word_topic(addr_word(BOB))
        ]
    );

    // A failed call emits nothing.
    chain.call(t, "transfer(address,uint256)", &[addr_word(BOB), u(5000)]);
    assert!(chain.logs.is_empty());
}

#[test]
fn event_data_and_topic_order() {
    let mut chain = Chain::new();
    let src = "contract C {
        event E(a: u256, indexed b: address, c: bool, indexed d: u256);
        event Empty();
        storage n: u256;
        fn next() -> u256 { n += 1; return n; }
        pub fn fire() {
            emit E(next(), caller(), true, next());
            emit Empty();
        }
    }";
    let c = chain.deploy(src);
    chain.call(c, "fire()", &[]).ok();
    assert_eq!(chain.logs.len(), 2);
    let log = &chain.logs[0];
    // Arguments are evaluated left to right: a = 1, d = 2.
    assert_eq!(
        log.topics(),
        &[topic("E(uint256,address,bool,uint256)"), word_topic(addr_word(ALICE)), word_topic(u(2))]
    );
    let mut data = u(1).to_be_bytes::<32>().to_vec();
    data.extend_from_slice(&u(1).to_be_bytes::<32>());
    assert_eq!(log.data.data.to_vec(), data);
    assert_eq!(chain.logs[1].topics(), &[topic("Empty()")]);
    assert!(chain.logs[1].data.data.is_empty());
}

#[test]
fn constructor_arguments() {
    let mut chain = Chain::new();
    let src = "contract C {
        storage owner: address;
        storage flag: bool;
        init(o: address, f: bool) { owner = o; flag = f; }
        pub view fn get() -> address { return owner; }
        pub view fn flag() -> bool { return flag; }
    }";
    let src = src.replace("pub view fn flag()", "pub view fn get_flag()");
    let c = chain.deploy_with(&src, ALICE, U256::ZERO, &[addr_word(BOB), u(1)]).unwrap();
    assert_eq!(chain.call(c, "get()", &[]).word(), addr_word(BOB));
    assert_eq!(chain.call(c, "get_flag()", &[]).word(), u(1));

    // Too few argument bytes and dirty values are rejected, like solc.
    assert!(chain.deploy_with(&src, ALICE, U256::ZERO, &[addr_word(BOB)]).is_err());
    assert!(chain.deploy_with(&src, ALICE, U256::ZERO, &[U256::MAX, u(1)]).is_err());
    assert!(chain.deploy_with(&src, ALICE, U256::ZERO, &[addr_word(BOB), u(2)]).is_err());
}

#[test]
fn payable_init() {
    let mut chain = Chain::new();
    let src = "contract C { payable init {} pub view fn held() -> u256 { return balance(this()); } }";
    let c = chain.try_deploy(src, ALICE, u(7)).unwrap();
    assert_eq!(chain.call(c, "held()", &[]).word(), u(7));
    assert_eq!(chain.balance(c), u(7));
    // Without `payable`, value is refused.
    assert!(chain.try_deploy("contract C { init {} }", ALICE, u(7)).is_err());
}

#[test]
fn bank_deposits_and_withdrawals() {
    let mut chain = Chain::new();
    let bank = chain.deploy(&example("bank"));
    let alice_start = chain.balance(ALICE);

    chain.call_value(ALICE, bank, "deposit()", ether(5)).ok();
    assert_eq!(chain.logs[0].topics()[0], topic("Deposit(address,uint256)"));
    chain.call_value(BOB, bank, "deposit()", ether(1)).ok();
    assert_eq!(chain.balance(bank), ether(6));
    assert_eq!(chain.call(bank, "reserves()", &[]).word(), ether(6));
    assert_eq!(chain.call(bank, "depositOf(address)", &[addr_word(ALICE)]).word(), ether(5));

    // Zero deposits and ETH sent to non-payable functions are refused.
    assert!(chain.call_value(ALICE, bank, "deposit()", U256::ZERO).reverted());
    let withdraw = tern::abi::selector("withdraw(uint256)").to_vec();
    assert!(chain.call_raw(ALICE, bank, withdraw, u(1)).reverted());

    chain.call(bank, "withdraw(uint256)", &[ether(2)]).ok();
    assert_eq!(chain.balance(ALICE), alice_start - ether(3)); // gas price is zero in tests
    assert_eq!(chain.balance(bank), ether(4));
    assert!(chain.call(bank, "withdraw(uint256)", &[ether(4)]).is_panic(0x11), "more than deposited");
    assert_eq!(chain.call(bank, "depositOf(address)", &[addr_word(BOB)]).word(), ether(1));
}

#[test]
fn send_value_reverts_when_recipient_refuses() {
    let mut chain = Chain::new();
    let src = "contract Payer {
        payable init {}
        pub fn pay(to: address, amount: u256) { send_value(to, amount); }
    }";
    let payer = chain.try_deploy(src, ALICE, u(100)).unwrap();
    // Tern contracts have no fallback, so a plain transfer to one reverts.
    let counter = chain.deploy(&example("counter"));
    assert!(chain.call(payer, "pay(address,uint256)", &[addr_word(counter), u(1)]).reverted());
    // Sending more than the balance fails too.
    assert!(chain.call(payer, "pay(address,uint256)", &[addr_word(BOB), u(101)]).reverted());
    let bob_before = chain.balance(BOB);
    chain.call(payer, "pay(address,uint256)", &[addr_word(BOB), u(60)]).ok();
    assert_eq!(chain.balance(BOB), bob_before + u(60));
    assert_eq!(chain.balance(payer), u(40));
}

#[test]
fn casts_and_nested_mapping_keys() {
    let mut chain = Chain::new();
    let src = "contract C {
        storage m: mapping(u256 => u256);
        pub fn addr(x: u256) -> address { return address(x); }
        pub fn id() -> u256 { return u256(caller()); }
        pub fn chain() -> u256 {
            m[1] = 10;
            m[10] = 100;
            m[m[m[1]]] += m[1];   // m[100] = 0 + 10, keys use the hashing scratch space too
            return m[100];
        }
    }";
    let src = src.replace("pub fn chain()", "pub fn nested()");
    let c = chain.deploy(&src);
    let low160 = (U256::from(1) << 160) - u(1);
    assert_eq!(chain.call(c, "addr(uint256)", &[U256::MAX]).word(), low160);
    assert_eq!(chain.call(c, "id()", &[]).word(), addr_word(ALICE));
    assert_eq!(chain.call(c, "nested()", &[]).word(), u(10));
}
