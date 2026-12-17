//! End-to-end tests: compile Tern, deploy with revm, call through the ABI.

use crate::common::*;
use revm::primitives::U256;

#[test]
fn counter() {
    let mut chain = Chain::new();
    let c = chain.deploy(&example("counter"));
    assert_eq!(chain.call(c, "get()", &[]).word(), u(0));
    chain.call(c, "inc()", &[]).ok();
    chain.call(c, "inc()", &[]).ok();
    assert_eq!(chain.call(c, "get()", &[]).word(), u(2));
    assert_eq!(chain.call(c, "add(uint256)", &[u(40)]).word(), u(42));
    assert_eq!(chain.call(c, "get()", &[]).word(), u(42));
}

#[test]
fn runtime_code_is_what_init_returns() {
    let mut chain = Chain::new();
    let src = example("counter");
    let c = chain.deploy(&src);
    assert_eq!(chain.code(c), compile(&src).unwrap().runtime);
}

#[test]
fn recursion_loops_and_control_flow() {
    let mut chain = Chain::new();
    let m = chain.deploy(&example("math"));
    let fibs = [0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55];
    for (n, want) in fibs.iter().enumerate() {
        assert_eq!(chain.call(m, "fib(uint256)", &[u(n as u64)]).word(), u(*want), "fib({n})");
    }
    assert_eq!(chain.call(m, "sum_to(uint256)", &[u(100)]).word(), u(5050));
    assert_eq!(chain.call(m, "sum_to(uint256)", &[u(0)]).word(), u(0));
    // odd numbers below 10: 1+3+5+7+9 = 25
    assert_eq!(chain.call(m, "odd_sum(uint256,uint256)", &[u(10), u(1000)]).word(), u(25));
    // stops once the total passes 5: 1+3+5 = 9
    assert_eq!(chain.call(m, "odd_sum(uint256,uint256)", &[u(10), u(5)]).word(), u(9));
    assert_eq!(chain.call(m, "pow(uint256,uint256)", &[u(3), u(13)]).word(), u(1_594_323));
    assert_eq!(chain.call(m, "pow(uint256,uint256)", &[u(2), u(255)]).word(), U256::from(1) << 255);
    assert_eq!(chain.call(m, "pow(uint256,uint256)", &[u(7), u(0)]).word(), u(1));
}

#[test]
fn checked_arithmetic_panics_like_solidity() {
    let mut chain = Chain::new();
    let m = chain.deploy(&example("math"));
    assert!(chain.call(m, "pow(uint256,uint256)", &[u(2), u(256)]).is_panic(0x11));
    assert!(chain.call(m, "sub(uint256,uint256)", &[u(1), u(2)]).is_panic(0x11));
    assert_eq!(chain.call(m, "sub(uint256,uint256)", &[u(2), u(2)]).word(), u(0));
    assert!(chain.call(m, "div(uint256,uint256)", &[u(1), u(0)]).is_panic(0x12));
    assert_eq!(chain.call(m, "div(uint256,uint256)", &[u(7), u(2)]).word(), u(3));

    let src = "contract C {
        pub fn add(a: u256, b: u256) -> u256 { return a + b; }
        pub fn mul(a: u256, b: u256) -> u256 { return a * b; }
        pub fn rem(a: u256, b: u256) -> u256 { return a % b; }
    }";
    let c = chain.deploy(src);
    assert_eq!(chain.call(c, "add(uint256,uint256)", &[U256::MAX - u(1), u(1)]).word(), U256::MAX);
    assert!(chain.call(c, "add(uint256,uint256)", &[U256::MAX, u(1)]).is_panic(0x11));
    assert_eq!(chain.call(c, "mul(uint256,uint256)", &[u(0), U256::MAX]).word(), u(0));
    assert_eq!(chain.call(c, "mul(uint256,uint256)", &[U256::MAX, u(1)]).word(), U256::MAX);
    assert!(
        chain.call(c, "mul(uint256,uint256)", &[U256::from(1) << 128, U256::from(1) << 128]).is_panic(0x11)
    );
    assert_eq!(chain.call(c, "rem(uint256,uint256)", &[u(17), u(5)]).word(), u(2));
    assert!(chain.call(c, "rem(uint256,uint256)", &[u(17), u(0)]).is_panic(0x12));
}

#[test]
fn operators() {
    let mut chain = Chain::new();
    let src = "contract C {
        pub fn cmp(a: u256, b: u256) -> u256 {
            let r = 0;
            if a < b { r += 1; }
            if a > b { r += 2; }
            if a <= b { r += 4; }
            if a >= b { r += 8; }
            if a == b { r += 16; }
            if a != b { r += 32; }
            return r;
        }
        pub fn bits(a: u256, b: u256) -> u256 {
            return ((a & b) << 16) | ((a | b) << 8) | (a ^ b);
        }
        pub fn not(a: u256) -> u256 { return ~a; }
        pub fn shr(a: u256, b: u256) -> u256 { return a >> b; }
    }";
    let c = chain.deploy(src);
    let cmp = |chain: &mut Chain, a, b| chain.call(c, "cmp(uint256,uint256)", &[u(a), u(b)]).word();
    assert_eq!(cmp(&mut chain, 1, 2), u(1 + 4 + 32));
    assert_eq!(cmp(&mut chain, 2, 1), u(2 + 8 + 32));
    assert_eq!(cmp(&mut chain, 3, 3), u(4 + 8 + 16));
    assert_eq!(
        chain.call(c, "bits(uint256,uint256)", &[u(0b1100), u(0b1010)]).word(),
        u(0b1000_0000_1110_0000_0110)
    );
    assert_eq!(chain.call(c, "not(uint256)", &[u(0)]).word(), U256::MAX);
    assert_eq!(chain.call(c, "shr(uint256,uint256)", &[u(256), u(4)]).word(), u(16));
}

#[test]
fn short_circuit_skips_side_effects() {
    let mut chain = Chain::new();
    let src = "contract C {
        storage hits: u256;
        fn touch() -> bool { hits += 1; return true; }
        pub fn and(x: bool) -> bool { return x && touch(); }
        pub fn or(x: bool) -> bool { return x || touch(); }
        pub fn hits() -> u256 { return hits; }
    }";
    // `hits` is both storage and a function: that is a compile error, so rename.
    let src = src.replace("pub fn hits()", "pub fn get_hits()");
    let c = chain.deploy(&src);
    assert_eq!(chain.call(c, "and(bool)", &[u(0)]).word(), u(0));
    assert_eq!(chain.call(c, "or(bool)", &[u(1)]).word(), u(1));
    assert_eq!(chain.call(c, "get_hits()", &[]).word(), u(0));
    assert_eq!(chain.call(c, "and(bool)", &[u(1)]).word(), u(1));
    assert_eq!(chain.call(c, "or(bool)", &[u(0)]).word(), u(1));
    assert_eq!(chain.call(c, "get_hits()", &[]).word(), u(2));
}

#[test]
fn init_and_access_control() {
    let mut chain = Chain::new();
    let v = chain.deploy(&example("vault"));
    assert_eq!(chain.call(v, "get_owner()", &[]).word(), addr_word(ALICE));

    // Only the owner may lock or hand over ownership.
    assert!(chain.call_from(BOB, v, "set_locked(bool)", &[u(1)]).reverted());
    assert_eq!(chain.call(v, "record(uint256)", &[u(600)]).word(), u(600));
    assert!(chain.call(v, "record(uint256)", &[u(401)]).reverted(), "over the limit");
    assert!(chain.call(v, "record(uint256)", &[u(0)]).reverted(), "zero amount");
    chain.call(v, "set_locked(bool)", &[u(1)]).ok();
    assert!(chain.call(v, "record(uint256)", &[u(1)]).reverted(), "locked");

    chain.call(v, "set_owner(address)", &[addr_word(BOB)]).ok();
    assert!(chain.call(v, "set_locked(bool)", &[u(0)]).reverted(), "alice is no longer owner");
    chain.call_from(BOB, v, "set_locked(bool)", &[u(0)]).ok();
    assert_eq!(chain.call(v, "record(uint256)", &[u(400)]).word(), u(1000));
    assert_eq!(chain.call(v, "get_total()", &[]).word(), u(1000));
}

#[test]
fn abi_edge_cases() {
    let mut chain = Chain::new();
    let v = chain.deploy(&example("vault"));
    let c = chain.deploy(&example("counter"));
    let sel = |sig: &str| tern::abi::selector(sig).to_vec();

    // Unknown selector, short calldata and empty calldata revert.
    assert!(chain.call_raw(ALICE, c, sel("nope()"), U256::ZERO).reverted());
    assert!(chain.call_raw(ALICE, c, vec![0x6d, 0x4c], U256::ZERO).reverted());
    assert!(chain.call_raw(ALICE, c, vec![], U256::ZERO).reverted());
    // Missing argument bytes revert.
    let mut short = sel("add(uint256)");
    short.extend_from_slice(&[0; 31]);
    assert!(chain.call_raw(ALICE, c, short, U256::ZERO).reverted());
    // Functions are non-payable.
    assert!(chain.call_raw(ALICE, c, sel("inc()"), u(1)).reverted());
    // Dirty bool and address arguments are rejected.
    assert!(chain.call(v, "set_locked(bool)", &[u(2)]).reverted());
    assert!(chain.call(v, "set_owner(address)", &[U256::from(1) << 160]).reverted());
    // Extra trailing calldata is fine, as in Solidity.
    let mut long = sel("get()");
    long.extend_from_slice(&[0xff; 7]);
    assert_eq!(chain.call_raw(ALICE, c, long, U256::ZERO), Outcome::Success(vec![0; 32]));
    // The constructor is non-payable too.
    assert!(chain.try_deploy(&example("counter"), ALICE, u(1)).is_err());
}

#[test]
fn shadowing_and_scopes() {
    let mut chain = Chain::new();
    let src = "contract C {
        pub fn f(x: u256) -> u256 {
            let y = x + 1;
            if true {
                let y = y * 10;     // shadows the outer y in this block
                x = y;
            }
            let i = 0;
            while i < 3 {
                let tmp = i;        // popped every iteration
                x += tmp;
                i += 1;
            }
            return x + y;           // outer y again
        }
    }";
    let c = chain.deploy(src);
    // y = 6; x = 60; x += 0+1+2 -> 63; 63 + 6
    assert_eq!(chain.call(c, "f(uint256)", &[u(5)]).word(), u(69));
}

#[test]
fn stack_too_deep() {
    let params = |n: usize| (0..n).map(|i| format!("a{i}: u256")).collect::<Vec<_>>().join(", ");
    // 17 parameters, all used: a0 is 18 slots down (return label + 17 params).
    let sum: Vec<String> = (0..17).map(|i| format!("a{i}")).collect();
    let src = format!("contract C {{ pub fn f({}) -> u256 {{ return {}; }} }}", params(17), sum.join(" + "));
    let Err(err) = compile(&src) else { panic!("expected stack too deep") };
    assert!(err.msg.starts_with("stack too deep"), "{}", err.msg);
    let blamed = &src[err.span.start..err.span.end];
    match PIPELINE {
        // The direct generator blames the variable, the SSA one the instruction that needs it.
        tern::Pipeline::Direct => assert_eq!(blamed, "a0"),
        tern::Pipeline::Ssa | tern::Pipeline::Optimized => assert_eq!(blamed, "a0 + a1"),
    }

    // 15 parameters is fine: a0 is 16 slots down (return label + 15 params).
    let src = format!("contract C {{ pub fn f({}) -> u256 {{ return a0 + a14; }} }}", params(15));
    let mut chain = Chain::new();
    let c = chain.deploy(&src);
    let args: Vec<U256> = (1..=15).map(u).collect();
    let sig = format!("f({})", vec!["uint256"; 15].join(","));
    assert_eq!(chain.call(c, &sig, &args).word(), u(16));
}

/// The SSA backend pops what is dead first, so 17 parameters work if the deep ones are unused.
#[test]
fn unused_parameters_do_not_count() {
    let params: Vec<String> = (0..17).map(|i| format!("a{i}: u256")).collect();
    let src = format!("contract C {{ pub fn f({}) -> u256 {{ return a0; }} }}", params.join(", "));
    match PIPELINE {
        tern::Pipeline::Direct => assert!(compile(&src).is_err()),
        tern::Pipeline::Ssa | tern::Pipeline::Optimized => {
            let mut chain = Chain::new();
            let c = chain.deploy(&src);
            let args: Vec<U256> = (1..=17).map(u).collect();
            let sig = format!("f({})", vec!["uint256"; 17].join(","));
            assert_eq!(chain.call(c, &sig, &args).word(), u(1));
        }
    }
}

#[test]
fn deep_recursion_runs_out_of_stack() {
    let mut chain = Chain::new();
    let src = "contract C {
        pub fn depth(n: u256) -> u256 {
            if n == 0 { return 0; }
            return depth(n - 1) + 1;
        }
    }";
    let c = chain.deploy(src);
    assert_eq!(chain.call(c, "depth(uint256)", &[u(100)]).word(), u(100));
    // Each frame uses a few stack slots; the EVM stack holds 1024.
    assert!(matches!(chain.call(c, "depth(uint256)", &[u(1000)]), Outcome::Halt(_)));
}

/// Checks on constant operands are decided at compile time by the optimizer, and
/// must still panic when the constants overflow.
#[test]
fn constant_operands_keep_their_checks() {
    let mut chain = Chain::new();
    let src = "contract C {
        pub fn ovf() -> u256 { let a = 1 << 255; return a * 2; }
        pub fn under() -> u256 { let a = 1; return a - 2; }
        pub fn div0() -> u256 { let z = 0; return 7 / z; }
        pub fn fine() -> u256 { let a = 6; return a / 2 + a % 4; }
        pub fn spin(n: u256) -> u256 {
            let i = 0;
            let x = 1;
            while true {
                if x != 1 { x = 2; }
                i += x;
                if i >= n { break; }
            }
            return i * x;
        }
    }";
    let c = chain.deploy(src);
    assert!(chain.call(c, "ovf()", &[]).is_panic(0x11));
    assert!(chain.call(c, "under()", &[]).is_panic(0x11));
    assert!(chain.call(c, "div0()", &[]).is_panic(0x12));
    assert_eq!(chain.call(c, "fine()", &[]).word(), u(5));
    assert_eq!(chain.call(c, "spin(uint256)", &[u(10)]).word(), u(10));
}
