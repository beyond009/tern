//! Just enough 256-bit integer support: parsing and encoding literals, and the
//! wrapping arithmetic of EVM words for constant folding.
//!
//! Values are stored as 32 big-endian bytes, exactly as the EVM sees a stack word.
//! Arithmetic converts to four 64-bit limbs, least significant first.

pub type U256 = [u8; 32];

/// `*n = *n * mul + add`. Returns `false` on overflow.
fn mul_add(n: &mut U256, mul: u32, add: u32) -> bool {
    let mut carry = add as u64;
    for byte in n.iter_mut().rev() {
        let v = (*byte as u64) * (mul as u64) + carry;
        *byte = v as u8;
        carry = v >> 8;
    }
    carry == 0
}

/// Parse a decimal (`1_000`) or hex (`0xff`) literal. `None` if it is malformed or exceeds 2^256-1.
pub fn parse(text: &str) -> Option<U256> {
    let mut n = [0u8; 32];
    let (digits, radix) = match text.strip_prefix("0x").or_else(|| text.strip_prefix("0X")) {
        Some(hex) => (hex, 16),
        None => (text, 10),
    };
    let mut any = false;
    for c in digits.chars() {
        if c == '_' {
            continue;
        }
        let d = c.to_digit(radix)?;
        if !mul_add(&mut n, radix, d) {
            return None;
        }
        any = true;
    }
    any.then_some(n)
}

pub fn from_u64(v: u64) -> U256 {
    let mut n = [0u8; 32];
    n[24..].copy_from_slice(&v.to_be_bytes());
    n
}

/// The bytes a PUSH needs: big-endian with leading zeros stripped (empty for zero, i.e. PUSH0).
pub fn minimal_bytes(n: &U256) -> &[u8] {
    let first = n.iter().position(|&b| b != 0).unwrap_or(32);
    &n[first..]
}

type Limbs = [u64; 4];

fn limbs(n: &U256) -> Limbs {
    let mut l = [0u64; 4];
    for (i, limb) in l.iter_mut().enumerate() {
        let start = 32 - 8 * (i + 1);
        *limb = u64::from_be_bytes(n[start..start + 8].try_into().unwrap());
    }
    l
}

fn bytes(l: Limbs) -> U256 {
    let mut n = [0u8; 32];
    for (i, limb) in l.iter().enumerate() {
        let start = 32 - 8 * (i + 1);
        n[start..start + 8].copy_from_slice(&limb.to_be_bytes());
    }
    n
}

pub fn is_zero(n: &U256) -> bool {
    n.iter().all(|&b| b == 0)
}

pub fn from_bool(b: bool) -> U256 {
    from_u64(b as u64)
}

/// `a + b` modulo 2^256.
pub fn add(a: &U256, b: &U256) -> U256 {
    let (a, b) = (limbs(a), limbs(b));
    let mut out = [0u64; 4];
    let mut carry = false;
    for i in 0..4 {
        let (s, c1) = a[i].overflowing_add(b[i]);
        let (s, c2) = s.overflowing_add(carry as u64);
        out[i] = s;
        carry = c1 || c2;
    }
    bytes(out)
}

/// `a - b` modulo 2^256.
pub fn sub(a: &U256, b: &U256) -> U256 {
    let (a, b) = (limbs(a), limbs(b));
    let mut out = [0u64; 4];
    let mut borrow = false;
    for i in 0..4 {
        let (d, b1) = a[i].overflowing_sub(b[i]);
        let (d, b2) = d.overflowing_sub(borrow as u64);
        out[i] = d;
        borrow = b1 || b2;
    }
    bytes(out)
}

/// `a * b` modulo 2^256.
pub fn mul(a: &U256, b: &U256) -> U256 {
    let (a, b) = (limbs(a), limbs(b));
    let mut out = [0u64; 4];
    for i in 0..4 {
        let mut carry = 0u128;
        for j in 0..4 - i {
            let t = out[i + j] as u128 + a[i] as u128 * b[j] as u128 + carry;
            out[i + j] = t as u64;
            carry = t >> 64;
        }
    }
    bytes(out)
}

/// `(a / b, a % b)`, both 0 when `b` is 0, as in the EVM.
pub fn divmod(a: &U256, b: &U256) -> (U256, U256) {
    if is_zero(b) {
        return ([0; 32], [0; 32]);
    }
    // Schoolbook binary long division: one bit of the quotient per step.
    let mut q = [0u8; 32];
    let mut r = [0u8; 32];
    for bit in (0..256).rev() {
        r = shl(1, &r);
        if a[31 - bit / 8] >> (bit % 8) & 1 == 1 {
            r[31] |= 1;
        }
        if !lt(&r, b) {
            r = sub(&r, b);
            q[31 - bit / 8] |= 1 << (bit % 8);
        }
    }
    (q, r)
}

pub fn lt(a: &U256, b: &U256) -> bool {
    a < b // big-endian bytes compare like the numbers they encode
}

pub fn and(a: &U256, b: &U256) -> U256 {
    std::array::from_fn(|i| a[i] & b[i])
}

pub fn or(a: &U256, b: &U256) -> U256 {
    std::array::from_fn(|i| a[i] | b[i])
}

pub fn xor(a: &U256, b: &U256) -> U256 {
    std::array::from_fn(|i| a[i] ^ b[i])
}

pub fn not(a: &U256) -> U256 {
    std::array::from_fn(|i| !a[i])
}

/// `v << shift`, 0 once `shift` reaches 256.
pub fn shl(shift: u32, v: &U256) -> U256 {
    if shift >= 256 {
        return [0; 32];
    }
    let (bytes_, bits) = ((shift / 8) as usize, shift % 8);
    std::array::from_fn(|i| {
        let hi = v.get(i + bytes_).copied().unwrap_or(0);
        let lo = v.get(i + bytes_ + 1).copied().unwrap_or(0);
        if bits == 0 { hi } else { hi << bits | lo >> (8 - bits) }
    })
}

/// `v >> shift`, 0 once `shift` reaches 256.
pub fn shr(shift: u32, v: &U256) -> U256 {
    if shift >= 256 {
        return [0; 32];
    }
    let (bytes_, bits) = ((shift / 8) as usize, shift % 8);
    std::array::from_fn(|i| {
        let at = |j: usize| if j < 32 { v[j] } else { 0 };
        let hi = i.checked_sub(bytes_).map_or(0, at);
        let lo = i.checked_sub(bytes_ + 1).map_or(0, at);
        if bits == 0 { hi } else { hi >> bits | lo << (8 - bits) }
    })
}

/// A shift amount as the EVM reads it: anything at or above 256 shifts everything out.
pub fn shift_amount(n: &U256) -> u32 {
    if n[..30].iter().any(|&b| b != 0) { 256 } else { (u16::from_be_bytes([n[30], n[31]]) as u32).min(256) }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_decimal_and_hex() {
        assert_eq!(parse("255"), Some(from_u64(255)));
        assert_eq!(parse("0xff"), Some(from_u64(255)));
        assert_eq!(parse("1_000_000"), Some(from_u64(1_000_000)));
        assert_eq!(parse("0x"), None);
        assert_eq!(parse("12a"), None);
    }

    #[test]
    fn max_and_overflow() {
        let max = "115792089237316195423570985008687907853269984665640564039457584007913129639935";
        assert_eq!(parse(max), Some([0xff; 32]));
        let over = "115792089237316195423570985008687907853269984665640564039457584007913129639936";
        assert_eq!(parse(over), None);
        assert_eq!(parse(&format!("0x1{}", "0".repeat(64))), None);
    }

    #[test]
    fn minimal_encoding() {
        assert_eq!(minimal_bytes(&from_u64(0)), &[] as &[u8]);
        assert_eq!(minimal_bytes(&from_u64(0x1234)), &[0x12, 0x34]);
    }

    #[test]
    fn arithmetic_wraps_like_the_evm() {
        let max = [0xff; 32];
        let n = from_u64;
        assert_eq!(add(&max, &n(1)), n(0));
        assert_eq!(sub(&n(0), &n(1)), max);
        assert_eq!(mul(&n(1 << 32), &n(1 << 32)), shl(64, &n(1)));
        assert_eq!(mul(&shl(128, &n(1)), &shl(128, &n(1))), n(0));
        assert_eq!(mul(&max, &max), n(1));
        assert_eq!(divmod(&n(7), &n(2)), (n(3), n(1)));
        assert_eq!(divmod(&n(7), &n(0)), (n(0), n(0)));
        assert_eq!(divmod(&max, &shl(128, &n(1))), (shr(128, &max), shr(128, &max)));
        assert_eq!(shl(4, &n(0x0f)), n(0xf0));
        assert_eq!(shl(255, &n(1))[0], 0x80);
        assert_eq!(shr(255, &shl(255, &n(1))), n(1));
        assert_eq!(shr(12, &n(0xabcd)), n(0xa));
        assert_eq!(shl(256, &n(1)), n(0));
        assert_eq!(shift_amount(&shl(100, &n(1))), 256);
        assert!(lt(&n(1), &shl(200, &n(1))));
    }
}
