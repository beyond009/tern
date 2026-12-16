//! Just enough 256-bit integer support for literals: parsing and minimal byte encoding.
//!
//! Values are stored as 32 big-endian bytes, exactly as the EVM sees a stack word.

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
}
