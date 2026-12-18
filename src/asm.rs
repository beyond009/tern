//! A tiny EVM assembler: instructions plus symbolic labels.
//!
//! Every label reference is encoded as `PUSH2`, so the size of each item is known
//! before any label is resolved and assembly needs just two passes: lay out
//! offsets, then emit bytes. Two-byte offsets cap code at 64 KiB, well above the
//! EIP-170 limit of 24 KiB.

use std::fmt::Write;

pub mod op {
    pub const STOP: u8 = 0x00;
    pub const ADD: u8 = 0x01;
    pub const MUL: u8 = 0x02;
    pub const SUB: u8 = 0x03;
    pub const DIV: u8 = 0x04;
    pub const MOD: u8 = 0x06;
    pub const LT: u8 = 0x10;
    pub const GT: u8 = 0x11;
    pub const EQ: u8 = 0x14;
    pub const ISZERO: u8 = 0x15;
    pub const AND: u8 = 0x16;
    pub const OR: u8 = 0x17;
    pub const XOR: u8 = 0x18;
    pub const NOT: u8 = 0x19;
    pub const SHL: u8 = 0x1b;
    pub const SHR: u8 = 0x1c;
    pub const KECCAK256: u8 = 0x20;
    pub const ADDRESS: u8 = 0x30;
    pub const BALANCE: u8 = 0x31;
    pub const CALLER: u8 = 0x33;
    pub const CALLVALUE: u8 = 0x34;
    pub const CALLDATALOAD: u8 = 0x35;
    pub const CALLDATASIZE: u8 = 0x36;
    pub const CODESIZE: u8 = 0x38;
    pub const CODECOPY: u8 = 0x39;
    pub const TIMESTAMP: u8 = 0x42;
    pub const NUMBER: u8 = 0x43;
    pub const POP: u8 = 0x50;
    pub const MLOAD: u8 = 0x51;
    pub const MSTORE: u8 = 0x52;
    pub const SLOAD: u8 = 0x54;
    pub const SSTORE: u8 = 0x55;
    pub const JUMP: u8 = 0x56;
    pub const JUMPI: u8 = 0x57;
    pub const GAS: u8 = 0x5a;
    pub const JUMPDEST: u8 = 0x5b;
    pub const PUSH0: u8 = 0x5f;
    pub const PUSH1: u8 = 0x60;
    pub const PUSH2: u8 = 0x61;
    pub const DUP1: u8 = 0x80;
    pub const SWAP1: u8 = 0x90;
    pub const LOG0: u8 = 0xa0;
    pub const CALL: u8 = 0xf1;
    pub const RETURN: u8 = 0xf3;
    pub const REVERT: u8 = 0xfd;

    /// (name, items popped, items pushed) for every opcode the compiler emits.
    pub fn info(op: u8) -> (&'static str, usize, usize) {
        try_info(op).unwrap_or_else(|| panic!("opcode {op:#04x} has no stack info"))
    }

    /// Like [`info`], or `None` for an opcode the compiler never emits (and for
    /// `PUSHn`, `DUPn`, `SWAPn` and `JUMPDEST`, which are items of their own).
    pub fn try_info(op: u8) -> Option<(&'static str, usize, usize)> {
        Some(match op {
            STOP => ("STOP", 0, 0),
            ADD => ("ADD", 2, 1),
            MUL => ("MUL", 2, 1),
            SUB => ("SUB", 2, 1),
            DIV => ("DIV", 2, 1),
            MOD => ("MOD", 2, 1),
            LT => ("LT", 2, 1),
            GT => ("GT", 2, 1),
            EQ => ("EQ", 2, 1),
            ISZERO => ("ISZERO", 1, 1),
            AND => ("AND", 2, 1),
            OR => ("OR", 2, 1),
            XOR => ("XOR", 2, 1),
            NOT => ("NOT", 1, 1),
            SHL => ("SHL", 2, 1),
            SHR => ("SHR", 2, 1),
            KECCAK256 => ("KECCAK256", 2, 1),
            ADDRESS => ("ADDRESS", 0, 1),
            BALANCE => ("BALANCE", 1, 1),
            CALLER => ("CALLER", 0, 1),
            CALLVALUE => ("CALLVALUE", 0, 1),
            CALLDATALOAD => ("CALLDATALOAD", 1, 1),
            CALLDATASIZE => ("CALLDATASIZE", 0, 1),
            CODESIZE => ("CODESIZE", 0, 1),
            CODECOPY => ("CODECOPY", 3, 0),
            TIMESTAMP => ("TIMESTAMP", 0, 1),
            NUMBER => ("NUMBER", 0, 1),
            POP => ("POP", 1, 0),
            MLOAD => ("MLOAD", 1, 1),
            MSTORE => ("MSTORE", 2, 0),
            SLOAD => ("SLOAD", 1, 1),
            SSTORE => ("SSTORE", 2, 0),
            JUMP => ("JUMP", 1, 0),
            JUMPI => ("JUMPI", 2, 0),
            GAS => ("GAS", 0, 1),
            0xa0 => ("LOG0", 2, 0),
            0xa1 => ("LOG1", 3, 0),
            0xa2 => ("LOG2", 4, 0),
            0xa3 => ("LOG3", 5, 0),
            0xa4 => ("LOG4", 6, 0),
            CALL => ("CALL", 7, 1),
            RETURN => ("RETURN", 2, 0),
            REVERT => ("REVERT", 2, 0),
            _ => return None,
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Label(pub u32);

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Item {
    /// A plain opcode.
    Op(u8),
    /// `DUPn` / `SWAPn` (n in 1..=16).
    Dup(u8),
    Swap(u8),
    /// Push a constant: minimal big-endian bytes, empty for `PUSH0`.
    Push(Vec<u8>),
    /// `PUSH2 <offset of label>`.
    PushLabel(Label),
    /// A `JUMPDEST` that a label points at.
    JumpDest(Label),
    /// A position marker that emits no code (e.g. the end of init code).
    Mark(Label),
}

#[derive(Debug, Clone, Default)]
pub struct Asm {
    pub items: Vec<Item>,
    pub label_names: Vec<String>,
}

impl Asm {
    pub fn new_label(&mut self, name: impl Into<String>) -> Label {
        self.label_names.push(name.into());
        Label(self.label_names.len() as u32 - 1)
    }

    fn size(item: &Item) -> usize {
        match item {
            Item::Op(_) | Item::Dup(_) | Item::Swap(_) | Item::JumpDest(_) => 1,
            Item::Push(bytes) => 1 + bytes.len(),
            Item::PushLabel(_) => 3,
            Item::Mark(_) => 0,
        }
    }

    fn offsets(&self) -> Vec<Option<usize>> {
        let mut offsets = vec![None; self.label_names.len()];
        let mut pc = 0;
        for item in &self.items {
            if let Item::JumpDest(l) | Item::Mark(l) = item {
                assert!(
                    offsets[l.0 as usize].is_none(),
                    "label {} placed twice",
                    self.label_names[l.0 as usize]
                );
                offsets[l.0 as usize] = Some(pc);
            }
            pc += Self::size(item);
        }
        offsets
    }

    pub fn assemble(&self) -> Vec<u8> {
        let offsets = self.offsets();
        let mut code = Vec::new();
        for item in &self.items {
            match item {
                Item::Op(op) => code.push(*op),
                Item::Dup(n) => code.push(op::DUP1 + n - 1),
                Item::Swap(n) => code.push(op::SWAP1 + n - 1),
                Item::Push(bytes) => {
                    assert!(bytes.len() <= 32);
                    code.push(op::PUSH0 + bytes.len() as u8);
                    code.extend_from_slice(bytes);
                }
                Item::PushLabel(l) => {
                    let target = offsets[l.0 as usize]
                        .unwrap_or_else(|| panic!("label {} never placed", self.label_names[l.0 as usize]));
                    let target = u16::try_from(target).expect("code larger than 64 KiB");
                    code.push(op::PUSH2);
                    code.extend_from_slice(&target.to_be_bytes());
                }
                Item::JumpDest(_) => code.push(op::JUMPDEST),
                Item::Mark(_) => {}
            }
        }
        code
    }

    /// Human-readable assembly with byte offsets, e.g. for `tern --asm`.
    pub fn listing(&self) -> String {
        let offsets = self.offsets();
        let name = |l: &Label| &self.label_names[l.0 as usize];
        let mut out = String::new();
        let mut pc = 0;
        for item in &self.items {
            match item {
                Item::JumpDest(l) => writeln!(out, "{pc:04x}  {}:", name(l)).unwrap(),
                Item::Mark(l) => writeln!(out, "{pc:04x}  {}: (marker)", name(l)).unwrap(),
                Item::Op(o) => writeln!(out, "{pc:04x}      {}", op::info(*o).0).unwrap(),
                Item::Dup(n) => writeln!(out, "{pc:04x}      DUP{n}").unwrap(),
                Item::Swap(n) => writeln!(out, "{pc:04x}      SWAP{n}").unwrap(),
                Item::Push(b) if b.is_empty() => writeln!(out, "{pc:04x}      PUSH0").unwrap(),
                Item::Push(b) => {
                    writeln!(out, "{pc:04x}      PUSH{} 0x{}", b.len(), crate::abi::hex(b)).unwrap()
                }
                Item::PushLabel(l) => {
                    let target = offsets[l.0 as usize].map_or("?".into(), |o| format!("{o:#06x}"));
                    writeln!(out, "{pc:04x}      PUSH2 {}  ; {target}", name(l)).unwrap()
                }
            }
            pc += Self::size(item);
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn resolves_forward_and_backward_labels() {
        let mut asm = Asm::default();
        let top = asm.new_label("top");
        let end = asm.new_label("end");
        asm.items = vec![
            Item::JumpDest(top),    // 0
            Item::PushLabel(end),   // 1..4
            Item::Op(op::JUMP),     // 4
            Item::PushLabel(top),   // 5..8
            Item::JumpDest(end),    // 8
            Item::Push(vec![]),     // 9
            Item::Push(vec![0xab]), // 10..12
        ];
        assert_eq!(asm.assemble(), vec![0x5b, 0x61, 0, 8, 0x56, 0x61, 0, 0, 0x5b, 0x5f, 0x60, 0xab]);
    }
}
