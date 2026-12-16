//! Tern: a small, readable compiler from a Rust-flavoured contract language to EVM bytecode.
//!
//! Pipeline: [`lexer`] -> [`parser`] -> [`check`] -> [`codegen`] -> [`asm`].

pub mod abi;
pub mod asm;
pub mod ast;
pub mod check;
pub mod codegen;
pub mod error;
pub mod lexer;
pub mod parser;
pub mod u256;

pub use codegen::Compiled;
pub use error::{Error, Result};

/// Compile a source file into deployable bytecode.
pub fn compile(src: &str) -> Result<Compiled> {
    let tokens = lexer::lex(src)?;
    let contract = parser::parse(tokens)?;
    check::check(&contract)?;
    codegen::generate(&contract)
}
