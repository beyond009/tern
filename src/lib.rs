//! Tern: a small, readable compiler from a Rust-flavoured contract language to EVM bytecode.
//!
//! Pipeline: [`lexer`] -> [`parser`] -> [`check`] -> [`codegen`] -> [`asm`].
//!
//! With [`Pipeline::Ssa`], function bodies go through [`lower`] (AST to the SSA
//! [`ir`]) and [`schedule`] (SSA to EVM) instead of the direct code generator.
//! [`Pipeline::Optimized`] also runs [`opt`] on the IR.

pub mod abi;
pub mod asm;
pub mod ast;
pub mod cei;
pub mod check;
pub mod codegen;
pub mod effects;
pub mod error;
pub mod graph;
pub mod ir;
pub mod lexer;
pub mod lower;
pub mod opt;
pub mod parser;
pub mod schedule;
pub mod u256;
pub mod validate;
pub mod validate_evm;

pub use codegen::{Compiled, Pipeline};
pub use error::{Error, Result};

/// Compile a source file into deployable bytecode with the direct pipeline.
pub fn compile(src: &str) -> Result<Compiled> {
    compile_with(src, Pipeline::Direct)
}

pub fn compile_with(src: &str, pipeline: Pipeline) -> Result<Compiled> {
    let contract = parse_and_check(src)?;
    codegen::generate(&contract, pipeline)
}

/// The SSA form of every function, as `tern --ir` prints it.
pub fn ir(src: &str) -> Result<Vec<ir::Function>> {
    lower::lower_all(&parse_and_check(src)?)
}

/// The SSA form of every function after [`opt::optimize`], as `tern --ir --opt` prints it.
pub fn ir_optimized(src: &str) -> Result<Vec<ir::Function>> {
    let mut fns = ir(src)?;
    for f in &mut fns {
        opt::optimize(f)?;
    }
    Ok(fns)
}

/// An SVG diagram of what each entry point may read, write, emit and send, as
/// `tern --graph` prints it. See [`effects`] for what the lines guarantee.
pub fn graph(src: &str) -> Result<String> {
    Ok(graph::render(&effects::summarize(&parse_and_check(src)?)))
}

fn parse_and_check(src: &str) -> Result<ast::Contract> {
    let tokens = lexer::lex(src)?;
    let contract = parser::parse(tokens)?;
    check::check(&contract)?;
    effects::verify(&contract)?;
    cei::verify(&contract)?;
    Ok(contract)
}
