//! The same end-to-end tests, with function bodies compiled through the SSA IR.

pub const PIPELINE: tern::Pipeline = tern::Pipeline::Ssa;

mod common;
mod suite;
