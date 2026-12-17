//! The same end-to-end tests, with function bodies compiled through the optimized SSA IR.

pub const PIPELINE: tern::Pipeline = tern::Pipeline::Optimized;

mod common;
mod suite;
