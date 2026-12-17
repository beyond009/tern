//! Any source text, through every pipeline and `--graph`: the compiler may reject it with an
//! `Err`, but it must never panic, overflow the stack or hang.

#![no_main]

use libfuzzer_sys::fuzz_target;
use tern::Pipeline;

fuzz_target!(|data: &[u8]| {
    let Ok(src) = std::str::from_utf8(data) else { return };
    for pipeline in [Pipeline::Direct, Pipeline::Ssa, Pipeline::Optimized] {
        let _ = tern::compile_with(src, pipeline);
    }
    let _ = tern::graph(src);
});
