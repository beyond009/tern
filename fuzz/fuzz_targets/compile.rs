//! Any source text, through every pipeline and `--graph`: the compiler may reject it with an
//! `Err`, but it must never panic, overflow the stack, hang or fail translation validation.

#![no_main]

use libfuzzer_sys::fuzz_target;
use tern::Pipeline;

fuzz_target!(|data: &[u8]| {
    let Ok(src) = std::str::from_utf8(data) else { return };
    for pipeline in [Pipeline::Direct, Pipeline::Ssa, Pipeline::Optimized] {
        // Translation validation reports a miscompile, or its own false alarm, as an
        // internal error: either is a bug, so crash on it.
        if let Err(e) = tern::compile_with(src, pipeline) {
            assert!(!e.msg.starts_with("internal compiler error"), "{pipeline:?}: {}", e.msg);
        }
    }
    let _ = tern::graph(src);
});
