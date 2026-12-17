use std::process::ExitCode;

use tern::abi::hex;

const USAGE: &str = "\
usage: tern <file.tern> [--ssa | --opt] [--runtime] [--asm] [--init-asm] [--abi] [--ir] [--graph]

  (default)    print deployment bytecode (init code + runtime) as hex
  --ssa        compile function bodies through the SSA IR (milestone 3)
  --opt        like --ssa, and optimize the IR (SCCP, DCE, CFG clean-up)
  --runtime    print runtime bytecode instead
  --asm        print runtime assembly
  --init-asm   print init (deployment) assembly
  --abi        print function selectors and signatures
  --ir         print the SSA IR of every function (optimized with --opt)
  --graph      print an SVG of what each entry point may read, write, emit and send";

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let Some(path) = args.iter().find(|a| !a.starts_with("--")) else {
        eprintln!("{USAGE}");
        return ExitCode::FAILURE;
    };
    let flag = |f: &str| args.iter().any(|a| a == f);
    if let Some(bad) = args.iter().find(|a| {
        a.starts_with("--")
            && !["--ssa", "--opt", "--runtime", "--asm", "--init-asm", "--abi", "--ir", "--graph"]
                .contains(&a.as_str())
    }) {
        eprintln!("unknown flag `{bad}`\n\n{USAGE}");
        return ExitCode::FAILURE;
    }

    let src = match std::fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("error: cannot read `{path}`: {e}");
            return ExitCode::FAILURE;
        }
    };
    if flag("--graph") {
        match tern::graph(&src) {
            Ok(svg) => print!("{svg}"),
            Err(e) => {
                eprint!("{}", e.render(path, &src));
                return ExitCode::FAILURE;
            }
        }
        return ExitCode::SUCCESS;
    }
    if flag("--ir") {
        match if flag("--opt") { tern::ir_optimized(&src) } else { tern::ir(&src) } {
            Ok(fns) => fns.iter().for_each(|f| println!("{f}")),
            Err(e) => {
                eprint!("{}", e.render(path, &src));
                return ExitCode::FAILURE;
            }
        }
        return ExitCode::SUCCESS;
    }
    let pipeline = if flag("--opt") {
        tern::Pipeline::Optimized
    } else if flag("--ssa") {
        tern::Pipeline::Ssa
    } else {
        tern::Pipeline::Direct
    };
    let out = match tern::compile_with(&src, pipeline) {
        Ok(out) => out,
        Err(e) => {
            eprint!("{}", e.render(path, &src));
            return ExitCode::FAILURE;
        }
    };

    if flag("--abi") {
        for entry in &out.abi {
            let ret = entry.returns.map_or(String::new(), |t| format!(" -> {}", t.name()));
            println!("0x{}  {}{ret}", hex(&entry.selector), entry.signature);
        }
    } else if flag("--asm") {
        print!("{}", out.runtime_asm.listing());
    } else if flag("--init-asm") {
        print!("{}", out.init_asm.listing());
    } else if flag("--runtime") {
        println!("0x{}", hex(&out.runtime));
    } else {
        println!("0x{}", hex(&out.initcode));
    }
    ExitCode::SUCCESS
}
