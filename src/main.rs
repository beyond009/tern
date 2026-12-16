use std::process::ExitCode;

use tern::abi::hex;

const USAGE: &str = "\
usage: tern <file.tern> [--runtime] [--asm] [--init-asm] [--abi]

  (default)    print deployment bytecode (init code + runtime) as hex
  --runtime    print runtime bytecode instead
  --asm        print runtime assembly
  --init-asm   print init (deployment) assembly
  --abi        print function selectors and signatures";

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let Some(path) = args.iter().find(|a| !a.starts_with("--")) else {
        eprintln!("{USAGE}");
        return ExitCode::FAILURE;
    };
    let flag = |f: &str| args.iter().any(|a| a == f);
    if let Some(bad) = args
        .iter()
        .find(|a| a.starts_with("--") && !["--runtime", "--asm", "--init-asm", "--abi"].contains(&a.as_str()))
    {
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
    let out = match tern::compile(&src) {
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
