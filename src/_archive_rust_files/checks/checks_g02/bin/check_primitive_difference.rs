//! Build one scoped Lean module and census every theorem's axiom dependencies.
//!
//! Usage: check_primitive_difference [--module NAME] [--receipt PATH | --verify-receipt [PATH]]
//!
//! Prints the receipt as JSON on stdout. `--receipt PATH` also writes it there (an explicit
//! regeneration of a reviewed receipt). `--verify-receipt` compares it with the stored
//! receipt of the module (or with PATH) first. Exit codes: 0 success, 1 a failed build,
//! census or comparison, 2 a usage error.

use checks_g02::lean_checker::{check, modules, resolve_module, verify_receipt};
use codex_check_common::repo_root;
use std::path::PathBuf;

const USAGE: &str = "usage: check_primitive_difference [-h] [--receipt RECEIPT | --verify-receipt [VERIFY_RECEIPT]] [--module MODULE]";

fn usage_error(msg: &str) -> ! {
    eprintln!("{USAGE}\ncheck_primitive_difference: error: {msg}");
    std::process::exit(2);
}

fn fail(msg: &str) -> ! {
    eprintln!("RuntimeError: {msg}");
    std::process::exit(1);
}

fn main() {
    let mut receipt_out: Option<PathBuf> = None;
    // None: not requested; Some(None): the module's stored receipt; Some(Some(p)): that file.
    let mut verify: Option<Option<String>> = None;
    let mut module = "PrimitiveDifference".to_string();

    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut i = 0;
    while i < args.len() {
        let (flag, inline) = match args[i].split_once('=') {
            Some((f, v)) if f.starts_with("--") => (f.to_string(), Some(v.to_string())),
            _ => (args[i].clone(), None),
        };
        i += 1;
        let required = |i: &mut usize| -> String {
            if let Some(v) = inline.clone() {
                return v;
            }
            match args.get(*i) {
                Some(v) if !v.starts_with('-') => {
                    *i += 1;
                    v.clone()
                }
                _ => usage_error(&format!("argument {flag}: expected one argument")),
            }
        };
        match flag.as_str() {
            "-h" | "--help" => {
                println!("{USAGE}\n\nBuild each scoped Lean module and census every theorem's axiom dependencies.");
                return;
            }
            "--receipt" => {
                if verify.is_some() {
                    usage_error("argument --receipt: not allowed with argument --verify-receipt");
                }
                receipt_out = Some(PathBuf::from(required(&mut i)));
            }
            "--verify-receipt" => {
                if receipt_out.is_some() {
                    usage_error("argument --verify-receipt: not allowed with argument --receipt");
                }
                verify = Some(match inline {
                    Some(v) => Some(v),
                    None => match args.get(i) {
                        Some(v) if !v.starts_with('-') => {
                            i += 1;
                            Some(v.clone())
                        }
                        _ => None,
                    },
                });
            }
            "--module" => module = required(&mut i),
            other => usage_error(&format!("unrecognized arguments: {other}")),
        }
    }

    let table = modules().unwrap_or_else(|e| fail(&e));
    let Some(config) = resolve_module(&table, &module) else {
        usage_error(&format!("argument --module: invalid choice: '{module}'"));
    };
    let root = repo_root();
    let receipt = check(&root, config).unwrap_or_else(|e| fail(&e));
    if let Some(choice) = &verify {
        let path = match choice {
            Some(p) => PathBuf::from(p),
            None => root.join(&config.receipt),
        };
        let text = std::fs::read_to_string(&path).unwrap_or_else(|e| fail(&format!("{}: {e}", path.display())));
        let expected: serde_json::Value =
            serde_json::from_str(&text).unwrap_or_else(|e| fail(&format!("{}: {e}", path.display())));
        if let Err(e) = verify_receipt(&receipt.value(), &expected, config) {
            fail(&e);
        }
        eprintln!("Verified reviewed receipt: {}", path.display());
    }
    let output = receipt.text();
    if let Some(path) = &receipt_out {
        if let Err(e) = std::fs::write(path, output.as_bytes()) {
            fail(&format!("{}: {e}", path.display()));
        }
    }
    print!("{output}");
}
