//! `gleason-checks`: run the Gleason receipt checkers and print, check or write a receipt.
//!
//! AuthorityEffect: None.

use std::path::PathBuf;
use std::process::ExitCode;
use tfqm_gleason_checks::lean_audit;
use tfqm_gleason_checks::receipt::{find_repo_root, Receipt};

const USAGE: &str = "usage: gleason-checks <finite|shadow|development|spine|all> [--check | --write] [--receipt PATH] [--root PATH]
       gleason-checks lean-audit <inventory | emit TARGET | verify --lean-output PATH [--expectation PATH] | update --lean-output PATH [--expectation PATH]> [--root PATH]

  (no flag)  print the receipt the checks produce
  --check    run the checks and require the receipt file to match byte for byte
  --write    run the checks and write the receipt file
  --receipt  receipt file to check or write (one receipt only); default under dag/derivations/evidence/lean_receipts
  --root     repository root; default is the nearest ancestor of the working directory holding lean4/ and dag/

lean-audit: the fail-closed axiom and inventory audit of the Gleason Lean modules (see lean_audit.rs).
  It exits 0 when the command passes, 1 when the audit fails or an input cannot be read, and 2 on a usage error.
  --lean-output  the Lean output of the emitted audit file (verify and update only)
  --expectation  expectation file relative to the root (verify and update only); default dag/derivations/evidence/lean_receipts/gleason_lean_audit.json";

enum Mode {
    Print,
    Check,
    Write,
}

struct Args {
    receipts: Vec<Receipt>,
    mode: Mode,
    receipt_path: Option<PathBuf>,
    root: Option<PathBuf>,
}

fn parse(mut it: impl Iterator<Item = String>) -> Result<Args, String> {
    let which = it.next().ok_or("missing receipt name")?;
    let receipts = if which == "all" { Receipt::ALL.to_vec() } else { vec![Receipt::parse(&which).ok_or(format!("unknown receipt {which:?}"))?] };
    let mut args = Args { receipts, mode: Mode::Print, receipt_path: None, root: None };
    while let Some(flag) = it.next() {
        match flag.as_str() {
            "--check" => args.mode = Mode::Check,
            "--write" => args.mode = Mode::Write,
            "--receipt" => args.receipt_path = Some(it.next().ok_or("--receipt needs a path")?.into()),
            "--root" => args.root = Some(it.next().ok_or("--root needs a path")?.into()),
            other => return Err(format!("unknown flag {other:?}")),
        }
    }
    if args.receipt_path.is_some() && args.receipts.len() != 1 {
        return Err("--receipt names one file; pick one receipt".into());
    }
    Ok(args)
}

fn run(args: Args) -> Result<(), String> {
    let root = repo_root(args.root)?;
    for r in args.receipts {
        let path = args.receipt_path.clone().unwrap_or_else(|| r.default_path(&root));
        match args.mode {
            Mode::Print => print!("{}", r.render(&root).map_err(|e| e.to_string())?),
            Mode::Check => {
                r.check_against(&root, &path).map_err(|e| e.to_string())?;
                println!("{}: {} matches", r.name(), path.display());
            }
            Mode::Write => {
                let text = r.render(&root).map_err(|e| e.to_string())?;
                std::fs::write(&path, text).map_err(|e| format!("cannot write {}: {e}", path.display()))?;
                println!("{}: wrote {}", r.name(), path.display());
            }
        }
    }
    Ok(())
}

fn repo_root(root: Option<PathBuf>) -> Result<PathBuf, String> {
    match root {
        Some(r) => Ok(r),
        None => {
            let cwd = std::env::current_dir().map_err(|e| e.to_string())?;
            find_repo_root(&cwd).ok_or_else(|| "cannot find the repository root; pass --root".to_string())
        }
    }
}

/// `lean-audit <inventory | emit TARGET | verify ... | update ...>`: usage errors exit 2, a failed
/// audit or an unreadable input exits 1.
fn lean_audit(args: impl Iterator<Item = String>) -> ExitCode {
    let (command, root) = match lean_audit::parse_args(args) {
        Ok(p) => p,
        Err(e) => {
            eprintln!("{e}\n\n{USAGE}");
            return ExitCode::from(2);
        }
    };
    match repo_root(root).and_then(|r| lean_audit::run(&r, &command).map_err(|e| e.to_string())) {
        Ok((text, passed)) => {
            print!("{text}");
            if passed {
                ExitCode::SUCCESS
            } else {
                ExitCode::FAILURE
            }
        }
        Err(e) => {
            eprintln!("{e}");
            ExitCode::FAILURE
        }
    }
}

fn main() -> ExitCode {
    let mut argv = std::env::args().skip(1).peekable();
    if argv.peek().map(String::as_str) == Some("lean-audit") {
        argv.next();
        return lean_audit(argv);
    }
    let args = match parse(argv) {
        Ok(a) => a,
        Err(e) => {
            eprintln!("{e}\n\n{USAGE}");
            return ExitCode::from(2);
        }
    };
    match run(args) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{e}");
            ExitCode::FAILURE
        }
    }
}
