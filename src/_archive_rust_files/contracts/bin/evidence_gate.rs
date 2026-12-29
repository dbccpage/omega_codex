//! `evidence_gate`: bind or check an evidence manifest (EC-16b).
//! AuthorityEffect: None. A pass says the recorded evidence matches the tree's
//! bytes; it never says a statement is the right one.
//!
//! ```text
//! evidence_gate check --spec S --manifest M [--root R] [--require-complete]
//! evidence_gate bind  --spec S --manifest M [--root R] [--lake PATH]
//! ```
//!
//! Paths are relative to `--root` (default: the current directory). Exit 0 is
//! a pass, 1 a refusal (each line names MISSING, STALE, FAILED or MALFORMED,
//! the obligation and the field), 2 a usage error. OWED lines report evidence
//! a named ticket still owes; `--require-complete` refuses them too.

use engine_contracts::evidence_manifest::{bind, check, refuses, render, Kind, SystemToolchain};
use std::path::PathBuf;

fn usage() -> ! {
    eprintln!("usage: evidence_gate (check|bind) --spec S --manifest M [--root R] [--require-complete] [--lake PATH]");
    std::process::exit(2)
}

fn main() {
    let mut args = std::env::args().skip(1);
    let mode = args.next().unwrap_or_else(|| usage());
    let (mut spec, mut manifest, mut root, mut lake, mut complete) = (None, None, PathBuf::from("."), None, false);
    while let Some(a) = args.next() {
        match a.as_str() {
            "--spec" => spec = args.next(),
            "--manifest" => manifest = args.next(),
            "--root" => root = args.next().map(PathBuf::from).unwrap_or_else(|| usage()),
            "--lake" => lake = args.next().map(PathBuf::from),
            "--require-complete" => complete = true,
            _ => usage(),
        }
    }
    let (Some(spec), Some(manifest)) = (spec, manifest) else { usage() };
    let mut tools = SystemToolchain::default();
    if let Some(lake) = lake {
        tools.lake = lake;
    }
    let findings = match mode.as_str() {
        "check" => check(&root, &spec, &manifest, &tools),
        "bind" => match bind(&root, &spec, &tools) {
            Err(f) => vec![f],
            Ok((value, missing)) if missing.is_empty() => {
                let path = root.join(&manifest);
                if let Err(e) = std::fs::write(&path, render(&value)) {
                    eprintln!("evidence_gate: write {}: {e}", path.display());
                    std::process::exit(1);
                }
                println!("evidence_gate: wrote {manifest}");
                check(&root, &spec, &manifest, &tools)
            }
            Ok((_, missing)) => missing,
        },
        _ => usage(),
    };
    for f in &findings {
        println!("{}", f.line());
    }
    let owed = findings.iter().filter(|f| f.kind == Kind::Owed).count();
    if refuses(&findings, complete) {
        println!("evidence_gate: REFUSED ({} findings, {owed} owed)", findings.len());
        std::process::exit(1);
    }
    println!("evidence_gate: PASS ({owed} owed)");
}
