//! Rebuild part of dag/derivation_dag.json from the tables in dag/build_dag_inputs.json
//! (see `checks_g03::build_dag`), write it in place and print a summary.
//!
//! Usage: build_dag [--dag PATH] [--check]
//!   --dag PATH   the DAG file to read and rewrite (default dag/derivation_dag.json)
//!   --check      write nothing; exit 1 if a run would change the file, listing what changes
//!
//! Without flags this behaves as the Python builder did. A rebuilt node is written from the
//! tables, so hand edits made to it in the DAG are lost (`artifacts.rust_modules` is kept);
//! the nodes whose content changes are listed on stderr.

use checks_g03::build_dag::{dag_text, rebuild, rebuild_report, summary, DAG_REL, INPUTS_REL};
use checks_g03::pyjson::J;
use checks_g03::source::Source;
use std::path::PathBuf;
use std::process::ExitCode;

fn run(dag: Option<PathBuf>, check_only: bool) -> Result<ExitCode, String> {
    let src = Source::repo();
    let dag_path = match dag {
        Some(p) if p.is_absolute() => p,
        Some(p) => src.root().join(p),
        None => src.path(DAG_REL),
    };
    let old_text = std::fs::read_to_string(&dag_path).map_err(|e| format!("{}: {e}", dag_path.display()))?;
    let before = J::parse(&old_text)?;
    let inputs = J::parse(&src.read_text(INPUTS_REL)?)?;
    let after = rebuild(&before, &inputs, &src)?;
    let new_text = dag_text(&after);
    let report = rebuild_report(&before, &after);
    let same = new_text == old_text.replace("\r\n", "\n");
    if !same {
        eprintln!(
            "build_dag: the rebuild differs from the file: {} node(s) changed, {} removed, {} added, lean_inventory {}, edges {}",
            report.changed.len(),
            report.removed.len(),
            report.added.len(),
            if report.inventory_changed { "changed" } else { "unchanged" },
            if report.edges_changed { "changed" } else { "unchanged" },
        );
        if !report.changed.is_empty() {
            eprintln!("build_dag: changed nodes (hand edits to these are overwritten): {}", report.changed.join(", "));
        }
    }
    if check_only {
        return Ok(if same { ExitCode::SUCCESS } else { ExitCode::from(1) });
    }
    std::fs::write(&dag_path, new_text).map_err(|e| format!("{}: {e}", dag_path.display()))?;
    println!("{}", summary(&after).dumps_indent2(true));
    Ok(ExitCode::SUCCESS)
}

fn main() -> ExitCode {
    let mut dag = None;
    let mut check_only = false;
    let mut args = std::env::args().skip(1);
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--dag" => dag = args.next().map(PathBuf::from),
            "--check" => check_only = true,
            other => {
                eprintln!("usage: build_dag [--dag PATH] [--check]\nerror: unrecognized arguments: {other}");
                return ExitCode::from(2);
            }
        }
    }
    match run(dag, check_only) {
        Ok(code) => code,
        Err(msg) => {
            eprintln!("build_dag: {msg}");
            ExitCode::from(1)
        }
    }
}
