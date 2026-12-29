//! Shape check for the dual-adversary critique tables in `dag/wdp_adversarial_critiques.json`.
//!
//! The Python module this replaces was data only: running it printed nothing and exited 0.
//! This binary takes no arguments, checks the shape of the data, prints a summary, and exits 1
//! on a shape error, an id that is not a DAG node, or a forbidden word. Drift between the
//! table's copied DAG fields and the DAG, and check paths that are not files, are printed only.

use checks_g01 as crit;
use std::process::ExitCode;

fn main() -> ExitCode {
    if std::env::args().len() > 1 {
        eprintln!("usage: wdp_adversarial_critiques   (no arguments)");
        return ExitCode::from(2);
    }
    let (c, dag) = match (crit::load(), codex_check_common::dag()) {
        (Ok(c), Ok(d)) => (c, d),
        (Err(e), _) | (_, Err(e)) => {
            eprintln!("error: {e}");
            return ExitCode::from(1);
        }
    };
    let mut failures: Vec<String> = crit::shape_errors(&c);
    failures.extend(crit::ids_not_in_dag(&c, &dag).into_iter().map(|id| format!("{id}: not a DAG node")));
    failures.extend(
        crit::forbidden_hits(&c).into_iter().map(|(id, w)| format!("{id}: forbidden word \"{w}\"")),
    );
    println!("{}: {} entries, {}: {} entries", crit::ADV1_KEY, c.adv1.len(), crit::ADV2_KEY, c.adv2.len());
    println!("DAG nodes without a critique: {}", crit::dag_ids_without_critique(&c, &dag).len());
    let drift = crit::dag_field_drift(&c, &dag);
    println!("copied DAG fields that differ from the DAG: {}", drift.len());
    for (id, f) in &drift {
        println!("  {id}: {f}");
    }
    let missing = crit::missing_check_paths(&c);
    println!("python_checks paths that are not files: {}", missing.len());
    for p in &missing {
        println!("  {p}");
    }
    if failures.is_empty() {
        println!("shape: ok");
        ExitCode::SUCCESS
    } else {
        for f in &failures {
            eprintln!("FAIL {f}");
        }
        eprintln!("{} failure(s)", failures.len());
        ExitCode::from(1)
    }
}
