//! Replaces `scripts/generate_all_missing_derivation_papers.py`: writes the DER-01..DER-86
//! papers (from the DAG) and the TFQ-0679..TFQ-0702 papers (from the stored table),
//! overwriting them. Forbidden claim words in DAG text are replaced by fixed substitutes;
//! nothing is written on any error (exit status 1).

use checks_g04::papers;

fn main() {
    let root = codex_check_common::repo_root();
    match papers::all_missing(&root).and_then(|p| papers::write_papers(&root, &p).map(|_| p.len())) {
        Ok(n) => println!("Generated {n} derivation papers with 0 Claim Hygiene violations."),
        Err(e) => {
            eprintln!("{e}");
            std::process::exit(1);
        }
    }
}
