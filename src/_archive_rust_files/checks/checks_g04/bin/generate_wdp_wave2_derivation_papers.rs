//! Replaces `scripts/generate_wdp_wave2_derivation_papers.py`: writes the WDP wave 2 derivation papers into
//! `dag/derivations/06_wdp/` of this repository, overwriting them. Nothing is written when
//! any paper contains a forbidden claim word (exit status 1).

use checks_g04::papers;

fn main() {
    let root = codex_check_common::repo_root();
    match papers::wdp_wave2().and_then(|p| papers::write_papers(&root, &p).map(|_| p.len())) {
        Ok(written) => println!(
            "SUCCESS: Successfully generated all {written} Wave 2 derivation papers in {}",
            root.join("dag/derivations/06_wdp").display()
        ),
        Err(e) => {
            eprintln!("ERROR: {e}");
            std::process::exit(1);
        }
    }
}
