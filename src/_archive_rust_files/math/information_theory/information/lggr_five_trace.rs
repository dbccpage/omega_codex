//! DER-364: independent contingency-table oracle for LGGR I B2, exactly five supplied rows.
//! Lean reuses the source sums; Rust counts the four (local, global) cells instead.
//! Exact fractions describe this fixture only, not measured population rates.
use crate::ExactRat;

pub const FIVE_TRACES: [[bool; 3]; 5] = [
    [true, true, true],
    [true, true, false],
    [true, true, false],
    [true, false, false],
    [false, true, false],
];

#[derive(Debug, PartialEq, Eq)]
pub struct Counts {
    pub n: i128,
    pub local: i128,
    pub global: i128,
    pub delta: i128,
    pub ngd: i128,
}

pub fn counts(rows: &[[bool; 3]]) -> Counts {
    let mut cells = [[0_i128; 2]; 2];
    for &[a, b, g] in rows {
        cells[usize::from(a && b)][usize::from(g)] += 1;
    }
    let [[_, rg], [gr, gg]] = cells;
    Counts {
        n: rows.len() as i128,
        local: gr + gg,
        global: rg + gg,
        delta: rg - gr,
        ngd: gr,
    }
}

pub fn rates(c: &Counts) -> Result<[ExactRat; 4], &'static str> {
    if c.n <= 0 {
        return Err("nonempty sample required");
    }
    Ok([
        ExactRat::new(c.local, c.n)?,
        ExactRat::new(c.global, c.n)?,
        ExactRat::new(c.delta, c.n)?,
        ExactRat::new(c.ngd, c.n)?,
    ])
}

pub fn is_exact_fixture(rows: &[[bool; 3]]) -> bool {
    rows == FIVE_TRACES
}

pub fn comparison_text() -> String {
    let mut out = String::from("trace\te1\te2\tlocal\teg\tdelta\tkind\n");
    for (i, &[a, b, g]) in FIVE_TRACES.iter().enumerate() {
        let local = i128::from(a && b);
        let delta = i128::from(g) - local;
        let kind = match delta {
            -1 => "NGD",
            0 => "ZDR",
            1 => "PGD",
            _ => unreachable!(),
        };
        out += &format!(
            "{}\t{}\t{}\t{}\t{}\t{}\t{}\n",
            i + 1,
            u8::from(a),
            u8::from(b),
            local,
            u8::from(g),
            delta,
            kind
        );
    }
    let c = counts(&FIVE_TRACES);
    out += &format!(
        "counts\t{}\t{}\t{}\t{}\t{}\n",
        c.n, c.local, c.global, c.delta, c.ngd
    );
    let r = rates(&c).unwrap();
    out += &format!(
        "rates\t{}/{}\t{}/{}\t{}/{}\t{}/{}\n",
        r[0].num(), r[0].den(), r[1].num(), r[1].den(), r[2].num(), r[2].den(), r[3].num(), r[3].den()
    );
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;
    const EVIDENCE: &str = "dag/derivations/09_information/der_364/evidence";
    fn root() -> PathBuf {
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .find(|p| p.join("lakefile.toml").is_file())
            .expect("repository root containing lakefile.toml")
            .to_path_buf()
    }

    #[test]
    fn b2_exact_five_rows_counts_and_rational_rates() {
        let c = counts(&FIVE_TRACES);
        assert_eq!(
            c,
            Counts {
                n: 5,
                local: 3,
                global: 1,
                delta: -2,
                ngd: 2
            }
        );
        assert_eq!(
            rates(&c).unwrap(),
            [
                ExactRat::new(3, 5).unwrap(),
                ExactRat::new(1, 5).unwrap(),
                ExactRat::new(-2, 5).unwrap(),
                ExactRat::new(2, 5).unwrap()
            ]
        );
        assert_eq!(
            comparison_text(),
            std::fs::read_to_string(root().join(EVIDENCE).join("b2_comparison.tsv")).unwrap()
        );
    }

    #[test]
    fn b2_duplicate_occurrence_and_empty_sample_controls() {
        let mut unique = FIVE_TRACES.to_vec();
        unique.dedup();
        assert_eq!(unique.len(), 4);
        assert!(!is_exact_fixture(&unique));
        assert_ne!(
            rates(&counts(&unique)).unwrap(),
            rates(&counts(&FIVE_TRACES)).unwrap()
        );
        assert!(rates(&counts(&[])).is_err());
        assert!(!is_exact_fixture(&[]));
    }

    #[test]
    fn b2_all_fifteen_single_bit_changes_break_exact_source_identity() {
        assert!(is_exact_fixture(&FIVE_TRACES));
        for row in 0..5 {
            for field in 0..3 {
                let mut changed = FIVE_TRACES;
                changed[row][field] = !changed[row][field];
                assert!(!is_exact_fixture(&changed));
            }
        }
        let mut reordered = FIVE_TRACES;
        reordered.swap(0, 4);
        assert!(!is_exact_fixture(&reordered));
        assert_eq!(counts(&reordered), counts(&FIVE_TRACES)); // ordering is custody, not a rate theorem
    }

    #[test]
    fn b2_wrong_sign_and_all_failures_as_ngd_are_rejected() {
        let c = counts(&FIVE_TRACES);
        assert_eq!(c.global - c.local, c.delta);
        assert_ne!(c.local - c.global, c.delta);
        assert_eq!(c.n - c.global, 4);
        assert_ne!(c.n - c.global, c.ngd);
        assert_ne!(
            ExactRat::new(c.ngd, c.local).unwrap(),
            rates(&c).unwrap()[3]
        );
    }

    #[test]
    #[ignore = "explicit real-Lean comparison; requires pinned Lean toolchain"]
    fn b2_exact_lean_rust_comparison() {
        let built = std::process::Command::new("lake")
            .args(["build", "WitnessedDifference.LggrIFiveTrace"])
            .current_dir(root())
            .output()
            .unwrap();
        assert!(
            built.status.success(),
            "{}",
            String::from_utf8_lossy(&built.stdout)
        );
        let run = std::process::Command::new("lake")
            .args([
                "env",
                "lean",
                "--run",
                "fm/lean/ProofChecks/DerivationSources/N09Information/Der364/Evidence/FiveTraceOracle.lean",
            ])
            .current_dir(root())
            .output()
            .unwrap();
        assert!(
            run.status.success(),
            "{}{}",
            String::from_utf8_lossy(&run.stdout),
            String::from_utf8_lossy(&run.stderr)
        );
        assert_eq!(
            String::from_utf8(run.stdout).unwrap().replace("\r\n", "\n"),
            comparison_text()
        );
    }
}
