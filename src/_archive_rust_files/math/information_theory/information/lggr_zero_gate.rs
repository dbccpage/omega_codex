//! E6: absolute nonzero-defect count versus a separate universal Boolean check.
use super::lggr_cancellation::Triple;
use super::lggr_count_gap::{count_gap, Refusal};
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZeroGate {
    pub count: usize,
    pub all_zdr: bool,
    pub ngd: usize,
    pub pgd: usize,
    pub zdr: usize,
    pub delta_sum: i128,
    pub nonzero: Vec<bool>,
}
pub fn zero_gate(ts: &[Triple]) -> Result<ZeroGate, Refusal> {
    let signed = count_gap(ts)?;
    let nonzero: Vec<bool> = signed.defects.iter().map(|d| *d != 0).collect();
    Ok(ZeroGate {
        count: nonzero.iter().filter(|b| **b).count(),
        all_zdr: ts.iter().all(|t| t.global == (t.left && t.right)),
        ngd: signed.defects.iter().filter(|d| **d == -1).count(),
        pgd: signed.defects.iter().filter(|d| **d == 1).count(),
        zdr: signed.defects.iter().filter(|d| **d == 0).count(),
        delta_sum: signed.defect_sum,
        nonzero,
    })
}
fn point(i: u32) -> Triple {
    assert!(i < 8);
    Triple {
        left: i & 4 != 0,
        right: i & 2 != 0,
        global: i & 1 != 0,
    }
}
fn sample(n: u32, mut code: u32) -> Vec<Triple> {
    (0..n)
        .map(|_| {
            let t = point(code % 8);
            code /= 8;
            t
        })
        .collect()
}
fn flag_text(flags: &[bool]) -> String {
    if flags.is_empty() {
        "EMPTY".into()
    } else {
        flags
            .iter()
            .map(|b| u8::from(*b).to_string())
            .collect::<Vec<_>>()
            .join(",")
    }
}
pub fn comparison_text() -> String {
    let mut text = String::new();
    for n in 0..=5 {
        for code in 0..8u32.pow(n) {
            let r = zero_gate(&sample(n, code)).unwrap();
            text += &format!(
                "{n} {code} {} {} {} {} {} {} {}\n",
                r.count,
                u8::from(r.all_zdr),
                r.ngd,
                r.pgd,
                r.zdr,
                r.delta_sum,
                flag_text(&r.nonzero)
            );
        }
    }
    text
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn e6_empty_singletons_and_cancellation_boundaries() {
        assert_eq!(
            zero_gate(&[]).unwrap(),
            ZeroGate {
                count: 0,
                all_zdr: true,
                ngd: 0,
                pgd: 0,
                zdr: 0,
                delta_sum: 0,
                nonzero: vec![]
            }
        );
        for i in 0..8 {
            let r = zero_gate(&[point(i)]).unwrap();
            let nonzero = matches!(i, 1 | 3 | 5 | 6);
            assert_eq!(r.count, usize::from(nonzero));
            assert_eq!(r.all_zdr, !nonzero);
            assert_eq!(r.nonzero, vec![nonzero]);
        }
        let cancel = zero_gate(&[point(6), point(1)]).unwrap();
        assert_eq!(
            (
                cancel.count,
                cancel.all_zdr,
                cancel.ngd,
                cancel.pgd,
                cancel.zdr,
                cancel.delta_sum
            ),
            (2, false, 1, 1, 0, 0)
        );
        let repeated = zero_gate(&[point(6), point(6)]).unwrap();
        assert_eq!(
            (repeated.count, repeated.all_zdr, repeated.delta_sum),
            (2, false, -2)
        );
        let clean = zero_gate(&[point(0), point(2), point(4), point(7)]).unwrap();
        assert_eq!((clean.count, clean.all_zdr, clean.zdr), (0, true, 4));
    }
    #[test]
    fn e6_exhaustive_lists_and_occurrences() {
        let mut total = 0;
        let mut zero_counts = [0usize; 6];
        for n in 0..=5 {
            for code in 0..8u32.pow(n) {
                let ts = sample(n, code);
                let r = zero_gate(&ts).unwrap();
                assert_eq!(r.count == 0, r.all_zdr);
                assert_eq!(r.count, r.ngd + r.pgd);
                assert_eq!(r.count + r.zdr, ts.len());
                assert_eq!(r.nonzero.len(), ts.len());
                for (t, b) in ts.iter().zip(&r.nonzero) {
                    assert_eq!(*b, t.global != (t.left && t.right));
                }
                zero_counts[n as usize] += usize::from(r.count == 0);
                total += 1;
            }
        }
        assert_eq!(total, 37449);
        assert_eq!(zero_counts, [1, 4, 16, 64, 256, 1024]);
    }
    #[test]
    fn e6_permutation_concatenation_and_multiplicity() {
        for n in 0..=4 {
            for code in 0..8u32.pow(n) {
                let ts = sample(n, code);
                let r = zero_gate(&ts).unwrap();
                let reversed: Vec<_> = ts.iter().rev().copied().collect();
                let rev = zero_gate(&reversed).unwrap();
                assert_eq!(
                    (r.count, r.all_zdr, r.delta_sum),
                    (rev.count, rev.all_zdr, rev.delta_sum)
                );
                assert_eq!(
                    r.nonzero.iter().rev().copied().collect::<Vec<_>>(),
                    rev.nonzero
                );
                let twice: Vec<_> = ts.iter().chain(ts.iter()).copied().collect();
                let d = zero_gate(&twice).unwrap();
                assert_eq!(
                    (d.count, d.all_zdr, d.delta_sum),
                    (2 * r.count, r.all_zdr, 2 * r.delta_sum)
                );
                for k in 0..=ts.len() {
                    let a = zero_gate(&ts[..k]).unwrap();
                    let b = zero_gate(&ts[k..]).unwrap();
                    assert_eq!(
                        (a.count + b.count, a.all_zdr && b.all_zdr),
                        (r.count, r.all_zdr)
                    );
                }
            }
        }
    }
    #[test]
    #[ignore = "requires pinned Lean; arbitrary-list theorem has a separate proof"]
    fn e6_actual_lean_comparison() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .find(|p| p.join("lakefile.toml").is_file())
            .expect("repository root containing lakefile.toml")
            .to_path_buf();
        let text = comparison_text();
        let committed =
            root.join("dag/derivations/09_information/der_9110/evidence/comparison.tsv");
        if std::env::var("OMEGA_RECORD_E6_COMPARISON").as_deref() == Ok("1") {
            std::fs::write(&committed, &text).unwrap();
        }
        assert_eq!(
            std::fs::read_to_string(committed)
                .unwrap()
                .replace("\r\n", "\n"),
            text
        );
        let fresh = root.join(".lake/e6-fresh-rust-comparison.tsv");
        std::fs::write(&fresh, &text).unwrap();
        let build = std::process::Command::new("lake")
            .args(["build", "WitnessedDifference.LggrIZeroGate"])
            .current_dir(&root)
            .output()
            .unwrap();
        assert!(
            build.status.success(),
            "{}{}",
            String::from_utf8_lossy(&build.stdout),
            String::from_utf8_lossy(&build.stderr)
        );
        let run = |p: &std::path::Path| {
            std::process::Command::new("lake")
                .args([
                    "env",
                    "lean",
                    "--run",
                    "fm/lean/ProofChecks/DerivationSources/N09Information/Der9110/Evidence/E6Oracle.lean",
                ])
                .arg(p)
                .current_dir(&root)
                .output()
                .unwrap()
        };
        let good = run(&fresh);
        assert!(
            good.status.success(),
            "{}{}",
            String::from_utf8_lossy(&good.stdout),
            String::from_utf8_lossy(&good.stderr)
        );
        assert_eq!(String::from_utf8(good.stdout).unwrap().trim(),"E6 VERIFIED: 37449 lists including empty; source/Omega EGD counts, universal ZDR, class counts, signed sums and occurrence flags agree");
        let rows: Vec<String> = text.lines().map(str::to_owned).collect();
        let mut mutants = Vec::new();
        for (label, row, field, value, expected) in [
            ("empty_is_false", 0, 3, "0", "universal ZDR"),
            ("positive_ignored", 2, 2, "0", "nonzero count"),
            ("negative_ignored", 7, 2, "0", "nonzero count"),
            ("cancellation_as_clean", 23, 2, "0", "nonzero count"),
            ("deduplicate_occurrences", 63, 2, "1", "nonzero count"),
            ("green_not_zdr", 8, 3, "0", "universal ZDR"),
            ("pgd_class", 2, 5, "0", "class counts"),
            ("signed_value", 7, 7, "1", "signed sum"),
            ("occurrence_flags", 23, 8, "0,0", "occurrence flags"),
        ] {
            let mut changed = rows.clone();
            let mut fields: Vec<_> = changed[row].split(' ').map(str::to_owned).collect();
            assert_ne!(fields[field], value);
            fields[field] = value.into();
            changed[row] = fields.join(" ");
            mutants.push((label, changed.join("\n") + "\n", expected));
        }
        mutants.push((
            "missing",
            rows[..rows.len() - 1].join("\n") + "\n",
            "sample coverage",
        ));
        let mut swapped = rows.clone();
        swapped.swap(0, 1);
        mutants.push((
            "identity",
            swapped.join("\n") + "\n",
            "sample identity/order",
        ));
        for (label, text, expected) in mutants {
            let p = root.join(format!(".lake/e6-mutant-{label}.tsv"));
            std::fs::write(&p, text).unwrap();
            let bad = run(&p);
            let log = format!(
                "{}{}",
                String::from_utf8_lossy(&bad.stdout),
                String::from_utf8_lossy(&bad.stderr)
            );
            assert!(!bad.status.success(), "survived {label}");
            assert!(log.contains(expected), "{label}: {log}");
        }
    }
}
