//! E7: both additive count identities, with checked arithmetic before subtraction.
use super::lggr_cancellation::Triple;
use super::lggr_zero_gate::zero_gate;
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Counts {
    pub length: usize,
    pub egd: usize,
    pub ngd: usize,
    pub pgd: usize,
    pub zdr: usize,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    Arithmetic,
    NonzeroSplit,
    Partition,
}
/// Validate supplied counts as count equations; this does not identify their source traces.
pub fn check_counts(c: Counts) -> Result<usize, Refusal> {
    let complement = c.length.checked_sub(c.zdr).ok_or(Refusal::Arithmetic)?;
    let split = c.ngd.checked_add(c.pgd).ok_or(Refusal::Arithmetic)?;
    let partition = c.egd.checked_add(c.zdr).ok_or(Refusal::Arithmetic)?;
    if c.egd != split {
        return Err(Refusal::NonzeroSplit);
    }
    if partition != c.length || complement != c.egd {
        return Err(Refusal::Partition);
    }
    Ok(complement)
}
pub fn decompose(ts: &[Triple]) -> Result<Counts, Refusal> {
    let r = zero_gate(ts).map_err(|_| Refusal::Arithmetic)?;
    let c = Counts {
        length: ts.len(),
        egd: r.count,
        ngd: r.ngd,
        pgd: r.pgd,
        zdr: r.zdr,
    };
    check_counts(c)?;
    Ok(c)
}
#[cfg(test)]
mod tests {
    use super::*;
    fn point(i: u32) -> Triple {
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
    #[test]
    fn e7_empty_singletons_cancellation_and_duplicates() {
        assert_eq!(
            decompose(&[]).unwrap(),
            Counts {
                length: 0,
                egd: 0,
                ngd: 0,
                pgd: 0,
                zdr: 0
            }
        );
        let expected = [
            (0, 0, 0, 1),
            (1, 0, 1, 0),
            (0, 0, 0, 1),
            (1, 0, 1, 0),
            (0, 0, 0, 1),
            (1, 0, 1, 0),
            (1, 1, 0, 0),
            (0, 0, 0, 1),
        ];
        for (i, (e, n, p, z)) in expected.into_iter().enumerate() {
            assert_eq!(
                decompose(&[point(i as u32)]).unwrap(),
                Counts {
                    length: 1,
                    egd: e,
                    ngd: n,
                    pgd: p,
                    zdr: z
                }
            );
        }
        assert_eq!(
            decompose(&[point(6), point(1)]).unwrap(),
            Counts {
                length: 2,
                egd: 2,
                ngd: 1,
                pgd: 1,
                zdr: 0
            }
        );
        assert_eq!(
            decompose(&[point(6), point(6)]).unwrap(),
            Counts {
                length: 2,
                egd: 2,
                ngd: 2,
                pgd: 0,
                zdr: 0
            }
        );
        assert_eq!(
            decompose(&[point(0), point(2), point(4), point(7)]).unwrap(),
            Counts {
                length: 4,
                egd: 0,
                ngd: 0,
                pgd: 0,
                zdr: 4
            }
        );
    }
    #[test]
    fn e7_exhaustive_lists_and_additive_splits() {
        let mut total = 0;
        for n in 0..=5 {
            for code in 0..8u32.pow(n) {
                let ts = sample(n, code);
                let c = decompose(&ts).unwrap();
                assert_eq!(c.egd, c.ngd + c.pgd);
                assert_eq!(c.egd + c.zdr, ts.len());
                assert_eq!(check_counts(c).unwrap(), c.egd);
                assert!(c.egd <= c.length && c.ngd <= c.egd && c.pgd <= c.egd && c.zdr <= c.length);
                let rev: Vec<_> = ts.iter().rev().copied().collect();
                assert_eq!(decompose(&rev).unwrap(), c);
                for k in 0..=ts.len() {
                    let a = decompose(&ts[..k]).unwrap();
                    let b = decompose(&ts[k..]).unwrap();
                    assert_eq!(
                        (a.egd + b.egd, a.ngd + b.ngd, a.pgd + b.pgd, a.zdr + b.zdr),
                        (c.egd, c.ngd, c.pgd, c.zdr)
                    );
                }
                total += 1;
            }
        }
        assert_eq!(total, 37449);
    }
    #[test]
    fn e7_inconsistent_counts_and_arithmetic_are_refused() {
        let truncated = Counts {
            length: 1,
            egd: 0,
            ngd: 0,
            pgd: 0,
            zdr: 2,
        };
        assert_eq!(
            truncated.length.saturating_sub(truncated.zdr),
            truncated.egd
        );
        assert_eq!(check_counts(truncated), Err(Refusal::Arithmetic));
        assert_eq!(
            check_counts(Counts {
                length: 1,
                egd: 1,
                ngd: 0,
                pgd: 0,
                zdr: 0
            }),
            Err(Refusal::NonzeroSplit)
        );
        assert_eq!(
            check_counts(Counts {
                length: 1,
                egd: 0,
                ngd: 0,
                pgd: 0,
                zdr: 0
            }),
            Err(Refusal::Partition)
        );
        assert_eq!(
            check_counts(Counts {
                length: usize::MAX,
                egd: usize::MAX,
                ngd: usize::MAX,
                pgd: 1,
                zdr: 0
            }),
            Err(Refusal::Arithmetic)
        );
        assert_eq!(
            check_counts(Counts {
                length: usize::MAX,
                egd: usize::MAX,
                ngd: usize::MAX,
                pgd: 0,
                zdr: 1
            }),
            Err(Refusal::Arithmetic)
        );
        assert_eq!(
            check_counts(Counts {
                length: usize::MAX,
                egd: usize::MAX,
                ngd: usize::MAX,
                pgd: 0,
                zdr: 0
            }),
            Ok(usize::MAX)
        );
    }
    #[test]
    #[ignore = "requires pinned Lean; reuses the exact E6 fixture with fresh Rust generation"]
    fn e7_actual_lean_comparison() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .find(|p| p.join("lakefile.toml").is_file())
            .expect("repository root containing lakefile.toml")
            .to_path_buf();
        let text = super::super::lggr_zero_gate::comparison_text();
        assert_eq!(
            std::fs::read_to_string(
                root.join("dag/derivations/09_information/der_9110/evidence/comparison.tsv")
            )
            .unwrap()
            .replace("\r\n", "\n"),
            text
        );
        for line in text.lines() {
            let fields: Vec<_> = line.split(' ').collect();
            assert_eq!(fields.len(), 9);
            let num = |i: usize| fields[i].parse::<usize>().unwrap();
            check_counts(Counts {
                length: num(0),
                egd: num(2),
                ngd: num(4),
                pgd: num(5),
                zdr: num(6),
            })
            .unwrap();
        }
        let fresh = root.join(".lake/e7-fresh-rust-comparison.tsv");
        std::fs::write(&fresh, &text).unwrap();
        let build = std::process::Command::new("lake")
            .args(["build", "WitnessedDifference.LggrIDecomposition"])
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
                    "fm/lean/ProofChecks/DerivationSources/N09Information/Der9111/Evidence/E7Oracle.lean",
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
        assert_eq!(String::from_utf8(good.stdout).unwrap().trim(),"E7 VERIFIED: 37449 lists; both additive identities, guarded complement and exact source/Omega occurrence counts agree on the reused E6 fixture");
        let rows: Vec<String> = text.lines().map(str::to_owned).collect();
        let mut mutants = Vec::new();
        let changes: Vec<(&str, usize, Vec<(usize, &str)>, &str)> = vec![
            ("omit_pgd", 2, vec![(5, "0")], "EGD split"),
            ("omit_ngd", 7, vec![(4, "0")], "EGD split"),
            ("signed_cancellation", 23, vec![(2, "0")], "EGD split"),
            ("empty_partition", 0, vec![(6, "1")], "EGD/ZDR partition"),
            (
                "truncated_subtraction",
                8,
                vec![(6, "2")],
                "EGD/ZDR partition",
            ),
            ("swap_classes", 7, vec![(4, "0"), (5, "1")], "class counts"),
            (
                "balanced_wrong_trace",
                8,
                vec![(2, "1"), (4, "1"), (6, "0")],
                "nonzero count",
            ),
            (
                "deduplicate",
                63,
                vec![(2, "1"), (4, "1"), (6, "1")],
                "nonzero count",
            ),
            ("signed_field", 7, vec![(7, "1")], "signed sum"),
            ("occurrence_flags", 23, vec![(8, "0,0")], "occurrence flags"),
        ];
        for (label, row, changes, expected) in changes {
            let mut changed = rows.clone();
            let mut fields: Vec<_> = changed[row].split(' ').map(str::to_owned).collect();
            for (field, value) in changes {
                assert_ne!(fields[field], value);
                fields[field] = value.into();
            }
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
            let p = root.join(format!(".lake/e7-mutant-{label}.tsv"));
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
