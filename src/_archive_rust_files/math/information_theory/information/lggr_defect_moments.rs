//! E10: exact signed-moment recovery with explicit admission of integer packets.
use super::lggr_cancellation::Triple;
use super::lggr_signed_balance::balance;
use super::lggr_zero_gate::{comparison_text as zero_text, zero_gate};
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SignedCounts {
    pub ngd: usize,
    pub pgd: usize,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Partition {
    pub ngd: usize,
    pub pgd: usize,
    pub zdr: usize,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    ExceedsLength,
    SignedOutOfRange,
    Parity,
    Arithmetic,
}
/// The two moments determine NGD and PGD without needing sample length.
pub fn reconstruct_signed(egd: usize, delta: i128) -> Result<SignedCounts, Refusal> {
    let e = i128::try_from(egd).map_err(|_| Refusal::Arithmetic)?;
    if delta < -e || delta > e {
        return Err(Refusal::SignedOutOfRange);
    }
    let plus = e.checked_add(delta).ok_or(Refusal::Arithmetic)?;
    let minus = e.checked_sub(delta).ok_or(Refusal::Arithmetic)?;
    if plus % 2 != 0 || minus % 2 != 0 {
        return Err(Refusal::Parity);
    }
    Ok(SignedCounts {
        ngd: usize::try_from(minus / 2).map_err(|_| Refusal::Arithmetic)?,
        pgd: usize::try_from(plus / 2).map_err(|_| Refusal::Arithmetic)?,
    })
}
/// Sample length is additionally required for ZDR. No truncating recovery is accepted.
pub fn reconstruct(length: usize, egd: usize, delta: i128) -> Result<Partition, Refusal> {
    let zdr = length.checked_sub(egd).ok_or(Refusal::ExceedsLength)?;
    let c = reconstruct_signed(egd, delta)?;
    Ok(Partition {
        ngd: c.ngd,
        pgd: c.pgd,
        zdr,
    })
}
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
/// Reuse the exact E6 table, first comparing each entry with independent Boolean classes
/// and the recovered moments. The original occurrence flags are retained unchanged.
pub fn comparison_text() -> String {
    let text = zero_text();
    let mut rows = text.lines();
    for n in 0..=5 {
        for code in 0..8u32.pow(n) {
            let ts = sample(n, code);
            let z = zero_gate(&ts).unwrap();
            let b = balance(&ts).unwrap();
            let r = reconstruct(ts.len(), z.count, b.delta_sum).unwrap();
            assert_eq!((r.ngd, r.pgd, r.zdr), (b.ngd, b.pgd, b.zdr));
            assert_eq!(
                (r.ngd, r.pgd, r.zdr, b.delta_sum),
                (z.ngd, z.pgd, z.zdr, z.delta_sum)
            );
            let f: Vec<_> = rows.next().unwrap().split(' ').collect();
            assert_eq!(
                (f[0], f[1]),
                (n.to_string().as_str(), code.to_string().as_str())
            );
            for (i, v) in [(2, z.count), (4, r.ngd), (5, r.pgd), (6, r.zdr)] {
                assert_eq!(f[i], v.to_string());
            }
            assert_eq!(f[7], b.delta_sum.to_string());
        }
    }
    assert!(rows.next().is_none());
    text
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn e10_source_examples_signs_and_length_information() {
        for (ts, want) in [
            (
                vec![],
                Partition {
                    ngd: 0,
                    pgd: 0,
                    zdr: 0,
                },
            ),
            (
                vec![point(6)],
                Partition {
                    ngd: 1,
                    pgd: 0,
                    zdr: 0,
                },
            ),
            (
                vec![point(1)],
                Partition {
                    ngd: 0,
                    pgd: 1,
                    zdr: 0,
                },
            ),
            (
                vec![point(6), point(1)],
                Partition {
                    ngd: 1,
                    pgd: 1,
                    zdr: 0,
                },
            ),
            (
                vec![point(7), point(0)],
                Partition {
                    ngd: 0,
                    pgd: 0,
                    zdr: 2,
                },
            ),
            (
                vec![point(6), point(6), point(0)],
                Partition {
                    ngd: 2,
                    pgd: 0,
                    zdr: 1,
                },
            ),
        ] {
            let z = zero_gate(&ts).unwrap();
            assert_eq!(reconstruct(ts.len(), z.count, z.delta_sum), Ok(want));
        }
        assert_eq!(
            reconstruct_signed(2, 0),
            Ok(SignedCounts { ngd: 1, pgd: 1 })
        );
        assert_ne!(reconstruct(2, 2, 0), reconstruct(3, 2, 0)); // Same two moments, different ZDR.
        assert_ne!(reconstruct_signed(0, 0), reconstruct_signed(2, 0)); // Signed sum alone loses cancellation.
        assert_ne!(reconstruct_signed(1, -1), reconstruct_signed(1, 1)); // EGD alone loses orientation.
    }
    #[test]
    fn e10_admission_matches_independent_partition_enumeration() {
        let mut checked = 0;
        for n in 0..=8usize {
            for e in 0..=n + 1 {
                for d in -(n as i128) - 2..=n as i128 + 2 {
                    let mut candidates = Vec::new();
                    for ngd in 0..=n {
                        for pgd in 0..=n - ngd {
                            if ngd + pgd == e && pgd as i128 - ngd as i128 == d {
                                candidates.push(Partition {
                                    ngd,
                                    pgd,
                                    zdr: n - ngd - pgd,
                                });
                            }
                        }
                    }
                    let actual = reconstruct(n, e, d);
                    match candidates.as_slice() {
                        [] => assert!(actual.is_err()),
                        [p] => assert_eq!(actual, Ok(*p)),
                        _ => panic!("nonunique partition"),
                    }
                    checked += 1;
                }
            }
        }
        assert_eq!(checked, 822);
    }
    #[test]
    fn e10_refuses_rounding_and_handles_machine_extremes() {
        assert_eq!(reconstruct(1, 2, 0), Err(Refusal::ExceedsLength));
        for d in [i128::MIN, i128::MAX, -2, 2] {
            assert_eq!(reconstruct_signed(1, d), Err(Refusal::SignedOutOfRange));
        }
        assert_eq!(reconstruct_signed(1, 0), Err(Refusal::Parity));
        assert_eq!(reconstruct_signed(2, 1), Err(Refusal::Parity));
        assert_eq!(
            reconstruct_signed(0, 0),
            Ok(SignedCounts { ngd: 0, pgd: 0 })
        );
        let max = usize::MAX;
        let m = i128::try_from(max).unwrap();
        assert_eq!(
            reconstruct(max, max, m),
            Ok(Partition {
                ngd: 0,
                pgd: max,
                zdr: 0
            })
        );
        assert_eq!(
            reconstruct(max, max, -m),
            Ok(Partition {
                ngd: max,
                pgd: 0,
                zdr: 0
            })
        );
        assert_eq!(
            reconstruct(max, 0, 0),
            Ok(Partition {
                ngd: 0,
                pgd: 0,
                zdr: max
            })
        );
        assert_eq!(
            reconstruct(max, max - 1, 0),
            Ok(Partition {
                ngd: (max - 1) / 2,
                pgd: (max - 1) / 2,
                zdr: 1
            })
        );
    }
    #[test]
    fn e10_exhaustive_moments_uniqueness_and_occurrence_multiplicity() {
        let mut signed = std::collections::BTreeMap::new();
        let mut full = std::collections::BTreeMap::new();
        let mut total = 0;
        for n in 0..=5 {
            for code in 0..8u32.pow(n) {
                let ts = sample(n, code);
                let z = zero_gate(&ts).unwrap();
                let b = balance(&ts).unwrap();
                let r = reconstruct(ts.len(), z.count, z.delta_sum).unwrap();
                assert_eq!((r.ngd, r.pgd, r.zdr), (b.ngd, b.pgd, b.zdr));
                assert_eq!(z.count as i128 + z.delta_sum, 2 * b.pgd as i128);
                assert_eq!(z.count as i128 - z.delta_sum, 2 * b.ngd as i128);
                if let Some(old) = signed.insert((z.count, z.delta_sum), (r.ngd, r.pgd)) {
                    assert_eq!(old, (r.ngd, r.pgd));
                }
                if let Some(old) = full.insert((n, z.count, z.delta_sum), r) {
                    assert_eq!(old, r);
                }
                let doubled: Vec<_> = ts.iter().chain(ts.iter()).copied().collect();
                let db = balance(&doubled).unwrap();
                assert_eq!(
                    reconstruct(doubled.len(), 2 * z.count, 2 * z.delta_sum),
                    Ok(Partition {
                        ngd: db.ngd,
                        pgd: db.pgd,
                        zdr: db.zdr
                    })
                );
                total += 1;
            }
        }
        assert_eq!((total, signed.len(), full.len()), (37449, 21, 56));
    }
    #[test]
    #[ignore = "requires pinned Lean; source and Omega moment recovery on shared E6 table"]
    fn e10_actual_lean_comparison() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .find(|p| p.join("lakefile.toml").is_file())
            .expect("repository root containing lakefile.toml")
            .to_path_buf();
        let text = comparison_text();
        assert_eq!(
            std::fs::read_to_string(
                root.join("dag/derivations/09_information/der_9110/evidence/comparison.tsv")
            )
            .unwrap()
            .replace("\r\n", "\n"),
            text
        );
        let fresh = root.join(".lake/e10-fresh-rust-comparison.tsv");
        std::fs::write(&fresh, &text).unwrap();
        let build = std::process::Command::new("lake")
            .args(["build", "WitnessedDifference.LggrIDefectMoments"])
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
                    "fm/lean/ProofChecks/DerivationSources/N09Information/Der9114/Evidence/E10Oracle.lean",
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
        assert_eq!(String::from_utf8(good.stdout).unwrap().trim(),"E10 VERIFIED: 37449 source/Omega moment reconstructions; exact half recovery, bounds, parity and occurrence partition; 21 signed and 56 full moment classes");
        let rows: Vec<_> = text.lines().map(str::to_owned).collect();
        let mut mutants = Vec::new();
        for (label, row, field, value, expected) in [
            ("plus_moment", 2, 5, "0", "plus moment"),
            ("minus_moment", 7, 4, "0", "minus moment"),
            ("signed_orientation", 7, 7, "1", "plus moment"),
            ("egd_loss", 23, 2, "0", "plus moment"),
            ("zdr_loss", 1, 6, "0", "partition complement"),
            ("all_zdr", 1, 3, "0", "source all ZDR"),
            ("occurrence_flag", 7, 8, "0", "occurrence flags"),
            ("parity", 2, 7, "0", "even moment"),
            ("range", 2, 7, "2", "signed bounds"),
            ("length_bound", 0, 2, "1", "EGD length bound"),
            ("truncated_negative", 7, 7, "0", "even moment"),
        ] {
            let mut altered = rows.clone();
            let mut f: Vec<_> = altered[row].split(' ').map(str::to_owned).collect();
            assert_ne!(f[field], value);
            f[field] = value.into();
            altered[row] = f.join(" ");
            mutants.push((label, altered.join("\n") + "\n", expected));
        }
        // Change both classes together to satisfy total EGD while retaining wrong signed orientation.
        let mut swapped = rows.clone();
        swapped[7] = "1 6 1 0 0 1 0 -1 1".into();
        mutants.push(("class_swap", swapped.join("\n") + "\n", "plus moment"));
        mutants.push((
            "missing_coverage",
            rows[..rows.len() - 1].join("\n") + "\n",
            "sample coverage",
        ));
        let mut reversed = rows.clone();
        reversed.swap(1, 2);
        mutants.push((
            "identity_order",
            reversed.join("\n") + "\n",
            "sample identity/order",
        ));
        assert_eq!(mutants.len(), 14);
        for (label, text, expected) in mutants {
            let p = root.join(format!(".lake/e10-mutant-{label}.tsv"));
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
