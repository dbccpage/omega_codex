//! LGGR I E2: independently counted pass gap and summed pointwise integer defects.
use super::lggr_cancellation::Triple;
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    Arithmetic,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CountGap {
    pub local: usize,
    pub global: usize,
    pub gap: i128,
    pub defect_sum: i128,
    pub defects: Vec<i128>,
}
pub fn count_gap(ts: &[Triple]) -> Result<CountGap, Refusal> {
    let local = ts.iter().filter(|t| t.left && t.right).count();
    let global = ts.iter().filter(|t| t.global).count();
    let l = i128::try_from(local).map_err(|_| Refusal::Arithmetic)?;
    let g = i128::try_from(global).map_err(|_| Refusal::Arithmetic)?;
    let gap = g.checked_sub(l).ok_or(Refusal::Arithmetic)?;
    // The sum is computed from individual verdicts, never from the aggregate gap.
    let defects: Vec<i128> = ts
        .iter()
        .map(|t| i128::from(t.global) - i128::from(t.left) * i128::from(t.right))
        .collect();
    let defect_sum = defects
        .iter()
        .try_fold(0i128, |s, d| s.checked_add(*d).ok_or(Refusal::Arithmetic))?;
    Ok(CountGap {
        local,
        global,
        gap,
        defect_sum,
        defects,
    })
}
fn traces(n: u32, mut code: u32) -> Vec<Triple> {
    (0..n)
        .map(|_| {
            let i = code % 8;
            code /= 8;
            Triple {
                left: i / 4 == 1,
                right: i / 2 % 2 == 1,
                global: i % 2 == 1,
            }
        })
        .collect()
}
fn defect_text(ds: &[i128]) -> String {
    if ds.is_empty() {
        "EMPTY".into()
    } else {
        ds.iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join(",")
    }
}
pub fn comparison_text() -> String {
    let mut text = String::new();
    for n in 0..=5 {
        for code in 0..8u32.pow(n) {
            let r = count_gap(&traces(n, code)).unwrap();
            text += &format!(
                "{n} {code} {} {} {} {} {}\n",
                r.local,
                r.global,
                r.gap,
                r.defect_sum,
                defect_text(&r.defects)
            );
        }
    }
    text
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn e2_exhaustive_signed_counts_and_permutations() {
        for n in 0..=5 {
            for code in 0..8u32.pow(n) {
                let mut ts = traces(n, code);
                let r = count_gap(&ts).unwrap();
                assert_eq!(r.gap, r.defect_sum);
                assert!(r.defects.iter().all(|d| (-1..=1).contains(d)));
                ts.reverse();
                let rev = count_gap(&ts).unwrap();
                assert_eq!(
                    (r.local, r.global, r.gap, r.defect_sum),
                    (rev.local, rev.global, rev.gap, rev.defect_sum)
                );
                assert_eq!(
                    r.defects.iter().rev().copied().collect::<Vec<_>>(),
                    rev.defects
                );
            }
        }
    }
    #[test]
    fn e2_empty_negative_and_cancellation_boundaries() {
        assert_eq!(
            count_gap(&[]).unwrap(),
            CountGap {
                local: 0,
                global: 0,
                gap: 0,
                defect_sum: 0,
                defects: vec![]
            }
        );
        let ngd = Triple {
            left: true,
            right: true,
            global: false,
        };
        let pgd = Triple {
            left: false,
            right: false,
            global: true,
        };
        let r = count_gap(&[ngd, ngd]).unwrap();
        assert_eq!((r.local, r.global, r.gap, r.defect_sum), (2, 0, -2, -2));
        // Natural subtraction would erase this negative result.
        assert_ne!(r.gap, (r.global.saturating_sub(r.local)) as i128);
        let c = count_gap(&[ngd, pgd]).unwrap();
        assert_eq!((c.local, c.global, c.gap, c.defect_sum), (1, 1, 0, 0));
        assert_eq!(c.defects, vec![-1, 1]);
        let pos = count_gap(&[pgd, pgd]).unwrap();
        assert_eq!((pos.gap, pos.defect_sum), (2, 2));
    }
    #[test]
    fn e2_occurrence_multiplicity_and_concatenation() {
        for n in 0..=4 {
            for code in 0..8u32.pow(n) {
                let ts = traces(n, code);
                let r = count_gap(&ts).unwrap();
                let doubled: Vec<_> = ts.iter().chain(ts.iter()).copied().collect();
                let d = count_gap(&doubled).unwrap();
                assert_eq!(
                    (d.local, d.global, d.gap, d.defect_sum),
                    (2 * r.local, 2 * r.global, 2 * r.gap, 2 * r.defect_sum)
                );
                for k in 0..=ts.len() {
                    let a = count_gap(&ts[..k]).unwrap();
                    let b = count_gap(&ts[k..]).unwrap();
                    assert_eq!(
                        (
                            a.local + b.local,
                            a.global + b.global,
                            a.gap + b.gap,
                            a.defect_sum + b.defect_sum
                        ),
                        (r.local, r.global, r.gap, r.defect_sum)
                    );
                }
            }
        }
    }
    #[test]
    #[ignore = "requires pinned Lean; compares source and Omega counters against fresh independent Rust"]
    fn e2_actual_lean_comparison() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .find(|p| p.join("lakefile.toml").is_file())
            .expect("repository root containing lakefile.toml")
            .to_path_buf();
        let text = comparison_text();
        let committed =
            root.join("dag/derivations/09_information/der_9106/evidence/comparison.tsv");
        if std::env::var("OMEGA_RECORD_E2_COMPARISON").as_deref() == Ok("1") {
            std::fs::write(&committed, &text).unwrap();
        }
        assert_eq!(
            std::fs::read_to_string(committed)
                .unwrap()
                .replace("\r\n", "\n"),
            text
        );
        let fresh = root.join(".lake/e2-fresh-rust-comparison.tsv");
        std::fs::write(&fresh, &text).unwrap();
        let build = std::process::Command::new("lake")
            .args(["build", "WitnessedDifference.LggrICountGap"])
            .current_dir(&root)
            .output()
            .unwrap();
        assert!(
            build.status.success(),
            "{}{}",
            String::from_utf8_lossy(&build.stdout),
            String::from_utf8_lossy(&build.stderr)
        );
        let run = |file: &std::path::Path| {
            std::process::Command::new("lake")
                .args([
                    "env",
                    "lean",
                    "--run",
                    "fm/lean/ProofChecks/DerivationSources/N09Information/Der9106/Evidence/E2Oracle.lean",
                ])
                .arg(file)
                .current_dir(&root)
                .output()
                .unwrap()
        };
        let actual = run(&fresh);
        assert!(
            actual.status.success(),
            "{}{}",
            String::from_utf8_lossy(&actual.stdout),
            String::from_utf8_lossy(&actual.stderr)
        );
        assert_eq!(String::from_utf8(actual.stdout).unwrap().trim(),"E2 VERIFIED: 37449 samples including empty; source and Omega counts, integer gaps and pointwise sums agree");
        let rows: Vec<String> = text.lines().map(str::to_owned).collect();
        let changes = [
            ("local", 2, "0", "local count 63"),
            ("global", 3, "1", "global count 63"),
            ("gap", 4, "2", "integer gap 63"),
            ("sum", 5, "0", "defect sum 63"),
            ("pointwise", 6, "0,0", "pointwise defects 63"),
        ];
        let mut mutants = Vec::new();
        for (label, field, value, expected) in changes {
            let mut changed = rows.clone();
            let mut fields: Vec<_> = changed[63].split(' ').map(str::to_owned).collect();
            assert_ne!(fields[field], value);
            fields[field] = value.into();
            changed[63] = fields.join(" ");
            mutants.push((label, changed.join("\n") + "\n", expected));
        }
        mutants.push((
            "missing",
            rows[..rows.len() - 1].join("\n") + "\n",
            "sample coverage",
        ));
        let mut changed = rows.clone();
        changed.swap(1, 2);
        mutants.push((
            "identity",
            changed.join("\n") + "\n",
            "sample identity/order",
        ));
        for (label, text, expected) in mutants {
            let file = root.join(format!(".lake/e2-oracle-mutant-{label}.tsv"));
            std::fs::write(&file, text).unwrap();
            let result = run(&file);
            let output = format!(
                "{}{}",
                String::from_utf8_lossy(&result.stdout),
                String::from_utf8_lossy(&result.stderr)
            );
            assert!(!result.status.success(), "survived {label}");
            assert!(output.contains(expected), "{label}: {output}");
        }
    }
}
