//! LGGR I E3: retain all five witness conditions and both exact source/Omega fixtures.
use super::lggr_cancellation::Triple;
use super::lggr_count_gap::{count_gap, Refusal};
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Dashboard {
    pub size: usize,
    pub local: usize,
    pub global: usize,
    pub ngd: usize,
    pub signed: i128,
}
pub fn dashboard(ts: &[Triple]) -> Result<Dashboard, Refusal> {
    let counts = count_gap(ts)?;
    let ngd = ts.iter().filter(|t| t.left && t.right && !t.global).count();
    Ok(Dashboard {
        size: ts.len(),
        local: counts.local,
        global: counts.global,
        ngd,
        signed: counts.defect_sum,
    })
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Comparison {
    pub left: Dashboard,
    pub right: Dashboard,
    pub conditions: [bool; 5],
}
impl Comparison {
    pub fn is_full_witness(&self) -> bool {
        self.conditions.iter().all(|b| *b)
    }
}
pub fn compare(a: &[Triple], b: &[Triple]) -> Result<Comparison, Refusal> {
    let left = dashboard(a)?;
    let right = dashboard(b)?;
    let conditions = [
        left.local == right.local,
        left.size == right.size,
        left.global != right.global,
        left.ngd != right.ngd,
        left.signed != right.signed,
    ];
    Ok(Comparison {
        left,
        right,
        conditions,
    })
}
pub const SOURCE_ALL_GREEN: [Triple; 1] = [Triple {
    left: true,
    right: true,
    global: true,
}];
pub const SOURCE_LGGR: [Triple; 1] = [Triple {
    left: true,
    right: true,
    global: false,
}];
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
fn bits(bs: [bool; 5]) -> String {
    bs.into_iter().map(|b| if b { '1' } else { '0' }).collect()
}
pub fn comparison_text() -> String {
    let mut text = String::new();
    for n in 0..=2 {
        for c in 0..8u32.pow(n) {
            for m in 0..=2 {
                for d in 0..8u32.pow(m) {
                    let r = compare(&traces(n, c), &traces(m, d)).unwrap();
                    let a = r.left;
                    let b = r.right;
                    text += &format!(
                        "{n} {c} {m} {d} {} {} {} {} {} {} {} {} {}\n",
                        a.local,
                        a.global,
                        a.ngd,
                        a.signed,
                        b.local,
                        b.global,
                        b.ngd,
                        b.signed,
                        bits(r.conditions)
                    );
                }
            }
        }
    }
    text
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn e3_exact_source_and_omega_fixtures() {
        let source = compare(&SOURCE_ALL_GREEN, &SOURCE_LGGR).unwrap();
        assert_eq!(
            source.left,
            Dashboard {
                size: 1,
                local: 1,
                global: 1,
                ngd: 0,
                signed: 0
            }
        );
        assert_eq!(
            source.right,
            Dashboard {
                size: 1,
                local: 1,
                global: 0,
                ngd: 1,
                signed: -1
            }
        );
        assert_eq!(source.conditions, [true; 5]);
        assert!(source.is_full_witness());
        let omega_a = [SOURCE_ALL_GREEN[0], SOURCE_LGGR[0]];
        let omega_b = [SOURCE_ALL_GREEN[0], SOURCE_ALL_GREEN[0]];
        let current = compare(&omega_a, &omega_b).unwrap();
        assert_eq!(
            current.left,
            Dashboard {
                size: 2,
                local: 2,
                global: 1,
                ngd: 1,
                signed: -1
            }
        );
        assert_eq!(
            current.right,
            Dashboard {
                size: 2,
                local: 2,
                global: 2,
                ngd: 0,
                signed: 0
            }
        );
        assert!(current.is_full_witness());
        assert_ne!(source.left.size, current.left.size);
    }
    #[test]
    fn e3_partial_collisions_do_not_erase_missing_conjuncts() {
        let empty = compare(&[], &[]).unwrap();
        assert_eq!(empty.conditions, [true, true, false, false, false]);
        assert!(!empty.is_full_witness());
        // Local-red triples can differ globally while both NGD counts stay zero.
        let partial = compare(&traces(1, 0), &traces(1, 1)).unwrap();
        assert_eq!(partial.conditions, [true, true, true, false, true]);
        assert!(!partial.is_full_witness());
        let longer = [
            SOURCE_LGGR[0],
            Triple {
                left: false,
                right: false,
                global: false,
            },
        ];
        let wrong_size = compare(&SOURCE_ALL_GREEN, &longer).unwrap();
        assert_eq!(wrong_size.conditions, [true, false, true, true, true]);
        assert!(!wrong_size.is_full_witness());
        let wrong_local = compare(&traces(1, 0), &SOURCE_LGGR).unwrap();
        assert!(!wrong_local.conditions[0]);
        assert!(!wrong_local.is_full_witness());
        assert!(!compare(&SOURCE_ALL_GREEN, &SOURCE_ALL_GREEN)
            .unwrap()
            .is_full_witness());
    }
    #[test]
    fn e3_exhaustive_order_and_occurrence_retention() {
        for n in 0..=2 {
            for c in 0..8u32.pow(n) {
                for m in 0..=2 {
                    for d in 0..8u32.pow(m) {
                        let mut a = traces(n, c);
                        let mut b = traces(m, d);
                        let r = compare(&a, &b).unwrap();
                        let swap = compare(&b, &a).unwrap();
                        assert_eq!(r.conditions, swap.conditions);
                        assert_eq!(r.left, swap.right);
                        a.reverse();
                        b.reverse();
                        assert_eq!(compare(&a, &b).unwrap(), r);
                        let aa: Vec<_> = a.iter().chain(a.iter()).copied().collect();
                        let doubled = dashboard(&aa).unwrap();
                        assert_eq!(
                            doubled,
                            Dashboard {
                                size: 2 * r.left.size,
                                local: 2 * r.left.local,
                                global: 2 * r.left.global,
                                ngd: 2 * r.left.ngd,
                                signed: 2 * r.left.signed
                            }
                        );
                    }
                }
            }
        }
    }
    #[test]
    #[ignore = "requires pinned Lean; compares complete source/Omega dashboards and every witness condition"]
    fn e3_actual_lean_comparison() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .find(|p| p.join("lakefile.toml").is_file())
            .expect("repository root containing lakefile.toml")
            .to_path_buf();
        let text = comparison_text();
        let committed =
            root.join("dag/derivations/09_information/der_9107/evidence/comparison.tsv");
        if std::env::var("OMEGA_RECORD_E3_COMPARISON").as_deref() == Ok("1") {
            std::fs::write(&committed, &text).unwrap();
        }
        assert_eq!(
            std::fs::read_to_string(committed)
                .unwrap()
                .replace("\r\n", "\n"),
            text
        );
        let fresh = root.join(".lake/e3-fresh-rust-comparison.tsv");
        std::fs::write(&fresh, &text).unwrap();
        let build = std::process::Command::new("lake")
            .args(["build", "WitnessedDifference.LggrILocalDashboard"])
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
                    "fm/lean/ProofChecks/DerivationSources/N09Information/Der9107/Evidence/E3Oracle.lean",
                ])
                .arg(p)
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
        assert_eq!(
            String::from_utf8(actual.stdout).unwrap().trim(),
            "E3 VERIFIED: 5329 sample pairs; all five conditions and both exact fixtures checked"
        );
        let rows: Vec<String> = text.lines().map(str::to_owned).collect();
        let row = rows.iter().position(|x| x.starts_with("1 7 1 6 ")).unwrap();
        let changes = [
            ("local", 4, "0", "left local"),
            ("global", 5, "0", "left global"),
            ("ngd", 10, "0", "right NGD"),
            ("delta", 11, "0", "right delta"),
            ("conditions", 12, "11000", "five conditions"),
        ];
        let mut mutants = Vec::new();
        for (label, field, value, expected) in changes {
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
            "pair coverage",
        ));
        let mut changed = rows.clone();
        changed.swap(0, 1);
        mutants.push(("identity", changed.join("\n") + "\n", "pair identity/order"));
        for (label, text, expected) in mutants {
            let file = root.join(format!(".lake/e3-oracle-mutant-{label}.tsv"));
            std::fs::write(&file, text).unwrap();
            let bad = run(&file);
            let output = format!(
                "{}{}",
                String::from_utf8_lossy(&bad.stdout),
                String::from_utf8_lossy(&bad.stderr)
            );
            assert!(!bad.status.success(), "survived {label}");
            assert!(output.contains(expected), "{label}: {output}");
        }
    }
}
