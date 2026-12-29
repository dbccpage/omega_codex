//! E9: the exact two-rate counterexample, retaining all eight source conclusions.
use super::lggr_cancellation::Triple;
use super::lggr_signed_balance::balance;
use super::lggr_zero_gate::zero_gate;
pub const CLEAN: [Triple; 2] = [
    Triple {
        left: true,
        right: true,
        global: true,
    },
    Triple {
        left: false,
        right: false,
        global: false,
    },
];
pub const CANCELLING: [Triple; 2] = [
    Triple {
        left: true,
        right: true,
        global: false,
    },
    Triple {
        left: false,
        right: false,
        global: true,
    },
];
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Profile {
    pub length: usize,
    pub local: usize,
    pub global: usize,
    pub signed: i128,
    pub egd: usize,
    pub ngd: usize,
    pub pgd: usize,
    pub zdr: usize,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    Arithmetic,
    KernelDisagreement,
}
pub fn profile(ts: &[Triple]) -> Result<Profile, Refusal> {
    let b = balance(ts).map_err(|_| Refusal::Arithmetic)?;
    let z = zero_gate(ts).map_err(|_| Refusal::Arithmetic)?;
    if (b.ngd, b.pgd, b.zdr, b.delta_sum) != (z.ngd, z.pgd, z.zdr, z.delta_sum) {
        return Err(Refusal::KernelDisagreement);
    }
    Ok(Profile {
        length: ts.len(),
        local: b.local,
        global: b.global,
        signed: b.delta_sum,
        egd: z.count,
        ngd: b.ngd,
        pgd: b.pgd,
        zdr: b.zdr,
    })
}
/// Low four bits: equal length/local/global/signed sum. High four: different EGD/NGD/PGD/ZDR.
pub fn comparison_mask(a: Profile, b: Profile) -> u8 {
    [
        a.length == b.length,
        a.local == b.local,
        a.global == b.global,
        a.signed == b.signed,
        a.egd != b.egd,
        a.ngd != b.ngd,
        a.pgd != b.pgd,
        a.zdr != b.zdr,
    ]
    .into_iter()
    .enumerate()
    .fold(0, |s, (i, b)| s | ((b as u8) << i))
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
fn profile_text(p: Profile) -> String {
    format!(
        "{} {} {} {} {} {} {} {}",
        p.length, p.local, p.global, p.signed, p.egd, p.ngd, p.pgd, p.zdr
    )
}
pub fn named_fixture_text() -> String {
    let trace = |t: &Triple| {
        format!(
            "{}{}{}",
            u8::from(t.left),
            u8::from(t.right),
            u8::from(t.global)
        )
    };
    format!(
        "clean {} {}\ncancelling {} {}\n",
        trace(&CLEAN[0]),
        trace(&CLEAN[1]),
        trace(&CANCELLING[0]),
        trace(&CANCELLING[1])
    )
}
pub fn comparison_text() -> String {
    let mut text = String::new();
    let mut profiles = Vec::new();
    for n in 0..=2 {
        for code in 0..8u32.pow(n) {
            let p = profile(&sample(n, code)).unwrap();
            text += &format!("S {} {code} {}\n", profiles.len(), profile_text(p));
            profiles.push(p);
        }
    }
    for (i, a) in profiles.iter().enumerate() {
        for (j, b) in profiles.iter().enumerate() {
            text += &format!("P {i} {j} {}\n", comparison_mask(*a, *b));
        }
    }
    text
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn e9_exact_published_fixture_and_all_eight_conclusions() {
        let clean = profile(&CLEAN).unwrap();
        let cancel = profile(&CANCELLING).unwrap();
        assert_eq!(
            clean,
            Profile {
                length: 2,
                local: 1,
                global: 1,
                signed: 0,
                egd: 0,
                ngd: 0,
                pgd: 0,
                zdr: 2
            }
        );
        assert_eq!(
            cancel,
            Profile {
                length: 2,
                local: 1,
                global: 1,
                signed: 0,
                egd: 2,
                ngd: 1,
                pgd: 1,
                zdr: 0
            }
        );
        assert_eq!(comparison_mask(clean, cancel), 255);
        assert_eq!(comparison_mask(cancel, clean), 255);
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .find(|p| p.join("lakefile.toml").is_file())
            .expect("repository root containing lakefile.toml")
            .to_path_buf();
        assert_eq!(
            std::fs::read_to_string(
                root.join("dag/derivations/09_information/der_9113/evidence/fixture.tsv")
            )
            .unwrap()
            .replace("\r\n", "\n"),
            named_fixture_text()
        );
        assert_eq!(sample(2, 7), CLEAN);
        assert_eq!(sample(2, 14), CANCELLING);
    }
    #[test]
    fn e9_exhaustive_complete_and_partial_collisions() {
        let mut ps = Vec::new();
        for n in 0..=2 {
            for code in 0..8u32.pow(n) {
                ps.push(profile(&sample(n, code)).unwrap());
            }
        }
        assert_eq!(ps.len(), 73);
        let mut pairs = 0;
        let mut witnesses = 0;
        let mut equal_dashboards = 0;
        for a in &ps {
            for b in &ps {
                let m = comparison_mask(*a, *b);
                if m == 255 {
                    witnesses += 1;
                    assert_eq!((a.length, b.length, a.signed, b.signed), (2, 2, 0, 0));
                    assert!(matches!((a.egd, b.egd), (0, 2) | (2, 0)));
                }
                if m & 15 == 15 {
                    equal_dashboards += 1;
                }
                assert_eq!(m, comparison_mask(*b, *a));
                pairs += 1;
            }
        }
        assert_eq!((pairs, witnesses, equal_dashboards), (5329, 72, 729));
    }
    #[test]
    fn e9_empty_reversal_duplicates_and_partial_masks() {
        let empty = profile(&[]).unwrap();
        assert_eq!(comparison_mask(empty, empty), 15);
        assert_eq!(
            comparison_mask(profile(&[point(0)]).unwrap(), profile(&[point(7)]).unwrap()),
            9
        );
        assert_eq!(
            profile(&[point(7), point(0)]).unwrap(),
            profile(&[point(0), point(7)]).unwrap()
        );
        let doubled_clean = CLEAN
            .iter()
            .chain(CLEAN.iter())
            .copied()
            .collect::<Vec<_>>();
        let doubled_cancel = CANCELLING
            .iter()
            .chain(CANCELLING.iter())
            .copied()
            .collect::<Vec<_>>();
        let c = profile(&doubled_clean).unwrap();
        let d = profile(&doubled_cancel).unwrap();
        assert_eq!((c.length, c.local, c.global, c.egd, c.zdr), (4, 2, 2, 0, 4));
        assert_eq!(
            (d.length, d.local, d.global, d.egd, d.ngd, d.pgd),
            (4, 2, 2, 4, 2, 2)
        );
        assert_eq!(comparison_mask(c, d), 255);
        let neg = profile(&[point(6)]).unwrap();
        assert_eq!(
            (neg.length, neg.local, neg.global, neg.signed, neg.egd, neg.ngd, neg.pgd, neg.zdr),
            (1, 1, 0, -1, 1, 1, 0, 0)
        );
    }
    #[test]
    #[ignore = "requires pinned Lean; compares actual counts and all eight conclusions"]
    fn e9_actual_lean_comparison() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .find(|p| p.join("lakefile.toml").is_file())
            .expect("repository root containing lakefile.toml")
            .to_path_buf();
        let text = comparison_text();
        let saved = root.join("dag/derivations/09_information/der_9113/evidence/comparison.tsv");
        if std::env::var("OMEGA_RECORD_E9").as_deref() == Ok("1") {
            std::fs::write(&saved, &text).unwrap();
        }
        assert_eq!(
            std::fs::read_to_string(&saved)
                .unwrap()
                .replace("\r\n", "\n"),
            text
        );
        let fresh = root.join(".lake/e9-fresh-rust-comparison.tsv");
        std::fs::write(&fresh, &text).unwrap();
        let build = std::process::Command::new("lake")
            .args(["build", "WitnessedDifference.LggrITwoRateDashboard"])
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
                    "fm/lean/ProofChecks/DerivationSources/N09Information/Der9113/Evidence/E9Oracle.lean",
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
        assert_eq!(String::from_utf8(good.stdout).unwrap().trim(),"E9 VERIFIED: 73 source/Omega profiles and 5329 ordered pairs; 72 complete witnesses, 729 equal dashboards; exact two-list fixture and all eight conjuncts retained");
        let rows: Vec<_> = text.lines().map(str::to_owned).collect();
        let mut mutants = Vec::new();
        for (label, row, field, value) in [
            ("clean_egd", 16, 7, "1"),
            ("cancel_ngd", 23, 8, "0"),
            ("cancel_pgd", 23, 9, "0"),
            ("clean_zdr", 16, 10, "0"),
            ("negative_sign", 7, 6, "0"),
        ] {
            let mut altered = rows.clone();
            let mut fields: Vec<_> = altered[row].split(' ').map(str::to_owned).collect();
            assert_ne!(fields[field], value);
            fields[field] = value.into();
            altered[row] = fields.join(" ");
            mutants.push((
                label.to_owned(),
                altered.join("\n") + "\n",
                "source profile",
            ));
        }
        let witness = 73 + 16 * 73 + 23;
        for bit in 0..8 {
            let mut altered = rows.clone();
            assert_eq!(altered[witness], "P 16 23 255");
            altered[witness] = format!("P 16 23 {}", 255u8 ^ (1 << bit));
            mutants.push((
                format!("missing_conjunct_{bit}"),
                altered.join("\n") + "\n",
                "eight-conjunct mask",
            ));
        }
        mutants.push((
            "missing_coverage".into(),
            rows[..rows.len() - 1].join("\n") + "\n",
            "sample and pair coverage",
        ));
        let mut altered = rows.clone();
        altered.swap(0, 1);
        mutants.push((
            "profile_identity".into(),
            altered.join("\n") + "\n",
            "profile identity/order",
        ));
        let mut altered = rows.clone();
        altered.swap(73, 74);
        mutants.push((
            "pair_identity".into(),
            altered.join("\n") + "\n",
            "pair identity/order",
        ));
        assert_eq!(mutants.len(), 16);
        for (label, text, expected) in mutants {
            let p = root.join(format!(".lake/e9-mutant-{label}.tsv"));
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
