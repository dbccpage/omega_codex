//! E5: all three arithmetic defect classes and their Boolean normal forms.
use super::lggr_cancellation::Triple;
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NormalForms {
    pub local_product: i8,
    pub defect: i8,
    pub arithmetic: [bool; 3],
    pub semantic: [bool; 3],
}
pub fn normal_forms(t: Triple) -> NormalForms {
    let local_product = i8::from(t.left) * i8::from(t.right);
    let defect = i8::from(t.global) - local_product;
    let arithmetic = [defect == -1, defect == 1, defect == 0];
    let local = t.left && t.right;
    let semantic = [local && !t.global, !local && t.global, t.global == local];
    NormalForms {
        local_product,
        defect,
        arithmetic,
        semantic,
    }
}
fn point(i: usize) -> Triple {
    assert!(i < 8);
    Triple {
        left: i & 4 != 0,
        right: i & 2 != 0,
        global: i & 1 != 0,
    }
}
fn bit(b: bool) -> u8 {
    u8::from(b)
}
pub fn comparison_text() -> String {
    let mut text = String::new();
    for i in 0..8 {
        let t = point(i);
        let r = normal_forms(t);
        text += &format!(
            "{i} {} {} {} {} {} {} {} {} {} {} {}\n",
            bit(t.left),
            bit(t.right),
            bit(t.global),
            r.local_product,
            r.defect,
            bit(r.arithmetic[0]),
            bit(r.arithmetic[1]),
            bit(r.arithmetic[2]),
            bit(r.semantic[0]),
            bit(r.semantic[1]),
            bit(r.semantic[2])
        );
    }
    text
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn e5_complete_truth_table() {
        let expected = [
            (0, 0, [false, false, true]),
            (0, 1, [false, true, false]),
            (0, 0, [false, false, true]),
            (0, 1, [false, true, false]),
            (0, 0, [false, false, true]),
            (0, 1, [false, true, false]),
            (1, -1, [true, false, false]),
            (1, 0, [false, false, true]),
        ];
        let mut totals = [0; 3];
        for (i, (lp, d, cls)) in expected.into_iter().enumerate() {
            let r = normal_forms(point(i));
            assert_eq!(r.local_product, lp);
            assert_eq!(r.defect, d);
            assert_eq!(r.arithmetic, cls);
            assert_eq!(r.semantic, cls);
            assert_eq!(r.arithmetic.iter().filter(|x| **x).count(), 1);
            for k in 0..3 {
                totals[k] += usize::from(cls[k]);
            }
        }
        assert_eq!(totals, [1, 3, 4]);
    }
    #[test]
    fn e5_semantic_boundaries() {
        // A global failure need not be NGD; both local verdicts must pass.
        for i in [0, 2, 4] {
            assert!(!point(i).global);
            assert!(!normal_forms(point(i)).semantic[0]);
            assert!(normal_forms(point(i)).semantic[2]);
        }
        // PGD includes either mixed local pair; it does not require both locals false.
        for i in [1, 3, 5] {
            assert!(normal_forms(point(i)).semantic[1]);
        }
        // Zero defect includes all-green and local-red/global-red cases.
        assert!(normal_forms(point(7)).semantic[2]);
        assert!(normal_forms(point(0)).semantic[2]);
        assert!(!normal_forms(point(6)).semantic[2]);
        // Conjunction cannot be replaced by disjunction.
        let mixed = point(4);
        assert!(mixed.left || mixed.right);
        assert_eq!(normal_forms(mixed).local_product, 0);
    }
    #[test]
    #[ignore = "requires pinned Lean; compares every source and current Omega predicate"]
    fn e5_actual_lean_comparison() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .find(|p| p.join("lakefile.toml").is_file())
            .expect("repository root containing lakefile.toml")
            .to_path_buf();
        let text = comparison_text();
        let committed =
            root.join("dag/derivations/09_information/der_9109/evidence/comparison.tsv");
        if std::env::var("OMEGA_RECORD_E5_COMPARISON").as_deref() == Ok("1") {
            std::fs::write(&committed, &text).unwrap();
        }
        assert_eq!(
            std::fs::read_to_string(committed)
                .unwrap()
                .replace("\r\n", "\n"),
            text
        );
        let fresh = root.join(".lake/e5-fresh-rust-comparison.tsv");
        std::fs::write(&fresh, &text).unwrap();
        let build = std::process::Command::new("lake")
            .args(["build", "WitnessedDifference.LggrINormalForms"])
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
                    "fm/lean/ProofChecks/DerivationSources/N09Information/Der9109/Evidence/E5Oracle.lean",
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
        assert_eq!(String::from_utf8(good.stdout).unwrap().trim(),"E5 VERIFIED: all 8 Boolean triples; source/Omega predicates, signed classes and three semantic equivalences checked");
        let rows: Vec<String> = text.lines().map(str::to_owned).collect();
        let mut mutants = Vec::new();
        for (label, row, field, value, expected) in [
            ("local_or", 4, 4, "1", "local product"),
            ("signed", 6, 5, "0", "signed defect"),
            ("ngd_as_global_failure", 0, 6, "1", "NGD class"),
            ("pgd_requires_two_red", 5, 7, "0", "PGD class"),
            ("zdr_only_all_green", 0, 8, "0", "ZDR class"),
            ("ngd_semantics", 6, 9, "0", "NGD semantics"),
        ] {
            let mut changed = rows.clone();
            let mut fields: Vec<_> = changed[row].split(' ').map(str::to_owned).collect();
            assert_ne!(fields[field], value);
            fields[field] = value.into();
            changed[row] = fields.join(" ");
            mutants.push((label, changed.join("\n") + "\n", expected));
        }
        mutants.push(("missing", rows[..7].join("\n") + "\n", "row coverage"));
        let mut swapped = rows.clone();
        swapped.swap(0, 1);
        mutants.push(("identity", swapped.join("\n") + "\n", "row identity"));
        for (label, text, expected) in mutants {
            let p = root.join(format!(".lake/e5-mutant-{label}.tsv"));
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
