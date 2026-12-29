//! E4: exact finite local quotient and both failed readouts.
//! Source enumeration is 000..111; target enumeration is reversed deliberately.
use super::lggr_cancellation::{delta, Triple};
use crate::spine::distinction::{unary_congruent, unary_factor, FinKernel, Rel};

pub fn source_point(i: usize) -> Triple {
    assert!(i < 8);
    Triple {
        left: i & 4 != 0,
        right: i & 2 != 0,
        global: i & 1 != 0,
    }
}
pub fn target_point(i: usize) -> Triple {
    source_point(7 - i)
}
pub fn source_kernel() -> FinKernel {
    let product = |i| {
        let t = source_point(i);
        u8::from(t.left) * u8::from(t.right)
    };
    FinKernel {
        n: 8,
        delta: (0..8)
            .map(|i| (0..8).map(|j| u8::from(product(i) == product(j))).collect())
            .collect(),
        zero: vec![false, true],
    }
}
pub fn target_setoid() -> Rel {
    Rel::from_fn(8, |i, j| {
        let x = target_point(i);
        let y = target_point(j);
        (x.left && x.right) == (y.left && y.right)
    })
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InvalidClass;
pub fn to_target_class(label: usize) -> Result<usize, InvalidClass> {
    let s = source_kernel();
    if label >= 8 || s.class_of(label) != label {
        return Err(InvalidClass);
    }
    Ok(target_setoid().class_label(7 - label))
}
pub fn to_source_class(label: usize) -> Result<usize, InvalidClass> {
    let t = target_setoid();
    if label >= 8 || t.class_label(label) != label {
        return Err(InvalidClass);
    }
    Ok(source_kernel().class_of(7 - label))
}
fn values(base: u32, mut code: u32) -> Vec<u8> {
    (0..8)
        .map(|_| {
            let v = (code % base) as u8;
            code /= base;
            v
        })
        .collect()
}
fn decisions(v: &[u8]) -> [bool; 4] {
    let s = source_kernel().zero_rel();
    let t = target_setoid();
    let reversed: Vec<_> = v.iter().rev().copied().collect();
    [
        unary_congruent(s, v),
        unary_factor(s, v).is_some(),
        unary_congruent(t, &reversed),
        unary_factor(t, &reversed).is_some(),
    ]
}
fn bit(b: bool) -> u8 {
    u8::from(b)
}
pub fn comparison_text() -> String {
    let s = source_kernel();
    let t = target_setoid();
    let mut out = String::new();
    for i in 0..8 {
        let x = source_point(i);
        let sc = s.class_of(i);
        let tc = t.class_label(7 - i);
        out += &format!(
            "C {i} {} {sc} {tc} {} {} {} {} {}\n",
            7 - i,
            to_source_class(to_target_class(sc).unwrap()).unwrap(),
            to_target_class(to_source_class(tc).unwrap()).unwrap(),
            bit(x.left && x.right),
            bit(x.global),
            delta(x)
        );
    }
    for i in 0..8 {
        for j in 0..8 {
            out += &format!(
                "P {i} {j} {} {} {} {}\n",
                bit(s.zero_rel().holds(i, j)),
                bit(t.holds(7 - i, 7 - j)),
                bit(s.class_of(i) == s.class_of(j)),
                bit(t.class_label(7 - i) == t.class_label(7 - j))
            );
        }
    }
    for (tag, base) in [("B", 2u32), ("D", 3u32)] {
        for code in 0..base.pow(8) {
            let ds = decisions(&values(base, code));
            out += &format!(
                "{tag} {code} {} {} {} {}\n",
                bit(ds[0]),
                bit(ds[1]),
                bit(ds[2]),
                bit(ds[3])
            );
        }
    }
    out
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn e4_exact_kernel_classes_and_readouts() {
        let k = source_kernel();
        let t = target_setoid();
        assert!(k.laws_hold());
        assert!(t.is_equivalence());
        assert_eq!(k.class_count(), 2);
        assert_eq!(t.class_count(), 2);
        assert_eq!((k.class_of(7), k.class_of(6)), (6, 6));
        assert_eq!((t.class_label(0), t.class_label(1)), (0, 0));
        assert_eq!((delta(source_point(7)), delta(source_point(6))), (0, -1));
        let local: Vec<_> = (0..8)
            .map(|i| {
                let x = source_point(i);
                bit(x.left && x.right)
            })
            .collect();
        let global: Vec<_> = (0..8).map(|i| bit(source_point(i).global)).collect();
        // +1 is an injective encoding of {-1,0,1}, never a signed-to-unsigned cast.
        let defects: Vec<_> = (0..8).map(|i| (delta(source_point(i)) + 1) as u8).collect();
        assert_eq!(decisions(&local), [true; 4]);
        assert_eq!(decisions(&global), [false; 4]);
        assert_eq!(decisions(&defects), [false; 4]);
        assert_eq!((to_target_class(0), to_target_class(6)), (Ok(2), Ok(0)));
        assert_eq!((to_source_class(0), to_source_class(2)), (Ok(6), Ok(0)));
    }
    #[test]
    fn e4_adapter_retains_every_pair_and_refuses_nonclasses() {
        let k = source_kernel();
        let t = target_setoid();
        for i in 0..8 {
            for j in 0..8 {
                assert_eq!(k.zero_rel().holds(i, j), t.holds(7 - i, 7 - j));
                assert_eq!(
                    to_target_class(k.class_of(i)).unwrap()
                        == to_target_class(k.class_of(j)).unwrap(),
                    k.zero_rel().holds(i, j)
                );
            }
            let sc = k.class_of(i);
            let tc = t.class_label(i);
            assert_eq!(to_source_class(to_target_class(sc).unwrap()), Ok(sc));
            assert_eq!(to_target_class(to_source_class(tc).unwrap()), Ok(tc));
        }
        for i in 0..=9 {
            assert_eq!(to_target_class(i).is_ok(), [0, 6].contains(&i));
            assert_eq!(to_source_class(i).is_ok(), [0, 2].contains(&i));
        }
        // Replacing the local-only relation with full triple identity changes the quotient.
        assert_eq!(Rel::identity(8).class_count(), 8);
        assert!(unary_factor(
            Rel::identity(8),
            &(0..8)
                .map(|i| bit(source_point(i).global))
                .collect::<Vec<_>>()
        )
        .is_some());
    }
    #[test]
    fn e4_all_boolean_and_signed_readouts() {
        for (base, expected) in [(2u32, 4), (3u32, 9)] {
            let mut count = 0;
            for code in 0..base.pow(8) {
                let ds = decisions(&values(base, code));
                assert!(ds.iter().all(|x| *x == ds[0]));
                count += usize::from(ds[0]);
            }
            assert_eq!(count, expected);
        }
    }
    #[test]
    #[ignore = "requires pinned Lean; runs actual quotient maps and readout comparison"]
    fn e4_actual_lean_comparison() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .find(|p| p.join("lakefile.toml").is_file())
            .expect("repository root containing lakefile.toml")
            .to_path_buf();
        let text = comparison_text();
        let committed =
            root.join("dag/derivations/09_information/der_9108/evidence/comparison.tsv");
        if std::env::var("OMEGA_RECORD_E4_COMPARISON").as_deref() == Ok("1") {
            std::fs::write(&committed, &text).unwrap();
        }
        assert_eq!(
            std::fs::read_to_string(committed)
                .unwrap()
                .replace("\r\n", "\n"),
            text
        );
        let fresh = root.join(".lake/e4-fresh-rust-comparison.tsv");
        std::fs::write(&fresh, &text).unwrap();
        let build = std::process::Command::new("lake")
            .args(["build", "WitnessedDifference.LggrILocalQuotient"])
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
                    "fm/lean/ProofChecks/DerivationSources/N09Information/Der9108/Evidence/E4Oracle.lean",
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
        assert_eq!(String::from_utf8(good.stdout).unwrap().trim(),"E4 VERIFIED: 8 carriers; 64 pairs; 256 Boolean and 6561 ternary readouts; actual quotient maps checked");
        let rows: Vec<String> = text.lines().map(str::to_owned).collect();
        let mut mutants = Vec::new();
        for (label, row, field, value, expected) in [
            ("source_class", 7, 3, "0", "source class"),
            ("target_class", 7, 4, "2", "target class"),
            ("source_roundtrip", 7, 5, "0", "source roundtrip"),
            ("global", 7, 8, "0", "global readout"),
            ("delta", 6, 9, "0", "signed readout"),
            ("relation", 8 + 7 * 8 + 6, 3, "0", "pair relation"),
            ("factor", 72, 3, "0", "factor decision"),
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
            "row coverage",
        ));
        let mut changed = rows.clone();
        changed.swap(0, 1);
        mutants.push(("identity", changed.join("\n") + "\n", "carrier identity"));
        for (label, text, expected) in mutants {
            let p = root.join(format!(".lake/e4-oracle-mutant-{label}.tsv"));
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
