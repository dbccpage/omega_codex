//! E16: exact diagnostic keys, exhaustive finite refusals and the four-class quotient.
use super::lggr_cancellation::Triple;
use super::lggr_diagnostic_quotient::{source_kernel, target_setoid, to_target_class};
use super::lggr_local_quotient::{source_point, target_point};
use crate::spine::distinction::{unary_factor, Rel};
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    Alphabet,
    Shape,
    Value,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KeyReport {
    pub congruent: bool,
    pub exact: bool,
    pub collision: Option<(usize, usize)>,
    pub split: Option<(usize, usize)>,
}
pub fn key4(t: Triple) -> u8 {
    2 * u8::from(t.left && t.right) + u8::from(t.global)
}
pub fn representative(k: u8) -> Option<usize> {
    match k {
        0 => Some(0),
        1 => Some(1),
        2 => Some(6),
        3 => Some(7),
        _ => None,
    }
}
fn analyze_relation(s: &Rel, v: &[u8]) -> KeyReport {
    let mut collision = None;
    let mut split = None;
    for i in 0..8 {
        for j in 0..8 {
            if v[i] == v[j] && !s.holds(i, j) && collision.is_none() {
                collision = Some((i, j));
            }
            if v[i] != v[j] && s.holds(i, j) && split.is_none() {
                split = Some((i, j));
            }
        }
    }
    KeyReport {
        congruent: split.is_none(),
        exact: split.is_none() && collision.is_none(),
        collision,
        split,
    }
}
pub fn analyze_key(alphabet: u8, values: &[u8]) -> Result<KeyReport, Refusal> {
    if !(2..=4).contains(&alphabet) {
        return Err(Refusal::Alphabet);
    }
    if values.len() != 8 {
        return Err(Refusal::Shape);
    }
    if values.iter().any(|v| *v >= alphabet) {
        return Err(Refusal::Value);
    }
    Ok(analyze_relation(&source_kernel().zero_rel(), values))
}
fn digits(base: u8, mut code: u32, n: usize) -> Vec<u8> {
    (0..n)
        .map(|_| {
            let d = (code % u32::from(base)) as u8;
            code /= u32::from(base);
            d
        })
        .collect()
}
pub fn bool_witness(values: &[u8]) -> Result<(usize, usize), Refusal> {
    analyze_key(2, values)?;
    for (i, j) in [(7, 6), (7, 0), (6, 0)] {
        if values[i] == values[j] {
            return Ok((i, j));
        }
    }
    unreachable!("three Boolean values must contain a repeated value")
}
pub fn exhaustive_census(base: u8) -> Result<(u32, u32, u32), Refusal> {
    if !(2..=4).contains(&base) {
        return Err(Refusal::Alphabet);
    }
    let s = source_kernel().zero_rel();
    let t = target_setoid();
    let mut congruent = 0;
    let mut exact = 0;
    let total = u32::from(base).pow(8);
    for code in 0..total {
        let v = digits(base, code, 8);
        let r = analyze_relation(&s, &v);
        let reversed: Vec<_> = v.iter().rev().copied().collect();
        let tr = analyze_relation(&t, &reversed);
        assert_eq!((r.congruent, r.exact), (tr.congruent, tr.exact));
        if r.congruent {
            congruent += 1;
            let f = unary_factor(s.clone(), &v).unwrap();
            for i in 0..8 {
                assert_eq!(f[s.class_label(i)], Some(v[i]));
            }
        }
        if r.exact {
            exact += 1;
        }
    }
    Ok((total, congruent, exact))
}
fn b(v: bool) -> u8 {
    u8::from(v)
}
pub fn comparison_text() -> String {
    let s = source_kernel();
    let t = target_setoid();
    let sv: Vec<_> = (0..8).map(|i| key4(source_point(i))).collect();
    let tv: Vec<_> = (0..8).map(|i| key4(target_point(i))).collect();
    let sf = unary_factor(s.zero_rel(), &sv).unwrap();
    let tf = unary_factor(t.clone(), &tv).unwrap();
    let mut out = String::new();
    for i in 0..8 {
        let x = source_point(i);
        let sc = s.class_of(i);
        let tc = t.class_label(7 - i);
        out += &format!(
            "C {i} {} {} {} {} {} {} {sc} {tc}\n",
            7 - i,
            b(x.left && x.right),
            b(x.global),
            sv[i],
            sf[sc].unwrap(),
            tf[tc].unwrap()
        );
    }
    for i in 0..8 {
        for j in 0..8 {
            out += &format!(
                "P {i} {j} {} {} {} {} {}\n",
                b(s.zero_rel().holds(i, j)),
                b(t.holds(7 - i, 7 - j)),
                b(sv[i] == sv[j]),
                b(s.class_of(i) == s.class_of(j)),
                b(t.class_label(7 - i) == t.class_label(7 - j))
            );
        }
    }
    for k in 0..4 {
        let i = representative(k).unwrap();
        let sc = s.class_of(i);
        let tc = to_target_class(sc).unwrap();
        out += &format!(
            "Q {k} {i} {sc} {tc} {} {}\n",
            sf[sc].unwrap(),
            tf[tc].unwrap()
        );
    }
    for code in 0..256 {
        let v = digits(2, code, 8);
        let r = analyze_key(2, &v).unwrap();
        let rev: Vec<_> = v.iter().rev().copied().collect();
        let tr = analyze_relation(&t, &rev);
        let (i, j) = bool_witness(&v).unwrap();
        out += &format!(
            "B {code} {} {} {i} {j} {} {} {} {}\n",
            b(r.congruent),
            b(tr.congruent),
            v[i],
            v[j],
            sv[i],
            sv[j]
        );
    }
    for base in [2u8, 3, 4] {
        for code in 0..u32::from(base).pow(4) {
            let qv = digits(base, code, 4);
            let v: Vec<_> = sv.iter().map(|k| qv[usize::from(*k)]).collect();
            let rev: Vec<_> = v.iter().rev().copied().collect();
            let sf = unary_factor(s.zero_rel(), &v).unwrap();
            let tf = unary_factor(t.clone(), &rev).unwrap();
            let exact = analyze_relation(&s.zero_rel(), &v).exact;
            out += &format!("D {base} {code} {}", b(exact));
            for k in 0..4 {
                out += &format!(" {}", sf[s.class_of(representative(k).unwrap())].unwrap());
            }
            for k in 0..4 {
                out += &format!(
                    " {}",
                    tf[t.class_label(7 - representative(k).unwrap())].unwrap()
                );
            }
            out.push('\n');
        }
    }
    for base in [2u8, 3, 4] {
        let (total, congruent, exact) = exhaustive_census(base).unwrap();
        out += &format!("S {base} {total} {congruent} {exact}\n");
    }
    out
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn e16_every_key_and_named_bool_witness() {
        for (base, total, congruent, exact) in
            [(2, 256, 16, 0), (3, 6561, 81, 0), (4, 65536, 256, 24)]
        {
            assert_eq!(exhaustive_census(base), Ok((total, congruent, exact)));
        }
        for code in 0..256 {
            let v = digits(2, code, 8);
            let (i, j) = bool_witness(&v).unwrap();
            assert!([(7, 6), (7, 0), (6, 0)].contains(&(i, j)));
            assert_eq!(v[i], v[j]);
            let x = source_point(i);
            let y = source_point(j);
            assert_ne!((x.left && x.right, x.global), (y.left && y.right, y.global));
        }
        let mut fibers = [0; 4];
        for i in 0..8 {
            let x = source_point(i);
            let k = key4(x);
            fibers[usize::from(k)] += 1;
            let r = source_point(representative(k).unwrap());
            assert_eq!((x.left && x.right, x.global), (r.left && r.right, r.global));
        }
        assert_eq!(fibers, [3, 3, 1, 1]);
        for k in 0..4 {
            assert_eq!(key4(source_point(representative(k).unwrap())), k);
        }
        // Congruence alone is insufficient for exactness; splitting a class also fails.
        let constant = analyze_key(2, &[0; 8]).unwrap();
        assert!(constant.congruent && !constant.exact && constant.collision.is_some());
        let split = analyze_key(2, &[0, 0, 1, 0, 0, 0, 0, 0]).unwrap();
        assert!(!split.congruent && !split.exact && split.split.is_some());
    }
    #[test]
    fn e16_reject_malformed_keys() {
        for base in [0, 1, 5, 255] {
            assert_eq!(analyze_key(base, &[0; 8]), Err(Refusal::Alphabet));
            assert_eq!(exhaustive_census(base), Err(Refusal::Alphabet));
        }
        for n in [0, 1, 7, 9, 16] {
            assert_eq!(analyze_key(2, &vec![0; n]), Err(Refusal::Shape));
        }
        for base in [2u8, 3, 4] {
            for i in 0..8 {
                for v in base..=255 {
                    let mut xs = [0; 8];
                    xs[i] = v;
                    assert_eq!(analyze_key(base, &xs), Err(Refusal::Value));
                }
            }
        }
        for k in 4..=255 {
            assert_eq!(representative(k), None);
        }
    }
    #[test]
    #[ignore = "requires pinned Lean; checks every Boolean key and actual four-class quotient readouts"]
    fn e16_actual_lean_comparison() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .find(|p| p.join("lakefile.toml").is_file())
            .expect("repository root containing lakefile.toml")
            .to_path_buf();
        let text = comparison_text();
        assert_eq!(text.lines().count(), 688);
        assert_eq!(
            std::fs::read_to_string(
                root.join("dag/derivations/09_information/der_9120/evidence/comparison.tsv")
            )
            .unwrap()
            .replace("\r\n", "\n"),
            text
        );
        let fresh = root.join(".lake/e16-fresh.tsv");
        std::fs::write(&fresh, &text).unwrap();
        let build = std::process::Command::new("lake")
            .args(["build", "WitnessedDifference.LggrIBoolKeyMinimality"])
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
                    "fm/lean/ProofChecks/DerivationSources/N09Information/Der9120/Evidence/E16Oracle.lean",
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
        assert_eq!(String::from_utf8(good.stdout).unwrap().trim(),"E16 VERIFIED: no Boolean exact key; four diagnostic classes; actual quotient keys; all Boolean trace keys and finite quotient readouts");
        let rows: Vec<_> = text.lines().map(str::to_owned).collect();
        let mut mutants = Vec::new();
        for (label, row, field, value, expected) in [
            ("carrier", 0, 2, "0", "carrier identity"),
            ("local", 0, 3, "1", "local verdict"),
            ("global", 0, 4, "1", "global verdict"),
            ("key", 0, 5, "1", "four-valued key"),
            ("sf", 0, 6, "1", "source factor"),
            ("tf", 0, 7, "1", "target factor"),
            ("sc", 0, 8, "1", "source class"),
            ("tc", 0, 9, "0", "target class"),
            ("pair_identity", 8, 2, "1", "pair identity"),
            ("sr", 8, 3, "0", "source relation"),
            ("tr", 8, 4, "0", "target relation"),
            ("ke", 8, 5, "0", "key equality"),
            ("se", 8, 6, "0", "source class equality"),
            ("te", 8, 7, "0", "target class equality"),
            ("representative", 72, 2, "1", "representative trace"),
            ("rep_classes", 72, 3, "1", "representative classes"),
            ("sinverse", 72, 5, "1", "source inverse"),
            ("tinverse", 72, 6, "1", "target inverse"),
            ("bool_id", 76, 1, "1", "Boolean key identity"),
            ("scongruence", 76, 2, "0", "source congruence"),
            ("tcongruence", 76, 3, "0", "target congruence"),
            ("collision_id", 76, 4, "0", "collision identity"),
            ("collision_value", 76, 6, "1", "collision value"),
            ("collision_distinct", 76, 8, "2", "collision distinction"),
            ("readout_id", 332, 1, "3", "quotient readout identity"),
            ("readout_exact", 332, 3, "1", "readout exactness"),
            ("sreadout", 332, 4, "1", "source readout"),
            ("treadout", 332, 8, "1", "target readout"),
            ("census_id", 685, 1, "3", "census identity"),
            ("trace_total", 685, 2, "16", "trace key count"),
            ("congruent_total", 685, 3, "15", "congruent key count"),
            ("exact_total", 687, 4, "0", "exact key count"),
        ] {
            let mut m = rows.clone();
            let mut f: Vec<_> = m[row].split(' ').map(str::to_owned).collect();
            assert_ne!(f[field], value);
            f[field] = value.into();
            m[row] = f.join(" ");
            mutants.push((label, m.join("\n") + "\n", expected));
        }
        mutants.push((
            "coverage",
            rows[..rows.len() - 1].join("\n") + "\n",
            "row coverage",
        ));
        assert_eq!(mutants.len(), 33);
        for (label, body, expected) in mutants {
            let p = root.join(format!(".lake/e16-mutant-{label}.tsv"));
            std::fs::write(&p, body).unwrap();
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
