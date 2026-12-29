//! LGGR I C1: independent complete corpora, separate G1/G2/G3 and exact finite sums.
//! IDs and declared segment tables define the finite model; completeness outside that
//! model and real-exponential weights are not inferred. Arithmetic overflow is refused.
use crate::ExactRat;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Segment {
    pub id: u32,
    pub pass: bool,
    pub weight: ExactRat,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Boundary {
    pub id: u32,
    pub rights: Vec<Segment>,
    pub lefts: Vec<Segment>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GlobalPath {
    pub id: u32,
    pub boundary: u32,
    pub right: u32,
    pub left: u32,
    pub pass: bool,
    pub weight: ExactRat,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Corpus {
    pub boundaries: Vec<Boundary>,
    pub global: Vec<GlobalPath>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Refusal {
    DuplicateBoundary(u32),
    DuplicateSegment(u32, &'static str, u32),
    DuplicateGlobal(u32),
    DuplicatePair(u32, u32, u32),
    UnknownPair(u32),
    MissingPair(u32, u32, u32),
    InvalidWeight,
    Arithmetic,
    G2(u32),
    G3(u32),
    InternalMismatch,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Report {
    pub pairs: usize,
    pub global: ExactRat,
    pub factored: ExactRat,
}
fn valid(q: ExactRat) -> Result<(), Refusal> {
    if q.num() < 0 || q.den() <= 0 || ExactRat::new(q.num(), q.den()).ok() != Some(q) {
        Err(Refusal::InvalidWeight)
    } else {
        Ok(())
    }
}
fn add(a: ExactRat, b: ExactRat) -> Result<ExactRat, Refusal> {
    a.checked_add(b).map_err(|_| Refusal::Arithmetic)
}
fn mul(a: ExactRat, b: ExactRat) -> Result<ExactRat, Refusal> {
    a.checked_mul(b).map_err(|_| Refusal::Arithmetic)
}

/// Compare the supplied global records with all compatible pairs, using both IDs
/// and occurrence counts. Equal aggregate weights cannot substitute for G1/G2/G3.
pub fn composition(c: &Corpus) -> Result<Report, Refusal> {
    let mut boundary_ids = BTreeSet::new();
    let mut pairs = BTreeMap::new();
    for b in &c.boundaries {
        if !boundary_ids.insert(b.id) {
            return Err(Refusal::DuplicateBoundary(b.id));
        }
        for (side, segments) in [("right", &b.rights), ("left", &b.lefts)] {
            let mut seen = BTreeSet::new();
            for s in segments {
                if !seen.insert(s.id) {
                    return Err(Refusal::DuplicateSegment(b.id, side, s.id));
                }
                valid(s.weight)?;
            }
        }
        for r in &b.rights {
            for l in &b.lefts {
                pairs.insert((b.id, r.id, l.id), (r, l));
            }
        }
    }
    let pair_count = pairs.len();
    let mut global_ids = BTreeSet::new();
    let mut used = BTreeSet::new();
    for p in &c.global {
        if !global_ids.insert(p.id) {
            return Err(Refusal::DuplicateGlobal(p.id));
        }
        let key = (p.boundary, p.right, p.left);
        if !used.insert(key) {
            return Err(Refusal::DuplicatePair(key.0, key.1, key.2));
        }
        if !pairs.contains_key(&key) {
            return Err(Refusal::UnknownPair(p.id));
        }
        valid(p.weight)?;
    }
    for &key in pairs.keys() {
        if !used.contains(&key) {
            return Err(Refusal::MissingPair(key.0, key.1, key.2));
        }
    }
    // G1 has passed before either algebraic condition is evaluated.
    for p in &c.global {
        let (r, l) = pairs[&(p.boundary, p.right, p.left)];
        if p.weight != mul(r.weight, l.weight)? {
            return Err(Refusal::G2(p.id));
        }
    }
    for p in &c.global {
        let (r, l) = pairs[&(p.boundary, p.right, p.left)];
        if p.pass != (r.pass && l.pass) {
            return Err(Refusal::G3(p.id));
        }
    }
    let mut global = ExactRat::zero();
    for p in &c.global {
        if p.pass {
            global = add(global, p.weight)?;
        }
    }
    // Independent RHS: sum each segment table, then multiply, without reading global paths.
    let mut factored = ExactRat::zero();
    for b in &c.boundaries {
        let mut r = ExactRat::zero();
        let mut l = ExactRat::zero();
        for s in &b.rights {
            if s.pass {
                r = add(r, s.weight)?;
            }
        }
        for s in &b.lefts {
            if s.pass {
                l = add(l, s.weight)?;
            }
        }
        factored = add(factored, mul(r, l)?)?;
    }
    if global != factored {
        return Err(Refusal::InternalMismatch);
    }
    Ok(Report {
        pairs: pair_count,
        global,
        factored,
    })
}

/// Deterministic declared model. A separate global record list uses a shuffled order
/// and independent IDs; the test constructor is not the runtime G1 certificate.
pub fn example(mask: u8, rational: bool) -> Corpus {
    let q = |n, d| ExactRat::new(n, d).unwrap();
    let w = if rational {
        [
            q(2, 3),
            q(3, 2),
            q(5, 2),
            q(7, 3),
            q(1, 5),
            q(3, 4),
            q(0, 1),
        ]
    } else {
        [
            q(2, 1),
            q(3, 1),
            q(5, 1),
            q(7, 1),
            q(1, 1),
            q(3, 1),
            q(0, 1),
        ]
    };
    let s = |id, k: usize| Segment {
        id,
        pass: mask & (1 << k) != 0,
        weight: w[k],
    };
    let boundaries = vec![
        Boundary {
            id: 10,
            lefts: vec![s(11, 0), s(12, 1)],
            rights: vec![s(21, 2), s(22, 3)],
        },
        Boundary {
            id: 20,
            lefts: vec![s(31, 4)],
            rights: vec![s(41, 5), s(42, 6)],
        },
    ];
    // Explicit split keys rather than constructing this list from the tables.
    let specs = [
        (701, 20, 42, 31),
        (107, 10, 21, 12),
        (503, 10, 22, 11),
        (211, 20, 41, 31),
        (997, 10, 21, 11),
        (307, 10, 22, 12),
    ];
    let global = specs
        .into_iter()
        .map(|(id, b, r, l)| {
            let bb = boundaries.iter().find(|x| x.id == b).unwrap();
            let rr = bb.rights.iter().find(|x| x.id == r).unwrap();
            let ll = bb.lefts.iter().find(|x| x.id == l).unwrap();
            GlobalPath {
                id,
                boundary: b,
                right: r,
                left: l,
                pass: rr.pass && ll.pass,
                weight: rr.weight.mul(ll.weight),
            }
        })
        .collect();
    Corpus { boundaries, global }
}

pub fn comparison_text() -> String {
    let mut out = String::new();
    for rational in [false, true] {
        for mask in 0..128u8 {
            let r = composition(&example(mask, rational)).unwrap();
            out += &format!(
                "{} {} {} {}/{} {}/{}\n",
                if rational { "Q" } else { "Z" },
                mask,
                r.pairs,
                r.global.num(),
                r.global.den(),
                r.factored.num(),
                r.factored.den()
            );
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn c1_all_boolean_masks_integer_and_rational() {
        for rat in [false, true] {
            for mask in 0..128 {
                let c = example(mask, rat);
                let r = composition(&c).unwrap();
                assert_eq!(r.pairs, 6);
                assert_eq!(r.global, r.factored);
                let mut shuffled = c.clone();
                shuffled.global.reverse();
                shuffled.boundaries.reverse();
                for b in &mut shuffled.boundaries {
                    b.lefts.reverse();
                    b.rights.reverse();
                }
                assert_eq!(composition(&shuffled), Ok(r));
            }
        }
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .find(|p| p.join("lakefile.toml").is_file())
            .expect("repository root containing lakefile.toml")
            .to_path_buf();
        assert_eq!(
            std::fs::read_to_string(
                root.join("dag/derivations/09_information/der_9101/evidence/comparison.tsv")
            )
            .unwrap()
            .replace("\r\n", "\n"),
            comparison_text()
        );
        assert_eq!(
            composition(&example(127, false)).unwrap().global,
            ExactRat::from_int(63)
        );
        assert_eq!(
            composition(&example(127, true)).unwrap().global,
            ExactRat::new(956, 90).unwrap()
        );
    }
    #[test]
    fn c1_g1_missing_duplicate_unknown_and_empty_are_refused() {
        let base = example(127, false);
        for i in 0..base.global.len() {
            let mut c = base.clone();
            c.global.remove(i);
            assert!(matches!(composition(&c), Err(Refusal::MissingPair(..))));
            let mut c = base.clone();
            c.global.push(c.global[i].clone());
            assert!(matches!(composition(&c), Err(Refusal::DuplicateGlobal(_))));
            let mut c = base.clone();
            let mut p = c.global[i].clone();
            p.id = 8888;
            c.global.push(p);
            assert!(matches!(composition(&c), Err(Refusal::DuplicatePair(..))));
            let mut c = base.clone();
            c.global[i].right = 9999;
            assert!(matches!(composition(&c), Err(Refusal::UnknownPair(_))));
        }
        let mut c = base.clone();
        c.global.clear();
        assert!(matches!(composition(&c), Err(Refusal::MissingPair(..))));
        let mut c = base.clone();
        c.boundaries.push(c.boundaries[0].clone());
        assert!(matches!(
            composition(&c),
            Err(Refusal::DuplicateBoundary(_))
        ));
        let mut c = base.clone();
        let dup = c.boundaries[0].rights[0].clone();
        c.boundaries[0].rights.push(dup);
        assert!(matches!(
            composition(&c),
            Err(Refusal::DuplicateSegment(..))
        ));
        let mut c = base.clone();
        c.boundaries[0].lefts.pop();
        assert!(matches!(composition(&c), Err(Refusal::UnknownPair(_))));
        assert_eq!(
            composition(&Corpus {
                boundaries: vec![],
                global: vec![]
            })
            .unwrap()
            .global,
            ExactRat::zero()
        );
        let empty = Corpus {
            boundaries: vec![Boundary {
                id: 4,
                rights: vec![],
                lefts: vec![],
            }],
            global: vec![],
        };
        assert_eq!(composition(&empty).unwrap().pairs, 0);
    }
    #[test]
    fn c1_g2_g3_are_separate_and_cancellation_does_not_certify_them() {
        for i in 0..6 {
            let mut c = example(127, false);
            c.global[i].weight = c.global[i].weight.add(ExactRat::one());
            assert_eq!(composition(&c), Err(Refusal::G2(c.global[i].id)));
            let mut c = example(127, false);
            c.global[i].pass = !c.global[i].pass;
            assert_eq!(composition(&c), Err(Refusal::G3(c.global[i].id)));
        }
        let mut c = example(127, false);
        c.global[1].weight = c.global[1].weight.add(ExactRat::one());
        c.global[2].weight = c.global[2].weight.sub(ExactRat::one());
        let sum = c
            .global
            .iter()
            .fold(ExactRat::zero(), |a, p| a.add(p.weight));
        assert_eq!(sum, ExactRat::from_int(63));
        assert!(matches!(composition(&c), Err(Refusal::G2(_))));
        // A zero-weight path contributes nothing even if its evaluator is wrong.
        let mut c = example(127, false);
        assert_eq!(c.global[0].weight, ExactRat::zero());
        c.global[0].pass = false;
        assert!(matches!(composition(&c), Err(Refusal::G3(_))));
    }
    #[test]
    fn c1_invalid_weights_and_overflow_are_explicit_refusals() {
        for w in [
            // Unreduced, zero- or negative-denominator values can no longer be built here: ExactRat fields are private since 2026-11-17.
            ExactRat::from_int(-1),
        ] {
            let mut c = example(127, false);
            c.global[0].weight = w;
            assert_eq!(composition(&c), Err(Refusal::InvalidWeight));
        }
        let mut c = example(127, false);
        c.boundaries[0].rights[0].weight = ExactRat::from_int(i128::MAX);
        assert_eq!(composition(&c), Err(Refusal::Arithmetic));
    }
    #[test]
    #[ignore = "requires pinned Lean; compares independent lists and exact arithmetic"]
    fn c1_actual_lean_rust_comparison() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .find(|p| p.join("lakefile.toml").is_file())
            .expect("repository root containing lakefile.toml")
            .to_path_buf();
        let built = std::process::Command::new("lake")
            .args(["build", "WitnessedDifference.LggrIKernelComposition"])
            .current_dir(&root)
            .output()
            .unwrap();
        assert!(
            built.status.success(),
            "{}{}",
            String::from_utf8_lossy(&built.stdout),
            String::from_utf8_lossy(&built.stderr)
        );
        let out = std::process::Command::new("lake")
            .args([
                "env",
                "lean",
                "--run",
                "fm/lean/ProofChecks/DerivationSources/N09Information/Der9101/Evidence/C1Oracle.lean",
            ])
            .current_dir(root)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(
            String::from_utf8(out.stdout).unwrap().replace("\r\n", "\n"),
            comparison_text()
        );
    }
}
