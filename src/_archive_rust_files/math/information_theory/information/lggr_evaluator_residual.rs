//! LGGR I D2: G1/G2-validated finite sums with independent global verdicts.
//! Signed weighted residuals measure G3 failure; cancellation does not erase
//! pointwise defects. Exact rational execution is bounded; overflow is refused.
use super::lggr_kernel_composition::{self as c1, Corpus, Refusal};
#[cfg(test)]
use super::lggr_kernel_composition::{Boundary, GlobalPath, Segment};
use crate::ExactRat;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Report {
    pub pairs: usize,
    pub global: ExactRat,
    pub factored: ExactRat,
    pub residual: ExactRat,
    pub negative_defects: usize,
    pub positive_defects: usize,
    pub zero_weight_defects: usize,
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

// G1/G2 checks intentionally keep the original global verdicts.
// This independent validator shares C1's declared record types but never calls
// C1 composition, whose success would require G3.
pub fn corrected(c: &Corpus) -> Result<Report, Refusal> {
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

    let mut global = ExactRat::zero();
    let mut reindexed_local = ExactRat::zero();
    let mut residual = ExactRat::zero();
    let mut negative_defects = 0;
    let mut positive_defects = 0;
    let mut zero_weight_defects = 0;
    for p in &c.global {
        let (r, l) = pairs[&(p.boundary, p.right, p.left)];
        let local = r.pass && l.pass;
        let g = if p.pass { p.weight } else { ExactRat::zero() };
        let l = if local { p.weight } else { ExactRat::zero() };
        global = add(global, g)?;
        reindexed_local = add(reindexed_local, l)?;
        residual = add(residual, g.checked_sub(l).map_err(|_| Refusal::Arithmetic)?)?;
        if local && !p.pass {
            negative_defects += 1;
        }
        if !local && p.pass {
            positive_defects += 1;
        }
        if local != p.pass && p.weight == ExactRat::zero() {
            zero_weight_defects += 1;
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
    if factored != reindexed_local || global != add(factored, residual)? {
        return Err(Refusal::InternalMismatch);
    }
    Ok(Report {
        pairs: pair_count,
        global,
        factored,
        residual,
        negative_defects,
        positive_defects,
        zero_weight_defects,
    })
}

pub fn example(local_mask: u8, global_mask: u8, rational: bool) -> Corpus {
    let mut c = c1::example(local_mask, rational);
    for p in &mut c.global {
        let i = match (p.boundary, p.right, p.left) {
            (10, 21, 11) => 0,
            (10, 21, 12) => 1,
            (10, 22, 11) => 2,
            (10, 22, 12) => 3,
            (20, 41, 31) => 4,
            (20, 42, 31) => 5,
            _ => unreachable!(),
        };
        p.pass = global_mask & (1 << i) != 0;
    }
    c
}

pub fn comparison_text() -> String {
    let mut out = String::new();
    for rational in [false, true] {
        for local in 0..128u8 {
            for global in 0..64u8 {
                let r = corrected(&example(local, global, rational)).unwrap();
                out += &format!(
                    "{} {} {} {} {}/{} {}/{} {}/{} {} {} {}\n",
                    if rational { "Q" } else { "Z" },
                    local,
                    global,
                    r.pairs,
                    r.global.num(),
                    r.global.den(),
                    r.factored.num(),
                    r.factored.den(),
                    r.residual.num(),
                    r.residual.den(),
                    r.negative_defects,
                    r.positive_defects,
                    r.zero_weight_defects
                );
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn d2_all_independent_masks_and_orderings() {
        for rat in [false, true] {
            for local in 0..128 {
                for global in 0..64 {
                    let c = example(local, global, rat);
                    let r = corrected(&c).unwrap();
                    assert_eq!(r.global, r.factored.add(r.residual));
                    assert_eq!(r.pairs, 6);
                    let mut reordered = c.clone();
                    reordered.global.reverse();
                    reordered.boundaries.reverse();
                    for b in &mut reordered.boundaries {
                        b.rights.reverse();
                        b.lefts.reverse();
                    }
                    assert_eq!(corrected(&reordered), Ok(r));
                }
            }
        }
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .find(|p| p.join("lakefile.toml").is_file())
            .expect("repository root containing lakefile.toml")
            .to_path_buf();
        assert_eq!(
            std::fs::read_to_string(
                root.join("dag/derivations/09_information/der_9102/evidence/comparison.tsv")
            )
            .unwrap()
            .replace("\r\n", "\n"),
            comparison_text()
        );
        let ngd = corrected(&example(127, 0, false)).unwrap();
        assert_eq!(ngd.residual, ExactRat::from_int(-63));
        let pgd = corrected(&example(0, 63, false)).unwrap();
        assert_eq!(pgd.residual, ExactRat::from_int(63));
        assert_eq!(
            corrected(&example(127, 62, false)).unwrap().global,
            ExactRat::from_int(53)
        );
        assert_eq!(
            corrected(&example(127, 63, true)).unwrap().global,
            ExactRat::new(478, 45).unwrap()
        );
    }
    #[test]
    fn d2_g1_refusals_preserve_independent_corpus_requirement() {
        let base = example(127, 17, false);
        for i in 0..6 {
            let mut c = base.clone();
            c.global.remove(i);
            assert!(matches!(corrected(&c), Err(Refusal::MissingPair(..))));
            let mut c = base.clone();
            c.global.push(c.global[i].clone());
            assert!(matches!(corrected(&c), Err(Refusal::DuplicateGlobal(_))));
            let mut c = base.clone();
            let mut p = c.global[i].clone();
            p.id = 12345;
            c.global.push(p);
            assert!(matches!(corrected(&c), Err(Refusal::DuplicatePair(..))));
            let mut c = base.clone();
            c.global[i].right = 99999;
            assert!(matches!(corrected(&c), Err(Refusal::UnknownPair(_))));
        }
        let mut c = base.clone();
        c.global.clear();
        assert!(matches!(corrected(&c), Err(Refusal::MissingPair(..))));
        let mut c = base.clone();
        c.boundaries.push(c.boundaries[0].clone());
        assert!(matches!(corrected(&c), Err(Refusal::DuplicateBoundary(_))));
        for left in [false, true] {
            let mut c = base.clone();
            let seg = if left {
                &mut c.boundaries[0].lefts
            } else {
                &mut c.boundaries[0].rights
            };
            seg.push(seg[0].clone());
            assert!(matches!(corrected(&c), Err(Refusal::DuplicateSegment(..))));
        }
        assert_eq!(
            corrected(&Corpus {
                boundaries: vec![],
                global: vec![]
            })
            .unwrap()
            .global,
            ExactRat::zero()
        );
        let empty = Corpus {
            boundaries: vec![Boundary {
                id: 0,
                lefts: vec![],
                rights: vec![],
            }],
            global: vec![],
        };
        assert_eq!(corrected(&empty).unwrap().pairs, 0);
    }
    #[test]
    fn d2_g2_is_required_but_g3_is_measured() {
        for i in 0..6 {
            let mut c = example(127, 63, false);
            c.global[i].weight = c.global[i].weight.add(ExactRat::one());
            assert_eq!(corrected(&c), Err(Refusal::G2(c.global[i].id)));
        }
        let mut c = example(127, 63, false);
        c.global[1].weight = c.global[1].weight.add(ExactRat::one());
        c.global[2].weight = c.global[2].weight.sub(ExactRat::one());
        assert_eq!(
            c.global
                .iter()
                .fold(ExactRat::zero(), |a, p| a.add(p.weight)),
            ExactRat::from_int(63)
        );
        assert!(matches!(corrected(&c), Err(Refusal::G2(_))));
        assert!(matches!(
            c1::composition(&example(127, 0, false)),
            Err(Refusal::G3(_))
        ));
        assert!(corrected(&example(127, 0, false)).is_ok());
    }
    #[test]
    fn d2_cancellation_and_zero_weight_do_not_erase_defects() {
        let s = |id, pass, weight| Segment {
            id,
            pass,
            weight: ExactRat::from_int(weight),
        };
        let c = Corpus {
            boundaries: vec![Boundary {
                id: 0,
                rights: vec![s(0, true, 5), s(1, false, 5)],
                lefts: vec![s(0, true, 1)],
            }],
            global: vec![
                GlobalPath {
                    id: 1,
                    boundary: 0,
                    right: 0,
                    left: 0,
                    pass: false,
                    weight: ExactRat::from_int(5),
                },
                GlobalPath {
                    id: 2,
                    boundary: 0,
                    right: 1,
                    left: 0,
                    pass: true,
                    weight: ExactRat::from_int(5),
                },
            ],
        };
        let r = corrected(&c).unwrap();
        assert_eq!(r.global, ExactRat::from_int(5));
        assert_eq!(r.global, r.factored);
        assert_eq!(r.residual, ExactRat::zero());
        assert_eq!((r.negative_defects, r.positive_defects), (1, 1));
        let r = corrected(&example(127, 31, false)).unwrap();
        assert_eq!(r.residual, ExactRat::zero());
        assert_eq!((r.negative_defects, r.zero_weight_defects), (1, 1));
    }
    #[test]
    fn d2_arithmetic_refusals_are_explicit() {
        for w in [
            // Unreduced, zero- or negative-denominator values can no longer be built here: ExactRat fields are private since 2026-11-17.
            ExactRat::from_int(-1),
        ] {
            let mut c = example(127, 63, false);
            c.global[0].weight = w;
            assert_eq!(corrected(&c), Err(Refusal::InvalidWeight));
        }
        let mut c = example(127, 63, false);
        c.boundaries[0].rights[0].weight = ExactRat::from_int(i128::MAX);
        assert_eq!(corrected(&c), Err(Refusal::Arithmetic));
    }
    #[test]
    #[ignore = "requires pinned Lean; exhaustive independent local/global evaluator comparison"]
    fn d2_actual_lean_rust_comparison() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .find(|p| p.join("lakefile.toml").is_file())
            .expect("repository root containing lakefile.toml")
            .to_path_buf();
        let b = std::process::Command::new("lake")
            .args(["build", "WitnessedDifference.LggrIEvaluatorResidual"])
            .current_dir(&root)
            .output()
            .unwrap();
        assert!(
            b.status.success(),
            "{}{}",
            String::from_utf8_lossy(&b.stdout),
            String::from_utf8_lossy(&b.stderr)
        );
        let out = std::process::Command::new("lake")
            .args([
                "env",
                "lean",
                "--run",
                "fm/lean/ProofChecks/DerivationSources/N09Information/Der9102/Evidence/D2Oracle.lean",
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
