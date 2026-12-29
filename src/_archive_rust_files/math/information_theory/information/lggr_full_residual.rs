//! LGGR I D3: independent G1 validation and four-term correction without G2/G3.
//! Explicit signed algebraic checker plus nonnegative paper-model wrapper.
use super::lggr_evaluator_residual as d2;
use super::lggr_kernel_composition::{self as c1, Corpus, Refusal};
use crate::ExactRat;
use std::collections::{BTreeMap, BTreeSet};
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Report {
    pub pairs: usize,
    pub global: ExactRat,
    pub factored: ExactRat,
    pub evaluator: ExactRat,
    pub weight: ExactRat,
    pub cross: ExactRat,
    pub negative_evaluator_defects: usize,
    pub positive_evaluator_defects: usize,
    pub negative_weight_defects: usize,
    pub positive_weight_defects: usize,
}
fn valid(q: ExactRat, signed: bool) -> Result<(), Refusal> {
    if (!signed && q.num() < 0) || q.den() <= 0 || ExactRat::new(q.num(), q.den()).ok() != Some(q) {
        Err(Refusal::InvalidWeight)
    } else {
        Ok(())
    }
}
fn add(a: ExactRat, b: ExactRat) -> Result<ExactRat, Refusal> {
    a.checked_add(b).map_err(|_| Refusal::Arithmetic)
}
fn sub(a: ExactRat, b: ExactRat) -> Result<ExactRat, Refusal> {
    a.checked_sub(b).map_err(|_| Refusal::Arithmetic)
}
fn mul(a: ExactRat, b: ExactRat) -> Result<ExactRat, Refusal> {
    a.checked_mul(b).map_err(|_| Refusal::Arithmetic)
}
fn masked(e: bool, w: ExactRat) -> ExactRat {
    if e {
        w
    } else {
        ExactRat::zero()
    }
}

// Keep G1 validation independent of the G2/G3-dependent earlier validators.
pub fn fully_corrected(c: &Corpus) -> Result<Report, Refusal> {
    checked(c, false)
}

/// Algebraic D3 accepts canonical signed rational weights explicitly.
pub fn fully_corrected_signed(c: &Corpus) -> Result<Report, Refusal> {
    checked(c, true)
}

fn checked(c: &Corpus, signed: bool) -> Result<Report, Refusal> {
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
                valid(s.weight, signed)?;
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
        valid(p.weight, signed)?;
    }
    for &key in pairs.keys() {
        if !used.contains(&key) {
            return Err(Refusal::MissingPair(key.0, key.1, key.2));
        }
    }

    let mut report = Report {
        pairs: pair_count,
        global: ExactRat::zero(),
        factored: ExactRat::zero(),
        evaluator: ExactRat::zero(),
        weight: ExactRat::zero(),
        cross: ExactRat::zero(),
        negative_evaluator_defects: 0,
        positive_evaluator_defects: 0,
        negative_weight_defects: 0,
        positive_weight_defects: 0,
    };
    let mut reindexed_local = ExactRat::zero();
    for p in &c.global {
        let (r, l) = pairs[&(p.boundary, p.right, p.left)];
        let local = r.pass && l.pass;
        let product = mul(r.weight, l.weight)?;
        let dw = sub(p.weight, product)?;
        let de = ExactRat::from_int(i128::from(p.pass) - i128::from(local));
        report.global = add(report.global, masked(p.pass, p.weight))?;
        reindexed_local = add(reindexed_local, masked(local, product))?;
        report.evaluator = add(report.evaluator, mul(de, product)?)?;
        report.weight = add(report.weight, masked(local, dw))?;
        report.cross = add(report.cross, mul(de, dw)?)?;
        report.negative_evaluator_defects += usize::from(local && !p.pass);
        report.positive_evaluator_defects += usize::from(!local && p.pass);
        report.negative_weight_defects += usize::from(dw.num() < 0);
        report.positive_weight_defects += usize::from(dw.num() > 0);
    }
    for b in &c.boundaries {
        let mut r = ExactRat::zero();
        let mut l = ExactRat::zero();
        for s in &b.rights {
            r = add(r, masked(s.pass, s.weight))?;
        }
        for s in &b.lefts {
            l = add(l, masked(s.pass, s.weight))?;
        }
        report.factored = add(report.factored, mul(r, l)?)?;
    }
    let corrected = add(
        add(add(report.factored, report.evaluator)?, report.weight)?,
        report.cross,
    )?;
    if report.factored != reindexed_local || report.global != corrected {
        return Err(Refusal::InternalMismatch);
    }
    Ok(report)
}
fn pair_index(p: &c1::GlobalPath) -> u8 {
    match (p.boundary, p.right, p.left) {
        (10, 21, 11) => 0,
        (10, 21, 12) => 1,
        (10, 22, 11) => 2,
        (10, 22, 12) => 3,
        (20, 41, 31) => 4,
        (20, 42, 31) => 5,
        _ => unreachable!(),
    }
}
pub fn example(local: u8, global: u8, rational: bool, mode: u8) -> Corpus {
    let mut c = d2::example(local, global, rational);
    for p in &mut c.global {
        p.weight = match mode {
            0 => p.weight,
            1 => p.weight.add(ExactRat::from_int(2)),
            2 => ExactRat::zero(),
            3 => {
                if pair_index(p) % 2 == 0 {
                    p.weight.mul(ExactRat::from_int(2)).add(ExactRat::one())
                } else {
                    ExactRat::zero()
                }
            }
            _ => panic!("unknown weight fixture"),
        };
    }
    c
}
pub fn comparison_text() -> String {
    let mut out = String::new();
    for rational in [false, true] {
        for mode in 0..4 {
            for local in 0..128 {
                for global in 0..64 {
                    let r = fully_corrected(&example(local, global, rational, mode)).unwrap();
                    out += &format!(
                        "{} {} {} {} {} {}/{} {}/{} {}/{} {}/{} {}/{} {} {} {} {}\n",
                        if rational { "Q" } else { "Z" },
                        mode,
                        local,
                        global,
                        r.pairs,
                        r.global.num(),
                        r.global.den(),
                        r.factored.num(),
                        r.factored.den(),
                        r.evaluator.num(),
                        r.evaluator.den(),
                        r.weight.num(),
                        r.weight.den(),
                        r.cross.num(),
                        r.cross.den(),
                        r.negative_evaluator_defects,
                        r.positive_evaluator_defects,
                        r.negative_weight_defects,
                        r.positive_weight_defects
                    );
                }
            }
        }
    }
    out
}

fn signed_weights() -> [ExactRat; 5] {
    [
        ExactRat::new(-3, 2).unwrap(),
        ExactRat::from_int(-1),
        ExactRat::zero(),
        ExactRat::one(),
        ExactRat::new(3, 2).unwrap(),
    ]
}
fn signed_example(g: usize, r: usize, l: usize, mask: u8) -> Corpus {
    let w = signed_weights();
    Corpus {
        boundaries: vec![c1::Boundary {
            id: 0,
            rights: vec![c1::Segment {
                id: 0,
                weight: w[r],
                pass: mask & 2 != 0,
            }],
            lefts: vec![c1::Segment {
                id: 0,
                weight: w[l],
                pass: mask & 4 != 0,
            }],
        }],
        global: vec![c1::GlobalPath {
            id: 0,
            boundary: 0,
            right: 0,
            left: 0,
            weight: w[g],
            pass: mask & 1 != 0,
        }],
    }
}
pub fn signed_comparison_text() -> String {
    let mut out = String::new();
    for g in 0..5 {
        for r in 0..5 {
            for l in 0..5 {
                for mask in 0..8 {
                    let a = fully_corrected_signed(&signed_example(g, r, l, mask)).unwrap();
                    out += &format!(
                        "S {} {} {} {} {}/{} {}/{} {}/{} {}/{} {}/{} {} {} {} {}\n",
                        g,
                        r,
                        l,
                        mask,
                        a.global.num(),
                        a.global.den(),
                        a.factored.num(),
                        a.factored.den(),
                        a.evaluator.num(),
                        a.evaluator.den(),
                        a.weight.num(),
                        a.weight.den(),
                        a.cross.num(),
                        a.cross.den(),
                        a.negative_evaluator_defects,
                        a.positive_evaluator_defects,
                        a.negative_weight_defects,
                        a.positive_weight_defects
                    );
                }
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn d3_signed_weights_and_nonnegative_boundary() {
        let ws = signed_weights();
        for g in 0..5 {
            for r in 0..5 {
                for l in 0..5 {
                    for mask in 0..8 {
                        let c = signed_example(g, r, l, mask);
                        let signed = fully_corrected_signed(&c).unwrap();
                        if [ws[g], ws[r], ws[l]].iter().all(|w| w.num() >= 0) {
                            assert_eq!(fully_corrected(&c), Ok(signed));
                        } else {
                            assert_eq!(fully_corrected(&c), Err(Refusal::InvalidWeight));
                        }
                    }
                }
            }
        }
        let mut c = signed_example(1, 1, 3, 7);
        c.boundaries[0].rights[0].weight = ExactRat::from_int(-2);
        c.boundaries[0].rights.push(c1::Segment {
            id: 1,
            weight: ExactRat::from_int(3),
            pass: true,
        });
        c.global.push(c1::GlobalPath {
            id: 1,
            boundary: 0,
            right: 1,
            left: 0,
            weight: ExactRat::from_int(4),
            pass: true,
        });
        let a = fully_corrected_signed(&c).unwrap();
        assert_eq!(
            (a.global, a.factored, a.evaluator, a.weight, a.cross),
            (
                ExactRat::from_int(3),
                ExactRat::one(),
                ExactRat::zero(),
                ExactRat::from_int(2),
                ExactRat::zero()
            )
        );
        c.global.reverse();
        c.boundaries[0].rights.reverse();
        assert_eq!(fully_corrected_signed(&c), Ok(a));
        let mut bad = signed_example(1, 3, 3, 7);
        bad.global[0].weight = ExactRat::from_int(-i128::MAX);
        bad.boundaries[0].rights[0].weight = ExactRat::from_int(2);
        assert_eq!(fully_corrected_signed(&bad), Err(Refusal::Arithmetic));
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .find(|p| p.join("lakefile.toml").is_file())
            .expect("repository root containing lakefile.toml")
            .to_path_buf();
        assert_eq!(
            std::fs::read_to_string(
                root.join("dag/derivations/09_information/der_9103/evidence/signed_comparison.tsv")
            )
            .unwrap()
            .replace("\r\n", "\n"),
            signed_comparison_text()
        );
    }
    #[test]
    #[ignore = "requires pinned Lean; signed rational D3 comparison"]
    fn d3_actual_signed_lean_rust_comparison() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .find(|p| p.join("lakefile.toml").is_file())
            .expect("repository root containing lakefile.toml")
            .to_path_buf();
        let b = std::process::Command::new("lake")
            .args(["build", "WitnessedDifference.LggrIFullResidual"])
            .current_dir(&root)
            .output()
            .unwrap();
        assert!(
            b.status.success(),
            "{}{}",
            String::from_utf8_lossy(&b.stdout),
            String::from_utf8_lossy(&b.stderr)
        );
        let o = std::process::Command::new("lake")
            .args([
                "env",
                "lean",
                "--run",
                "fm/lean/ProofChecks/DerivationSources/N09Information/Der9103/Evidence/D3SignedOracle.lean",
            ])
            .current_dir(root)
            .output()
            .unwrap();
        assert!(
            o.status.success(),
            "{}{}",
            String::from_utf8_lossy(&o.stdout),
            String::from_utf8_lossy(&o.stderr)
        );
        assert_eq!(
            String::from_utf8(o.stdout).unwrap().replace("\r\n", "\n"),
            signed_comparison_text()
        );
    }

    #[test]
    fn d3_all_masks_weights_and_orderings() {
        for rational in [false, true] {
            for mode in 0..4 {
                for local in 0..128 {
                    for global in 0..64 {
                        let c = example(local, global, rational, mode);
                        let r = fully_corrected(&c).unwrap();
                        let mut reverse = c.clone();
                        reverse.global.reverse();
                        reverse.boundaries.reverse();
                        for b in &mut reverse.boundaries {
                            b.lefts.reverse();
                            b.rights.reverse();
                        }
                        assert_eq!(fully_corrected(&reverse), Ok(r));
                    }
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
                root.join("dag/derivations/09_information/der_9103/evidence/comparison.tsv")
            )
            .unwrap()
            .replace("\r\n", "\n"),
            comparison_text()
        );
    }
    #[test]
    fn d3_all_four_terms_and_cross_term_are_observable() {
        let c = example(127, 62, false, 1);
        let r = fully_corrected(&c).unwrap();
        assert_eq!(
            (r.global, r.factored, r.evaluator, r.weight, r.cross),
            (
                ExactRat::from_int(63),
                ExactRat::from_int(63),
                ExactRat::from_int(-10),
                ExactRat::from_int(12),
                ExactRat::from_int(-2)
            )
        );
        assert_ne!(r.global, r.factored.add(r.evaluator).add(r.weight));
        assert!(matches!(d2::corrected(&c), Err(Refusal::G2(_))));
        // A zero actual weight is not an absent path; both defect channels survive.
        let r = fully_corrected(&example(127, 0, false, 2)).unwrap();
        assert_eq!(
            (r.global, r.factored, r.evaluator, r.weight, r.cross),
            (
                ExactRat::zero(),
                ExactRat::from_int(63),
                ExactRat::from_int(-63),
                ExactRat::from_int(-63),
                ExactRat::from_int(63)
            )
        );
        assert_eq!(
            (r.negative_evaluator_defects, r.negative_weight_defects),
            (6, 5)
        );
        let r = fully_corrected(&example(0, 63, false, 2)).unwrap();
        assert_eq!(
            (r.evaluator, r.cross),
            (ExactRat::from_int(63), ExactRat::from_int(-63))
        );
        assert_eq!(r.positive_evaluator_defects, 6);
    }
    #[test]
    fn d3_reduces_to_d2_when_g2_holds() {
        for rat in [false, true] {
            for lm in 0..128 {
                for gm in 0..64 {
                    let c = example(lm, gm, rat, 0);
                    let a = fully_corrected(&c).unwrap();
                    let b = d2::corrected(&c).unwrap();
                    assert_eq!(
                        (a.global, a.factored, a.evaluator),
                        (b.global, b.factored, b.residual)
                    );
                    assert_eq!((a.weight, a.cross), (ExactRat::zero(), ExactRat::zero()));
                }
            }
        }
    }
    #[test]
    fn d3_still_requires_g1() {
        for i in 0..6 {
            let base = example(73, 17, true, 3);
            let mut c = base.clone();
            c.global.remove(i);
            assert!(matches!(fully_corrected(&c), Err(Refusal::MissingPair(..))));
            let mut c = base.clone();
            c.global.push(c.global[i].clone());
            assert!(matches!(
                fully_corrected(&c),
                Err(Refusal::DuplicateGlobal(_))
            ));
            let mut c = base.clone();
            let mut p = c.global[i].clone();
            p.id = 999;
            c.global.push(p);
            assert!(matches!(
                fully_corrected(&c),
                Err(Refusal::DuplicatePair(..))
            ));
            let mut c = base.clone();
            c.global[i].left = 999;
            assert!(matches!(fully_corrected(&c), Err(Refusal::UnknownPair(_))));
        }
        let mut c = example(127, 0, false, 1);
        c.global.clear();
        assert!(matches!(fully_corrected(&c), Err(Refusal::MissingPair(..))));
        let mut c = example(127, 0, false, 1);
        c.boundaries.push(c.boundaries[0].clone());
        assert!(matches!(
            fully_corrected(&c),
            Err(Refusal::DuplicateBoundary(_))
        ));
        for left in [false, true] {
            let mut c = example(127, 0, false, 1);
            let s = if left {
                &mut c.boundaries[0].lefts
            } else {
                &mut c.boundaries[0].rights
            };
            s.push(s[0].clone());
            assert!(matches!(
                fully_corrected(&c),
                Err(Refusal::DuplicateSegment(..))
            ));
        }
        assert_eq!(
            fully_corrected(&Corpus {
                boundaries: vec![],
                global: vec![]
            })
            .unwrap()
            .global,
            ExactRat::zero()
        );
    }
    #[test]
    fn d3_invalid_weights_and_overflow_fail_closed() {
        for w in [
            // Unreduced, zero- or negative-denominator values can no longer be built here: ExactRat fields are private since 2026-11-17.
            ExactRat::from_int(-1),
        ] {
            for global in [false, true] {
                let mut c = example(127, 63, false, 1);
                if global {
                    c.global[0].weight = w;
                } else {
                    c.boundaries[0].rights[0].weight = w;
                }
                assert_eq!(fully_corrected(&c), Err(Refusal::InvalidWeight));
            }
        }
        let mut c = example(127, 63, false, 1);
        c.boundaries[0].rights[0].weight = ExactRat::from_int(i128::MAX);
        assert_eq!(fully_corrected(&c), Err(Refusal::Arithmetic));
        let mut c = example(127, 63, false, 1);
        for p in &mut c.global {
            p.weight = ExactRat::from_int(i128::MAX);
        }
        assert_eq!(fully_corrected(&c), Err(Refusal::Arithmetic));
    }
    #[test]
    #[ignore = "requires pinned Lean; independent four-term residual comparison"]
    fn d3_actual_lean_rust_comparison() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .find(|p| p.join("lakefile.toml").is_file())
            .expect("repository root containing lakefile.toml")
            .to_path_buf();
        let b = std::process::Command::new("lake")
            .args(["build", "WitnessedDifference.LggrIFullResidual"])
            .current_dir(&root)
            .output()
            .unwrap();
        assert!(
            b.status.success(),
            "{}{}",
            String::from_utf8_lossy(&b.stdout),
            String::from_utf8_lossy(&b.stderr)
        );
        let o = std::process::Command::new("lake")
            .args([
                "env",
                "lean",
                "--run",
                "fm/lean/ProofChecks/DerivationSources/N09Information/Der9103/Evidence/D3Oracle.lean",
            ])
            .current_dir(&root)
            .output()
            .unwrap();
        assert!(
            o.status.success(),
            "{}{}",
            String::from_utf8_lossy(&o.stdout),
            String::from_utf8_lossy(&o.stderr)
        );
        assert_eq!(
            String::from_utf8(o.stdout).unwrap().replace("\r\n", "\n"),
            comparison_text()
        );
    }
}
