//! DER-119. Representative calibration: completeness, sharpness and the minimum probe count.
//!
//! Lean module mirrored: `WitnessedDifference.RepresentativeCalibration`
//! (`fm/lean/Math/WitnessedDifference/RepresentativeCalibration.lean`): `ClassConst`, `Meets`,
//! `AgreeOn`, `Disj`, `flipOn`, `Valid`, `heads`, `calibration_complete`, `sharpness`,
//! `valid_iff_meets`, `meets_length`, `heads_meets`, `min_probes`,
//! `overlap_flip_not_constant`, `overlap_valid_not_meets`, `repeated_legacy_disjoint`,
//! `repeated_not_disjoint`, `repeated_one_probe`, `nonconstant_det_fails`,
//! `fixture_det_differs`, `fixture_hypotheses`, `fixture_complete`, `fixture_sharp`,
//! `fixture_min`.
//!
//! Legacy source: new, no legacy Rust source ported. The Lean module reconstructs LGGR
//! at 0b026fac77076df047bcc77f2dfd6533d9e91f11 and PFP at
//! 8050c66900899771766f33e8f5fdd200b7dd9120 (Lean sources). The legacy Rust tree
//! `theory_of_finite_quantum_mechanics/code/rust/src/local_green_global_red_lggr/`
//! (e45ed2e133920aa3790af8c5e072ee9829898490) was not used.
//!
//! Minimum (task, comparison class, cost measure). Task: certify `det = spec` on every
//! listed element, for every class-constant `spec` and `det`. Comparison class: probe
//! sets `R` on which agreement is checked. Cost measure: the number of probes `|R|`.
//! For pairwise disjoint nonempty classes the minimum is the number of classes, attained
//! by one representative per class.
//!
//! A mechanised mirror on fixtures over a small universe, not a proof.

/// Lean `ClassConst classes f`, with `f` a table on the universe `0..f.len()`.
pub fn class_const(classes: &[Vec<usize>], f: &[bool]) -> bool {
    classes.iter().all(|c| c.iter().all(|&a| c.iter().all(|&b| f[a] == f[b])))
}

/// Lean `Meets classes R`.
pub fn meets(classes: &[Vec<usize>], r: &[usize]) -> bool {
    classes.iter().all(|c| r.iter().any(|x| c.contains(x)))
}

/// Lean `AgreeOn xs f g`.
pub fn agree_on(xs: &[usize], f: &[bool], g: &[bool]) -> bool {
    xs.iter().all(|&x| f[x] == g[x])
}

/// Lean `Disj classes`: listed classes pairwise share no element.
pub fn disj(classes: &[Vec<usize>]) -> bool {
    (0..classes.len()).all(|i| (0..i).all(|j| classes[j].iter().all(|x| !classes[i].contains(x))))
}

/// Lean `flipOn miss spec`.
pub fn flip_on(miss: &[usize], spec: &[bool]) -> Vec<bool> {
    spec.iter().enumerate().map(|(x, &v)| if miss.contains(&x) { !v } else { v }).collect()
}

/// Lean `heads`: one representative per class.
pub fn heads(classes: &[Vec<usize>]) -> Vec<usize> {
    classes.iter().map(|c| c.first().copied().unwrap_or(0)).collect()
}

/// Lean `Valid classes R`, decided by enumerating every `spec`, `det` on the universe
/// `0..universe` (`universe <= 6`).
pub fn valid(classes: &[Vec<usize>], r: &[usize], universe: usize) -> bool {
    let table = |code: usize| -> Vec<bool> { (0..universe).map(|i| (code >> i) & 1 == 1).collect() };
    (0..1usize << universe).all(|sc| {
        let spec = table(sc);
        !class_const(classes, &spec)
            || (0..1usize << universe).all(|dc| {
                let det = table(dc);
                !class_const(classes, &det)
                    || !agree_on(r, &spec, &det)
                    || classes.iter().all(|c| agree_on(c, &spec, &det))
            })
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fx_classes() -> Vec<Vec<usize>> {
        vec![vec![0], vec![1, 2], vec![3, 4]]
    }

    #[test]
    fn fixture_complete_and_sharp() {
        // fixture_hypotheses, fixture_det_differs, fixture_complete, fixture_sharp on the
        // universe 0..8.
        let cls = fx_classes();
        let spec: Vec<bool> = (0..8).map(|x| x < 3).collect();
        let det: Vec<bool> = (0..8).map(|x| x == 0 || x == 1 || x == 2 || x == 7).collect();
        assert_ne!(spec, det);
        assert!(disj(&cls) && class_const(&cls, &spec) && class_const(&cls, &det));
        assert!(meets(&cls, &[0, 1, 3]) && agree_on(&[0, 1, 3], &spec, &det));
        assert!(cls.iter().all(|c| agree_on(c, &spec, &det)));
        let flipped = flip_on(&[3, 4], &spec);
        assert!(class_const(&cls, &flipped));
        assert!(agree_on(&[0, 1], &spec, &flipped));
        assert_ne!(spec[3], flipped[3]);
        assert!(!meets(&cls, &[0, 1]));
    }

    #[test]
    fn min_probes_exhaustive() {
        // valid_iff_meets, meets_length, min_probes, fixture_min: over all 32 probe sets
        // R within 0..5, Valid coincides with Meets, every valid set has >= 3 probes, and
        // the heads attain 3.
        let cls = fx_classes();
        let mut least = usize::MAX;
        for mask in 0..32usize {
            let r: Vec<usize> = (0..5).filter(|i| (mask >> i) & 1 == 1).collect();
            let v = valid(&cls, &r, 5);
            assert_eq!(v, meets(&cls, &r), "{r:?}");
            if v {
                least = least.min(r.len());
            }
        }
        assert_eq!(least, cls.len());
        assert_eq!(heads(&cls), vec![0, 1, 3]);
        assert!(valid(&cls, &heads(&cls), 5));
    }

    #[test]
    fn disjointness_needed() {
        // overlap_valid_not_meets, overlap_flip_not_constant, repeated_not_disjoint,
        // repeated_one_probe.
        let overlap = vec![vec![1usize, 2], vec![2]];
        assert!(valid(&overlap, &[1], 4) && !meets(&overlap, &[1]));
        let chain = vec![vec![1usize, 2], vec![2, 3]];
        let zero = vec![false; 4];
        assert!(class_const(&chain, &zero));
        assert!(!class_const(&chain, &flip_on(&[1, 2], &zero)));
        let rep = vec![vec![1usize], vec![1]];
        assert!(!disj(&rep));
        assert!(meets(&rep, &[1]) && 1 < rep.len());
    }

    #[test]
    fn nonconstant_det_fails() {
        let cls = vec![vec![0usize, 1]];
        let spec = vec![false, false];
        let det = vec![false, true];
        assert!(class_const(&cls, &spec) && meets(&cls, &[0]) && agree_on(&[0], &spec, &det));
        assert!(!class_const(&cls, &det) && !agree_on(&[0, 1], &spec, &det));
    }
}
