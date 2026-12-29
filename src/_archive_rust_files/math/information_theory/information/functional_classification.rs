//! DER-69, DER-252. Functional observer classification (linkage, stability, blind spots,
//! faithfulness without tolerance) and the retention and functional signature census:
//! 19 of 64 and 20 of 32 signatures realisable, with witnesses.
//!
//! Lean modules mirrored:
//! * `WitnessedDifference.FunctionalClassification` (DER-69): `Linked`, `Stable`,
//!   `BlindSpot`, `no_blind_spot_linked`, `linked_stability`, `composed_report_linked`,
//!   `calibrated_linkage`, `linked_blind_spot`, `faithful_without_tolerance`,
//!   `injective_report_behavioral_minimal`, `inactive_behavior_iff_report`,
//!   `singleton_identity`, `singleton_no_blind_spot`.
//! * `WitnessedDifference.SignatureCensus` (DER-252): `RSig`, `rcrit`, `RWit`, `rcheck`,
//!   `rreports`, `rsucc`, `rwit`, `retention_witness_check`, `retention_count`,
//!   `retention_trivial_unique`, `retention_necessary`, `FSig`, `fcrit`, `FWit`, `fcheck`,
//!   `fdata`, `fwit`, `functional_witness_check`, `functional_count`,
//!   `functional_exclusions_disjoint`, `functional_necessary`.
//!
//! Legacy source: ADAPTED from
//! `theory_of_finite_quantum_mechanics/code/rust/src/category_theory/finite_functional_classification.rs`
//! at e45ed2e133920aa3790af8c5e072ee9829898490 (`RetentionSignature`,
//! `RetentionSignature::is_realizable`, `FiniteRetentionModel::signature`,
//! `FunctionalSignature`, `FunctionalSignature::is_realizable`,
//! `FiniteFunctionalModel::signature`). Adapted, not copied: the legacy `FiniteMoore`
//! machinery, error types, packet layer (`wdp/functional_classification.rs`) and
//! `AuthorityEffect` are left out; models here are plain tables with one context input;
//! the witnesses are the Lean `rwit` / `fwit` tables, not the legacy `realize_*`
//! constructors. The Lean module cites TFQM at 127b1519ded2786543d727ecb666dcdf079c1795;
//! the file was read at the revision above. Left unresolved: retention models with more
//! than one input symbol.
//!
//! No lower bound is stated. The census is a classification: which Boolean signatures
//! some finite model realises. The necessity half is checked here by enumerating every
//! model on at most 3 states; that is finite evidence for it, while the Lean theorems
//! `retention_necessary` / `functional_necessary` carry it for every carrier.
//! Functional predicates only; no claim about what any system experiences or is.

/// Lean `RSig` / legacy `RetentionSignature`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct RetentionSignature {
    pub nontrivial: bool,
    pub reversible: bool,
    pub observable: bool,
    pub tolerance: bool,
    pub minimal: bool,
    pub active: bool,
}

impl RetentionSignature {
    pub fn from_bits(bits: u8) -> Self {
        let b = |i: u8| (bits >> i) & 1 == 1;
        RetentionSignature { nontrivial: b(5), reversible: b(4), observable: b(3), tolerance: b(2), minimal: b(1), active: b(0) }
    }
    /// Lean `rcrit`.
    pub fn rcrit(self) -> bool {
        if self.nontrivial {
            !(self.observable && !self.tolerance && !self.minimal)
                && (self.active || (self.reversible && (self.minimal == (self.observable && !self.tolerance))))
        } else {
            self.reversible && self.observable && !self.tolerance && self.minimal && !self.active
        }
    }
    /// Legacy `RetentionSignature::is_realizable` (same predicate, legacy phrasing).
    pub fn is_realizable_legacy(self) -> bool {
        if !self.nontrivial {
            return self.reversible && self.observable && !self.tolerance && self.minimal && !self.active;
        }
        if self.observable && !self.tolerance && !self.minimal {
            return false;
        }
        if !self.active {
            return self.reversible && self.minimal == (self.observable && !self.tolerance);
        }
        true
    }
}

/// Lean `RWit`: states `0..raw.len()`, raw report, recognition map on raw values, and one
/// successor map (a single context input).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RetentionModel {
    pub raw: Vec<usize>,
    pub rmap: Vec<usize>,
    pub succ: Vec<usize>,
}

impl RetentionModel {
    pub fn n(&self) -> usize {
        self.raw.len()
    }
    /// The recognised report `recog (raw x)`.
    pub fn obs(&self, x: usize) -> usize {
        self.rmap.get(self.raw[x]).copied().unwrap_or(0)
    }
    /// The signature read off the definitions (Lean `Nontrivial`, `Reversible`,
    /// `Observable`, `Tolerance`, `Minimal`, `Active`). Minimality compares the recognised
    /// reports along the two orbits for `n * n` steps, which decides behavioural equality
    /// for one input.
    pub fn signature(&self) -> RetentionSignature {
        let n = self.n();
        let pairs = || (0..n).flat_map(move |x| (0..n).map(move |y| (x, y)));
        let behaviourally_equal = |x: usize, y: usize| {
            let (mut a, mut b) = (x, y);
            for _ in 0..n * n {
                if self.obs(a) != self.obs(b) {
                    return false;
                }
                a = self.succ[a];
                b = self.succ[b];
            }
            true
        };
        RetentionSignature {
            nontrivial: n > 1,
            reversible: pairs().all(|(x, y)| x == y || self.succ[x] != self.succ[y]),
            observable: pairs().all(|(x, y)| x == y || self.raw[x] != self.raw[y]),
            tolerance: pairs().any(|(x, y)| self.raw[x] != self.raw[y] && self.obs(x) == self.obs(y)),
            minimal: pairs().all(|(x, y)| x == y || !behaviourally_equal(x, y)),
            active: (0..n).any(|x| self.succ[x] != x),
        }
    }
}

/// Lean `rwit`: the witness model of a signature passing `rcrit`.
pub fn retention_witness(b: RetentionSignature) -> RetentionModel {
    if !b.nontrivial {
        return RetentionModel { raw: vec![0], rmap: vec![0], succ: vec![0] };
    }
    let (raw, rmap): (Vec<usize>, Vec<usize>) = match (b.minimal, b.observable, b.tolerance) {
        (true, true, false) => (vec![0, 1], vec![0, 1]),
        (true, false, false) => (vec![0, 0, 1], vec![0, 1]),
        (true, true, true) => (vec![0, 1, 2], vec![0, 0, 1]),
        (true, false, true) => (vec![0, 0, 1, 2], vec![0, 0, 1]),
        (false, true, true) => (vec![0, 1], vec![0, 0]),
        (false, false, false) => (vec![0, 0], vec![0]),
        (false, false, true) => (vec![0, 0, 1], vec![0, 0]),
        (false, true, false) => (vec![0, 1], vec![0, 1]),
    };
    let n = raw.len();
    let succ = (0..n)
        .map(|x| {
            if !b.active {
                x
            } else if b.reversible {
                (x + 1) % n
            } else if b.minimal {
                (x + 1).min(n - 1)
            } else {
                0
            }
        })
        .collect();
    RetentionModel { raw, rmap, succ }
}

/// Lean `FSig` / legacy `FunctionalSignature`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct FunctionalSignature {
    /// The report factors through the presentation (`Linked q s`).
    pub linked: bool,
    /// The presentation is stable under the context map (`Stable q t`).
    pub presentation_stable: bool,
    /// The report is stable under the context map (`Stable s t`).
    pub report_stable: bool,
    /// The report equals the declared target (`Calibrated s target`).
    pub calibrated: bool,
    /// Two different states share a presentation (`BlindSpot q`).
    pub blind_spot: bool,
}

impl FunctionalSignature {
    pub fn from_bits(bits: u8) -> Self {
        let b = |i: u8| (bits >> i) & 1 == 1;
        FunctionalSignature { linked: b(4), presentation_stable: b(3), report_stable: b(2), calibrated: b(1), blind_spot: b(0) }
    }
    /// Lean `fcrit` (and legacy `FunctionalSignature::is_realizable`).
    pub fn fcrit(self) -> bool {
        (self.blind_spot || self.linked) && !(self.linked && self.presentation_stable && !self.report_stable)
    }
}

/// Lean `FWit` / legacy `FiniteFunctionalModel`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FunctionalModel {
    pub q: Vec<usize>,
    pub s: Vec<usize>,
    pub t: Vec<usize>,
    pub target: Vec<usize>,
}

impl FunctionalModel {
    /// Legacy `FiniteFunctionalModel::signature` / Lean `fcheck`.
    pub fn signature(&self) -> FunctionalSignature {
        let n = self.q.len();
        let pairs = || (0..n).flat_map(move |x| (0..n).map(move |y| (x, y)));
        FunctionalSignature {
            linked: pairs().all(|(x, y)| self.q[x] != self.q[y] || self.s[x] == self.s[y]),
            presentation_stable: (0..n).all(|x| self.q[x] == self.q[self.t[x]]),
            report_stable: (0..n).all(|x| self.s[x] == self.s[self.t[x]]),
            calibrated: self.s == self.target,
            blind_spot: pairs().any(|(x, y)| x != y && self.q[x] == self.q[y]),
        }
    }
}

/// Lean `fwit`: the witness model of a signature passing `fcrit`.
pub fn functional_witness(b: FunctionalSignature) -> FunctionalModel {
    let q: Vec<usize> = if b.blind_spot { vec![0, 0, 1] } else { vec![0, 1] };
    let (s, t): (Vec<usize>, Vec<usize>) = match (b.blind_spot, b.linked, b.presentation_stable, b.report_stable) {
        (false, _, true, _) => (vec![0, 1], vec![0, 1]),
        (false, _, false, true) => (vec![0, 0], vec![1, 0]),
        (false, _, false, false) => (vec![0, 1], vec![1, 0]),
        (true, true, true, _) => (vec![0, 0, 1], vec![0, 1, 2]),
        (true, true, false, true) => (vec![0, 0, 0], vec![2, 2, 2]),
        (true, true, false, false) => (vec![0, 0, 1], vec![2, 2, 2]),
        (true, false, true, true) => (vec![0, 1, 2], vec![0, 1, 2]),
        (true, false, true, false) => (vec![0, 1, 2], vec![1, 0, 2]),
        (true, false, false, true) => (vec![0, 1, 0], vec![2, 1, 0]),
        (true, false, false, false) => (vec![0, 1, 0], vec![2, 2, 2]),
    };
    let mut target = s.clone();
    if !b.calibrated {
        target[0] += 1;
    }
    FunctionalModel { q, s, t, target }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;

    fn tables(n: usize, range: usize) -> Vec<Vec<usize>> {
        (0..range.pow(n as u32)).map(|c| (0..n).map(|i| c / range.pow(i as u32) % range).collect()).collect()
    }

    #[test]
    fn retention_count() {
        // retention_count: 64 signatures, 19 pass rcrit: 1 trivial, 4 nontrivial inactive,
        // 14 nontrivial active. retention_trivial_unique. The legacy predicate agrees.
        let all: Vec<RetentionSignature> = (0..64).map(RetentionSignature::from_bits).collect();
        let ok: Vec<_> = all.iter().filter(|b| b.rcrit()).collect();
        assert_eq!(ok.len(), 19);
        assert_eq!(ok.iter().filter(|b| !b.nontrivial).count(), 1);
        assert_eq!(ok.iter().filter(|b| b.nontrivial && !b.active).count(), 4);
        assert_eq!(ok.iter().filter(|b| b.nontrivial && b.active).count(), 14);
        let trivial = RetentionSignature {
            nontrivial: false, reversible: true, observable: true, tolerance: false, minimal: true, active: false,
        };
        assert!(ok.iter().any(|b| **b == trivial));
        assert!(all.iter().all(|b| b.rcrit() == b.is_realizable_legacy()));
    }

    #[test]
    fn retention_witnesses_match() {
        // retention_witness_check: every signature passing rcrit is the signature of its
        // witness, and the witness has at most 4 states.
        for b in (0..64).map(RetentionSignature::from_bits).filter(|b| b.rcrit()) {
            let m = retention_witness(b);
            assert!(m.n() <= 4);
            assert_eq!(m.signature(), b, "{b:?}");
        }
    }

    #[test]
    fn retention_necessary_small_models() {
        // retention_necessary on every model with at most 3 states (raw and recognised
        // values below n): each realised signature passes rcrit. Also the DER-69 lemmas
        // faithful_without_tolerance, injective_report_behavioral_minimal,
        // inactive_behavior_iff_report, singleton_identity.
        let mut realised = BTreeSet::new();
        for n in 1..=3usize {
            let ts = tables(n, n);
            for raw in &ts {
                for rmap in &ts {
                    for succ in &ts {
                        let m = RetentionModel { raw: raw.clone(), rmap: rmap.clone(), succ: succ.clone() };
                        let sg = m.signature();
                        assert!(sg.rcrit(), "{m:?}");
                        realised.insert(sg);
                        let obs_injective = (0..n).all(|x| (0..x).all(|y| m.obs(x) != m.obs(y)));
                        if sg.observable && !sg.tolerance {
                            assert!(obs_injective && sg.minimal);
                        }
                        if !sg.active {
                            assert_eq!(sg.minimal, obs_injective);
                            assert!(sg.reversible);
                        }
                        if n == 1 {
                            assert!(!sg.active);
                        }
                    }
                }
            }
        }
        assert!(realised.len() <= 19);
    }

    #[test]
    fn functional_count() {
        // functional_count and functional_exclusions_disjoint.
        let all: Vec<FunctionalSignature> = (0..32).map(FunctionalSignature::from_bits).collect();
        assert_eq!(all.iter().filter(|b| b.fcrit()).count(), 20);
        assert_eq!(all.iter().filter(|b| !b.blind_spot && !b.linked).count(), 8);
        assert_eq!(all.iter().filter(|b| b.linked && b.presentation_stable && !b.report_stable).count(), 4);
        assert_eq!(
            all.iter()
                .filter(|b| (!b.blind_spot && !b.linked) && (b.linked && b.presentation_stable && !b.report_stable))
                .count(),
            0
        );
    }

    #[test]
    fn functional_witnesses_match() {
        // functional_witness_check: witnesses on at most 3 states realise all 20.
        for b in (0..32).map(FunctionalSignature::from_bits).filter(|b| b.fcrit()) {
            let m = functional_witness(b);
            assert!(m.q.len() <= 3);
            assert_eq!(m.signature(), b, "{b:?}");
        }
    }

    #[test]
    fn functional_census_small_models() {
        // functional_necessary on every model with at most 3 states, with the DER-69
        // lemmas no_blind_spot_linked, linked_stability, linked_blind_spot,
        // calibrated_linkage, composed_report_linked, singleton_no_blind_spot. The
        // signatures realised on at most 3 states are exactly the 20 passing fcrit.
        let mut realised = BTreeSet::new();
        for n in 1..=3usize {
            let ts = tables(n, n);
            for q in &ts {
                for s in &ts {
                    // composed_report_linked: a report computed from q is linked.
                    let composed: Vec<usize> = q.iter().map(|&v| s[v]).collect();
                    let cm = FunctionalModel { q: q.clone(), s: composed.clone(), t: (0..n).collect(), target: composed };
                    assert!(cm.signature().linked);
                    for t in &ts {
                        for calibrated in [true, false] {
                            let mut target = s.clone();
                            if !calibrated {
                                target[0] += 1;
                            }
                            let m = FunctionalModel { q: q.clone(), s: s.clone(), t: t.clone(), target: target.clone() };
                            let sg = m.signature();
                            assert!(sg.fcrit(), "{m:?}");
                            realised.insert(sg);
                            assert!(sg.blind_spot || sg.linked);
                            assert!(!(sg.linked && sg.presentation_stable) || sg.report_stable);
                            if sg.linked && sg.blind_spot {
                                assert!((0..n).any(|x| (0..x).any(|y| s[x] == s[y])));
                            }
                            if sg.calibrated {
                                let via_target = FunctionalModel { s: target.clone(), ..m.clone() };
                                assert_eq!(via_target.signature().linked, sg.linked);
                            }
                            if n == 1 {
                                assert!(!sg.blind_spot);
                            }
                        }
                    }
                }
            }
        }
        let want: BTreeSet<_> = (0..32).map(FunctionalSignature::from_bits).filter(|b| b.fcrit()).collect();
        assert_eq!(realised, want);
    }
}
