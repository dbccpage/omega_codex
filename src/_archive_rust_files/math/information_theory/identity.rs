//! Spine rung 6, identity of presentations: an exhaustive census over small finite
//! presentations, matched to `fm/lean/Math/WitnessedDifference/PresentationIdentity.lean`
//! (DER-700, DER-701).
//!
//! A finite presentation has carrier `0..n`, readouts `0..m`, a readout table
//! `delta[t][k]` and a zero set `zero` (a bit mask over readouts) whose induced relation
//! `t ~ k iff delta[t][k] in zero` is an equivalence (the three laws of `DiffObs`).
//! An isomorphism `P -> Q` on the same `n, m` is a pair of permutations `(car, res)` with
//! `res[P.delta[t][k]] = Q.delta[car[t]][car[k]]` and `w in P.zero iff res[w] in Q.zero`.
//!
//! The census checks, for every presentation at the stated bounds:
//! * the automorphisms form a group (identity present, closed under composition and inverse);
//! * with Lean's equality, every automorphism of `P` comes from an equality exactly when the
//!   automorphism group has one element (Lean: `univalent_at_iff_rigid`); the census counts
//!   how many presentations are rigid. This is a statement about Lean's identity type, not
//!   univalence in a univalent host (OWE-350, open);
//! * a canonical form (the least image under all `(car, res)` pairs) is constant on
//!   isomorphism classes and is itself isomorphic to `P`, so for finite presentations
//!   "isomorphic" is decided by comparing canonical forms (the truncated statement
//!   `identify_iff_iso`, made decidable at these bounds by search).
//!
//! New code; nothing is copied from a legacy repository. The bounds are `n <= 3`, `m <= 3`
//! with `n * n * log m` kept small; a pass shows only the counts at those bounds.

/// Largest readout count: the zero set is a `u32` bit mask.
pub const MAX_READOUTS: usize = 32;

/// A finite presentation on carrier `0..n` with readouts `0..m`.
///
/// The fields are public for construction and reading, but every public operation checks
/// the representation first ([`FinPres::well_formed`]): `delta` has `n * n` entries, each
/// below `m`; `m <= MAX_READOUTS`; and `zero` has no bit at or above `m`. A malformed value
/// is refused (an empty answer, `None` or `false`), never indexed.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FinPres {
    pub n: usize,
    pub m: usize,
    /// Row-major `n * n` table of readouts, each `< m`.
    pub delta: Vec<usize>,
    /// Bit `w` set when readout `w` counts as zero.
    pub zero: u32,
}

/// Whether `f` is a permutation of `0..k`: length `k`, every entry below `k`, no repeat.
pub fn is_permutation(f: &[usize], k: usize) -> bool {
    if f.len() != k {
        return false;
    }
    let mut seen = vec![false; k];
    for &j in f {
        if j >= k || seen[j] {
            return false;
        }
        seen[j] = true;
    }
    true
}

impl FinPres {
    /// A checked constructor: `None` unless the representation invariants hold.
    pub fn new(n: usize, m: usize, delta: Vec<usize>, zero: u32) -> Option<FinPres> {
        let p = FinPres { n, m, delta, zero };
        if p.well_formed() { Some(p) } else { None }
    }

    /// The representation invariants that make table indexing and mask operations safe.
    pub fn well_formed(&self) -> bool {
        self.m <= MAX_READOUTS
            && self.n.checked_mul(self.n) == Some(self.delta.len())
            && self.delta.iter().all(|&v| v < self.m)
            && (self.m == MAX_READOUTS || self.zero >> self.m == 0)
    }

    fn d(&self, t: usize, k: usize) -> usize {
        self.delta[t * self.n + k]
    }

    fn is_zero(&self, w: usize) -> bool {
        self.zero >> w & 1 == 1
    }

    /// The three laws of `DiffObs`: the zero relation is reflexive, symmetric, transitive.
    /// A malformed value is not lawful.
    pub fn lawful(&self) -> bool {
        if !self.well_formed() {
            return false;
        }
        let n = self.n;
        let z = |t: usize, k: usize| self.is_zero(self.d(t, k));
        (0..n).all(|t| z(t, t))
            && (0..n).all(|t| (0..n).all(|k| !z(t, k) || z(k, t)))
            && (0..n).all(|t| {
                (0..n).all(|k| (0..n).all(|w| !(z(t, k) && z(k, w)) || z(t, w)))
            })
    }

    /// The image of `self` under `(car, res)`: the unique `Q` making `(car, res)` an
    /// isomorphism `self -> Q`. `None` unless `self` is well formed, `car` is a permutation
    /// of `0..n` and `res` a permutation of `0..m`.
    pub fn image(&self, car: &[usize], res: &[usize]) -> Option<FinPres> {
        if !self.well_formed() || !is_permutation(car, self.n) || !is_permutation(res, self.m) {
            return None;
        }
        Some(self.image_unchecked(car, res))
    }

    /// The image, for callers that have already checked `self`, `car` and `res`.
    fn image_unchecked(&self, car: &[usize], res: &[usize]) -> FinPres {
        let n = self.n;
        let mut delta = vec![0; n * n];
        for t in 0..n {
            for k in 0..n {
                delta[car[t] * n + car[k]] = res[self.d(t, k)];
            }
        }
        let mut zero = 0u32;
        for w in 0..self.m {
            if self.is_zero(w) {
                zero |= 1 << res[w];
            }
        }
        FinPres { n, m: self.m, delta, zero }
    }

    /// Whether `(car, res)` is an isomorphism `self -> other`, the finite form of a Lean
    /// `PresIso`: both presentations well formed, `car` a permutation of the carrier, `res`
    /// a permutation of the readouts, `delta` carried and zero both preserved and reflected.
    /// Because `res` is a bijection and the image is compared as a whole (zero mask
    /// included), preservation and reflection of zero are both checked.
    pub fn is_iso(&self, other: &FinPres, car: &[usize], res: &[usize]) -> bool {
        other.well_formed()
            && self.n == other.n
            && self.m == other.m
            && self.image(car, res).as_ref() == Some(other)
    }

    /// All automorphisms, as `(car, res)` pairs. Empty for a malformed value.
    pub fn automorphisms(&self) -> Vec<(Vec<usize>, Vec<usize>)> {
        let mut out = Vec::new();
        if !self.well_formed() {
            return out;
        }
        for car in permutations(self.n) {
            for res in permutations(self.m) {
                if self.image_unchecked(&car, &res) == *self {
                    out.push((car.clone(), res));
                }
            }
        }
        out
    }

    /// The least image under every `(car, res)` pair. `None` for a malformed value.
    pub fn canonical(&self) -> Option<FinPres> {
        if !self.well_formed() {
            return None;
        }
        let mut best: Option<FinPres> = None;
        for car in permutations(self.n) {
            for res in permutations(self.m) {
                let q = self.image_unchecked(&car, &res);
                if best.as_ref().map_or(true, |b| q < *b) {
                    best = Some(q);
                }
            }
        }
        best
    }

    /// Search for an isomorphism `self -> other`.
    pub fn find_iso(&self, other: &FinPres) -> Option<(Vec<usize>, Vec<usize>)> {
        if !self.well_formed() || !other.well_formed() || self.n != other.n || self.m != other.m {
            return None;
        }
        for car in permutations(self.n) {
            for res in permutations(self.m) {
                if self.image_unchecked(&car, &res) == *other {
                    return Some((car, res));
                }
            }
        }
        None
    }
}

/// All permutations of `0..k`, in lexicographic order.
pub fn permutations(k: usize) -> Vec<Vec<usize>> {
    fn go(prefix: &mut Vec<usize>, used: &mut Vec<bool>, out: &mut Vec<Vec<usize>>) {
        let k = used.len();
        if prefix.len() == k {
            out.push(prefix.clone());
            return;
        }
        for i in 0..k {
            if !used[i] {
                used[i] = true;
                prefix.push(i);
                go(prefix, used, out);
                prefix.pop();
                used[i] = false;
            }
        }
    }
    let mut out = Vec::new();
    go(&mut Vec::new(), &mut vec![false; k], &mut out);
    out
}

pub fn compose(f: &[usize], g: &[usize]) -> Vec<usize> {
    // first f, then g
    f.iter().map(|&i| g[i]).collect()
}

pub fn inverse(f: &[usize]) -> Vec<usize> {
    let mut out = vec![0; f.len()];
    for (i, &j) in f.iter().enumerate() {
        out[j] = i;
    }
    out
}

/// Every lawful presentation with carrier `0..n` and readouts `0..m`.
pub fn all_presentations(n: usize, m: usize) -> Vec<FinPres> {
    let cells = n * n;
    let total = m.pow(cells as u32);
    let mut out = Vec::new();
    for code in 0..total {
        let mut delta = vec![0; cells];
        let mut c = code;
        for slot in delta.iter_mut() {
            *slot = c % m;
            c /= m;
        }
        for zero in 0..(1u32 << m) {
            let p = FinPres { n, m, delta: delta.clone(), zero };
            if p.lawful() {
                out.push(p);
            }
        }
    }
    out
}

/// The `xor` observer on `Bool` of the Lean module: carrier `{0, 1}`, readouts `{0, 1}`,
/// `delta = xor`, zero is readout `0`.
pub fn xor_obs() -> FinPres {
    FinPres { n: 2, m: 2, delta: vec![0, 1, 1, 0], zero: 0b01 }
}

/// Census counts at one `(n, m)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Census {
    pub n: usize,
    pub m: usize,
    pub presentations: usize,
    pub rigid: usize,
    pub classes: usize,
    /// Largest automorphism group seen.
    pub max_aut: usize,
}

/// Run every check at `(n, m)`; return the counts, or the first failure.
pub fn census(n: usize, m: usize) -> Result<Census, String> {
    use std::collections::BTreeSet;
    let all = all_presentations(n, m);
    let mut rigid = 0;
    let mut max_aut = 0;
    let mut classes = BTreeSet::new();
    let cars = permutations(n);
    let ress = permutations(m);
    for p in &all {
        let aut = p.automorphisms();
        let id_car: Vec<usize> = (0..n).collect();
        let id_res: Vec<usize> = (0..m).collect();
        if !aut.contains(&(id_car, id_res)) {
            return Err(format!("identity is not an automorphism of {p:?}"));
        }
        for (c1, r1) in &aut {
            let inv = (inverse(c1), inverse(r1));
            if !aut.contains(&inv) {
                return Err(format!("automorphisms of {p:?} not closed under inverse"));
            }
            for (c2, r2) in &aut {
                let comp = (compose(c1, c2), compose(r1, r2));
                if !aut.contains(&comp) {
                    return Err(format!("automorphisms of {p:?} not closed under composition"));
                }
            }
        }
        if aut.len() == 1 {
            rigid += 1;
        }
        max_aut = max_aut.max(aut.len());
        let canon = p.canonical().ok_or_else(|| format!("malformed {p:?}"))?;
        if p.find_iso(&canon).is_none() {
            return Err(format!("canonical form of {p:?} is not isomorphic to it"));
        }
        for car in &cars {
            for res in &ress {
                let q = p.image(car, res).ok_or_else(|| format!("image refused for {p:?}"))?;
                if !q.lawful() {
                    return Err(format!("image of lawful {p:?} is not lawful"));
                }
                if q.canonical().as_ref() != Some(&canon) {
                    return Err(format!("canonical form not constant on the class of {p:?}"));
                }
            }
        }
        classes.insert(canon);
    }
    Ok(Census { n, m, presentations: all.len(), rigid, classes: classes.len(), max_aut })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn xor_obs_has_two_automorphisms_not_both_from_host_equality() {
        let p = xor_obs();
        assert!(p.lawful());
        let aut = p.automorphisms();
        // Lean: negIso (negate carrier, keep readout) and refl.
        assert_eq!(aut.len(), 2);
        assert!(aut.contains(&(vec![1, 0], vec![0, 1])));
    }

    #[test]
    fn readout_free_off_the_image() {
        // Lean: offImageObs. One carrier point, readouts (a, b) coded 2a + b, delta = (0, 0),
        // zero = first component 0, i.e. codes 0 and 1.
        let p = FinPres { n: 1, m: 4, delta: vec![0], zero: 0b0011 };
        assert!(p.lawful());
        let aut = p.automorphisms();
        // swapHigh exchanges codes 2 and 3 and keeps the carrier: a second automorphism.
        assert!(aut.contains(&(vec![0], vec![0, 1, 3, 2])));
        assert!(aut.len() > 1);
    }

    /// The reviewed counts (presentations, rigid, classes, largest automorphism group),
    /// exhaustive over every lawful presentation at each listed `(n, m)` and nothing beyond.
    pub const REVIEWED: [((usize, usize), (usize, usize, usize, usize)); 8] = [
        ((1, 1), (1, 1, 1, 1)),
        ((1, 2), (4, 4, 2, 1)),
        ((1, 3), (12, 6, 3, 2)),
        ((2, 1), (1, 0, 1, 2)),
        ((2, 2), (20, 8, 8, 2)),
        ((2, 3), (156, 72, 21, 4)),
        ((3, 1), (1, 0, 1, 6)),
        ((3, 2), (522, 420, 55, 6)),
    ];

    #[test]
    fn census_small_bounds() {
        for ((n, m), (pres, rigid, classes, max_aut)) in REVIEWED {
            let c = census(n, m).expect("census");
            assert_eq!((c.presentations, c.rigid, c.classes, c.max_aut), (pres, rigid, classes, max_aut), "at {n},{m}");
        }
    }

    // ---- 73-A: the checked isomorphism interface ----

    #[test]
    fn collapsing_readout_map_is_refused() {
        // The reviewed counterexample: res = [0, 0] collapses two readouts and fails zero
        // reflection; it cannot be a Lean PresIso.
        let p = FinPres { n: 1, m: 2, delta: vec![0], zero: 1 };
        assert!(p.well_formed());
        assert!(!p.is_iso(&p, &[0], &[0, 0]));
        assert_eq!(p.image(&[0], &[0, 0]), None);
    }

    #[test]
    fn duplicate_wrong_length_and_out_of_range_maps_are_refused() {
        let p = xor_obs();
        for (car, res) in [
            (vec![0, 0], vec![0, 1]),    // duplicate carrier entry
            (vec![0, 1], vec![1, 1]),    // duplicate readout entry
            (vec![0], vec![0, 1]),       // carrier map too short
            (vec![0, 1, 2], vec![0, 1]), // carrier map too long
            (vec![0, 1], vec![0]),       // readout map too short
            (vec![0, 2], vec![0, 1]),    // carrier entry out of range
            (vec![0, 1], vec![0, 9]),    // readout entry out of range
        ] {
            assert!(!p.is_iso(&p, &car, &res), "{car:?} {res:?}");
            assert_eq!(p.image(&car, &res), None, "{car:?} {res:?}");
        }
    }

    #[test]
    fn malformed_presentations_are_refused_without_panic() {
        let bad = [
            FinPres { n: 2, m: 2, delta: vec![0, 1, 1], zero: 1 },    // table too short
            FinPres { n: 1, m: 2, delta: vec![5], zero: 1 },          // readout out of range
            FinPres { n: 1, m: 2, delta: vec![0], zero: 0b100 },      // zero bit past m
            FinPres { n: 1, m: 40, delta: vec![0], zero: 1 },         // more readouts than the mask holds
        ];
        for p in &bad {
            assert!(!p.well_formed());
            assert!(!p.lawful());
            assert!(p.automorphisms().is_empty());
            assert_eq!(p.canonical(), None);
            assert_eq!(p.find_iso(&xor_obs()), None);
            assert!(!xor_obs().is_iso(p, &[0, 1], &[0, 1]));
            assert_eq!(FinPres::new(p.n, p.m, p.delta.clone(), p.zero), None);
        }
    }

    #[test]
    fn valid_identity_and_nontrivial_automorphism_still_accepted() {
        let p = xor_obs();
        assert!(p.is_iso(&p, &[0, 1], &[0, 1]));
        assert!(p.is_iso(&p, &[1, 0], &[0, 1]));
        let off = FinPres::new(1, 4, vec![0], 0b0011).unwrap();
        assert!(off.is_iso(&off, &[0], &[0, 1, 3, 2]));
    }

    #[test]
    fn rigid_presentations_exist_and_so_do_symmetric_ones() {
        let c = census(2, 3).unwrap();
        assert!(c.rigid > 0, "some presentation is rigid");
        assert!(c.rigid < c.presentations, "and fails somewhere");
    }

    #[test]
    fn negative_a_non_iso_pair_is_refused() {
        // Constant readout with zero everywhere vs. xor: different zero relations.
        let flat = FinPres { n: 2, m: 2, delta: vec![0, 0, 0, 0], zero: 0b01 };
        assert!(flat.lawful());
        assert!(flat.find_iso(&xor_obs()).is_none());
        assert_ne!(flat.canonical(), xor_obs().canonical());
        assert!(flat.canonical().is_some());
    }

    #[test]
    fn negative_unlawful_table_is_excluded() {
        // 0 ~ 1 but not 1 ~ 0: symmetry fails.
        let bad = FinPres { n: 2, m: 2, delta: vec![0, 0, 1, 0], zero: 0b01 };
        assert!(!bad.lawful());
    }
}
