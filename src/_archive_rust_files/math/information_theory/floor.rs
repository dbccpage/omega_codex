//! Rung 1 (Floor) kernels: finite, exact mirrors of the Lean theorems of the
//! derived nodes on spine rung 1 (docs/codex_spine.md) that had no Rust:
//! DER-03, DER-45, TFQ-0630, TFQ-0537, TFQ-0453, DER-86, DER-87, DER-102,
//! DER-331, DER-333 and DER-335.
//!
//! What this file is. Every carrier is an explicit finite set `{0, .., n-1}`
//! (`Bool` is `{0, 1}` with `false = 0`, `true = 1`; `Unit` is `{0}`;
//! `Fin n` is `{0, .., n-1}`), every relation is a bit table ([`Rel`]), and
//! every map is a value table (`&[usize]`). The functions here compute; the
//! quantification over the finite classes is done by the tests in
//! `code/rust/tests/spine/floor.rs`, which compare the results with the Lean
//! statements.
//!
//! What this file is not. A Lean theorem about arbitrary types is mirrored
//! only on the finite carriers enumerated by the tests; the Lean module named
//! in each doc comment is the proof, and nothing here extends it. Theorems
//! about `Prop` (weak excluded middle and its equivalents in DER-86) have no
//! computable content and are not mirrored; each such omission is named in
//! the doc comment of the module concerned.
//!
//! Legacy sources. The legacy Rust trees were read for code to adapt
//! (`theory_of_finite_quantum_mechanics/code/rust/src/wdp`, `genesis_tm` at
//! e45ed2e133920aa3790af8c5e072ee9829898490; `anomalon/omega_engine/crates_rs`
//! at cdbd787a9f011d6e3391db12a04d3c9e5436e8a5; `19L57G1` at
//! 45bb09864f9b52ed5ecf66e977ca81f0ed623de7, which holds no Rust). Their
//! relations are keyed by strings or tied to their own carriers and none
//! states these theorems, so no legacy code is adapted here; the file is
//! written against the Lean modules of this repository only.

/// Finite binary relation on the carrier `{0, .., n-1}`, `n <= 8`, stored as
/// a bit table: bit `x * n + y` is set exactly when `x` is related to `y`.
///
/// Shared carrier of every node mirrored in this file. It plays the part of
/// `X -> X -> Prop` (or `Bool`-valued tables such as `Rel2` of
/// `fm/lean/TorsorAndOperations.lean`, DER-03) on a finite carrier.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Rel {
    n: usize,
    bits: u64,
}

impl Rel {
    /// Largest carrier size a [`Rel`] can hold (64 bits, 8 x 8).
    pub const MAX_N: usize = 8;

    /// Relation on `n` points from a raw bit table; bits beyond `n * n` are dropped.
    /// Shared helper (all nodes of this file).
    pub fn new(n: usize, bits: u64) -> Rel {
        assert!(n <= Self::MAX_N, "carrier too large for a bit table");
        let mask = if n * n == 64 { u64::MAX } else { (1u64 << (n * n)) - 1 };
        Rel { n, bits: bits & mask }
    }

    /// The empty relation on `n` points (`emptyTwo` of TFQ-0537 at `n = 2`,
    /// `E2` of DER-03 at `n = 2`).
    pub fn empty(n: usize) -> Rel {
        Rel::new(n, 0)
    }

    /// The full relation on `n` points (`Full`, `FULL2` of DER-335; `selfLoop`
    /// of TFQ-0537 and `loop` of DER-102 at `n = 1`).
    pub fn full(n: usize) -> Rel {
        Rel::new(n, u64::MAX)
    }

    /// Relation with exactly the listed pairs. Shared helper.
    pub fn from_pairs(n: usize, pairs: &[(usize, usize)]) -> Rel {
        let mut bits = 0u64;
        for &(x, y) in pairs {
            assert!(x < n && y < n, "pair outside the carrier");
            bits |= 1u64 << (x * n + y);
        }
        Rel::new(n, bits)
    }

    /// Relation from a predicate on pairs. Shared helper.
    pub fn from_fn(n: usize, f: impl Fn(usize, usize) -> bool) -> Rel {
        let mut bits = 0u64;
        for x in 0..n {
            for y in 0..n {
                if f(x, y) {
                    bits |= 1u64 << (x * n + y);
                }
            }
        }
        Rel::new(n, bits)
    }

    /// The least relation containing the pair `(a, b)`: `edge a b` of
    /// `fm/lean/Math/WitnessedDifference/PointingFloor.lean` (DER-331).
    pub fn edge(n: usize, a: usize, b: usize) -> Rel {
        Rel::from_pairs(n, &[(a, b)])
    }

    /// Carrier size. Shared helper.
    pub fn n(&self) -> usize {
        self.n
    }

    /// Raw bit table. Shared helper.
    pub fn bits(&self) -> u64 {
        self.bits
    }

    /// Whether `x` is related to `y`. Points outside the carrier are related to nothing.
    pub fn holds(&self, x: usize, y: usize) -> bool {
        x < self.n && y < self.n && (self.bits >> (x * self.n + y)) & 1 == 1
    }

    /// The related pairs, in row order. Shared helper.
    pub fn pairs(&self) -> Vec<(usize, usize)> {
        let mut out = Vec::new();
        for x in 0..self.n {
            for y in 0..self.n {
                if self.holds(x, y) {
                    out.push((x, y));
                }
            }
        }
        out
    }

    /// Some point is related to itself (negation of `Legal` of DER-87, of
    /// `Irrefl` of DER-102 / DER-331 / DER-335, of `protectedLaw` of DER-45).
    pub fn has_loop(&self) -> bool {
        (0..self.n).any(|x| self.holds(x, x))
    }

    /// No point is related to itself: `Irrefl` (DER-03, DER-86, DER-102,
    /// DER-331, DER-333, DER-335), `Legal` (DER-87), `protectedLaw` (DER-45).
    pub fn is_irrefl(&self) -> bool {
        !self.has_loop()
    }

    /// `r x y -> r y x` for all pairs. Used by DER-331 (`half_symm`).
    pub fn is_symmetric(&self) -> bool {
        self.pairs().iter().all(|&(x, y)| self.holds(y, x))
    }

    /// No pair is related both ways and no loop: the conclusion of
    /// `own_ends_asymm` and `step_oneway` (DER-333).
    pub fn is_asymmetric(&self) -> bool {
        self.pairs().iter().all(|&(x, y)| !self.holds(y, x))
    }

    /// Containment of relations on the same carrier (`edge_least` of DER-331,
    /// `loop_survives_additions` of DER-87).
    pub fn is_subset_of(&self, other: &Rel) -> bool {
        self.n == other.n && self.bits & !other.bits == 0
    }

    /// The converse relation (`quiver_reverse_iff` of DER-331).
    pub fn converse(&self) -> Rel {
        Rel::from_fn(self.n, |x, y| self.holds(y, x))
    }

    /// Union of two relations on the same carrier (symmetric closure in
    /// `half_of_quiver`, DER-331).
    pub fn union(&self, other: &Rel) -> Rel {
        assert_eq!(self.n, other.n);
        Rel::new(self.n, self.bits | other.bits)
    }

    /// `Image q R` of `fm/lean/Math/WitnessedDifference/IdentificationObstruction.lean`
    /// (DER-87): what is asserted on `{0, .., m-1}` after each point `x` is
    /// replaced by `q[x]`.
    pub fn image(&self, q: &[usize], m: usize) -> Rel {
        assert_eq!(q.len(), self.n);
        let mut out = Rel::empty(m);
        for (x, y) in self.pairs() {
            assert!(q[x] < m && q[y] < m, "replacement leaves the target carrier");
            out.bits |= 1u64 << (q[x] * m + q[y]);
        }
        out
    }

    /// Every relation on `n` points, `n <= 4` (1, 2, 16, 512, 65536 relations).
    /// Shared enumerator; at `n = 2` these are the 16 relations on two points.
    pub fn all(n: usize) -> impl Iterator<Item = Rel> {
        assert!(n <= 4, "exhaustive enumeration is limited to four points");
        (0u64..(1u64 << (n * n))).map(move |bits| Rel::new(n, bits))
    }
}

/// Every function `{0, .., n-1} -> {0, .., m-1}` as a value table (`m^n`
/// tables; one empty table when `n = 0`). Shared enumerator.
pub fn maps(n: usize, m: usize) -> Vec<Vec<usize>> {
    let mut out = vec![Vec::new()];
    for _ in 0..n {
        let mut next = Vec::with_capacity(out.len() * m.max(1));
        for f in &out {
            for v in 0..m {
                let mut g = f.clone();
                g.push(v);
                next.push(g);
            }
        }
        out = next;
    }
    out
}

/// Whether a value table is injective. `Injective` of DER-335; the conclusion
/// of `d2_map_injective` (DER-102) and `beginning_embeds` (DER-333).
pub fn is_injective(f: &[usize]) -> bool {
    (0..f.len()).all(|x| (0..x).all(|y| f[x] != f[y]))
}

/// Pointed witnessed relation on a finite carrier: `PtdRel` of
/// `fm/lean/PointedInitiality.lean` (DER-102), also the
/// `Setting` of NineReadings as used by DER-331 with its fields `ret`, `prot`
/// and `Ops` dropped (they are `False` in every fixture mirrored here).
///
/// The Lean structure carries the proof `w : r a b`; here [`Ptd::new`]
/// refuses a pointing whose edge is not asserted, and [`Ptd::raw`] builds the
/// unchecked triple for the readings of DER-331 that are asked of settings
/// without that proof.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Ptd {
    /// The relation `r`.
    pub rel: Rel,
    /// The first designated point `a`.
    pub a: usize,
    /// The second designated point `b`.
    pub b: usize,
}

impl Ptd {
    /// `PtdRel` of DER-102: `None` unless `a`, `b` lie in the carrier and `r a b` holds.
    pub fn new(rel: Rel, a: usize, b: usize) -> Option<Ptd> {
        if rel.holds(a, b) {
            Some(Ptd { rel, a, b })
        } else {
            None
        }
    }

    /// A `Setting` of DER-331 without the asserted-edge proof (points must lie in the carrier).
    pub fn raw(rel: Rel, a: usize, b: usize) -> Ptd {
        assert!(a < rel.n() && b < rel.n());
        Ptd { rel, a, b }
    }

    /// Every `PtdRel` on the carrier `{0, .., n-1}`, `n <= 4`: all relations,
    /// all pointings with the edge asserted. Comparison class of the bounded
    /// initiality checks of DER-102, DER-333 and DER-335.
    pub fn all(n: usize) -> Vec<Ptd> {
        let mut out = Vec::new();
        for rel in Rel::all(n) {
            for (a, b) in rel.pairs() {
                out.push(Ptd { rel, a, b });
            }
        }
        out
    }
}

/// `Hom P T` of DER-102 as a predicate on a value table: `f a = a`, `f b = b`
/// and `r`-edges go to `r`-edges.
pub fn is_hom(p: &Ptd, t: &Ptd, f: &[usize]) -> bool {
    f.len() == p.rel.n()
        && f.iter().all(|&v| v < t.rel.n())
        && f[p.a] == t.a
        && f[p.b] == t.b
        && p.rel.pairs().iter().all(|&(x, y)| t.rel.holds(f[x], f[y]))
}

/// All morphisms `P -> T` of DER-102, as value tables. By `hom_ext` a
/// morphism is its underlying function, so the tables are the morphisms.
pub fn homs(p: &Ptd, t: &Ptd) -> Vec<Vec<usize>> {
    maps(p.rel.n(), t.rel.n())
        .into_iter()
        .filter(|f| is_hom(p, t, f))
        .collect()
}

/// Bounded form of `Initial P` of DER-102: exactly one morphism from `P`
/// into every pointed witnessed relation on a carrier of size `1..=bound`
/// (`bound <= 4`). The Lean `Initial` quantifies over every carrier in
/// `Type`; this checks the listed finite carriers only.
pub fn is_initial_up_to(p: &Ptd, bound: usize) -> bool {
    (1..=bound).all(|n| Ptd::all(n).iter().all(|t| homs(p, t).len() == 1))
}

/// DER-03, `fm/lean/TorsorAndOperations.lean`, section 5 (root-to-two-point
/// carrier bounds, OQ-01 / RT-03) and section 6 (symmetry floor).
///
/// Mirrored on finite carriers: all nine listed theorems. The six stated
/// over arbitrary types (`subsingleton_image_no_irrefl_witness`,
/// `indexed_admission_requires_index_ne`,
/// `list_expansion_requires_length_two`, `second_token_required`,
/// `equivariant_fixed_point_preserved`, `equivariant_family_invariant`) are
/// checked by the tests on small carriers only.
pub mod der_03 {
    use super::{maps, Rel};

    /// `counterpart` (the swap of `Bool`) used by `equivariant_witness_is_S2Bool`
    /// and `no_swap_fixed_offdiag_pair`.
    pub fn counterpart(x: usize) -> usize {
        1 - x
    }

    /// `D2` of `fm/lean/TorsorAndOperations.lean`: the single pair `false -> true`.
    pub fn d2() -> Rel {
        Rel::edge(2, 0, 1)
    }

    /// `D2rev` of `fm/lean/TorsorAndOperations.lean`: the single pair `true -> false`.
    pub fn d2rev() -> Rel {
        Rel::edge(2, 1, 0)
    }

    /// `S2Bool` of `fm/lean/TorsorAndOperations.lean`: both off-diagonal pairs.
    pub fn s2bool() -> Rel {
        Rel::from_pairs(2, &[(0, 1), (1, 0)])
    }

    /// Hypothesis `heq` of `equivariant_witness_is_S2Bool`:
    /// `R (counterpart x) (counterpart y) = R x y` on two points.
    pub fn is_swap_equivariant(r: &Rel) -> bool {
        r.n() == 2
            && (0..2).all(|x| (0..2).all(|y| r.holds(counterpart(x), counterpart(y)) == r.holds(x, y)))
    }

    /// Hypothesis `hne` of `equivariant_witness_is_S2Bool`: an off-diagonal pair is related.
    pub fn has_offdiag_pair(r: &Rel) -> bool {
        r.holds(0, 1) || r.holds(1, 0)
    }

    /// `equivariant_witness_is_S2Bool`: the relations among all 16 on two
    /// points that are irreflexive, non-empty and, when `equivariant` is set,
    /// swap-equivariant. With the flag the Lean theorem says the list is `[S2Bool]`.
    pub fn irreflexive_witnesses(equivariant: bool) -> Vec<Rel> {
        Rel::all(2)
            .filter(|r| r.is_irrefl() && has_offdiag_pair(r) && (!equivariant || is_swap_equivariant(r)))
            .collect()
    }

    /// `subsingleton_image_no_irrefl_witness`: the maps `f` from the one-point
    /// carrier into the carrier of `r` with `r (f x) (f y)`. Empty for irreflexive `r`.
    pub fn subsingleton_image_witnesses(r: &Rel) -> Vec<Vec<usize>> {
        maps(1, r.n()).into_iter().filter(|f| r.holds(f[0], f[0])).collect()
    }

    /// `indexed_admission_requires_index_ne`: with `X0` the one-point carrier,
    /// `step[i]` is `step i x`; returns the index pairs `(i, j)` with
    /// `R (step i x) (step j y)`. For irreflexive `R` every returned pair has `i != j`.
    pub fn indexed_admissions(r: &Rel, step: &[usize]) -> Vec<(usize, usize)> {
        let mut out = Vec::new();
        for i in 0..step.len() {
            for j in 0..step.len() {
                if r.holds(step[i], step[j]) {
                    out.push((i, j));
                }
            }
        }
        out
    }

    /// `list_expansion_requires_length_two`: the pairs `(a, b)` of members of
    /// the expansion list `F x0` with `R a b`. For irreflexive `R` a
    /// non-empty result needs `a != b` and a list of length at least two.
    pub fn related_members(r: &Rel, list: &[usize]) -> Vec<(usize, usize)> {
        r.pairs()
            .into_iter()
            .filter(|(a, b)| list.contains(a) && list.contains(b))
            .collect()
    }

    /// `second_token_required`: `step_false` and `step_true` are the states
    /// `step q0 false` and `step q0 true`; returns whether the hypothesis
    /// (`readout` separates them) holds. The Lean conclusion is then
    /// `step_false != step_true`.
    pub fn readout_separates(step_false: usize, step_true: usize, readout: &[bool]) -> bool {
        readout[step_false] != readout[step_true]
    }

    /// `no_swap_fixed_offdiag_pair`: the pairs `p` of `Bool x Bool` with
    /// `p.1 != p.2` that the swap of both components fixes. The Lean theorem says: none.
    pub fn swap_fixed_offdiag_pairs() -> Vec<(usize, usize)> {
        let mut out = Vec::new();
        for x in 0..2 {
            for y in 0..2 {
                if x != y && (counterpart(x), counterpart(y)) == (x, y) {
                    out.push((x, y));
                }
            }
        }
        out
    }

    /// Hypothesis `heq` of `equivariant_fixed_point_preserved`: `f (sigma x) = sigma (f x)`.
    pub fn commutes(sigma: &[usize], f: &[usize]) -> bool {
        (0..sigma.len()).all(|x| f[sigma[x]] == sigma[f[x]])
    }

    /// `equivariant_family_invariant`: hypothesis `F (actS s) = (F s).map actR`
    /// for a family `F : S -> List R` given as one list per point of `S`.
    pub fn family_equivariant(act_s: &[usize], act_r: &[usize], family: &[Vec<usize>]) -> bool {
        (0..act_s.len()).all(|s| family[act_s[s]] == map_list(act_r, &family[s]))
    }

    /// `(F s).map actR` of `equivariant_family_invariant`.
    pub fn map_list(act_r: &[usize], list: &[usize]) -> Vec<usize> {
        list.iter().map(|&x| act_r[x]).collect()
    }

    /// `swap3` of `fm/lean/TorsorAndOperations.lean`: fixes `0`, exchanges `1` and `2`.
    pub fn swap3() -> Vec<usize> {
        vec![0, 2, 1]
    }

    /// `offer12` of `fm/lean/TorsorAndOperations.lean`: the two-element offer `{1, 2}`.
    pub fn offer12() -> Vec<bool> {
        vec![false, true, true]
    }

    /// `swap3_deterministic_vs_multi_offer`, first conjunct: the endomaps of
    /// `Fin 3` that commute with `sigma`. For `sigma = swap3` each sends `0` to `0`.
    pub fn equivariant_endomaps(sigma: &[usize]) -> Vec<Vec<usize>> {
        maps(sigma.len(), sigma.len()).into_iter().filter(|f| commutes(sigma, f)).collect()
    }

    /// `swap3_deterministic_vs_multi_offer`, second conjunct: the offer is `sigma`-invariant.
    pub fn offer_invariant(sigma: &[usize], offer: &[bool]) -> bool {
        (0..sigma.len()).all(|x| offer[sigma[x]] == offer[x])
    }

    /// `swap3_deterministic_vs_multi_offer`, third conjunct: the members of
    /// the offer that `sigma` fixes. For `swap3` and `offer12`: none.
    pub fn offer_fixed_members(sigma: &[usize], offer: &[bool]) -> Vec<usize> {
        (0..sigma.len()).filter(|&x| offer[x] && sigma[x] == x).collect()
    }
}

/// DER-45 and TFQ-0630 (both name
/// `fm/lean/WitnessedDifference/PrimitiveTermsFloor.lean`): the explicit
/// admission floor.
///
/// Mirrored: all eight listed theorems. `endpoints_apart`,
/// `no_cut_on_subsingleton` and `identification_breaks_law` are stated in
/// Lean for every type `V`; the tests enumerate cuts on carriers of at most
/// three points. The cost statements are about the declared two-response
/// language only, as in the Lean comment; no cost theorem for another
/// language is claimed.
pub mod primitive_terms_floor {
    use super::Rel;

    /// `ExhibitedCut V` on a finite carrier: a relation, two points, the
    /// exhibited pair and the protected law (no loop). Built only by
    /// [`ExhibitedCut::new`], which checks both proof fields.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub struct ExhibitedCut {
        relation: Rel,
        first: usize,
        second: usize,
    }

    impl ExhibitedCut {
        /// `ExhibitedCut` of DER-45 / TFQ-0630: `None` unless
        /// `relation first second` holds (`exhibited`) and the relation has
        /// no loop (`protectedLaw`).
        pub fn new(relation: Rel, first: usize, second: usize) -> Option<ExhibitedCut> {
            if relation.holds(first, second) && relation.is_irrefl() {
                Some(ExhibitedCut { relation, first, second })
            } else {
                None
            }
        }

        /// Field `relation` of `ExhibitedCut`.
        pub fn relation(&self) -> Rel {
            self.relation
        }

        /// Field `first` of `ExhibitedCut`.
        pub fn first(&self) -> usize {
            self.first
        }

        /// Field `second` of `ExhibitedCut`.
        pub fn second(&self) -> usize {
            self.second
        }

        /// Every exhibited cut on `n` points, `n <= 4`. Class enumerated for
        /// `endpoints_apart` and `no_cut_on_subsingleton`.
        pub fn all(n: usize) -> Vec<ExhibitedCut> {
            let mut out = Vec::new();
            for relation in Rel::all(n).filter(Rel::is_irrefl) {
                for (first, second) in relation.pairs() {
                    out.push(ExhibitedCut { relation, first, second });
                }
            }
            out
        }
    }

    /// Hypothesis `preserves` of `identification_breaks_law`:
    /// `cut.relation x y -> target (q x) (q y)`.
    pub fn preserves(cut: &ExhibitedCut, q: &[usize], target: &Rel) -> bool {
        cut.relation.pairs().iter().all(|&(x, y)| target.holds(q[x], q[y]))
    }

    /// `instance_without_law_allows_singleton`: a relation on the one-point
    /// carrier with an instance (the full one).
    pub fn singleton_instance_without_law() -> Rel {
        Rel::full(1)
    }

    /// `law_without_instance_allows_singleton`: a relation on the one-point
    /// carrier with the law (the empty one).
    pub fn singleton_law_without_instance() -> Rel {
        Rel::empty(1)
    }

    /// `forwardCut`: the cut `false -> true` on `Bool`.
    pub fn forward_cut() -> ExhibitedCut {
        ExhibitedCut::new(Rel::edge(2, 0, 1), 0, 1).expect("forward cut is a cut")
    }

    /// `reverseCut`: the cut `true -> false` on `Bool`.
    pub fn reverse_cut() -> ExhibitedCut {
        ExhibitedCut::new(Rel::edge(2, 1, 0), 1, 0).expect("reverse cut is a cut")
    }

    /// `SeparationResponse` of the declared unary/binary separation language.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub enum SeparationResponse {
        /// `unaryMark`.
        UnaryMark,
        /// `binaryLink`.
        BinaryLink,
    }

    /// `itemCost` (`raw_item_cost_ties`): two admitted items for either response.
    pub fn item_cost(_response: SeparationResponse) -> u32 {
        2
    }

    /// `arityCost` (`declared_arity_cost_selects`): the declared arity tie-breaker.
    pub fn arity_cost(response: SeparationResponse) -> u32 {
        match response {
            SeparationResponse::UnaryMark => 1,
            SeparationResponse::BinaryLink => 2,
        }
    }
}

/// TFQ-0537, `fm/lean/Math/WitnessedDifference/PointedRelation.lean`: relatedness,
/// distinctness and irreflexivity of a pointed relation.
///
/// Mirrored: all seven listed theorems, on finite carriers. The Lean
/// non-implications are negated universal statements over every carrier in a
/// universe; here the countermodels are the same two fixtures and the search
/// functions find them among all pointed relations of bounded size. The
/// positive implication is checked on carriers of at most three points.
pub mod tfq_0537 {
    use super::Rel;

    /// `selfLoop`: the full relation on the one-point carrier.
    pub fn self_loop() -> Rel {
        Rel::full(1)
    }

    /// `emptyTwo`: the empty relation on the two-point carrier.
    pub fn empty_two() -> Rel {
        Rel::empty(2)
    }

    /// `related_not_implies_distinct`: the pointed relations `(R, a, b)` on
    /// `n` points with `R a b` and `a = b`.
    pub fn related_not_distinct(n: usize) -> Vec<(Rel, usize, usize)> {
        let mut out = Vec::new();
        for r in Rel::all(n) {
            for a in 0..n {
                if r.holds(a, a) {
                    out.push((r, a, a));
                }
            }
        }
        out
    }

    /// `distinct_not_implies_related`: the pointed relations `(R, a, b)` on
    /// `n` points with `a != b` and not `R a b`.
    pub fn distinct_not_related(n: usize) -> Vec<(Rel, usize, usize)> {
        let mut out = Vec::new();
        for r in Rel::all(n) {
            for a in 0..n {
                for b in 0..n {
                    if a != b && !r.holds(a, b) {
                        out.push((r, a, b));
                    }
                }
            }
        }
        out
    }

    /// `irreflexive_related_implies_distinct`: the counterexamples on `n`
    /// points, that is irreflexive `R` with `R a b` and `a = b`. The Lean
    /// theorem says there are none. With `require_irrefl` unset the
    /// irreflexivity hypothesis is dropped (used by the mutation test).
    pub fn related_equal_pairs(n: usize, require_irrefl: bool) -> Vec<(Rel, usize)> {
        let mut out = Vec::new();
        for r in Rel::all(n) {
            if require_irrefl && !r.is_irrefl() {
                continue;
            }
            for (a, b) in r.pairs() {
                if a == b {
                    out.push((r, a));
                }
            }
        }
        out
    }
}

/// TFQ-0453, `fm/lean/WitnessedDifference/WdpBatch7.lean`. The node's own
/// section is "minimal or initial refused" (`no_hom_from_self_loop_to_strict_clock`,
/// `stuttered_adequate_process_not_state_minimal`); the DAG entry lists all
/// ten theorems of the file and all ten are mirrored.
///
/// `no_hom_from_self_loop_to_strict_clock` is stated for arbitrary types and
/// is checked on carriers of at most three states; the arithmetic identities
/// are checked on a finite window of naturals.
pub mod tfq_0453 {
    use super::maps;

    /// `allPairsCount n = n * (n - 1) / 2` (`closure_round_bound_allPairs`).
    pub fn all_pairs_count(n: u64) -> u64 {
        n * n.saturating_sub(1) / 2
    }

    /// `closure_fixpoint_no_unresolved_demand`: the off-diagonal pairs of a
    /// separation table (`sep[i][j]`) that are still unresolved.
    pub fn unresolved_pairs(sep: &[Vec<bool>]) -> Vec<(usize, usize)> {
        let mut out = Vec::new();
        for i in 0..sep.len() {
            for j in 0..sep.len() {
                if i != j && !sep[i][j] {
                    out.push((i, j));
                }
            }
        }
        out
    }

    /// `postFixpointNewDemands` (`collapsed_pair_needs_external_policy_or_supply`).
    pub fn post_fixpoint_new_demands(unresolved_pairs: u64, fresh_supply: u64, external_goal: bool) -> u64 {
        unresolved_pairs + fresh_supply + u64::from(external_goal)
    }

    /// `u0fActiveMarks` (`identity_is_index_not_profile_u0f`,
    /// `distinct_indices_can_share_profile`): the active unary mark profile of each datum.
    pub fn u0f_active_marks(datum: usize) -> Vec<bool> {
        match datum {
            1 => vec![true],
            _ => Vec::new(),
        }
    }

    /// `no_hom_from_self_loop_to_strict_clock`: the clock homomorphisms
    /// `h` with `h (stepS s) = stepT (h s)`, as value tables.
    pub fn clock_homs(step_s: &[usize], step_t: &[usize]) -> Vec<Vec<usize>> {
        maps(step_s.len(), step_t.len())
            .into_iter()
            .filter(|h| (0..step_s.len()).all(|s| h[step_s[s]] == step_t[h[s]]))
            .collect()
    }

    /// Whether a step map has a fixed point (`hloop` for the source, the
    /// negation of `hclock` for the target of
    /// `no_hom_from_self_loop_to_strict_clock`).
    pub fn has_fixed_point(step: &[usize]) -> bool {
        (0..step.len()).any(|s| step[s] == s)
    }

    /// `minimal2Obs`: the identity readout on `Bool`.
    pub fn minimal2_obs(b: bool) -> bool {
        b
    }

    /// `stuttered3Obs`: the three-state stuttered readout.
    pub fn stuttered3_obs(x: usize) -> bool {
        x != 0
    }

    /// `inertStep` (clause a of `sealed_terminal_clauses_a_to_f_bundle`).
    pub fn inert_step(x: usize) -> usize {
        x
    }

    /// `emptyJudgmentProfile` (clause b).
    pub fn empty_judgment_profile(_x: usize) -> Vec<bool> {
        Vec::new()
    }

    /// `firstSeparationMinCost` (clause c).
    pub const FIRST_SEPARATION_MIN_COST: u64 = 2;
    /// `readingLMu1TiedClasses` (clause d).
    pub const READING_L_MU1_TIED_CLASSES: u64 = 3;
    /// `readingFMu1Classes` (clause d).
    pub const READING_F_MU1_CLASSES: u64 = 5;
    /// `mu2UniqueClassCount` (clause d).
    pub const MU2_UNIQUE_CLASS_COUNT: u64 = 1;

    /// `unaryMarkResponse` (clause e).
    pub fn unary_mark_response(marked: usize, x: usize) -> bool {
        marked == x
    }

    /// `completeGraphEdges m = m * (m - 1) / 2`
    /// (`sn4_terminal_demand_empty_with_retained_history`,
    /// `complete_graph_cycle_rank_identity`).
    pub fn complete_graph_edges(m: u64) -> u64 {
        m * m.saturating_sub(1) / 2
    }

    /// `completeGraphCycleRank m = m * (m - 1) / 2 - (m - 1)`, with the
    /// truncated subtraction of `Nat`.
    pub fn complete_graph_cycle_rank(m: u64) -> u64 {
        (m * m.saturating_sub(1) / 2).saturating_sub(m.saturating_sub(1))
    }
}

/// DER-86, `fm/lean/Studies/OccurrenceLadder.lean`: asserted, irreflexive,
/// readout-separated, occurred and retained witnessing.
///
/// Mirrored on finite carriers: sections 1 to 6 except the items below.
///
/// Not mirrored, with the reason:
/// * `bit_register_on_prop_gives_wem`, `prop_ne_cotrans_iff_wem`,
///   `id_readout_on_prop_isApart_iff_wem`, `bit_register_on_prop_gives_isApart`:
///   statements about `Prop` and weak excluded middle. They have no finite
///   computable instance; on any finite carrier here equality is decided and
///   the statements would be vacuous.
/// * `located_dec`: every relation in this file is a Boolean table, hence
///   located; there is nothing to compute.
///
/// Mirrored in a weaker or restricted form:
/// * `no_readout_uniform_criterion` quantifies over predicates on relations.
///   Only the fact its proof uses is mirrored
///   ([`readout_verdicts_differ`]): the identity readout witnesses, the
///   constant one does not.
/// * `occurrence_not_decodable_from_W_Q`, `second_occurrence_not_decodable_from_W_Q`:
///   the Lean models are indexed by `o : Prop`; here by `o : bool`, the two
///   instances `True`, `False` that the Lean proofs use.
/// * `apart_isApart_of_ne_dec`, `apart_isApart_of_decEq`,
///   `apart_isApart_of_located` differ only in their decidability
///   hypothesis, which every finite readout here satisfies; one function
///   ([`apart_is_apartness`]) stands for the three.
/// * The run lemmas (`invariant_run_of_allowed`, `invariant_run`,
///   `proj_preserved_run` and their users) are inductions over all lists;
///   the tests enumerate lists of bounded length.
pub mod der_86 {
    use super::Rel;

    /// `WitnessedBy W Q`: `W a b -> Q a != Q b` (section 1).
    pub fn witnessed_by(w: &Rel, q: &[usize]) -> bool {
        w.pairs().iter().all(|&(a, b)| q[a] != q[b])
    }

    /// The identity readout of `irrefl_iff_witnessed_by_id` and
    /// `irrefl_iff_possibly_witnessed`.
    pub fn id_readout(n: usize) -> Vec<usize> {
        (0..n).collect()
    }

    /// The fact used by `no_readout_uniform_criterion`: for `W`, the
    /// identity readout witnesses and the constant readout does not, so
    /// whether `W` is witnessed is not a function of `W` alone.
    pub fn readout_verdicts_differ(w: &Rel) -> bool {
        witnessed_by(w, &id_readout(w.n())) && !witnessed_by(w, &vec![0; w.n()])
    }

    /// `pair_has_separating_boolean_coarsening`: the coarsening
    /// `g o = decide (o = Q a)` as a table over the register `{0, .., o_size-1}`.
    pub fn boolean_coarsening(q: &[usize], a: usize, o_size: usize) -> Vec<bool> {
        (0..o_size).map(|o| o == q[a]).collect()
    }

    /// `Tri` on `Fin 3`: `x != y` (`triangle_needs_three`).
    pub fn tri() -> Rel {
        Rel::from_fn(3, |x, y| x != y)
    }

    /// `mergeA x = decide (x = 1)` (`bit_cuts_incomparable`).
    pub fn merge_a(x: usize) -> usize {
        usize::from(x == 1)
    }

    /// `mergeB x = decide (x = 0)` (`bit_cuts_incomparable`).
    pub fn merge_b(x: usize) -> usize {
        usize::from(x == 0)
    }

    /// `bit_cuts_incomparable`: the maps `g : Bool -> Bool` with
    /// `g (from x) = to x` for every `x : Fin 3`. Empty in both directions
    /// for `mergeA`, `mergeB`.
    pub fn factorizations(from: &dyn Fn(usize) -> usize, to: &dyn Fn(usize) -> usize) -> Vec<Vec<usize>> {
        super::maps(2, 2)
            .into_iter()
            .filter(|g| (0..3).all(|x| g[from(x)] == to(x)))
            .collect()
    }

    /// `Apart Q a b`: `Q a != Q b` (section 2), as a relation.
    pub fn apart(q: &[usize]) -> Rel {
        Rel::from_fn(q.len(), |a, b| q[a] != q[b])
    }

    /// Cotransitivity: `r x y -> r x z or r y z`. Third field of `IsApart`.
    pub fn is_cotransitive(r: &Rel) -> bool {
        let n = r.n();
        r.pairs()
            .iter()
            .all(|&(x, y)| (0..n).all(|z| r.holds(x, z) || r.holds(y, z)))
    }

    /// `IsApart (Apart Q)` for a finite readout: irreflexive, symmetric and
    /// cotransitive (`apart_isApart_of_ne_dec`, `apart_isApart_of_decEq`,
    /// `apart_isApart_of_located`, whose decidability hypotheses hold here).
    pub fn apart_is_apartness(q: &[usize]) -> bool {
        let r = apart(q);
        r.is_irrefl() && r.is_symmetric() && is_cotransitive(&r)
    }

    /// `Oriented` on `Bool`: the single pair `false -> true`
    /// (`oriented_not_a_readout`).
    pub fn oriented() -> Rel {
        Rel::edge(2, 0, 1)
    }

    /// `Gap` on `Fin 3`: `0` and `2` related both ways (`gap_not_a_readout`).
    pub fn gap() -> Rel {
        Rel::from_pairs(3, &[(0, 2), (2, 0)])
    }

    /// `oriented_not_a_readout`, `gap_not_a_readout`: the readouts into a
    /// register of size `o_size` whose apartness is exactly `r`.
    pub fn readouts_presenting(r: &Rel, o_size: usize) -> Vec<Vec<usize>> {
        super::maps(r.n(), o_size).into_iter().filter(|q| apart(q) == *r).collect()
    }

    /// `EvModel P R` (section 3) on finite sorts: `Event = {0, .., k-1}`,
    /// `src`, `dst`, `Occurred` as tables over events, and the readout `Q`
    /// as a table over `P = {0, .., n_p-1}`.
    #[derive(Clone, PartialEq, Eq, Debug)]
    pub struct EvModel {
        /// Size of the point sort `P`.
        pub n_p: usize,
        /// `src : Event -> P`.
        pub src: Vec<usize>,
        /// `dst : Event -> P`.
        pub dst: Vec<usize>,
        /// `Occurred : Event -> Prop`, decided.
        pub occurred: Vec<bool>,
        /// `Q : P -> R`.
        pub q: Vec<usize>,
    }

    impl EvModel {
        /// The events that witness `W a b`: occurred, from `a` to `b`, with
        /// `Q a != Q b`. `W_is_truncation`: `W a b` holds exactly when this
        /// list is non-empty, and the relation does not carry its length.
        pub fn witnesses(&self, a: usize, b: usize) -> Vec<usize> {
            (0..self.src.len())
                .filter(|&e| self.occurred[e] && self.src[e] == a && self.dst[e] == b && self.q[a] != self.q[b])
                .collect()
        }

        /// `EvModel.W`: witnessed difference.
        pub fn w(&self, a: usize, b: usize) -> bool {
            !self.witnesses(a, b).is_empty()
        }

        /// `EvModel.W` as a relation on `P` (`W_irrefl`, `W_witnessed_by_Q`).
        pub fn w_rel(&self) -> Rel {
            Rel::from_fn(self.n_p, |a, b| self.w(a, b))
        }
    }

    /// `noEvents` (`ne_statable_without_events`).
    pub fn no_events() -> EvModel {
        EvModel { n_p: 2, src: vec![], dst: vec![], occurred: vec![], q: vec![0, 1] }
    }

    /// `possible` (`possible_not_witnessed`): separated, not occurred.
    pub fn possible() -> EvModel {
        EvModel { n_p: 2, src: vec![0], dst: vec![1], occurred: vec![false], q: vec![0, 1] }
    }

    /// `blindAt o` (`occurrence_not_decodable_from_W_Q`), with `o : bool`;
    /// `blind` of `occurred_not_witnessed` is `blind_at(true)`.
    pub fn blind_at(o: bool) -> EvModel {
        EvModel { n_p: 2, src: vec![0], dst: vec![1], occurred: vec![o], q: vec![0, 0] }
    }

    /// `oneEvent` (`occurred_witnessed`, `orientation_lost_in_readout`).
    pub fn one_event() -> EvModel {
        EvModel { n_p: 2, src: vec![0], dst: vec![1], occurred: vec![true], q: vec![0, 1] }
    }

    /// `selfEvent` (`self_event_not_a_difference`).
    pub fn self_event() -> EvModel {
        EvModel { n_p: 2, src: vec![0], dst: vec![0], occurred: vec![true], q: vec![0, 1] }
    }

    /// `twoEvents` (`multiplicity_invisible_event`).
    pub fn two_events() -> EvModel {
        EvModel { n_p: 2, src: vec![0, 0], dst: vec![1, 1], occurred: vec![true, true], q: vec![0, 1] }
    }

    /// `occModel extra` (`occModel_W`, `second_occurrence_not_decodable_from_W_Q`),
    /// with `extra : bool`: event `false` occurs, event `true` occurs iff `extra`.
    pub fn occ_model(extra: bool) -> EvModel {
        EvModel { n_p: 2, src: vec![0, 0], dst: vec![1, 1], occurred: vec![true, extra], q: vec![0, 1] }
    }

    /// `forgotten_not_decodable`: the decoders `f : D -> X` with
    /// `f (describe r) = datum r` for every `r`, as tables.
    pub fn decoders(describe: &[usize], datum: &[usize], d_size: usize, x_size: usize) -> Vec<Vec<usize>> {
        super::maps(d_size, x_size)
            .into_iter()
            .filter(|f| (0..describe.len()).all(|r| f[describe[r]] == datum[r]))
            .collect()
    }

    /// `run step s l` (section 4): fold a step function over a list of events.
    pub fn run<S: Clone, E>(step: &dyn Fn(&S, &E) -> S, s: &S, l: &[E]) -> S {
        let mut cur = s.clone();
        for e in l {
            cur = step(&cur, e);
        }
        cur
    }

    /// `Accepted step s e`: the step changed the state.
    pub fn accepted<S: PartialEq, E>(step: &dyn Fn(&S, &E) -> S, s: &S, e: &E) -> bool {
        step(s, e) != *s
    }

    /// `LogState Ev P R`: the log of recorded events and the current readout.
    #[derive(Clone, PartialEq, Eq, Debug)]
    pub struct LogState {
        /// `log : List Ev`.
        pub log: Vec<usize>,
        /// `Q : P -> R`.
        pub q: Vec<usize>,
    }

    /// `LogEvent Ev P R`.
    #[derive(Clone, PartialEq, Eq, Debug)]
    pub enum LogEvent {
        /// `record e`.
        Record(usize),
        /// `reread Q'`.
        Reread(Vec<usize>),
    }

    impl LogEvent {
        /// `LogEvent.isReadout`.
        pub fn is_readout(&self) -> bool {
            matches!(self, LogEvent::Reread(_))
        }
    }

    /// `logStep`: a record appends to the log, a reread replaces the readout.
    pub fn log_step(s: &LogState, ev: &LogEvent) -> LogState {
        match ev {
            LogEvent::Record(e) => {
                let mut log = s.log.clone();
                log.push(*e);
                LogState { log, q: s.q.clone() }
            }
            LogEvent::Reread(q) => LogState { log: s.log.clone(), q: q.clone() },
        }
    }

    /// `ObservableNow src dst s a b`: some logged event runs from `a` to `b`
    /// and the current readout separates them. Present-day decodability, not
    /// event-time witnessing.
    pub fn observable_now(src: &[usize], dst: &[usize], s: &LogState, a: usize, b: usize) -> bool {
        s.log.iter().any(|&e| src[e] == a && dst[e] == b && s.q[a] != s.q[b])
    }

    /// `toEvModel src dst s`: the event model whose occurred events are the
    /// logged ones (`observableNow_iff_W`).
    pub fn to_ev_model(src: &[usize], dst: &[usize], s: &LogState) -> EvModel {
        EvModel {
            n_p: s.q.len(),
            src: src.to_vec(),
            dst: dst.to_vec(),
            occurred: (0..src.len()).map(|e| s.log.contains(&e)).collect(),
            q: s.q.clone(),
        }
    }

    /// Right-hand side of `observable_retained_under_reread_iff`: `Q'` keeps
    /// every logged pair that the current readout separates. As a Boolean it
    /// is also `sepMono` of section 5.
    pub fn sep_mono(src: &[usize], dst: &[usize], s: &LogState, q2: &[usize]) -> bool {
        s.log
            .iter()
            .all(|&e| s.q[src[e]] == s.q[dst[e]] || q2[src[e]] != q2[dst[e]])
    }

    /// `guardedStep`: a reread is applied only under the `sepMono` guard.
    pub fn guarded_step(src: &[usize], dst: &[usize], s: &LogState, ev: &LogEvent) -> LogState {
        match ev {
            LogEvent::Record(_) => log_step(s, ev),
            LogEvent::Reread(q2) => {
                if sep_mono(src, dst, s, q2) {
                    log_step(s, ev)
                } else {
                    s.clone()
                }
            }
        }
    }

    /// `srcU` of section 5: the one event starts at `false`.
    pub fn src_u() -> Vec<usize> {
        vec![0]
    }

    /// `dstU` of section 5: the one event ends at `true`.
    pub fn dst_u() -> Vec<usize> {
        vec![1]
    }

    /// `separatedState` (`record_persists_observable_lost`).
    pub fn separated_state() -> LogState {
        LogState { log: vec![0], q: vec![0, 1] }
    }

    /// `Receipt Ev P R`: an event with the readout in force at its recording.
    #[derive(Clone, PartialEq, Eq, Debug)]
    pub struct Receipt {
        /// `ev`.
        pub ev: usize,
        /// `q`.
        pub q: Vec<usize>,
    }

    /// `ReceiptState Ev P R`.
    #[derive(Clone, PartialEq, Eq, Debug)]
    pub struct ReceiptState {
        /// `receipts`.
        pub receipts: Vec<Receipt>,
        /// `Q`, the current readout.
        pub q: Vec<usize>,
    }

    impl ReceiptState {
        /// `ReceiptState.toLog`: forget the stored readouts (`toLog_step`).
        pub fn to_log(&self) -> LogState {
            LogState { log: self.receipts.iter().map(|r| r.ev).collect(), q: self.q.clone() }
        }
    }

    /// `receiptStep`: a record stores the event with the current readout.
    pub fn receipt_step(s: &ReceiptState, ev: &LogEvent) -> ReceiptState {
        match ev {
            LogEvent::Record(e) => {
                let mut receipts = s.receipts.clone();
                receipts.push(Receipt { ev: *e, q: s.q.clone() });
                ReceiptState { receipts, q: s.q.clone() }
            }
            LogEvent::Reread(q) => ReceiptState { receipts: s.receipts.clone(), q: q.clone() },
        }
    }

    /// `WitnessedAt src dst s a b`: some receipt's event runs from `a` to `b`
    /// and its stored readout separated them (`witnessedAt_persists`,
    /// `record_witnessedAt_iff`).
    pub fn witnessed_at(src: &[usize], dst: &[usize], s: &ReceiptState, a: usize, b: usize) -> bool {
        s.receipts
            .iter()
            .any(|r| src[r.ev] == a && dst[r.ev] == b && r.q[a] != r.q[b])
    }
}

/// DER-87, `fm/lean/Math/WitnessedDifference/IdentificationObstruction.lean`: merged
/// ends, surviving loops and removal-only repair.
///
/// Mirrored: all thirteen listed theorems on finite carriers. `Legal` is
/// [`Rel::is_irrefl`] and `Image` is [`Rel::image`].
/// `only_removal_restores_not_not` is the double-negation form of
/// `only_removal_restores` for hosts without excluded middle; on a finite
/// table the two coincide, so the difference between them is not mirrored.
pub mod der_87 {
    use super::Rel;

    /// `merge u v x`: `v` is replaced by `u`, every other point is kept.
    pub fn merge(u: usize, v: usize, x: usize) -> usize {
        if x == v {
            u
        } else {
            x
        }
    }

    /// `merge u v` as a value table on `n` points.
    pub fn merge_table(n: usize, u: usize, v: usize) -> Vec<usize> {
        (0..n).map(|x| merge(u, v, x)).collect()
    }

    /// Right-hand side of `image_loop_iff`: the asserted pairs whose two ends `q` merges.
    pub fn merged_pairs(r: &Rel, q: &[usize]) -> Vec<(usize, usize)> {
        r.pairs().into_iter().filter(|&(x, y)| q[x] == q[y]).collect()
    }

    /// Left-hand side of `identification_obstructed_iff`: identifying `u` and
    /// `v` makes some `x r x` asserted.
    pub fn identification_obstructed(r: &Rel, u: usize, v: usize) -> bool {
        r.image(&merge_table(r.n(), u, v), r.n()).has_loop()
    }

    /// `only_removal_restores`: the assertions of `r` missing from `r2`.
    pub fn removed_pairs(r: &Rel, r2: &Rel) -> Vec<(usize, usize)> {
        r.pairs().into_iter().filter(|&(x, y)| !r2.holds(x, y)).collect()
    }

    /// `tableA` (`fixtureA`): only `0 r 1` on `Fin 3`.
    pub fn table_a() -> Rel {
        Rel::from_pairs(3, &[(0, 1)])
    }

    /// `tableB` (`fixtureB`): `0 r 1` and `1 r 2` on `Fin 3`.
    pub fn table_b() -> Rel {
        Rel::from_pairs(3, &[(0, 1), (1, 2)])
    }
}

/// DER-102, `fm/lean/PointedInitiality.lean`: unique maps
/// from the oriented two-point witness.
///
/// Mirrored: every listed theorem except `hom_ext`, in bounded form.
/// `Initial` quantifies over every carrier in `Type`; here
/// [`super::is_initial_up_to`] quantifies over carriers of at most `bound`
/// points, so a passing check is the Lean statement restricted to those
/// targets, and a failing check (a target with zero or two maps) is a
/// genuine refutation of initiality. `hom_ext` (a morphism is determined by
/// its function) is proof-irrelevance bookkeeping: morphisms are value
/// tables here and there is nothing to compute. The theorems about a general
/// initial object (`initial_unique`, `initial_unique_endo`,
/// `initial_carrier_bool`, `initial_toBool_unique`, `initial_a_ne_b`,
/// `initial_edge_iff`) are checked on the objects of at most three points
/// that pass the bounded check.
pub mod der_102 {
    use super::{is_initial_up_to, Ptd, Rel};

    /// `D2`: the oriented two-point relation `false -> true`.
    pub fn d2_rel() -> Rel {
        Rel::edge(2, 0, 1)
    }

    /// `S2`: the symmetric two-point relation.
    pub fn s2_rel() -> Rel {
        Rel::from_pairs(2, &[(0, 1), (1, 0)])
    }

    /// `d2`: the oriented two-point object.
    pub fn d2() -> Ptd {
        Ptd::new(d2_rel(), 0, 1).expect("d2 asserts its edge")
    }

    /// `s2`: the symmetric two-point object, same carrier and points as `d2`.
    pub fn s2() -> Ptd {
        Ptd::new(s2_rel(), 0, 1).expect("s2 asserts its edge")
    }

    /// `loop`: the reflexive one-point object.
    pub fn loop_obj() -> Ptd {
        Ptd::new(Rel::full(1), 0, 0).expect("loop asserts its edge")
    }

    /// `wideObj n`: carrier `Fin (n + 2)`, one edge `0 -> 1`, points `0` and `1` (`n <= 6`).
    pub fn wide_obj(n: usize) -> Ptd {
        Ptd::new(Rel::edge(n + 2, 0, 1), 0, 1).expect("wideObj asserts its edge")
    }

    /// `wideHomA n : wideObj (n + 1) -> d2`: the points beyond `1` go to `false`.
    pub fn wide_hom_a(n: usize) -> Vec<usize> {
        (0..n + 3).map(|x| usize::from(x == 1)).collect()
    }

    /// `wideHomB n : wideObj (n + 1) -> d2`: the points beyond `1` go to `true`.
    pub fn wide_hom_b(n: usize) -> Vec<usize> {
        (0..n + 3).map(|x| usize::from(x != 0)).collect()
    }

    /// The map `fun t => cond t T.b T.a` that `d2_initial` exhibits as the unique morphism `d2 -> T`.
    pub fn d2_canonical_map(t: &Ptd) -> Vec<usize> {
        vec![t.a, t.b]
    }

    /// The swap of `Bool` as a value table (`swap_preserves_s2`, `swap_not_hom_s2`).
    pub fn swap() -> Vec<usize> {
        vec![1, 0]
    }

    /// The objects on carriers of `1..=bound` points that have exactly one
    /// morphism into every object on such carriers. Bounded form of the class
    /// that `initial_carrier_bool`, `initial_a_ne_b` and `initial_edge_iff`
    /// speak about.
    pub fn bounded_initial_objects(bound: usize) -> Vec<Ptd> {
        let mut out = Vec::new();
        for n in 1..=bound {
            for p in Ptd::all(n) {
                if is_initial_up_to(&p, bound) {
                    out.push(p);
                }
            }
        }
        out
    }
}

/// DER-331, `fm/lean/Math/WitnessedDifference/PointingFloor.lean`: the least
/// relation on a supplied pair, two independence pairs, and reading A from
/// one occurrence token with unshared ends.
///
/// Mirrored: all forty-one listed theorems on finite carriers. The sort of
/// occurrences `Oc` is `{0, .., k-1}`; the unshared ends `Oc x Bool` are
/// encoded as `2 * o + bit`. Theorems stated for arbitrary sorts are checked
/// on the small quivers the tests enumerate. Formal distinctions only: a
/// token here is an index, and nothing states that anything occurred.
pub mod der_331 {
    use super::{maps, Ptd, Rel};

    /// Reading `W` of NineReadings as used here: the designated edge is asserted.
    pub fn reading_w(s: &Ptd) -> bool {
        s.rel.holds(s.a, s.b)
    }

    /// Reading `A`: the designated edge is asserted and the relation is irreflexive.
    pub fn reading_a(s: &Ptd) -> bool {
        reading_w(s) && s.rel.is_irrefl()
    }

    /// Reading `D`, in its own form: no map `p` from the one-point carrier
    /// has `p () = a` and `p () = b`. `D_iff_ne` says this is `a != b`.
    pub fn reading_d(s: &Ptd) -> bool {
        !maps(1, s.rel.n()).iter().any(|p| p[0] == s.a && p[0] == s.b)
    }

    /// `OneWay S`: asserted from `a` to `b` and refuted from `b` to `a`.
    pub fn one_way(s: &Ptd) -> bool {
        s.rel.holds(s.a, s.b) && !s.rel.holds(s.b, s.a)
    }

    /// `rebuild X a b`: carrier and pointing supplied, relation the least one
    /// (`rebuild_a_iff`, `rebuild_oneway_iff`).
    pub fn rebuild(n: usize, a: usize, b: usize) -> Ptd {
        Ptd::raw(Rel::edge(n, a, b), a, b)
    }

    /// Right-hand side of `irrefl_iff_no_loop_map`: the maps `f` from the
    /// one-point carrier that send its full relation into `r`.
    pub fn loop_maps(r: &Rel) -> Vec<Vec<usize>> {
        maps(1, r.n()).into_iter().filter(|f| r.holds(f[0], f[0])).collect()
    }

    /// Hypothesis `hs` of `pointing_of_single_edge`: every related pair is `(a, b)`.
    pub fn is_single_edge(r: &Rel, a: usize, b: usize) -> bool {
        r.pairs().iter().all(|&p| p == (a, b))
    }

    /// `loopR`: every edge points at `1` on `Fin 2`.
    pub fn loop_r() -> Rel {
        Rel::from_fn(2, |_, y| y == 1)
    }

    /// `oLoop`: one-way designated edge with a loop elsewhere.
    pub fn o_loop() -> Ptd {
        Ptd::raw(loop_r(), 0, 1)
    }

    /// `d2r` of NineReadings: the single edge `0 -> 1` on `Fin 2`.
    pub fn d2r() -> Rel {
        Rel::edge(2, 0, 1)
    }

    /// `d2Bare` of NineReadings.
    pub fn d2_bare() -> Ptd {
        Ptd::raw(d2r(), 0, 1)
    }

    /// `pathR`: the path `0 -> 1 -> 2`.
    pub fn path_r() -> Rel {
        Rel::from_pairs(3, &[(0, 1), (1, 2)])
    }

    /// `path01`: the path pointed at its first edge.
    pub fn path01() -> Ptd {
        Ptd::new(path_r(), 0, 1).expect("path01 asserts its edge")
    }

    /// `path12`: the path pointed at its second edge.
    pub fn path12() -> Ptd {
        Ptd::new(path_r(), 1, 2).expect("path12 asserts its edge")
    }

    /// A quiver on finite sorts: occurrences `{0, .., k-1}` with source and
    /// target maps into the vertex sort `{0, .., n_v-1}`.
    #[derive(Clone, PartialEq, Eq, Debug)]
    pub struct Quiver {
        /// Size of the vertex sort `V`.
        pub n_v: usize,
        /// `s : Oc -> V`.
        pub s: Vec<usize>,
        /// `t : Oc -> V`.
        pub t: Vec<usize>,
    }

    impl Quiver {
        /// Number of occurrences.
        pub fn n_oc(&self) -> usize {
            self.s.len()
        }

        /// `qRel s t`: some occurrence runs from `x` to `y` (`quiver_token`,
        /// `quiver_irrefl_iff`).
        pub fn q_rel(&self) -> Rel {
            let pairs: Vec<(usize, usize)> = (0..self.n_oc()).map(|o| (self.s[o], self.t[o])).collect();
            Rel::from_pairs(self.n_v, &pairs)
        }

        /// The reversed quiver: source and target exchanged (`quiver_reverse_iff`).
        pub fn reverse(&self) -> Quiver {
            Quiver { n_v: self.n_v, s: self.t.clone(), t: self.s.clone() }
        }

        /// `glue s t p = cond p.2 (t p.1) (s p.1)` as a table over the
        /// unshared ends `2 * o + bit` (`quiver_is_glued`,
        /// `irrefl_iff_glue_separates`).
        pub fn glue(&self) -> Vec<usize> {
            (0..2 * self.n_oc())
                .map(|p| if p % 2 == 1 { self.t[p / 2] } else { self.s[p / 2] })
                .collect()
        }

        /// Every quiver with `n_oc` occurrences on `n_v` vertices. Class
        /// enumerated by the tests of DER-331 and DER-333.
        pub fn all(n_oc: usize, n_v: usize) -> Vec<Quiver> {
            let tables = maps(n_oc, n_v);
            let mut out = Vec::new();
            for s in &tables {
                for t in &tables {
                    out.push(Quiver { n_v, s: s.clone(), t: t.clone() });
                }
            }
            out
        }
    }

    /// `endS o = (o, false)`, encoded `2 * o`.
    pub fn end_s(o: usize) -> usize {
        2 * o
    }

    /// `endT o = (o, true)`, encoded `2 * o + 1`.
    pub fn end_t(o: usize) -> usize {
        2 * o + 1
    }

    /// The one-bit end label `p.2` of an unshared end (`own_ends_bit_readout`).
    pub fn end_bit(p: usize) -> usize {
        p % 2
    }

    /// The unshared-ends quiver of `n_oc` occurrences: vertex sort
    /// `Oc x Bool`, source `endS`, target `endT` (`own_ends_noloop`,
    /// `own_ends_a_o`).
    pub fn own_ends(n_oc: usize) -> Quiver {
        Quiver {
            n_v: 2 * n_oc,
            s: (0..n_oc).map(end_s).collect(),
            t: (0..n_oc).map(end_t).collect(),
        }
    }

    /// `ownEndsSetting Oc o`: the unshared-ends setting pointed at the ends of token `o`.
    pub fn own_ends_setting(n_oc: usize, o: usize) -> Ptd {
        Ptd::raw(own_ends(n_oc).q_rel(), end_s(o), end_t(o))
    }

    /// `deck p = (p.1, !p.2)`: the deck swap of the unshared ends
    /// (`deck_invol`, `deck_fixed_point_free`).
    pub fn deck(p: usize) -> usize {
        p ^ 1
    }

    /// `deck` as a table over the unshared ends of `n_oc` occurrences.
    pub fn deck_table(n_oc: usize) -> Vec<usize> {
        (0..2 * n_oc).map(deck).collect()
    }

    /// `hRel i v`: some half sits at `x` and its partner at `y`
    /// (`half_symm`, `half_irrefl_iff`, `half_of_quiver`).
    pub fn h_rel(i: &[usize], v: &[usize], n_v: usize) -> Rel {
        let pairs: Vec<(usize, usize)> = (0..i.len()).map(|h| (v[h], v[i[h]])).collect();
        Rel::from_pairs(n_v, &pairs)
    }

    /// Hypothesis `hinv` of `half_symm`: `i (i h) = h`.
    pub fn is_involution(i: &[usize]) -> bool {
        (0..i.len()).all(|h| i[i[h]] == h)
    }

    /// Hypothesis `hf` of `half_a`: `i k != k` for every half.
    pub fn is_fixed_point_free(i: &[usize]) -> bool {
        (0..i.len()).all(|h| i[h] != h)
    }

    /// `half_never_oneway`: the pairs related one way only.
    pub fn one_way_pairs(r: &Rel) -> Vec<(usize, usize)> {
        r.pairs().into_iter().filter(|&(a, b)| !r.holds(b, a)).collect()
    }

    /// `halfSetting H i h`: halves as vertices, pointed at a token and its partner (`half_a`).
    pub fn half_setting(i: &[usize], h: usize) -> Ptd {
        let ident: Vec<usize> = (0..i.len()).collect();
        Ptd::raw(h_rel(i, &ident, i.len()), h, i[h])
    }

    /// The one-occurrence quiver from `false` to `true` (`fwdS`, `fwdT`;
    /// `fwd_rev_quiver_differ`, `direction_not_recovered`).
    pub fn fwd() -> Quiver {
        Quiver { n_v: 2, s: vec![0], t: vec![1] }
    }
}

/// DER-335, `fm/lean/Math/WitnessedDifference/MorphismClasses.lean`: which of the 32
/// classes of maps leave a two-element pointed candidate with exactly one map
/// into every object.
///
/// Mirrored: all thirty-four listed theorems, in bounded form. The Lean
/// object classes range over every carrier in `Type`; the functions with
/// `_up_to` in their name range over carriers of `1..=bound` points
/// (`bound <= 4`). A bounded "initial" is therefore necessary for the Lean
/// "initial", not sufficient; that the bounded classification of the 32
/// classes equals the Lean one at `bound = 3` is what the tests compare.
/// `initial_P_NE_iff` assumes a decidable candidate in Lean; every candidate
/// here is a Boolean table. Scope as in Lean: this menu of five conditions,
/// these two object classes, candidates on `Bool`; no minimum is claimed.
pub mod der_335 {
    use super::{is_injective, maps, Rel};

    /// `MClass`: one flag per menu condition, in menu order (32 values).
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
    pub struct MClass {
        /// P: points preserved.
        pub p: bool,
        /// E: edges preserved.
        pub e: bool,
        /// NE: non-edges preserved.
        pub ne: bool,
        /// I: injective.
        pub i: bool,
        /// S: surjective.
        pub s: bool,
    }

    /// `classP`.
    pub const CLASS_P: MClass = MClass { p: true, e: false, ne: false, i: false, s: false };
    /// `classPE`.
    pub const CLASS_PE: MClass = MClass { p: true, e: true, ne: false, i: false, s: false };
    /// `classPNE`.
    pub const CLASS_PNE: MClass = MClass { p: true, e: false, ne: true, i: false, s: false };
    /// `classPENE`.
    pub const CLASS_PENE: MClass = MClass { p: true, e: true, ne: true, i: false, s: false };
    /// `classPI`.
    pub const CLASS_PI: MClass = MClass { p: true, e: false, ne: false, i: true, s: false };
    /// `classPEI`.
    pub const CLASS_PEI: MClass = MClass { p: true, e: true, ne: false, i: true, s: false };
    /// `classPNEI`.
    pub const CLASS_PNEI: MClass = MClass { p: true, e: false, ne: true, i: true, s: false };

    impl MClass {
        /// All 32 classes of the menu.
        pub fn all() -> Vec<MClass> {
            (0u8..32)
                .map(|m| MClass {
                    p: m & 1 != 0,
                    e: m & 2 != 0,
                    ne: m & 4 != 0,
                    i: m & 8 != 0,
                    s: m & 16 != 0,
                })
                .collect()
        }

        /// Right-hand side of `admits_primary_iff`:
        /// `P and not I and not S and not (E and NE)`.
        pub fn primary_formula(&self) -> bool {
            self.p && !self.i && !self.s && !(self.e && self.ne)
        }

        /// Right-hand side of `admits_secondary_iff`: `P and not S and not (E and NE)`.
        pub fn secondary_formula(&self) -> bool {
            self.p && !self.s && !(self.e && self.ne)
        }
    }

    /// A pointed relation `(r, a, b)` as plain data: a candidate on `Bool`
    /// (`r0`, `a0`, `b0`) or an object on any finite carrier. The asserted
    /// pair is not enforced, because several Lean cells do not use it.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
    pub struct Pointed {
        /// The relation.
        pub r: Rel,
        /// First designated point.
        pub a: usize,
        /// Second designated point.
        pub b: usize,
    }

    /// The 32 candidates of `AdmitsPrimary`: relations on `Bool` with a
    /// pointing whose pair is asserted.
    pub fn candidates() -> Vec<Pointed> {
        objects(2)
    }

    /// The objects of the primary class on `n` points: every relation, every
    /// pointing with `r a b`. The secondary class is the irreflexive ones.
    pub fn objects(n: usize) -> Vec<Pointed> {
        let mut out = Vec::new();
        for r in Rel::all(n) {
            for (a, b) in r.pairs() {
                out.push(Pointed { r, a, b });
            }
        }
        out
    }

    /// `PreservesPoints f a0 b0 a b`.
    pub fn preserves_points(f: &[usize], c: &Pointed, o: &Pointed) -> bool {
        f[c.a] == o.a && f[c.b] == o.b
    }

    /// `PreservesEdges r0 r f`.
    pub fn preserves_edges(f: &[usize], r0: &Rel, r: &Rel) -> bool {
        r0.pairs().iter().all(|&(x, y)| r.holds(f[x], f[y]))
    }

    /// `PreservesNonEdges r0 r f`: `not r0 x y -> not r (f x) (f y)`.
    pub fn preserves_non_edges(f: &[usize], r0: &Rel, r: &Rel) -> bool {
        (0..r0.n()).all(|x| (0..r0.n()).all(|y| r0.holds(x, y) || !r.holds(f[x], f[y])))
    }

    /// `Surjective f` onto `{0, .., n-1}`.
    pub fn is_surjective(f: &[usize], n: usize) -> bool {
        (0..n).all(|z| f.contains(&z))
    }

    /// `MClass.Cond C r0 a0 b0 r a b f`: every condition in `C` holds of `f`.
    pub fn cond(class: &MClass, c: &Pointed, o: &Pointed, f: &[usize]) -> bool {
        (!class.p || preserves_points(f, c, o))
            && (!class.e || preserves_edges(f, &c.r, &o.r))
            && (!class.ne || preserves_non_edges(f, &c.r, &o.r))
            && (!class.i || is_injective(f))
            && (!class.s || is_surjective(f, o.r.n()))
    }

    /// The `C`-morphisms from a candidate to an object, as value tables.
    /// "Exactly one" in `InitialPrimary` / `InitialSecondary` is this list
    /// having length one.
    pub fn class_maps(class: &MClass, c: &Pointed, o: &Pointed) -> Vec<Vec<usize>> {
        maps(c.r.n(), o.r.n()).into_iter().filter(|f| cond(class, c, o, f)).collect()
    }

    /// Bounded `MClass.InitialPrimary`: exactly one `C`-morphism into every
    /// object with an asserted pair on `1..=bound` points.
    pub fn initial_primary_up_to(class: &MClass, c: &Pointed, bound: usize) -> bool {
        (1..=bound).all(|n| objects(n).iter().all(|o| class_maps(class, c, o).len() == 1))
    }

    /// Bounded `MClass.InitialSecondary`: the same over irreflexive objects only.
    pub fn initial_secondary_up_to(class: &MClass, c: &Pointed, bound: usize) -> bool {
        (1..=bound).all(|n| {
            objects(n)
                .iter()
                .filter(|o| o.r.is_irrefl())
                .all(|o| class_maps(class, c, o).len() == 1)
        })
    }

    /// Bounded `MClass.AdmitsPrimary`: the candidates (asserted pair) that
    /// are initial for the class over the primary objects up to `bound`.
    pub fn primary_initial_candidates(class: &MClass, bound: usize) -> Vec<Pointed> {
        candidates()
            .into_iter()
            .filter(|c| initial_primary_up_to(class, c, bound))
            .collect()
    }

    /// Bounded `MClass.AdmitsSecondary`: the irreflexive candidates that are
    /// initial for the class over the irreflexive objects up to `bound`.
    pub fn secondary_initial_candidates(class: &MClass, bound: usize) -> Vec<Pointed> {
        candidates()
            .into_iter()
            .filter(|c| c.r.is_irrefl() && initial_secondary_up_to(class, c, bound))
            .collect()
    }

    /// `Doubled r0` on `Bool x Bool`, encoded `x + 2 * copy`: two disjoint
    /// copies of the candidate (`two_copies_not_unique`,
    /// `two_irrefl_copies_not_unique`).
    pub fn doubled(r0: &Rel) -> Rel {
        Rel::from_fn(4, |p, q| p / 2 == q / 2 && r0.holds(p % 2, q % 2))
    }

    /// The two copy inclusions `fun x => (x, false)` and `fun x => (x, true)` into `Doubled r0`.
    pub fn copy_inclusions() -> (Vec<usize>, Vec<usize>) {
        (vec![0, 1], vec![2, 3])
    }

    /// `ThreeChain`: the single edge `(0, 1)` on `Fin 3` (`no_surjection_onto_three_irrefl`).
    pub fn three_chain() -> Rel {
        Rel::edge(3, 0, 1)
    }

    /// `D2` of PointedInitiality as a candidate pointed `false`, `true`.
    pub fn d2() -> Pointed {
        Pointed { r: Rel::edge(2, 0, 1), a: 0, b: 1 }
    }

    /// `S2` of PointedInitiality as a candidate pointed `false`, `true`.
    pub fn s2() -> Pointed {
        Pointed { r: Rel::from_pairs(2, &[(0, 1), (1, 0)]), a: 0, b: 1 }
    }

    /// `FULL2` as a candidate pointed `false`, `true`.
    pub fn full2() -> Pointed {
        Pointed { r: Rel::full(2), a: 0, b: 1 }
    }
}

/// DER-333, `fm/lean/WitnessedDifference/Beginning.lean`: the beginning as one
/// occurrence with unglued ends.
///
/// Mirrored: all thirty-five listed theorems on finite carriers, with these
/// restrictions. `Forced bill fact` quantifies over every `PtdRel` (a
/// `Type 1` of models); [`forced_up_to`] quantifies over carriers of at most
/// `bound` points, which suffices for the refutations (`third_not_forced`,
/// `second_edge_not_forced`: one model) and is a bounded check for
/// `ne_forced`. `ofEnds` on the quotient `Quot (GlueKer s t)` is mirrored by
/// the explicit partition [`glue_classes`]. `step_oneway` and
/// `step_carries_beginning` take any `Nat`-valued count; the tests use counts
/// with values below three on carriers of at most three states, and
/// `succ_step_raises` is checked on a finite window of `Nat`. The bill is a
/// formal statement: nothing here is an occurrence or a performed witnessing.
pub mod der_333 {
    use super::der_331::{end_s, end_t, own_ends, Quiver};
    use super::{Ptd, Rel};

    /// `IsEnd s t v`: some occurrence starts or stops at `v`.
    pub fn is_end(q: &Quiver, v: usize) -> bool {
        (0..q.n_oc()).any(|o| q.s[o] == v || q.t[o] == v)
    }

    /// `Supported s t`: every place is an end.
    pub fn supported(q: &Quiver) -> bool {
        (0..q.n_v).all(|v| is_end(q, v))
    }

    /// The classes of `GlueKer s t` on the unshared ends: ends that the
    /// gluing sends to one place, each class listed with that place
    /// (`ofEnds` of the class). `ofEnds_injective`: distinct classes have
    /// distinct places. `ofEnds_onto_iff_supported`: the places listed are
    /// all of `V` exactly when the quiver is supported.
    pub fn glue_classes(q: &Quiver) -> Vec<(usize, Vec<usize>)> {
        let glue = q.glue();
        let mut out: Vec<(usize, Vec<usize>)> = Vec::new();
        for (p, &v) in glue.iter().enumerate() {
            // Two ends are in one class exactly when GlueKer relates them.
            match out.iter_mut().find(|(_, class)| glue[class[0]] == v) {
                Some((_, class)) => class.push(p),
                None => out.push((v, vec![p])),
            }
        }
        out
    }

    /// The quiver of `support_can_fail`: one occurrence housed in
    /// `Option Bool` (`none = 0`, `some false = 1`, `some true = 2`).
    pub fn option_bool_quiver() -> Quiver {
        Quiver { n_v: 3, s: vec![1], t: vec![2] }
    }

    /// Re-housing along `j : V -> V'`: the quiver with source `j . s` and
    /// target `j . t` on `n_v2` places (`rehouse_rel`, `rehouse_outside`,
    /// `rehouse_irrefl`, `merge_makes_loop`, `rehouse_supported_iff`).
    pub fn rehouse(q: &Quiver, j: &[usize], n_v2: usize) -> Quiver {
        Quiver {
            n_v: n_v2,
            s: q.s.iter().map(|&v| j[v]).collect(),
            t: q.t.iter().map(|&v| j[v]).collect(),
        }
    }

    /// `collapse : Unit x Bool -> Unit` as a table (`collapse_not_rehousing`).
    pub fn collapse() -> Vec<usize> {
        vec![0, 0]
    }

    /// `oneOcc`: one occurrence, its two ends, the edge between them.
    pub fn one_occ() -> Ptd {
        Ptd::new(own_ends(1).q_rel(), end_s(0), end_t(0)).expect("oneOcc asserts its edge")
    }

    /// `twoOcc`: two occurrences with their own ends, pointed at the first.
    /// `Bool x Bool` is encoded `2 * o + bit`.
    pub fn two_occ() -> Ptd {
        Ptd::new(own_ends(2).q_rel(), end_s(0), end_t(0)).expect("twoOcc asserts its edge")
    }

    /// `twoOccA : twoOcc -> s2`, `fun p => p.2`.
    pub fn two_occ_a() -> Vec<usize> {
        (0..4).map(|p| p % 2).collect()
    }

    /// `twoOccB : twoOcc -> s2`, `fun p => cond p.1 (!p.2) p.2`.
    pub fn two_occ_b() -> Vec<usize> {
        (0..4).map(|p| if p / 2 == 1 { 1 - p % 2 } else { p % 2 }).collect()
    }

    /// `beginningBill P`: the relation is irreflexive (the asserted pair is part of every `Ptd`).
    pub fn beginning_bill(p: &Ptd) -> bool {
        p.rel.is_irrefl()
    }

    /// `HasThird P`: some place is neither designated point.
    pub fn has_third(p: &Ptd) -> bool {
        (0..p.rel.n()).any(|x| x != p.a && x != p.b)
    }

    /// `HasSecondEdge P`: some related pair other than the asserted one.
    pub fn has_second_edge(p: &Ptd) -> bool {
        p.rel.pairs().iter().any(|&pair| pair != (p.a, p.b))
    }

    /// Bounded `Forced bill fact`: the fact holds in every model of the bill
    /// on carriers of `1..=bound` points. `false` is a genuine refutation of
    /// the Lean `Forced` (`not_forced_of_model`); `true` is the Lean
    /// statement restricted to those carriers.
    pub fn forced_up_to(bill: &dyn Fn(&Ptd) -> bool, fact: &dyn Fn(&Ptd) -> bool, bound: usize) -> bool {
        (1..=bound).all(|n| Ptd::all(n).iter().all(|m| !bill(m) || fact(m)))
    }

    /// Hypothesis `hmu` of `step_oneway`: the step strictly raises the count.
    /// With `strict` unset the comparison is `<=` (`loop_step_not_oneway`).
    pub fn raises(step: &Rel, mu: &[u64], strict: bool) -> bool {
        step.pairs()
            .iter()
            .all(|&(x, y)| if strict { mu[x] < mu[y] } else { mu[x] <= mu[y] })
    }

    /// `succStep x y`: `y = x + 1` on `Nat` (`succ_step_raises`).
    pub fn succ_step(x: u64, y: u64) -> bool {
        y == x + 1
    }

    /// `loopStep`: the step on one state that relates it to itself.
    pub fn loop_step() -> Rel {
        Rel::full(1)
    }
}
