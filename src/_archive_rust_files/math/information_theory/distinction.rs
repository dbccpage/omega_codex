//! Rung 2 (Distinction) kernels: finite exact mirrors of the derived nodes of
//! spine rung 2 (docs/codex_spine.md).
//!
//! Every public item names the DAG node, the Lean module and the Lean theorem
//! it mirrors. A function here decides a statement on the finite carriers it
//! enumerates (relations as bit tables, exhaustive loops over small classes).
//! It is not a proof for arbitrary types; the Lean module is. Where a Lean
//! theorem quantifies over every type, or over `Prop` (the weak law of
//! excluded middle, double-negation elimination, locatedness), the item says
//! so and decides only the finite or decidable instance.
//!
//! Layers are kept apart as in the Lean sources: formal distinction (tables
//! of readings and implications), structural obstruction (what a class of
//! finite objects cannot do), and no operational or witnessing claim.
//!
//! Legacy Rust consulted, read-only (nothing is copied verbatim):
//! `theory_of_finite_quantum_mechanics` at
//! `e45ed2e133920aa3790af8c5e072ee9829898490`,
//! `code/rust/src/homotopy_type_theory/primitive_difference.rs` (residual
//! quotient classes, delta congruence, pair descent; adapted in the DER-05
//! section to bit tables without the trait machinery) and
//! `code/rust/src/wdp/difference.rs` (the Same/Different outcome; the TFQ-0538
//! parity readout is written from the Lean instead).

use std::collections::BTreeSet;

// ---------------------------------------------------------------------------
// Shared finite carriers
// ---------------------------------------------------------------------------

/// A binary relation on the points `0..n`, `n <= 8`, as a bit table: bit
/// `x * n + y` is set when the relation holds at `(x, y)`.
///
/// Shared carrier for the rung. It mirrors a `Bool`-valued (decided) relation
/// on `Fin n`; it cannot represent an undecided `Prop`-valued relation.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct Rel {
    n: usize,
    bits: u64,
}

impl Rel {
    /// Largest supported carrier.
    pub const MAX_POINTS: usize = 8;

    fn mask(n: usize) -> u64 {
        assert!(n <= Self::MAX_POINTS, "Rel supports at most 8 points");
        if n * n == 64 {
            u64::MAX
        } else {
            (1u64 << (n * n)) - 1
        }
    }

    /// The empty relation on `n` points.
    pub fn empty(n: usize) -> Rel {
        let _ = Self::mask(n);
        Rel { n, bits: 0 }
    }

    /// The relation holding at every pair of `n` points.
    pub fn full(n: usize) -> Rel {
        Rel { n, bits: Self::mask(n) }
    }

    /// Equality on `n` points.
    pub fn identity(n: usize) -> Rel {
        Rel::from_fn(n, |x, y| x == y)
    }

    /// Relation with the given bit table (bits beyond `n * n` are dropped).
    pub fn from_bits(n: usize, bits: u64) -> Rel {
        Rel { n, bits: bits & Self::mask(n) }
    }

    /// Relation decided by `f`.
    pub fn from_fn(n: usize, f: impl Fn(usize, usize) -> bool) -> Rel {
        let mut bits = 0u64;
        let _ = Self::mask(n);
        for x in 0..n {
            for y in 0..n {
                if f(x, y) {
                    bits |= 1u64 << (x * n + y);
                }
            }
        }
        Rel { n, bits }
    }

    /// Number of points.
    pub fn points(&self) -> usize {
        self.n
    }

    /// The bit table.
    pub fn bits(&self) -> u64 {
        self.bits
    }

    /// Whether the relation holds at `(x, y)`. Points outside `0..n` are
    /// related to nothing.
    pub fn holds(&self, x: usize, y: usize) -> bool {
        x < self.n && y < self.n && (self.bits >> (x * self.n + y)) & 1 == 1
    }

    /// All `2^(n*n)` relations on `n <= 4` points.
    pub fn all(n: usize) -> impl Iterator<Item = Rel> {
        assert!(n <= 4, "exhaustive relation enumeration is bounded at 4 points");
        (0..(1u64 << (n * n))).map(move |bits| Rel { n, bits })
    }

    /// Pointwise complement.
    pub fn complement(&self) -> Rel {
        Rel { n: self.n, bits: !self.bits & Self::mask(self.n) }
    }

    /// Inclusion of relations on the same carrier.
    pub fn subset_of(&self, other: &Rel) -> bool {
        self.n == other.n && self.bits & !other.bits == 0
    }

    /// `forall x, not r x x`.
    pub fn is_irreflexive(&self) -> bool {
        (0..self.n).all(|x| !self.holds(x, x))
    }

    /// `forall x, r x x`.
    pub fn is_reflexive(&self) -> bool {
        (0..self.n).all(|x| self.holds(x, x))
    }

    /// `forall x y, r x y -> r y x`.
    pub fn is_symmetric(&self) -> bool {
        (0..self.n).all(|x| (0..self.n).all(|y| !self.holds(x, y) || self.holds(y, x)))
    }

    /// `forall x y z, r x y -> r y z -> r x z`.
    pub fn is_transitive(&self) -> bool {
        (0..self.n).all(|x| {
            (0..self.n).all(|y| {
                (0..self.n).all(|z| !(self.holds(x, y) && self.holds(y, z)) || self.holds(x, z))
            })
        })
    }

    /// Cotransitivity in the form of `ApartnessSchemaPrices.Cotrans`:
    /// `forall x y, r x y -> forall z, r x z \/ r z y`.
    pub fn is_cotransitive(&self) -> bool {
        (0..self.n).all(|x| {
            (0..self.n).all(|y| {
                !self.holds(x, y) || (0..self.n).all(|z| self.holds(x, z) || self.holds(z, y))
            })
        })
    }

    /// Reflexive, symmetric and transitive.
    pub fn is_equivalence(&self) -> bool {
        self.is_reflexive() && self.is_symmetric() && self.is_transitive()
    }

    /// Reflexive and transitive.
    pub fn is_preorder(&self) -> bool {
        self.is_reflexive() && self.is_transitive()
    }

    /// Least point related to `x`. For an equivalence this is a canonical
    /// class label; no representative is chosen by the caller.
    pub fn class_label(&self, x: usize) -> usize {
        (0..self.n).find(|&y| self.holds(x, y)).unwrap_or(x)
    }

    /// Number of distinct class labels (the number of classes of an
    /// equivalence).
    pub fn class_count(&self) -> usize {
        (0..self.n).map(|x| self.class_label(x)).collect::<BTreeSet<_>>().len()
    }
}

/// All maps `0..n -> 0..m` as value tables (`m^n` of them; bounded use).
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

/// All equivalence relations on `n <= 4` points, by filtering `Rel::all`.
pub fn equivalences(n: usize) -> Vec<Rel> {
    Rel::all(n).filter(Rel::is_equivalence).collect()
}

// ---------------------------------------------------------------------------
// DER-02: two-position relation census, C2 torsor, closure and merger
// ---------------------------------------------------------------------------

/// DER-02, `TorsorAndOperations.lean`, `E2`: the empty relation on the two
/// positions (`0` is `false`, `1` is `true`).
pub fn e2() -> Rel {
    Rel::empty(2)
}

/// DER-02, `TorsorAndOperations.lean`, `D2`: the oriented edge `false -> true`.
pub fn d2() -> Rel {
    Rel::from_fn(2, |x, y| x == 0 && y == 1)
}

/// DER-02, `TorsorAndOperations.lean`, `D2rev`: the oriented edge `true -> false`.
pub fn d2rev() -> Rel {
    Rel::from_fn(2, |x, y| x == 1 && y == 0)
}

/// DER-02, `TorsorAndOperations.lean`, `S2Bool`: the primitive difference
/// (`xor`) as a relation.
pub fn s2() -> Rel {
    Rel::from_fn(2, |x, y| x != y)
}

/// DER-02 census: the irreflexive relations among all 16 relations on two
/// positions. The node statement says there are four: `E2`, `D2`, `D2rev`,
/// `S2Bool`.
pub fn rel2_irreflexive_census() -> Vec<Rel> {
    Rel::all(2).filter(Rel::is_irreflexive).collect()
}

/// DER-02, `TorsorAndOperations.lean`, `offdiag_nonempty_iff`, at one relation
/// on two positions: irreflexive with an off-diagonal pair iff it is `D2`,
/// `D2rev` or `S2Bool`.
pub fn offdiag_nonempty_iff(r: Rel) -> bool {
    let lhs = (r.holds(0, 1) || r.holds(1, 0)) && !r.holds(0, 0) && !r.holds(1, 1);
    let rhs = r == d2() || r == d2rev() || r == s2();
    r.points() == 2 && lhs == rhs
}

/// Maps `f` with `src x y -> dst (f x) (f y)` (relation-preserving maps).
pub fn relation_preserving_maps(src: Rel, dst: Rel) -> Vec<Vec<usize>> {
    let n = src.points();
    maps(n, dst.points())
        .into_iter()
        .filter(|f| (0..n).all(|x| (0..n).all(|y| !src.holds(x, y) || dst.holds(f[x], f[y]))))
        .collect()
}

/// DER-02, `TorsorAndOperations.lean`, `D2_automorphism_trivial` and
/// `S2_automorphism_iff`: maps `f` with `r (f x) (f y) = r x y` everywhere.
/// The Lean statements say this set is `{id}` for `D2` and `{id, counterpart}`
/// for `S2Bool`.
pub fn relation_automorphisms(r: Rel) -> Vec<Vec<usize>> {
    let n = r.points();
    maps(n, n)
        .into_iter()
        .filter(|f| (0..n).all(|x| (0..n).all(|y| r.holds(f[x], f[y]) == r.holds(x, y))))
        .collect()
}

/// DER-02, `TorsorAndOperations.lean`, `D2_initial_pointed`, at one relation
/// on two positions: if `r` is irreflexive, every asserted pair receives an
/// injective `D2`-preserving map. Vacuously true when `r` is not irreflexive.
pub fn d2_initial_pointed(r: Rel) -> bool {
    if r.points() != 2 || !r.is_irreflexive() {
        return true;
    }
    let injective_exists = relation_preserving_maps(d2(), r).iter().any(|f| f[0] != f[1]);
    (0..2).all(|p| (0..2).all(|q| !r.holds(p, q) || injective_exists))
}

/// DER-02, `TorsorAndOperations.lean`, `C2`: the two-element operation group.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash, PartialOrd, Ord)]
pub enum C2 {
    /// Identity.
    E,
    /// The exchange.
    R,
}

impl C2 {
    /// Both elements.
    pub const ALL: [C2; 2] = [C2::E, C2::R];
}

/// DER-02, `TorsorAndOperations.lean`, `c2Mul`.
pub fn c2_mul(a: C2, b: C2) -> C2 {
    if a == b {
        C2::E
    } else {
        C2::R
    }
}

/// DER-02, `TorsorAndOperations.lean`, `c2Act`: `R` exchanges the two positions.
pub fn c2_act(g: C2, x: bool) -> bool {
    match g {
        C2::E => x,
        C2::R => !x,
    }
}

/// DER-02, `TorsorAndOperations.lean`, `c2Displacement`: `R` exactly when the
/// primitive difference of the two positions holds.
pub fn c2_displacement(x: bool, y: bool) -> C2 {
    if x != y {
        C2::R
    } else {
        C2::E
    }
}

/// DER-02, `TorsorAndOperations.lean`, `c2Mul_assoc`, `c2Mul_id_left`,
/// `c2Mul_id_right`, `c2Mul_self_inv`, decided for a supplied multiplication
/// table.
pub fn c2_group_laws(mul: impl Fn(C2, C2) -> C2) -> bool {
    let all = C2::ALL;
    all.iter().all(|&a| {
        mul(C2::E, a) == a
            && mul(a, C2::E) == a
            && mul(a, a) == C2::E
            && all.iter().all(|&b| all.iter().all(|&c| mul(mul(a, b), c) == mul(a, mul(b, c))))
    })
}

/// DER-02, `TorsorAndOperations.lean`, `c2Act_id`, `c2Act_mul`,
/// `c2Act_faithful`, `c2Act_free`, `c2Act_transitive`, decided for a supplied
/// action on the two positions: a free and transitive action (a torsor).
pub fn c2_action_is_torsor(act: impl Fn(C2, bool) -> bool) -> bool {
    let bools = [false, true];
    let id = bools.iter().all(|&x| act(C2::E, x) == x);
    let compat = C2::ALL.iter().all(|&g| {
        C2::ALL.iter().all(|&h| bools.iter().all(|&x| act(c2_mul(g, h), x) == act(g, act(h, x))))
    });
    let faithful = C2::ALL.iter().all(|&g| {
        C2::ALL.iter().all(|&h| g == h || bools.iter().any(|&x| act(g, x) != act(h, x)))
    });
    let free = C2::ALL.iter().all(|&g| g == C2::E || bools.iter().all(|&x| act(g, x) != x));
    let transitive =
        bools.iter().all(|&x| bools.iter().all(|&y| C2::ALL.iter().any(|&g| act(g, x) == y)));
    id && compat && faithful && free && transitive
}

/// DER-02, `TorsorAndOperations.lean`, `c2Displacement_spec`,
/// `c2Displacement_unique`, `c2Displacement_swap_invariant`,
/// `c2Displacement_nonid_iff_S2`, decided for a supplied displacement map
/// against `c2_act`.
pub fn c2_displacement_laws(disp: impl Fn(bool, bool) -> C2) -> bool {
    let bools = [false, true];
    bools.iter().all(|&x| {
        bools.iter().all(|&y| {
            let spec = c2_act(disp(x, y), x) == y;
            let unique = C2::ALL.iter().all(|&g| (c2_act(g, x) == y) == (g == disp(x, y)));
            let swap = disp(!x, !y) == disp(x, y);
            let nonid = (disp(x, y) == C2::R) == (x != y);
            spec && unique && swap && nonid
        })
    })
}

/// DER-02, `TorsorAndOperations.lean`, `c2_faithful_injective`, decided for
/// every map `f : C2 -> 0..q` (table `[f E, f R]`): if `f R != f E` then `f`
/// is injective, checked by comparing all pairs of arguments. The Lean
/// theorem is for every target type.
pub fn c2_faithful_injective(q: usize) -> bool {
    maps(2, q).iter().all(|f| {
        let separates = f[1] != f[0];
        let injective = (0..2).all(|a| (0..2).all(|b| f[a] != f[b] || a == b));
        !separates || injective
    })
}

/// DER-02, `TorsorAndOperations.lean`, `singleton_action_trivial`: the number
/// of maps `C2 -> (Unit -> Unit)`. There is one, so `R` and `E` act alike on
/// the one-point carrier (and `c2_collapse_homomorphism` holds trivially).
pub fn singleton_actions() -> usize {
    maps(2, maps(1, 1).len()).len()
}

/// DER-02, `TorsorAndOperations.lean`, `Clos`: `z = x \/ R x z \/ R z x`.
pub fn clos_rel(r: Rel, x: usize, z: usize) -> bool {
    z == x || r.holds(x, z) || r.holds(z, x)
}

/// DER-02, `TorsorAndOperations.lean`, `Irred`: no point lies in the closure
/// of both `x` and `y`.
pub fn irred_rel(r: Rel, x: usize, y: usize) -> bool {
    (0..r.points()).all(|z| !(clos_rel(r, x, z) && clos_rel(r, y, z)))
}

/// DER-02, `TorsorAndOperations.lean`, `IsApart`: irreflexive, symmetric and
/// cotransitive in the form `R x y -> R x z \/ R y z`.
pub fn is_apartness(r: Rel) -> bool {
    let n = r.points();
    r.is_irreflexive()
        && r.is_symmetric()
        && (0..n).all(|x| {
            (0..n).all(|y| (0..n).all(|z| !r.holds(x, y) || r.holds(x, z) || r.holds(y, z)))
        })
}

/// DER-02, `TorsorAndOperations.lean`, `edge01OnFin3`: the symmetric edge
/// between points 0 and 1 of three points
/// (`cotrans_not_forced_by_irrefl_symm`).
pub fn edge01_on_three() -> Rel {
    Rel::from_fn(3, |x, y| (x == 0 && y == 1) || (x == 1 && y == 0))
}

// ---------------------------------------------------------------------------
// DER-04: mirror non-identification
// ---------------------------------------------------------------------------

/// DER-04, `MirrorNonIdentification.lean`, `Model`: the two referent
/// assignments of the two shared presentations.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum MirrorModel {
    /// Both presentations project to one referent.
    OneReferent,
    /// The presentations project to two referents.
    TwoReferents,
}

impl MirrorModel {
    /// Both models.
    pub const ALL: [MirrorModel; 2] = [MirrorModel::OneReferent, MirrorModel::TwoReferents];
}

/// DER-04, `MirrorNonIdentification.lean`, `projection`: referent index of a
/// presentation (`Unit` is the single index 0).
pub fn mirror_projection(m: MirrorModel, x: bool) -> u8 {
    match m {
        MirrorModel::OneReferent => 0,
        MirrorModel::TwoReferents => x as u8,
    }
}

/// DER-04, `MirrorNonIdentification.lean`, `identityAnswer`.
pub fn identity_answer(m: MirrorModel) -> bool {
    matches!(m, MirrorModel::OneReferent)
}

/// DER-04, `MirrorNonIdentification.lean`, `accessible`: the same primitive
/// difference in both models.
pub fn mirror_accessible(_m: MirrorModel, x: bool, y: bool) -> bool {
    x != y
}

/// DER-04, `MirrorNonIdentification.lean`, `observe`: the four accessible
/// values as a 4-bit code (bit 0 `(f,f)`, bit 1 `(f,t)`, bit 2 `(t,f)`,
/// bit 3 `(t,t)`).
pub fn mirror_observe(m: MirrorModel) -> u8 {
    let mut code = 0u8;
    for (i, (x, y)) in [(false, false), (false, true), (true, false), (true, true)]
        .into_iter()
        .enumerate()
    {
        if mirror_accessible(m, x, y) {
            code |= 1 << i;
        }
    }
    code
}

/// DER-04, `MirrorNonIdentification.lean`, `mirror_non_identification`: the
/// number of total decoders `Observation -> Bool` (all `2^16` truth tables on
/// the 16 observation codes) that return the identity answer on both models.
/// The Lean theorem says there is none.
pub fn observation_decoders_answering_both() -> usize {
    (0u32..(1 << 16))
        .filter(|table| {
            MirrorModel::ALL
                .iter()
                .all(|&m| ((table >> mirror_observe(m)) & 1 == 1) == identity_answer(m))
        })
        .count()
}

/// DER-04, `MirrorNonIdentification.lean`,
/// `presentation_difference_does_not_descend`: the number of maps
/// `f : Unit -> Unit -> Bool` with `difference x y = f (proj x) (proj y)` on
/// the one-referent projection. The Lean theorem says there is none.
pub fn descending_presentation_differences() -> usize {
    [false, true]
        .into_iter()
        .filter(|&value| {
            [false, true].iter().all(|&x| [false, true].iter().all(|&y| (x != y) == value))
        })
        .count()
}

/// DER-04, `MirrorNonIdentification.lean`, `Decodes`, for an observation
/// `o : Model -> X` given as codes `[o one, o two]`: some decoder returns the
/// identity answer on both models. The search runs over every assignment of
/// a Boolean to the observed codes; decoder values at unobserved codes do not
/// enter the condition.
pub fn mirror_decodes(o: [usize; 2]) -> bool {
    let image: Vec<usize> = if o[0] == o[1] { vec![o[0]] } else { vec![o[0], o[1]] };
    maps(image.len(), 2).iter().any(|values| {
        MirrorModel::ALL.iter().enumerate().all(|(i, &m)| {
            let position = image.iter().position(|&code| code == o[i]).expect("code is observed");
            (values[position] == 1) == identity_answer(m)
        })
    })
}

/// DER-04, `MirrorNonIdentification.lean`, `FiberConstant`: models with equal
/// observation have equal identity answer.
pub fn mirror_fiber_constant(o: [usize; 2]) -> bool {
    MirrorModel::ALL.iter().enumerate().all(|(i, &m)| {
        MirrorModel::ALL
            .iter()
            .enumerate()
            .all(|(j, &n)| o[i] != o[j] || identity_answer(m) == identity_answer(n))
    })
}

/// DER-04, `MirrorNonIdentification.lean`, `decoder`: answer `true` exactly
/// on the observation of the one-referent model
/// (`decoder_correct_of_separates`).
pub fn mirror_decoder(o: [usize; 2], x: usize) -> bool {
    x == o[0]
}

/// DER-04, `MirrorNonIdentification.lean`, `enhanced`: the shared observation
/// paired with an extra observation `extra : Model -> 0..c`, encoded as
/// `observe + 16 * extra`.
pub fn mirror_enhanced(extra: [usize; 2]) -> [usize; 2] {
    [
        mirror_observe(MirrorModel::OneReferent) as usize + 16 * extra[0],
        mirror_observe(MirrorModel::TwoReferents) as usize + 16 * extra[1],
    ]
}

// ---------------------------------------------------------------------------
// DER-05: zero equivalence, residual quotient, descent
// ---------------------------------------------------------------------------

/// DER-05, `ZeroEquivalence.lean`, `Kernel`, on a finite carrier `0..n` with
/// values `0..zero.len()`: a difference readout `delta` and a decided zero
/// predicate on values. `laws_hold` checks the three equivalence laws, which
/// the Lean structure carries as fields.
///
/// Adapted from the legacy `FiniteCarrier` of
/// `theory_of_finite_quantum_mechanics@e45ed2e`
/// (`homotopy_type_theory/primitive_difference.rs`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FinKernel {
    /// Number of carrier points.
    pub n: usize,
    /// `delta[x][y]`, a value index.
    pub delta: Vec<Vec<u8>>,
    /// `zero[v]`: whether value `v` is zero.
    pub zero: Vec<bool>,
}

impl FinKernel {
    /// DER-05, `ZeroEquivalence.lean`, `ZeroRel`.
    pub fn zero_rel(&self) -> Rel {
        Rel::from_fn(self.n, |x, y| self.zero[self.delta[x][y] as usize])
    }

    /// DER-05, `ZeroEquivalence.lean`, `Nonzero`.
    pub fn nonzero_rel(&self) -> Rel {
        self.zero_rel().complement()
    }

    /// The fields `zero_refl`, `zero_symm`, `zero_trans` of the Lean
    /// structure, decided (`zeroRel_equivalence`).
    pub fn laws_hold(&self) -> bool {
        self.delta.len() == self.n
            && self.delta.iter().all(|row| {
                row.len() == self.n && row.iter().all(|&v| (v as usize) < self.zero.len())
            })
            && self.zero_rel().is_equivalence()
    }

    /// DER-05, `ZeroEquivalence.lean`, `classOf`, as the least zero-related
    /// point (a label of the class, not a chosen representative of the
    /// generic quotient).
    pub fn class_of(&self, x: usize) -> usize {
        self.zero_rel().class_label(x)
    }

    /// Number of classes of the residual quotient.
    pub fn class_count(&self) -> usize {
        self.zero_rel().class_count()
    }

    /// DER-05, `ZeroEquivalence.lean`, `DeltaCongruent`.
    pub fn delta_congruent(&self) -> bool {
        binary_congruent(self.zero_rel(), &self.delta)
    }

    /// DER-05, `ZeroEquivalence.lean`, `relabel`: pull the kernel back along
    /// `f : 0..f.len() -> 0..n`.
    pub fn relabel(&self, f: &[usize]) -> FinKernel {
        FinKernel {
            n: f.len(),
            delta: f.iter().map(|&x| f.iter().map(|&y| self.delta[x][y]).collect()).collect(),
            zero: self.zero.clone(),
        }
    }

    /// DER-05, `ZeroEquivalence.lean`, `fromSetoid`: the kernel whose readout
    /// is the relation itself (value 1 when related) and whose zero values
    /// are the related ones.
    pub fn from_equivalence(s: Rel) -> FinKernel {
        let n = s.points();
        FinKernel {
            n,
            delta: (0..n).map(|x| (0..n).map(|y| s.holds(x, y) as u8).collect()).collect(),
            zero: vec![false, true],
        }
    }
}

/// DER-05, `ZeroEquivalence.lean`, `UnaryCongruent`.
pub fn unary_congruent(s: Rel, phi: &[u8]) -> bool {
    let n = s.points();
    (0..n).all(|x| (0..n).all(|y| !s.holds(x, y) || phi[x] == phi[y]))
}

/// DER-05, `ZeroEquivalence.lean`, `UnaryDescends` / `unaryFactor`: build the
/// factor on class labels by reading every point; `None` when two points of
/// one class disagree. Independent of `unary_congruent`
/// (`unary_descends_iff`).
pub fn unary_factor(s: Rel, phi: &[u8]) -> Option<Vec<Option<u8>>> {
    let n = s.points();
    let mut table: Vec<Option<u8>> = vec![None; n];
    for x in 0..n {
        let label = s.class_label(x);
        match table[label] {
            None => table[label] = Some(phi[x]),
            Some(v) if v == phi[x] => {}
            Some(_) => return None,
        }
    }
    Some(table)
}

/// DER-05, `ZeroEquivalence.lean`, `BinaryCongruent`.
pub fn binary_congruent(s: Rel, d: &[Vec<u8>]) -> bool {
    let n = s.points();
    (0..n).all(|x| {
        (0..n).all(|x2| {
            !s.holds(x, x2)
                || (0..n).all(|y| (0..n).all(|y2| !s.holds(y, y2) || d[x][y] == d[x2][y2]))
        })
    })
}

/// DER-05, `ZeroEquivalence.lean`, `BinaryDescends` / `binaryFactor`: build
/// the factor on pairs of class labels; `None` on a conflict. Independent of
/// `binary_congruent` (`binary_descends_iff`).
pub fn binary_factor(s: Rel, d: &[Vec<u8>]) -> Option<Vec<Vec<Option<u8>>>> {
    let n = s.points();
    let mut table: Vec<Vec<Option<u8>>> = vec![vec![None; n]; n];
    for x in 0..n {
        for y in 0..n {
            let (lx, ly) = (s.class_label(x), s.class_label(y));
            match table[lx][ly] {
                None => table[lx][ly] = Some(d[x][y]),
                Some(v) if v == d[x][y] => {}
                Some(_) => return None,
            }
        }
    }
    Some(table)
}

/// DER-05, `ZeroEquivalence.lean`, `ZeroStatusDescends`: the zero status of
/// `k` factors through the quotient by `s`.
pub fn zero_status_descends(k: &FinKernel, s: Rel) -> bool {
    let zr = k.zero_rel();
    let status: Vec<Vec<u8>> =
        (0..k.n).map(|x| (0..k.n).map(|y| zr.holds(x, y) as u8).collect()).collect();
    binary_factor(s, &status).is_some()
}

/// DER-05, `ZeroEquivalence.lean`, `RefinesZero`.
pub fn refines_zero(k: &FinKernel, s: Rel) -> bool {
    s.subset_of(&k.zero_rel())
}

/// DER-05, `ZeroEquivalence.lean`, fixture `constantAllZero` on `Bool`.
pub fn kernel_constant_all_zero() -> FinKernel {
    FinKernel { n: 2, delta: vec![vec![0, 0], vec![0, 0]], zero: vec![true, true] }
}

/// DER-05, `ZeroEquivalence.lean`, fixture `nonconstantAllZero` on `Bool`
/// (`delta x _ = x`, every value zero).
pub fn kernel_nonconstant_all_zero() -> FinKernel {
    FinKernel { n: 2, delta: vec![vec![0, 0], vec![1, 1]], zero: vec![true, true] }
}

/// DER-05, `ZeroEquivalence.lean`, fixture `binary` (`delta = xor`, zero is
/// `false`).
pub fn kernel_binary() -> FinKernel {
    FinKernel { n: 2, delta: vec![vec![0, 1], vec![1, 0]], zero: vec![true, false] }
}

/// DER-05, `ZeroEquivalence.lean`, fixture `rich` on three points with rows
/// `0,0,2 / 1,1,2 / 2,2,0` and zero values `0`, `1`.
pub fn kernel_rich() -> FinKernel {
    FinKernel {
        n: 3,
        delta: vec![vec![0, 0, 2], vec![1, 1, 2], vec![2, 2, 0]],
        zero: vec![true, true, false],
    }
}

/// DER-05, `ZeroEquivalence.lean`, fixture `emptyKernel`.
pub fn kernel_empty() -> FinKernel {
    FinKernel { n: 0, delta: Vec::new(), zero: vec![true, false] }
}

/// DER-05, `ZeroEquivalence.lean`, fixture `singletonKernel`.
pub fn kernel_singleton() -> FinKernel {
    FinKernel { n: 1, delta: vec![vec![0]], zero: vec![true, false] }
}

/// DER-05, `ZeroEquivalence.lean`, `isolatedEdge` on three points.
pub fn isolated_edge() -> Rel {
    edge01_on_three()
}

/// DER-05, `ZeroEquivalence.lean`, `isolatedEdge_not_equivalence_complement`:
/// whether `r` is the complement of some equivalence on its carrier
/// (exhaustive over all equivalences, `n <= 4`).
pub fn is_equivalence_complement(r: Rel) -> bool {
    equivalences(r.points()).iter().any(|s| s.complement() == r)
}

/// DER-05, `ZeroEquivalence.lean`, `nonzero_collision_violates_irrefl`
/// (`PrimitiveDifference.Push`): the image of `r` along `c : 0..n -> 0..m`.
pub fn push_rel(r: Rel, c: &[usize], m: usize) -> Rel {
    let n = r.points();
    Rel::from_fn(m, |u, v| (0..n).any(|x| (0..n).any(|y| r.holds(x, y) && c[x] == u && c[y] == v)))
}

/// DER-05, `ZeroEquivalence.lean`, `NoSuccessor` for a step relation
/// (`static_kernel_does_not_determine_terminal`: on the same classes the
/// empty step halts everywhere and the identity step halts nowhere).
pub fn no_successor(step: Rel, s: usize) -> bool {
    (0..step.points()).all(|t| !step.holds(s, t))
}

// ---------------------------------------------------------------------------
// DER-21: profile equality, mutual comparability, quotient retention
// ---------------------------------------------------------------------------

/// DER-21, `ProfilePreorderAndGenerator.lean`, `ProfileEquiv`: equal outgoing
/// and incoming profiles.
pub fn profile_equiv(e: Rel) -> Rel {
    let n = e.points();
    Rel::from_fn(n, |x, y| {
        (0..n).all(|z| e.holds(x, z) == e.holds(y, z) && e.holds(z, x) == e.holds(z, y))
    })
}

/// DER-21, `ProfilePreorderAndGenerator.lean`, `MutualComp`.
pub fn mutual_comp(e: Rel) -> Rel {
    Rel::from_fn(e.points(), |x, y| e.holds(x, y) && e.holds(y, x))
}

/// DER-21, `ProfilePreorderAndGenerator.lean`, `boolLeq` (`false <= true`).
pub fn bool_leq() -> Rel {
    Rel::from_fn(2, |x, y| x == 0 || y == 1)
}

/// DER-21, `ProfilePreorderAndGenerator.lean`, `collapseMap`: the factor map
/// from fine classes to coarse classes as sorted pairs of class labels;
/// `None` unless `fine` refines `coarse` (`RelationRefinement`).
pub fn collapse_map(fine: Rel, coarse: Rel) -> Option<Vec<(usize, usize)>> {
    if !fine.subset_of(&coarse) {
        return None;
    }
    let pairs: BTreeSet<(usize, usize)> =
        (0..fine.points()).map(|x| (fine.class_label(x), coarse.class_label(x))).collect();
    Some(pairs.into_iter().collect())
}

// ---------------------------------------------------------------------------
// DER-46 and TFQ-0631: primitive context floor (mask plugging)
// ---------------------------------------------------------------------------

/// DER-46 / TFQ-0631, `WitnessedDifference/PrimitiveContextFloor.lean`,
/// `plug`: replace every hole of a context by the datum `d`.
pub fn plug_hole(d: usize, context: &[Option<usize>]) -> Vec<usize> {
    context.iter().map(|slot| slot.unwrap_or(d)).collect()
}

/// DER-46 / TFQ-0631, `PrimitiveContextFloor.lean`, `Recognizes`: the context
/// has a hole and plugs to the tuple.
pub fn recognizes(tuple: &[usize], d: usize, context: &[Option<usize>]) -> bool {
    context.contains(&None) && plug_hole(d, context) == tuple
}

/// DER-46 / TFQ-0631, `PrimitiveContextFloor.lean`, `mask`: a hole at every
/// occurrence of `d` (`mask_plugs_to_tuple`, `mask_has_hole_of_mentioned`).
pub fn mask_datum(d: usize, tuple: &[usize]) -> Vec<Option<usize>> {
    tuple.iter().map(|&x| if x == d { None } else { Some(x) }).collect()
}

/// All contexts of length `len` over the data `0..k` (each slot a hole or a
/// datum): the finite search space for the existential of `Apart`.
pub fn hole_contexts(len: usize, k: usize) -> Vec<Vec<Option<usize>>> {
    let mut out: Vec<Vec<Option<usize>>> = vec![Vec::new()];
    for _ in 0..len {
        let mut next = Vec::new();
        for c in &out {
            for slot in std::iter::once(None).chain((0..k).map(Some)) {
                let mut e = c.clone();
                e.push(slot);
                next.push(e);
            }
        }
        out = next;
    }
    out
}

/// DER-46 / TFQ-0631, `PrimitiveContextFloor.lean`,
/// `profile_inhabited_iff_mentioned`, left side: some context over the data
/// `0..k` recognizes `d` (search over `hole_contexts`). A recognizing context
/// has the length of the tuple, so the search is complete for data below `k`.
pub fn profile_inhabited(tuple: &[usize], d: usize, k: usize) -> bool {
    hole_contexts(tuple.len(), k).iter().any(|c| recognizes(tuple, d, c))
}

/// DER-46 / TFQ-0631, `PrimitiveContextFloor.lean`, `Apart`: some context
/// recognizes exactly one of `a`, `b` (search over `hole_contexts`).
pub fn apart_by_context(tuple: &[usize], a: usize, b: usize, k: usize) -> bool {
    hole_contexts(tuple.len(), k)
        .iter()
        .any(|c| recognizes(tuple, a, c) != recognizes(tuple, b, c))
}

/// DER-46 / TFQ-0631, `PrimitiveContextFloor.lean`, `Separates`.
pub fn separates_requirements(tuple: &[usize], reqs: &[(usize, usize)], k: usize) -> bool {
    reqs.iter().all(|&(a, b)| apart_by_context(tuple, a, b, k))
}

/// DER-46 / TFQ-0631, `PrimitiveContextFloor.lean`, `Covers`
/// (`persistent_separation_iff_requirement_cover`).
pub fn covers_requirements(tuple: &[usize], reqs: &[(usize, usize)]) -> bool {
    reqs.iter().all(|&(a, b)| tuple.contains(&a) || tuple.contains(&b))
}

// ---------------------------------------------------------------------------
// TFQ-0538: difference parity and the triangle coboundary
// ---------------------------------------------------------------------------

/// TFQ-0538, `WitnessedDifference/Difference.lean`, `PrimitiveDifference`:
/// two marks with `left != right`. The constructor refuses equal marks.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct MarkedDifference {
    left: usize,
    right: usize,
}

impl MarkedDifference {
    /// `None` when the marks coincide (the `apart` field cannot be supplied).
    pub fn new(left: usize, right: usize) -> Option<MarkedDifference> {
        (left != right).then_some(MarkedDifference { left, right })
    }

    /// The left mark.
    pub fn left(&self) -> usize {
        self.left
    }

    /// The right mark.
    pub fn right(&self) -> usize {
        self.right
    }

    /// TFQ-0538, `Difference.lean`, `parity` (`parity_left`, `parity_right`,
    /// `parity_separates_marks`): `Some(false)` at the left mark,
    /// `Some(true)` at the right mark, `None` elsewhere.
    pub fn parity(&self, x: usize) -> Option<bool> {
        if x == self.left {
            Some(false)
        } else if x == self.right {
            Some(true)
        } else {
            None
        }
    }
}

/// TFQ-0538, `Difference.lean`, `Cochain.d0` over the integers.
pub fn cochain_d0(f: &[i64], a: usize, b: usize) -> i64 {
    f[b] - f[a]
}

/// TFQ-0538, `Difference.lean`, `Cochain.d1` over the integers
/// (`triangle_d1_d0`: `d1 (d0 f) = 0`).
pub fn cochain_d1(edge: impl Fn(usize, usize) -> i64, a: usize, b: usize, c: usize) -> i64 {
    edge(b, c) - edge(a, c) + edge(a, b)
}

// ---------------------------------------------------------------------------
// TFQ-0536: failed sameness and the rest of WdpBatch2
// ---------------------------------------------------------------------------

/// TFQ-0536, `WitnessedDifference/WdpBatch2.lean`, `InterchangeableUnder`:
/// `p` and `q` have the same left and right comparison outcomes under the
/// declared sameness table.
pub fn interchangeable_under(same: Rel, p: usize, q: usize) -> bool {
    (0..same.points())
        .all(|r| same.holds(p, r) == same.holds(q, r) && same.holds(r, p) == same.holds(r, q))
}

/// TFQ-0536, `WdpBatch2.lean`, `failed_sameness_not_interchangeable`, decided
/// at one table: if `same` is reflexive, every failed comparison is on a
/// non-interchangeable pair of distinct presentations.
pub fn failed_sameness_not_interchangeable(same: Rel) -> bool {
    let n = same.points();
    !same.is_reflexive()
        || (0..n).all(|p| {
            (0..n).all(|q| same.holds(p, q) || (!interchangeable_under(same, p, q) && p != q))
        })
}

/// TFQ-0536, `WdpBatch2.lean`, `failed_sameness_supplies_no_order`, decided
/// at one table: for a symmetric table, failure and interchangeability are
/// invariant under exchanging the pair.
pub fn failed_sameness_supplies_no_order(same: Rel) -> bool {
    let n = same.points();
    !same.is_symmetric()
        || (0..n).all(|p| {
            (0..n).all(|q| {
                same.holds(p, q) == same.holds(q, p)
                    && interchangeable_under(same, p, q) == interchangeable_under(same, q, p)
            })
        })
}

/// TFQ-0536, `WdpBatch2.lean`, `DiagnosticClass`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DiagnosticClass {
    /// `Phi = 0`, `Gamma = 0`.
    ExactClass,
    /// `Phi > 0`, `Gamma = 0`.
    ClosedResidual,
    /// `Gamma > 0`.
    ActiveClosureFailure,
}

/// TFQ-0536, `WdpBatch2.lean`, `classifySignature`.
pub fn classify_signature(phi: i64, gamma: i64) -> DiagnosticClass {
    if 0 < gamma {
        DiagnosticClass::ActiveClosureFailure
    } else if 0 < phi {
        DiagnosticClass::ClosedResidual
    } else {
        DiagnosticClass::ExactClass
    }
}

/// TFQ-0536, `WdpBatch2.lean`, `diagnostic_trichotomy_exclusive_exhaustive`
/// with `active_closure_forces_positive_phi`, decided at one integer triple
/// for a supplied classifier: under `0 <= phi`, `0 <= gamma`, `0 <= c`,
/// `gamma <= c * phi`, exactly one of the three classes holds and the
/// classifier names it.
pub fn diagnostic_trichotomy(
    classify: impl Fn(i64, i64) -> DiagnosticClass,
    phi: i64,
    gamma: i64,
    c: i64,
) -> bool {
    if !(0 <= phi && 0 <= gamma && 0 <= c && gamma <= c * phi) {
        return true;
    }
    let exact = phi == 0 && gamma == 0;
    let closed = 0 < phi && gamma == 0;
    let active = 0 < phi && 0 < gamma;
    let named = match classify(phi, gamma) {
        DiagnosticClass::ExactClass => exact,
        DiagnosticClass::ClosedResidual => closed,
        DiagnosticClass::ActiveClosureFailure => active,
    };
    [exact, closed, active].iter().filter(|&&b| b).count() == 1 && named
}

/// TFQ-0536, `WdpBatch2.lean`, `tetrahedron_d2_d1_zero`: the alternating sum
/// of the four triangle coboundaries of a 1-cochain
/// `[x01, x02, x03, x12, x13, x23]` on a 3-simplex.
pub fn tetrahedron_d2_d1(x: [i64; 6]) -> i64 {
    let [x01, x02, x03, x12, x13, x23] = x;
    let f123 = x23 - x13 + x12;
    let f023 = x23 - x03 + x02;
    let f013 = x13 - x03 + x01;
    let f012 = x12 - x02 + x01;
    f123 - f023 + f013 - f012
}

/// TFQ-0536, `WdpBatch2.lean`, `graphDivergenceTotal`
/// (`finite_graph_divergence_sum_zero`, `gauss_law_necessary_zero_sum`): the
/// sum over vertices of the divergence of an edge flow on an oriented graph
/// with `vertices` vertices, computed vertex by vertex.
pub fn graph_divergence_total(vertices: usize, edges: &[(usize, usize)], flow: &[i64]) -> i64 {
    let mut div = vec![0i64; vertices];
    for (&(tail, head), &x) in edges.iter().zip(flow) {
        div[tail] -= x;
        div[head] += x;
    }
    div.iter().sum()
}

/// TFQ-0536, `WdpBatch2.lean`, `cycle_pairing_gauge_invariant` (and
/// `sumOverQ_add`): the pairing `sum_e a(e) * gamma(e)` on an edge list.
pub fn edge_pairing(a: &[i64], gamma: &[i64]) -> i64 {
    a.iter().zip(gamma).map(|(x, y)| x * y).sum()
}

/// TFQ-0536, `WdpBatch2.lean`, `rp2Delta0Table`: the 15 by 6 coboundary of
/// the 6-vertex triangulation of the projective plane (data of the module).
pub const RP2_DELTA0: [[i64; 6]; 15] = [
    [-1, 1, 0, 0, 0, 0],
    [-1, 0, 1, 0, 0, 0],
    [-1, 0, 0, 1, 0, 0],
    [-1, 0, 0, 0, 1, 0],
    [-1, 0, 0, 0, 0, 1],
    [0, -1, 1, 0, 0, 0],
    [0, -1, 0, 1, 0, 0],
    [0, -1, 0, 0, 1, 0],
    [0, -1, 0, 0, 0, 1],
    [0, 0, -1, 1, 0, 0],
    [0, 0, -1, 0, 1, 0],
    [0, 0, -1, 0, 0, 1],
    [0, 0, 0, -1, 1, 0],
    [0, 0, 0, -1, 0, 1],
    [0, 0, 0, 0, -1, 1],
];

/// TFQ-0536, `WdpBatch2.lean`, `rp2Delta1Table`: the 10 by 15 coboundary.
pub const RP2_DELTA1: [[i64; 15]; 10] = [
    [1, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    [0, 1, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    [0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    [0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 1, 0, 0],
    [0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 1, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 1, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 1],
];

/// TFQ-0536, `WdpBatch2.lean`, `rp2DoubleRightInvTable`: twice a rational
/// right inverse of `RP2_DELTA1` (15 by 10).
pub const RP2_DOUBLE_RIGHT_INV: [[i64; 10]; 15] = [
    [0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, 1, 1, 1, 1, 1, -1, 1, -1, -1],
    [-1, 1, -1, 1, 1, 1, -1, 1, 1, -1],
    [0, 0, 0, 0, 2, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, -1, 1, 1, 1, 1, -1, 1, -1, -1],
    [0, 0, 0, 0, 0, 0, 0, 2, 0, 0],
    [1, -1, 1, 1, 1, -1, -1, 1, -1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 2, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 2],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, -1, 1, 1, 1, -1, 1, -1, -1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
];

/// TFQ-0536, `WdpBatch2.lean`, `rp2_delta1_delta0_zero`: every entry of
/// `delta1 * delta0` is zero, for supplied tables.
pub fn rp2_delta1_delta0_zero(d1: &[[i64; 15]; 10], d0: &[[i64; 6]; 15]) -> bool {
    (0..10).all(|t| (0..6).all(|v| (0..15).map(|e| d1[t][e] * d0[e][v]).sum::<i64>() == 0))
}

/// TFQ-0536, `WdpBatch2.lean`, `rp2_delta1_double_right_inverse`:
/// `delta1 * (2R) = 2 * I`, for supplied tables. Over the integers this says
/// only that twice every 2-cochain is a coboundary.
pub fn rp2_delta1_double_right_inverse(d1: &[[i64; 15]; 10], r2: &[[i64; 10]; 15]) -> bool {
    (0..10).all(|i| {
        (0..10).all(|j| {
            (0..15).map(|e| d1[i][e] * r2[e][j]).sum::<i64>() == if i == j { 2 } else { 0 }
        })
    })
}

/// TFQ-0536, `WdpBatch2.lean`, `rp2_column_sum_even`: every column of
/// `delta1` sums to an even integer.
pub fn rp2_column_sum_even(d1: &[[i64; 15]; 10]) -> bool {
    (0..15).all(|e| (0..10).map(|t| d1[t][e]).sum::<i64>().rem_euclid(2) == 0)
}

/// TFQ-0536, `WdpBatch2.lean`, `rp2TotalBoundary`
/// (`rp2_no_integral_repair_for_single_triangle`: the value is even, so it
/// is never 1).
pub fn rp2_total_boundary(h: &[i64; 15]) -> i64 {
    2 * (h[0] - h[4] + h[5] + h[6] - h[7] + h[9] + h[10] - h[11] + h[12] + h[13] + h[14])
}

/// `delta1` applied to an integer 1-cochain, triangle by triangle
/// (TFQ-0536, `rp2_single_triangle_not_integer_coboundary`, first conjunct:
/// the sum of these ten values is `rp2_total_boundary`).
pub fn rp2_delta1_apply(h: &[i64; 15]) -> [i64; 10] {
    let mut out = [0i64; 10];
    for (t, row) in RP2_DELTA1.iter().enumerate() {
        out[t] = row.iter().zip(h).map(|(a, b)| a * b).sum();
    }
    out
}

/// TFQ-0536, `WdpBatch2.lean`, `CompletionDimensionPackage`: the dimension
/// data of an observer completion (`K` the observer kernel, `B` the repair
/// subspace, `R` the realization subspace, `L` the kernel of the completion
/// rows), with the inclusions and rank bounds of the Lean structure decided
/// by `is_valid`. The dimensions are supplied numbers; no subspace is built.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CompletionDimensions {
    /// Number of completion rows.
    pub m: u32,
    /// `dim K`.
    pub dim_k: u32,
    /// `dim (K meet B)`.
    pub dim_kb: u32,
    /// `dim (R meet K)`.
    pub dim_rk: u32,
    /// `dim (R meet K meet B)`.
    pub dim_rkb: u32,
    /// `dim (K meet L)`.
    pub dim_kl: u32,
    /// `dim (R meet K meet L)`.
    pub dim_rkl: u32,
}

impl CompletionDimensions {
    /// The six hypothesis fields of the Lean structure (natural subtraction
    /// is truncated, as in Lean).
    pub fn is_valid(&self) -> bool {
        self.dim_rkb <= self.dim_kb
            && self.dim_kb <= self.dim_k
            && self.dim_rkb <= self.dim_rk
            && self.dim_rk <= self.dim_k
            && self.dim_rk.saturating_sub(self.dim_rkl) <= self.m
            && self.dim_k.saturating_sub(self.dim_kl) <= self.m
    }

    /// TFQ-0536, `WdpBatch2.lean`, `raw_completion_lower_bound`.
    pub fn raw_bound_holds(&self) -> bool {
        !(self.is_valid() && self.dim_rkl == 0) || self.dim_rk <= self.m
    }

    /// TFQ-0536, `WdpBatch2.lean`, `quotient_completion_lower_bound`.
    pub fn quotient_bound_holds(&self) -> bool {
        !(self.is_valid() && self.dim_kl <= self.dim_kb)
            || self.dim_k.saturating_sub(self.dim_kb) <= self.m
    }

    /// TFQ-0536, `WdpBatch2.lean`, `sharp_joint_completion_lower_bound`.
    pub fn sharp_joint_bound_holds(&self) -> bool {
        !(self.is_valid() && self.dim_kl + self.dim_rkb <= self.dim_kb)
            || self.dim_k.saturating_sub(self.dim_kb) + self.dim_rkb <= self.m
    }

    /// TFQ-0536, `WdpBatch2.lean`, `sharp_joint_gap_identity`.
    pub fn gap_identity_holds(&self) -> bool {
        let quotient_min = self.dim_k.saturating_sub(self.dim_kb);
        !self.is_valid()
            || (self.dim_rk + quotient_min).saturating_sub(quotient_min + self.dim_rkb)
                == self.dim_rk.saturating_sub(self.dim_rkb)
    }

    /// TFQ-0536, `WdpBatch2.lean`, `equal_image_regime_reduction`.
    pub fn equal_image_reduction_holds(&self) -> bool {
        if !self.is_valid() {
            return true;
        }
        let joint = self.dim_k.saturating_sub(self.dim_kb) + self.dim_rkb;
        let first =
            !(self.dim_rk == self.dim_kb && self.dim_rkb == self.dim_kb) || joint == self.dim_k;
        let second = self.dim_rkb != self.dim_rk || self.dim_rk.saturating_sub(self.dim_rkb) == 0;
        let third = self.dim_rkb != self.dim_kb || joint == self.dim_k;
        first && second && third
    }
}

// ---------------------------------------------------------------------------
// TFQ-0452: identity is index, not profile (WdpBatch7)
// ---------------------------------------------------------------------------

/// TFQ-0452, `WitnessedDifference/WdpBatch7.lean`, `allPairsCount`
/// (`closure_round_bound_allPairs`).
pub fn all_pairs_count(n: u64) -> u64 {
    n * n.saturating_sub(1) / 2
}

/// TFQ-0452, `WdpBatch7.lean`, `closure_fixpoint_no_unresolved_demand`: the
/// unresolved off-diagonal pairs of a separation table.
pub fn unresolved_pairs(sep: Rel) -> Vec<(usize, usize)> {
    let n = sep.points();
    (0..n)
        .flat_map(|i| (0..n).map(move |j| (i, j)))
        .filter(|&(i, j)| i != j && !sep.holds(i, j))
        .collect()
}

/// TFQ-0452, `WdpBatch7.lean`, `postFixpointNewDemands`
/// (`collapsed_pair_needs_external_policy_or_supply`).
pub fn post_fixpoint_new_demands(unresolved: u64, fresh_supply: u64, external_goal: bool) -> u64 {
    unresolved + fresh_supply + u64::from(external_goal)
}

/// TFQ-0452, `WdpBatch7.lean`, `u0fActiveMarks`: the active mark profile of
/// each of the three data (`identity_is_index_not_profile_u0f`,
/// `distinct_indices_can_share_profile`).
pub fn u0f_active_marks(datum: usize) -> Vec<bool> {
    if datum == 1 {
        vec![true]
    } else {
        Vec::new()
    }
}

/// TFQ-0452, `WdpBatch7.lean`, `no_hom_from_self_loop_to_strict_clock`, at
/// one pair of step tables: the maps `h` with `h (stepS s) = stepT (h s)`.
/// The theorem says there is none when `stepS` has a fixed point and `stepT`
/// has none.
pub fn clock_homomorphisms(step_s: &[usize], step_t: &[usize]) -> Vec<Vec<usize>> {
    maps(step_s.len(), step_t.len())
        .into_iter()
        .filter(|h| (0..step_s.len()).all(|s| h[step_s[s]] == step_t[h[s]]))
        .collect()
}

/// TFQ-0452, `WdpBatch7.lean`, `stuttered3Obs`
/// (`stuttered_adequate_process_not_state_minimal`).
pub fn stuttered3_obs(x: usize) -> bool {
    x != 0
}

/// TFQ-0452, `WdpBatch7.lean`, `unaryMarkResponse`
/// (`sealed_terminal_clauses_a_to_f_bundle`, clause e).
pub fn unary_mark_response(marked: usize, x: usize) -> bool {
    marked == x
}

/// TFQ-0452, `WdpBatch7.lean`, `completeGraphEdges`.
pub fn complete_graph_edges(m: u64) -> u64 {
    m * m.saturating_sub(1) / 2
}

/// TFQ-0452, `WdpBatch7.lean`, `completeGraphCycleRank`
/// (`complete_graph_cycle_rank_identity`,
/// `sn4_terminal_demand_empty_with_retained_history`).
pub fn complete_graph_cycle_rank(m: u64) -> u64 {
    (m * m.saturating_sub(1) / 2).saturating_sub(m.saturating_sub(1))
}

// ---------------------------------------------------------------------------
// TFQ-0627: foundational bridges (inscription apartness)
// ---------------------------------------------------------------------------

/// TFQ-0627, `WitnessedDifference/FoundationalBridges.lean`, `Inscription`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Inscription {
    /// The empty inscription.
    Empty,
    /// One more nesting.
    Nest(Box<Inscription>),
}

/// TFQ-0627, `FoundationalBridges.lean`, `markA`.
pub fn mark_a() -> Inscription {
    Inscription::Empty
}

/// TFQ-0627, `FoundationalBridges.lean`, `markB`.
pub fn mark_b() -> Inscription {
    Inscription::Nest(Box::new(Inscription::Empty))
}

/// TFQ-0627, `FoundationalBridges.lean`, `is_same_inscription`
/// (`inscription_distinct_marks_apart`, `markA_neq_markB_bool`), by
/// structural recursion.
pub fn is_same_inscription(x: &Inscription, y: &Inscription) -> bool {
    match (x, y) {
        (Inscription::Empty, Inscription::Empty) => true,
        (Inscription::Nest(a), Inscription::Nest(b)) => is_same_inscription(a, b),
        _ => false,
    }
}

/// TFQ-0627, `FoundationalBridges.lean`, `bool_d0`.
pub fn bool_d0(f: &[bool], u: usize, v: usize) -> bool {
    f[u] ^ f[v]
}

/// TFQ-0627, `FoundationalBridges.lean`, `bool_d1`
/// (`binary_triangle_coboundary_zero`).
pub fn bool_d1(e: impl Fn(usize, usize) -> bool, a: usize, b: usize, c: usize) -> bool {
    (e(a, b) ^ e(b, c)) ^ e(a, c)
}

/// TFQ-0627, `FoundationalBridges.lean`, `product_state_bound`
/// (`product_state_space_bound`).
pub fn product_state_bound(m: u64, n: u64) -> u64 {
    m * n
}

/// TFQ-0627, `FoundationalBridges.lean`, `FiniteTransducer`
/// (`finite_history_prefix_step`): whether a step table stays inside the
/// declared state count. In Lean the bound is carried by `Fin`.
pub fn transducer_step_in_range(num_states: usize, step: &[Vec<usize>]) -> bool {
    step.len() == num_states && step.iter().all(|row| row.iter().all(|&s| s < num_states))
}

/// TFQ-0627, `FoundationalBridges.lean`, `frac_add`
/// (`multiplicity_disjoint_additive`): numerators over one positive
/// denominator add; `None` when the denominator is zero.
pub fn multiplicity_add(c1: u64, c2: u64, total: u64) -> Option<(u64, u64)> {
    (total > 0).then_some((c1 + c2, total))
}

/// TFQ-0627, `FoundationalBridges.lean`, `EvaluatorStatus`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum EvaluatorStatus {
    /// In profile, evidence valid.
    Accept,
    /// In profile, evidence invalid.
    Reject,
    /// Declared in the Lean type; `evaluate_claim` never returns it.
    Refuse,
    /// Not in profile.
    OutsideProfile,
}

/// TFQ-0627, `FoundationalBridges.lean`, `evaluate_claim`
/// (`evaluation_outside_profile_iff`).
pub fn evaluate_claim(in_profile: bool, evidence_valid: bool) -> EvaluatorStatus {
    if in_profile {
        if evidence_valid {
            EvaluatorStatus::Accept
        } else {
            EvaluatorStatus::Reject
        }
    } else {
        EvaluatorStatus::OutsideProfile
    }
}

/// TFQ-0627, `FoundationalBridges.lean`, `AuthorityEffect`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ReceiptAuthority {
    /// No authority effect.
    None,
    /// An external token.
    External(u64),
}

/// TFQ-0627, `FoundationalBridges.lean`, `mathematical_receipt_authority`
/// (`mathematical_receipt_zero_authority`, `no_self_authorization`).
pub fn mathematical_receipt_authority() -> ReceiptAuthority {
    ReceiptAuthority::None
}

/// TFQ-0627, `FoundationalBridges.lean`, `triangle_xor`
/// (`triangle_parity_equal_ab`, `_bc`, `_ac`, `triangle_parity_pairwise_distinct`).
pub fn triangle_xor(a: usize, b: usize, c: usize) -> bool {
    ((a != b) ^ (b != c)) ^ (a != c)
}

/// TFQ-0627, `FoundationalBridges.lean`, `l1_norm` (`l1_attainment_at_zero`).
pub fn l1_norm(x: i64) -> u64 {
    x.unsigned_abs()
}

/// TFQ-0627, `FoundationalBridges.lean`,
/// `frustrated_spin_cycle_no_joint_assignment`: the assignments of three
/// Boolean spins that are pairwise different around the cycle. The theorem
/// says there is none.
pub fn frustrated_cycle_assignments() -> Vec<[bool; 3]> {
    let b = [false, true];
    let mut out = Vec::new();
    for s1 in b {
        for s2 in b {
            for s3 in b {
                if s1 != s2 && s2 != s3 && s3 != s1 {
                    out.push([s1, s2, s3]);
                }
            }
        }
    }
    out
}

/// TFQ-0627, `FoundationalBridges.lean`, `is_deterministic_step`
/// (`deterministic_unique_successor`), for a list of transitions
/// `(src, input, dst)`: every two with equal source and input have equal
/// destination. `d_square_zero` / `zero_curvature_of_nilpotent` restates its
/// own hypothesis and has no separate finite content.
pub fn transitions_deterministic(ts: &[(usize, usize, usize)]) -> bool {
    ts.iter().all(|a| ts.iter().all(|b| !(a.0 == b.0 && a.1 == b.1) || a.2 == b.2))
}

// ---------------------------------------------------------------------------
// TFQ-0702: witnessed reasoning (Horn closure, soundness and completeness)
// ---------------------------------------------------------------------------

/// TFQ-0702, `WitnessedDifference/WitnessedReasoning.lean`, `Rule`, with
/// atoms as indices.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HornRule {
    /// Premise atoms.
    pub premises: Vec<usize>,
    /// Conclusion atom.
    pub conclusion: usize,
}

/// TFQ-0702, `WitnessedReasoning.lean`, `Theory`, on the finite atom set
/// `0..atoms` with listed facts and rules. The Lean `Theory` has
/// `Prop`-valued fact and rule predicates over any atom type; this is the
/// finite listed case.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HornTheory {
    /// Number of atoms.
    pub atoms: usize,
    /// Fact atoms.
    pub facts: Vec<usize>,
    /// Rules.
    pub rules: Vec<HornRule>,
}

impl HornTheory {
    /// Whether every listed index is below `atoms`.
    pub fn in_range(&self) -> bool {
        self.facts.iter().all(|&a| a < self.atoms)
            && self
                .rules
                .iter()
                .all(|r| r.conclusion < self.atoms && r.premises.iter().all(|&a| a < self.atoms))
    }

    /// TFQ-0702, `WitnessedReasoning.lean`, `Derivable`: the least set
    /// containing the facts and closed under the rules, by forward iteration.
    pub fn derivable(&self) -> Vec<bool> {
        let mut known = vec![false; self.atoms];
        for &a in &self.facts {
            known[a] = true;
        }
        loop {
            let mut changed = false;
            for r in &self.rules {
                if !known[r.conclusion] && r.premises.iter().all(|&a| known[a]) {
                    known[r.conclusion] = true;
                    changed = true;
                }
            }
            if !changed {
                return known;
            }
        }
    }

    /// TFQ-0702, `WitnessedReasoning.lean`, `Models`.
    pub fn models(&self, v: &[bool]) -> bool {
        self.facts.iter().all(|&a| v[a])
            && self.rules.iter().all(|r| !r.premises.iter().all(|&a| v[a]) || v[r.conclusion])
    }

    /// TFQ-0702, `WitnessedReasoning.lean`, `derivable_iff_entailed`, right
    /// side: `a` is true in every model, by enumeration of all `2^atoms`
    /// valuations (`atoms <= 16`).
    pub fn entailed(&self, a: usize) -> bool {
        assert!(self.atoms <= 16);
        (0u32..(1u32 << self.atoms)).all(|bits| {
            let v: Vec<bool> = (0..self.atoms).map(|i| (bits >> i) & 1 == 1).collect();
            !self.models(&v) || v[a]
        })
    }

    /// TFQ-0702, `WitnessedReasoning.lean`, `Justified`.
    pub fn justified(&self, known: &[usize], a: usize) -> bool {
        self.facts.contains(&a)
            || self
                .rules
                .iter()
                .any(|r| r.conclusion == a && r.premises.iter().all(|p| known.contains(p)))
    }

    /// TFQ-0702, `WitnessedReasoning.lean`, `CheckedTrace`: the trace is
    /// listed newest first, each entry justified by the entries after it.
    pub fn checked_trace(&self, trace: &[usize]) -> bool {
        (0..trace.len()).all(|i| self.justified(&trace[i + 1..], trace[i]))
    }

    /// The theory with one more fact (`learned_rule_conservative`).
    pub fn with_fact(&self, a: usize) -> HornTheory {
        let mut t = self.clone();
        t.facts.push(a);
        t
    }
}

/// TFQ-0702, `WitnessedReasoning.lean`, `report_collision` and
/// `constant_question_needs_no_injective_report`: the number of decoders
/// `0..reports -> 0..answers` with `decode (E w) = q w` for every world.
pub fn report_decoders(e: &[usize], q: &[usize], reports: usize, answers: usize) -> usize {
    maps(reports, answers)
        .iter()
        .filter(|decode| (0..e.len()).all(|w| decode[e[w]] == q[w]))
        .count()
}

/// TFQ-0702, `WitnessedReasoning.lean`, `run`: iterate a step table
/// `step[state][action]` along a list of actions.
pub fn run_steps(step: &[Vec<usize>], s: usize, actions: &[usize]) -> usize {
    actions.iter().fold(s, |state, &a| step[state][a])
}

/// TFQ-0702, `WitnessedReasoning.lean`, `Indistinguishable`: equal
/// observation after every action list, decided by closing the pair `(s, t)`
/// under the step table (the quantifier over all action lists is replaced by
/// reachability of pairs, which is exact for a finite table).
/// `history_collision` then says no decoder of observation histories
/// separates such a pair; that statement is over functions of all action
/// lists and is mirrored only through this relation.
pub fn indistinguishable(step: &[Vec<usize>], observe: &[usize], s: usize, t: usize) -> bool {
    let mut seen: BTreeSet<(usize, usize)> = BTreeSet::new();
    let mut stack = vec![(s, t)];
    while let Some((x, y)) = stack.pop() {
        if !seen.insert((x, y)) {
            continue;
        }
        if observe[x] != observe[y] {
            return false;
        }
        for a in 0..step[x].len() {
            stack.push((step[x][a], step[y][a]));
        }
    }
    true
}

// ---------------------------------------------------------------------------
// TFQ-0691: executable reasoning (step checker, replay, certificates)
// ---------------------------------------------------------------------------

/// TFQ-0691, `WitnessedDifference/ExecutableReasoning.lean`, `FiniteTheory`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FiniteTheory {
    /// Atom names.
    pub atoms: Vec<String>,
    /// Fact atom indices.
    pub facts: Vec<usize>,
    /// Rules over atom indices.
    pub rules: Vec<HornRule>,
}

impl FiniteTheory {
    /// TFQ-0691, `ExecutableReasoning.lean`, `FiniteTheory.Valid`: distinct
    /// nonempty atom names and every index in range.
    pub fn valid(&self) -> bool {
        let n = self.atoms.len();
        let distinct = (0..n).all(|i| (i + 1..n).all(|j| self.atoms[i] != self.atoms[j]));
        distinct
            && self.atoms.iter().all(|a| !a.is_empty())
            && self.facts.iter().all(|&a| a < n)
            && self.rules.iter().all(|r| r.conclusion < n && r.premises.iter().all(|&a| a < n))
    }

    /// TFQ-0691, `ExecutableReasoning.lean`, `FiniteTheory.abstract`: the
    /// theory over atom indices. The index range is widened to cover every
    /// listed index, since the Lean abstract theory is over all of `Nat`.
    pub fn abstract_theory(&self) -> HornTheory {
        let mut atoms = self.atoms.len();
        for &a in &self.facts {
            atoms = atoms.max(a + 1);
        }
        for r in &self.rules {
            atoms = atoms.max(r.conclusion + 1);
            for &a in &r.premises {
                atoms = atoms.max(a + 1);
            }
        }
        HornTheory { atoms, facts: self.facts.clone(), rules: self.rules.clone() }
    }
}

/// TFQ-0691, `ExecutableReasoning.lean`, `IndexStep`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IndexStep {
    /// Atom concluded by the step.
    pub conclusion: usize,
    /// Rule index, or `None` for a fact step.
    pub rule: Option<usize>,
    /// Positions in the known list, one per rule premise.
    pub premises: Vec<usize>,
}

/// TFQ-0691, `ExecutableReasoning.lean`, `ProofCertificate`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofCertificate {
    /// The theory the certificate is bound to.
    pub theory: FiniteTheory,
    /// The goal atom.
    pub goal: usize,
    /// The steps.
    pub steps: Vec<IndexStep>,
}

/// TFQ-0691, `ExecutableReasoning.lean`, `ModelCertificate`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModelCertificate {
    /// The theory the certificate is bound to.
    pub theory: FiniteTheory,
    /// The goal atom.
    pub goal: usize,
    /// One truth value per atom.
    pub values: Vec<bool>,
}

/// TFQ-0691, `ExecutableReasoning.lean`, `references` (`references_sound`):
/// position `ids[k]` of the known list holds atom `atoms[k]`, for every `k`,
/// and the two lists have equal length.
pub fn references(known: &[usize], ids: &[usize], atoms: &[usize]) -> bool {
    ids.len() == atoms.len() && ids.iter().zip(atoms).all(|(&i, &a)| known.get(i) == Some(&a))
}

/// TFQ-0691, `ExecutableReasoning.lean`, `checkStep` (`checkStep_sound`,
/// `checkStep_justified`).
pub fn check_step(t: &FiniteTheory, known: &[usize], s: &IndexStep) -> bool {
    match s.rule {
        None => t.facts.contains(&s.conclusion) && s.premises.is_empty(),
        Some(i) => match t.rules.get(i) {
            None => false,
            Some(r) => s.conclusion == r.conclusion && references(known, &s.premises, &r.premises),
        },
    }
}

/// TFQ-0691, `ExecutableReasoning.lean`, `replay` (`replay_sound`,
/// `replay_refines_trace`): extend the known list step by step, refusing at
/// the first step that does not check.
pub fn replay_steps(t: &FiniteTheory, known: &[usize], steps: &[IndexStep]) -> Option<Vec<usize>> {
    let mut known = known.to_vec();
    for s in steps {
        if !check_step(t, &known, s) {
            return None;
        }
        known.push(s.conclusion);
    }
    Some(known)
}

/// TFQ-0691, `ExecutableReasoning.lean`, `checkProof` (`checkProof_binding`,
/// `checkProof_sound`).
pub fn check_proof(t: &FiniteTheory, goal: usize, p: &ProofCertificate) -> bool {
    t.valid()
        && goal < t.atoms.len()
        && p.theory == *t
        && p.goal == goal
        && match replay_steps(t, &[], &p.steps) {
            None => false,
            Some(known) => known.last() == Some(&goal),
        }
}

/// TFQ-0691, `ExecutableReasoning.lean`, `ModelValid`.
pub fn model_valid(t: &FiniteTheory, goal: usize, values: &[bool]) -> bool {
    let is_true = |a: usize| values.get(a) == Some(&true);
    values.len() == t.atoms.len()
        && values.get(goal) == Some(&false)
        && t.facts.iter().all(|&a| is_true(a))
        && t.rules.iter().all(|r| !r.premises.iter().all(|&a| is_true(a)) || is_true(r.conclusion))
}

/// TFQ-0691, `ExecutableReasoning.lean`, `checkCountermodel`
/// (`checkCountermodel_binding`, `checkCountermodel_models`,
/// `checkCountermodel_sound`).
pub fn check_countermodel(t: &FiniteTheory, goal: usize, m: &ModelCertificate) -> bool {
    t.valid()
        && goal < t.atoms.len()
        && m.theory == *t
        && m.goal == goal
        && model_valid(t, goal, &m.values)
}

/// TFQ-0691, `ExecutableReasoning.lean`, `graphTheory`: one fact for the
/// start vertex and one single-premise rule per edge.
pub fn graph_theory(atoms: Vec<String>, edges: &[(usize, usize)], start: usize) -> FiniteTheory {
    FiniteTheory {
        atoms,
        facts: vec![start],
        rules: edges.iter().map(|&(u, v)| HornRule { premises: vec![u], conclusion: v }).collect(),
    }
}

/// TFQ-0691, `ExecutableReasoning.lean`, `Reachable`
/// (`graph_derivable_iff_reachable`): vertices reachable from `start` along
/// the directed edges, by graph search on `0..n`.
pub fn reachable(edges: &[(usize, usize)], start: usize, n: usize) -> Vec<bool> {
    let mut seen = vec![false; n];
    if start >= n {
        return seen;
    }
    seen[start] = true;
    let mut stack = vec![start];
    while let Some(u) = stack.pop() {
        for &(a, b) in edges {
            if a == u && b < n && !seen[b] {
                seen[b] = true;
                stack.push(b);
            }
        }
    }
    seen
}

// ---------------------------------------------------------------------------
// TFQ-0700: tolerance adapter
// ---------------------------------------------------------------------------

/// TFQ-0700, `WitnessedDifference/ToleranceAdapter.lean`, `absRat` on
/// integers (`absRat_nonneg`, `absRat_eq_zero_iff`, `absRat_add_le`,
/// `absRat_neg_sub`).
pub fn abs_rat(q: i64) -> i64 {
    if 0 <= q {
        q
    } else {
        -q
    }
}

/// TFQ-0700, `ToleranceAdapter.lean`, `Dist2`: two integer weights.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Dist2 {
    /// Weight at outcome 0.
    pub p0: i64,
    /// Weight at outcome 1.
    pub p1: i64,
}

/// TFQ-0700, `ToleranceAdapter.lean`, `Dist4`: four integer weights.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Dist4 {
    /// Weight at `(0, 0)`.
    pub p00: i64,
    /// Weight at `(0, 1)`.
    pub p01: i64,
    /// Weight at `(1, 0)`.
    pub p10: i64,
    /// Weight at `(1, 1)`.
    pub p11: i64,
}

/// TFQ-0700, `ToleranceAdapter.lean`, `l1`.
pub fn l1_dist2(p: Dist2, q: Dist2) -> i64 {
    abs_rat(p.p0 - q.p0) + abs_rat(p.p1 - q.p1)
}

/// TFQ-0700, `ToleranceAdapter.lean`, `pairDefect` for a two-context family
/// `w = [w false, w true]` (`pairDefect_nonneg`, `pairDefect_eq_zero_iff`).
pub fn pair_defect(w: &[Dist2; 2], i: usize, j: usize) -> i64 {
    l1_dist2(w[i], w[j])
}

/// TFQ-0700, `ToleranceAdapter.lean`, `IsTolerant` (`isTolerant_zero_iff`,
/// `IsTolerant_mono`). Reflexive and symmetric in the pair; not transitive
/// across families, which the tests exhibit.
pub fn is_tolerant(w: &[Dist2; 2], eps: i64) -> bool {
    (0..2).all(|i| (0..2).all(|j| pair_defect(w, i, j) <= eps))
}

/// TFQ-0700, `ToleranceAdapter.lean`, `marginal` / `fibreMass`
/// (`marginal_sub`, `sum_fibreMass`).
pub fn marginal(p: Dist4) -> Dist2 {
    Dist2 { p0: p.p00 + p.p01, p1: p.p10 + p.p11 }
}

/// TFQ-0700, `ToleranceAdapter.lean`, `l1_4` (`l1_marginal_le`).
pub fn l1_dist4(p: Dist4, q: Dist4) -> i64 {
    abs_rat(p.p00 - q.p00)
        + abs_rat(p.p01 - q.p01)
        + abs_rat(p.p10 - q.p10)
        + abs_rat(p.p11 - q.p11)
}

/// TFQ-0700, `ToleranceAdapter.lean`, `repairDist4` (`repairWeight_nonneg`,
/// `fibreMass_repair`, `l1_repair`, `marginal_transport`).
pub fn repair_dist4(p: Dist4, nu: Dist2) -> Dist4 {
    Dist4 {
        p00: p.p00 + (nu.p0 - (p.p00 + p.p01)),
        p01: p.p01,
        p10: p.p10 + (nu.p1 - (p.p10 + p.p11)),
        p11: p.p11,
    }
}

/// TFQ-0700, `ToleranceAdapter.lean`, `avgMarginal` (cleared denominator,
/// times 2; `sum_avgMarginal`).
pub fn avg_marginal(w: &[Dist2; 2]) -> Dist2 {
    Dist2 { p0: w[0].p0 + w[1].p0, p1: w[0].p1 + w[1].p1 }
}

/// TFQ-0700, `ToleranceAdapter.lean`, `scaleDist2` (`exists_repair`,
/// `two_context_tolerance_iff`).
pub fn scale_dist2(d: Dist2) -> Dist2 {
    Dist2 { p0: 2 * d.p0, p1: 2 * d.p1 }
}

/// TFQ-0700, `ToleranceAdapter.lean`, `adaptTol`: the family when its pair
/// defect is within `eps` (`Sum.inr`), otherwise the defect (`Sum.inl`)
/// (`adaptTol_eq_inr_iff`, `adaptTol_succeeds_iff`, `adaptTol_mono`,
/// `adaptTol_zero_iff_adapt`, `tolerant_adapter_signature`).
pub fn adapt_tol(w: &[Dist2; 2], eps: i64) -> Result<[Dist2; 2], i64> {
    let defect = pair_defect(w, 0, 1);
    if defect <= eps {
        Ok(*w)
    } else {
        Err(defect)
    }
}

// ---------------------------------------------------------------------------
// DER-90: apartness schema prices
// ---------------------------------------------------------------------------
//
// The three Lean theorems `cotrans_schema_iff_wlem`,
// `stability_schema_iff_dne` and `located_schema_implies_wlem` quantify over
// every observer on every type and over `Prop`. They are not computations and
// are NOT mirrored. What is decided here:
//   * the decidable fixtures (`boolObs_cotrans`, `boolObs_located`,
//     `oriented_not_cotrans`, `obsApart_cotrans_of_decidable`,
//     `located_of_decidable`) on bit tables;
//   * the two pricing views of the Lean proofs (`wlemView`, `pairView`)
//     evaluated in small finite Heyting algebras, where the weak law and
//     double-negation elimination can fail. This is an algebra-valued finite
//     instance of the pricing argument, not the schema over `Prop`.

/// A finite Heyting algebra: the up-closed subsets of a finite partial order
/// on at most 8 points, as bit masks. Used only for the DER-90 pricing
/// instances (`ApartnessSchemaPrices.lean`, `wlemView`, `pairView`); it is a
/// finite truth-value model, not `Prop`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UpsetAlgebra {
    order: Rel,
    elements: Vec<u32>,
}

impl UpsetAlgebra {
    /// The algebra of up-sets of `order` (`order.holds(x, y)` reads `x <= y`).
    /// `None` unless `order` is reflexive, transitive and antisymmetric.
    pub fn new(order: Rel) -> Option<UpsetAlgebra> {
        let n = order.points();
        let antisymmetric =
            (0..n).all(|x| (0..n).all(|y| x == y || !(order.holds(x, y) && order.holds(y, x))));
        if !order.is_preorder() || !antisymmetric {
            return None;
        }
        let elements = (0u32..(1u32 << n))
            .filter(|&s| {
                (0..n).all(|x| {
                    (0..n).all(|y| !((s >> x) & 1 == 1 && order.holds(x, y)) || (s >> y) & 1 == 1)
                })
            })
            .collect();
        Some(UpsetAlgebra { order, elements })
    }

    /// The two-element Boolean algebra (one point).
    pub fn boolean() -> UpsetAlgebra {
        UpsetAlgebra::new(Rel::identity(1)).expect("one point is a partial order")
    }

    /// The three-element chain (two points `0 < 1`): the weak law holds,
    /// double-negation elimination fails.
    pub fn chain3() -> UpsetAlgebra {
        UpsetAlgebra::new(Rel::from_fn(2, |x, y| x <= y)).expect("chain is a partial order")
    }

    /// The five-element algebra of the fork `0 < 1`, `0 < 2`: the weak law
    /// fails.
    pub fn fork5() -> UpsetAlgebra {
        UpsetAlgebra::new(Rel::from_fn(3, |x, y| x == y || x == 0))
            .expect("fork is a partial order")
    }

    /// All elements.
    pub fn elements(&self) -> &[u32] {
        &self.elements
    }

    /// Top element.
    pub fn top(&self) -> u32 {
        (1u32 << self.order.points()) - 1
    }

    /// Meet.
    pub fn meet(&self, a: u32, b: u32) -> u32 {
        a & b
    }

    /// Join.
    pub fn join(&self, a: u32, b: u32) -> u32 {
        a | b
    }

    /// Heyting implication: the points all of whose successors in `a` are in
    /// `b`.
    pub fn imp(&self, a: u32, b: u32) -> u32 {
        let n = self.order.points();
        let mut out = 0u32;
        for x in 0..n {
            if (0..n).all(|y| !(self.order.holds(x, y) && (a >> y) & 1 == 1) || (b >> y) & 1 == 1) {
                out |= 1 << x;
            }
        }
        out
    }

    /// Negation `a -> bottom`.
    pub fn neg(&self, a: u32) -> u32 {
        self.imp(a, 0)
    }

    /// Bi-implication.
    pub fn iff(&self, a: u32, b: u32) -> u32 {
        self.imp(a, b) & self.imp(b, a)
    }

    /// DER-90, `ApartnessSchemaPrices.lean`, `WLEM` read in this algebra:
    /// `neg p \/ neg neg p` is top for every element.
    pub fn wlem_valid(&self) -> bool {
        self.elements.iter().all(|&p| self.join(self.neg(p), self.neg(self.neg(p))) == self.top())
    }

    /// DER-90, `ApartnessSchemaPrices.lean`, `DNE` read in this algebra:
    /// `neg neg p -> p` is top for every element.
    pub fn dne_valid(&self) -> bool {
        self.elements.iter().all(|&p| self.imp(self.neg(self.neg(p)), p) == self.top())
    }

    /// DER-90, `ApartnessSchemaPrices.lean`, `obsApart (viewObs v)`: the
    /// apartness value `neg (v x <-> v y)` of a view with values in this
    /// algebra.
    pub fn view_apart(&self, v: &[u32], x: usize, y: usize) -> u32 {
        self.neg(self.iff(v[x], v[y]))
    }

    /// DER-90, `ApartnessSchemaPrices.lean`, `Cotrans (obsApart (viewObs v))`
    /// as a value: the meet over all `x, y, z` of
    /// `apart x y -> (apart x z \/ apart z y)`.
    pub fn view_cotrans_value(&self, v: &[u32]) -> u32 {
        let mut value = self.top();
        for x in 0..v.len() {
            for y in 0..v.len() {
                for z in 0..v.len() {
                    let rhs = self.join(self.view_apart(v, x, z), self.view_apart(v, z, y));
                    value &= self.imp(self.view_apart(v, x, y), rhs);
                }
            }
        }
        value
    }

    /// DER-90, `ApartnessSchemaPrices.lean`, `Stable (viewObs v)` as a value:
    /// the meet over all `x, y` of `neg (apart x y) -> (v x <-> v y)`.
    pub fn view_stable_value(&self, v: &[u32]) -> u32 {
        let mut value = self.top();
        for x in 0..v.len() {
            for y in 0..v.len() {
                value &= self.imp(self.neg(self.view_apart(v, x, y)), self.iff(v[x], v[y]));
            }
        }
        value
    }

    /// DER-90, `ApartnessSchemaPrices.lean`, `wlemView`: `t0 -> p`,
    /// `t1 -> neg p`, `t2 -> top`.
    pub fn wlem_view(&self, p: u32) -> [u32; 3] {
        [p, self.neg(p), self.top()]
    }

    /// DER-90, `ApartnessSchemaPrices.lean`, `pairView`: `false -> top`,
    /// `true -> p`.
    pub fn pair_view(&self, p: u32) -> [u32; 2] {
        [self.top(), p]
    }
}

/// DER-90, `ApartnessSchemaPrices.lean`, `boolObs`: the apartness of the
/// identity kernel observer on `Bool` (`boolObs_cotrans`, `boolObs_located`;
/// a bit table is its own locating Boolean function, which is the content of
/// `located_of_decidable` on a decided relation).
pub fn bool_obs_apart() -> Rel {
    s2()
}

/// DER-90, `ApartnessSchemaPrices.lean`, `oriented_not_cotrans`: the single
/// oriented edge `t0 -> t1` on three points.
pub fn oriented_edge_three() -> Rel {
    Rel::from_fn(3, |x, y| x == 0 && y == 1)
}

// ---------------------------------------------------------------------------
// DER-103: nine readings and the implication matrix
// ---------------------------------------------------------------------------

/// DER-103, `WitnessedDifference/NineReadings.lean`, `Setting`, on a finite
/// carrier `0..n` with decided relations and a listed operation family.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FinSetting {
    /// Carrier size.
    pub n: usize,
    /// Asserted difference relation.
    pub r: Rel,
    /// First endpoint.
    pub a: usize,
    /// Second endpoint.
    pub b: usize,
    /// Retention store.
    pub ret: Rel,
    /// Protected-demand store.
    pub prot: Rel,
    /// Admitted operation family, as value tables.
    pub ops: Vec<Vec<usize>>,
}

/// DER-103, `NineReadings.lean`, `Reading`: the nine readings.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash, PartialOrd, Ord)]
pub enum Reading {
    /// Bare witnessed pair.
    W,
    /// Pointed witnessed irreflexive relation.
    A,
    /// `A` plus symmetry.
    Bs,
    /// `A` plus cotransitivity.
    Bc,
    /// `A` plus locatedness.
    Bl,
    /// Witnessed non-identification.
    C,
    /// Non-factorization through the point.
    D,
    /// Irreducibility under the admitted family.
    E,
    /// Protected retained primitive difference.
    F,
}

impl Reading {
    /// All nine, in the order of the Lean table.
    pub const ALL: [Reading; 9] = [
        Reading::W,
        Reading::A,
        Reading::Bs,
        Reading::Bc,
        Reading::Bl,
        Reading::C,
        Reading::D,
        Reading::E,
        Reading::F,
    ];

    fn index(self) -> usize {
        Reading::ALL.iter().position(|&r| r == self).expect("reading is listed")
    }
}

/// DER-103, `NineReadings.lean`, `Clos`: the closure of an operation family
/// on `0..n` under identity and composition.
pub fn op_closure(n: usize, ops: &[Vec<usize>]) -> BTreeSet<Vec<usize>> {
    let mut closed: BTreeSet<Vec<usize>> = BTreeSet::new();
    closed.insert((0..n).collect());
    for f in ops {
        closed.insert(f.clone());
    }
    loop {
        let current: Vec<Vec<usize>> = closed.iter().cloned().collect();
        let before = closed.len();
        for f in &current {
            for g in &current {
                closed.insert((0..n).map(|x| f[g[x]]).collect());
            }
        }
        if closed.len() == before {
            return closed;
        }
    }
}

impl FinSetting {
    /// DER-103, `NineReadings.lean`, `holds`: truth of a reading on this
    /// setting. `Bl` is `A` plus locatedness; a bit table is located by
    /// itself (`bl_iff_a_of_decidable`), so on this carrier `Bl` and `A`
    /// coincide by construction. That is why no setting of this type can be
    /// a countermodel for a cell into `Bl` from a reading containing `A`.
    pub fn holds(&self, reading: Reading) -> bool {
        let w = self.r.holds(self.a, self.b);
        let a = w && self.r.is_irreflexive();
        match reading {
            Reading::W => w,
            Reading::A => a,
            Reading::Bs => a && self.r.is_symmetric(),
            Reading::Bc => a && self.r.is_cotransitive(),
            Reading::Bl => a,
            Reading::C => w && self.prot.holds(self.a, self.b),
            Reading::D => self.a != self.b,
            Reading::E => op_closure(self.n, &self.ops).iter().all(|f| f[self.a] != f[self.b]),
            Reading::F => {
                a && self.ret.holds(self.a, self.b) && self.prot.holds(self.a, self.b)
            }
        }
    }
}

/// DER-103, `NineReadings.lean`, `Cell`: status of a cell of the matrix.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Cell {
    /// Diagonal.
    Same,
    /// General implication (Lean `imp_<p>_<q>`, over every `Setting`).
    Imp,
    /// Concrete countermodel (Lean `nimp_<p>_<q>`).
    Counter,
    /// OPEN: neither an implication nor a countermodel is claimed. No
    /// decided setting is a countermodel (Lean `no_dec_cm_<p>_bl`).
    Open,
}

const READING_TABLE: [[Cell; 9]; 9] = {
    use Cell::Counter as C;
    use Cell::Imp as I;
    use Cell::Open as O;
    use Cell::Same as S;
    [
        [S, C, C, C, C, C, C, C, C],
        [I, S, C, C, O, C, I, C, C],
        [I, I, S, C, O, C, I, C, C],
        [I, I, C, S, O, C, I, C, C],
        [I, I, C, C, S, C, I, C, C],
        [I, C, C, C, C, S, C, C, C],
        [C, C, C, C, C, C, S, C, C],
        [C, C, C, C, C, C, I, S, C],
        [I, I, C, C, O, I, I, C, S],
    ]
};

/// DER-103, `NineReadings.lean`, `kind`: the declared status of cell
/// `(p, q)`. The four OPEN cells are `A`, `Bs`, `Bc`, `F` into `Bl`.
pub fn reading_kind(p: Reading, q: Reading) -> Cell {
    READING_TABLE[p.index()][q.index()]
}

/// DER-103, `NineReadings.lean`, `kind_tally`: the counts of
/// `[Same, Imp, Counter, Open]` cells of a supplied table.
pub fn kind_tally(kind: impl Fn(Reading, Reading) -> Cell) -> [usize; 4] {
    let mut tally = [0usize; 4];
    for p in Reading::ALL {
        for q in Reading::ALL {
            let slot = match kind(p, q) {
                Cell::Same => 0,
                Cell::Imp => 1,
                Cell::Counter => 2,
                Cell::Open => 3,
            };
            tally[slot] += 1;
        }
    }
    tally
}

fn setting(
    n: usize,
    r: Rel,
    a: usize,
    b: usize,
    stores_full: bool,
    ops: Vec<Vec<usize>>,
) -> FinSetting {
    let store = if stores_full { Rel::full(n) } else { Rel::empty(n) };
    FinSetting { n, r, a, b, ret: store, prot: store, ops }
}

/// DER-103, `NineReadings.lean`, the thirteen concrete settings, by their
/// Lean names (`unitBare`, `unitFull`, `d2Bare`, `d2Merged`, `d2Protected`,
/// `d2ProtectedMerged`, `s2Bare`, `s2Merged`, `tri`, `triProtected`,
/// `triSym`, `boolEmpty`, `boolEmptyMerged`).
pub fn nine_reading_fixtures() -> Vec<(&'static str, FinSetting)> {
    let merger = vec![vec![0usize, 0]];
    let tri_r = oriented_edge_three();
    let tri_sym = edge01_on_three();
    vec![
        ("unitBare", setting(1, Rel::full(1), 0, 0, false, Vec::new())),
        ("unitFull", setting(1, Rel::full(1), 0, 0, true, Vec::new())),
        ("d2Bare", setting(2, d2(), 0, 1, false, Vec::new())),
        ("d2Merged", setting(2, d2(), 0, 1, false, merger.clone())),
        ("d2Protected", setting(2, d2(), 0, 1, true, Vec::new())),
        ("d2ProtectedMerged", setting(2, d2(), 0, 1, true, merger.clone())),
        ("s2Bare", setting(2, s2(), 0, 1, false, Vec::new())),
        ("s2Merged", setting(2, s2(), 0, 1, false, merger.clone())),
        ("tri", setting(3, tri_r, 0, 1, false, Vec::new())),
        ("triProtected", setting(3, tri_r, 0, 1, true, Vec::new())),
        ("triSym", setting(3, tri_sym, 0, 1, false, Vec::new())),
        ("boolEmpty", setting(2, Rel::empty(2), 0, 1, false, Vec::new())),
        ("boolEmptyMerged", setting(2, Rel::empty(2), 0, 1, false, merger)),
    ]
}

/// DER-103, `NineReadings.lean`, `nimp_<p>_<q>`: the first of the thirteen
/// fixtures on which `p` holds and `q` fails, if any.
pub fn fixture_countermodel(p: Reading, q: Reading) -> Option<&'static str> {
    nine_reading_fixtures()
        .into_iter()
        .find(|(_, s)| s.holds(p) && !s.holds(q))
        .map(|(name, _)| name)
}

/// DER-103 bounded census: `matrix[p][q]` is true when some setting on a
/// carrier of `1..=max_n` points (`max_n <= 3`) has `p` and not `q`. The
/// settings enumerated are every relation, every endpoint pair, retention and
/// protection each empty or full, and the operation family empty or one
/// single map. Finite evidence only: a `false` entry is "no countermodel in
/// this class", which the Lean matrix records either as an implication
/// (`imp_*`, proved for every `Setting`) or as OPEN.
pub fn census_countermodel_matrix(max_n: usize) -> [[bool; 9]; 9] {
    assert!(max_n <= 3);
    let mut matrix = [[false; 9]; 9];
    for n in 1..=max_n {
        let mut families: Vec<Vec<Vec<usize>>> = vec![Vec::new()];
        families.extend(maps(n, n).into_iter().map(|f| vec![f]));
        let closures: Vec<BTreeSet<Vec<usize>>> =
            families.iter().map(|ops| op_closure(n, ops)).collect();
        for r in Rel::all(n) {
            let irrefl = r.is_irreflexive();
            let symm = r.is_symmetric();
            let cotrans = r.is_cotransitive();
            for a in 0..n {
                for b in 0..n {
                    let w = r.holds(a, b);
                    let ra = w && irrefl;
                    for stores in 0..4u8 {
                        let (ret, prot) = (stores & 1 == 1, stores & 2 == 2);
                        for closure in &closures {
                            let e = closure.iter().all(|f| f[a] != f[b]);
                            let truth = [
                                w,
                                ra,
                                ra && symm,
                                ra && cotrans,
                                ra,
                                w && prot,
                                a != b,
                                e,
                                ra && ret && prot,
                            ];
                            for p in 0..9 {
                                for q in 0..9 {
                                    if truth[p] && !truth[q] {
                                        matrix[p][q] = true;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    matrix
}

// ---------------------------------------------------------------------------
// Shared regime carrier (DER-104, DER-124, DER-138, DER-140)
// ---------------------------------------------------------------------------

/// An instance: a form index with its argument tuple (Lean `Inst4`,
/// `Nat x List Nat`).
pub type Inst = (usize, Vec<usize>);

/// `MinimalSeparation.Regime4` and `WdpBatch9.RungRegime` in one carrier:
/// a data count, form arities, admitted instances, held rules and imposed
/// requirements. `Regime4` is the case `rules = []`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Regime {
    /// Number of admitted data (`0..data`).
    pub data: usize,
    /// Arity of each admitted form.
    pub forms: Vec<usize>,
    /// Admitted instances.
    pub insts: Vec<Inst>,
    /// Forms covered by a rule (every instance of the form is derivable).
    pub rules: Vec<usize>,
    /// Imposed separation requirements.
    pub reqs: Vec<(usize, usize)>,
}

/// `MinimalSeparation.Ctx4` / `WdpBatch9.RungCtx`: a form with slots, each a
/// hole or a datum.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ctx {
    /// Form index.
    pub form: usize,
    /// Slots.
    pub slots: Vec<Option<usize>>,
}

impl Ctx {
    /// `plug4` / `plugCtx`: fill every hole with `d`.
    pub fn plug(&self, d: usize) -> Inst {
        (self.form, plug_hole(d, &self.slots))
    }
}

/// `MinimalSeparation.Item4`: the admitted items of a delta.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RegimeItem {
    /// A fresh datum.
    NewDatum,
    /// A fresh form of the given arity.
    NewForm(usize),
    /// An instance of a form.
    NewInst(usize, Vec<usize>),
}

/// `WdpBatch9.RungEvent`: the six sealed event kinds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RungEvent {
    /// A supply token (no effect on the regime).
    Supply(usize),
    /// Admit a datum.
    AdmitDatum,
    /// Admit a form of the given arity.
    AdmitForm(usize),
    /// Admit an instance.
    AdmitInst(usize, Vec<usize>),
    /// Admit a rule covering a form.
    AdmitRuleAll(usize),
    /// Impose a requirement `i < j`.
    Impose(usize, usize),
}

impl Regime {
    /// A `Regime4` value (no rules).
    pub fn regime4(data: usize, forms: &[usize], insts: &[Inst], reqs: &[(usize, usize)]) -> Regime {
        Regime {
            data,
            forms: forms.to_vec(),
            insts: insts.to_vec(),
            rules: Vec::new(),
            reqs: reqs.to_vec(),
        }
    }

    /// The same regime with the given rule list (`derivableWithRules` of
    /// `MinimalSeparation` is `derivable` of this regime).
    pub fn with_rules(&self, rules: &[usize]) -> Regime {
        Regime { rules: rules.to_vec(), ..self.clone() }
    }

    /// `derivableRung` (and `derivable4` when there are no rules): the
    /// instance is admitted or its form is covered by a rule.
    pub fn derivable(&self, i: &Inst) -> bool {
        self.insts.contains(i) || self.rules.contains(&i.0)
    }

    /// `wfCtx4` / `RungIso.wfCtx`: admitted form, slot count equal to the
    /// arity, at least one hole, filled slots admitted data.
    pub fn wf_ctx(&self, c: &Ctx) -> bool {
        c.form < self.forms.len()
            && c.slots.len() == self.forms[c.form]
            && c.slots.contains(&None)
            && c.slots.iter().all(|s| s.map_or(true, |x| x < self.data))
    }

    /// Every well-formed context, by enumeration (finite: slot lists of the
    /// form's arity over holes and admitted data).
    pub fn wf_ctxs(&self) -> Vec<Ctx> {
        let mut out = Vec::new();
        for (form, &arity) in self.forms.iter().enumerate() {
            for slots in hole_contexts(arity, self.data) {
                let c = Ctx { form, slots };
                if self.wf_ctx(&c) {
                    out.push(c);
                }
            }
        }
        out
    }

    /// A well-formed context reading `d` and `d2` differently, if any.
    pub fn separating_ctx(&self, d: usize, d2: usize) -> Option<Ctx> {
        self.wf_ctxs()
            .into_iter()
            .find(|c| self.derivable(&c.plug(d)) != self.derivable(&c.plug(d2)))
    }

    /// `separable4` / `RungIso.separable`. The data are bare naturals: they
    /// need not be admitted (`separable4_unadmitted_audit`).
    pub fn separable(&self, d: usize, d2: usize) -> bool {
        self.separating_ctx(d, d2).is_some()
    }

    /// `collapsed4` / `RungIso.collapsed`: every well-formed context reads
    /// the two data alike.
    pub fn collapsed(&self, d: usize, d2: usize) -> bool {
        self.wf_ctxs().iter().all(|c| self.derivable(&c.plug(d)) == self.derivable(&c.plug(d2)))
    }

    /// DER-124, `Regime4Uncollapse.lean`, `Wf4`: instances name declared
    /// forms and admitted data (arities are not demanded).
    pub fn wf4(&self) -> bool {
        self.insts.iter().all(|p| p.0 < self.forms.len())
            && self.insts.iter().all(|p| p.1.iter().all(|&x| x < self.data))
    }

    /// `RungIso.wf`: instances well-typed, rules on declared forms,
    /// requirements ordered and in range, arities at least one.
    pub fn wf_rung(&self) -> bool {
        self.insts.iter().all(|p| {
            p.0 < self.forms.len()
                && p.1.len() == self.forms[p.0]
                && p.1.iter().all(|&a| a < self.data)
        }) && self.rules.iter().all(|&f| f < self.forms.len())
            && self.reqs.iter().all(|q| q.0 < q.1 && q.1 < self.data)
            && self.forms.iter().all(|&a| 1 <= a)
    }

    fn admit_inst(&self, f: usize, args: &[usize]) -> Option<Regime> {
        let ok = f < self.forms.len()
            && args.len() == self.forms[f]
            && args.iter().all(|&x| x < self.data);
        ok.then(|| {
            let mut r = self.clone();
            let inst = (f, args.to_vec());
            if !r.insts.contains(&inst) {
                r.insts.push(inst);
            }
            r
        })
    }

    /// `applyItem4`: admit one item, or refuse.
    pub fn apply_item(&self, it: &RegimeItem) -> Option<Regime> {
        match it {
            RegimeItem::NewDatum => Some(Regime { data: self.data + 1, ..self.clone() }),
            RegimeItem::NewForm(a) => (1 <= *a).then(|| {
                let mut r = self.clone();
                r.forms.push(*a);
                r
            }),
            RegimeItem::NewInst(f, args) => self.admit_inst(*f, args),
        }
    }

    /// `applyDelta4`: admit a list of items, refusing at the first refusal.
    pub fn apply_delta(&self, delta: &[RegimeItem]) -> Option<Regime> {
        delta.iter().try_fold(self.clone(), |r, it| r.apply_item(it))
    }

    /// `WdpBatch9.stepRung`: one sealed event.
    pub fn step(&self, e: &RungEvent) -> Option<Regime> {
        match e {
            RungEvent::Supply(_) => Some(self.clone()),
            RungEvent::AdmitDatum => Some(Regime { data: self.data + 1, ..self.clone() }),
            RungEvent::AdmitForm(a) => (1 <= *a).then(|| {
                let mut r = self.clone();
                r.forms.push(*a);
                r
            }),
            RungEvent::AdmitInst(f, args) => self.admit_inst(*f, args),
            RungEvent::AdmitRuleAll(f) => (*f < self.forms.len()).then(|| {
                let mut r = self.clone();
                if !r.rules.contains(f) {
                    r.rules.push(*f);
                }
                r
            }),
            RungEvent::Impose(i, j) => (i < j && *j < self.data).then(|| {
                let mut r = self.clone();
                if !r.reqs.contains(&(*i, *j)) {
                    r.reqs.push((*i, *j));
                }
                r
            }),
        }
    }

    /// `WdpBatch9.replayRung`: replay a history, refusing at the first
    /// refused event.
    pub fn replay(&self, history: &[RungEvent]) -> Option<Regime> {
        history.iter().try_fold(self.clone(), |r, e| r.step(e))
    }

    /// `MinimalSeparation.validResponse4`: the delta is admitted, separates
    /// the target pair and every requirement of the starting regime.
    pub fn valid_response(&self, i: usize, j: usize, delta: &[RegimeItem]) -> bool {
        match self.apply_delta(delta) {
            None => false,
            Some(s) => s.separable(i, j) && self.reqs.iter().all(|q| s.separable(q.0, q.1)),
        }
    }

    /// `Regime4Renaming.mapData4`: rename the data in instances and
    /// requirements.
    pub fn map_data(&self, f: impl Fn(usize) -> usize) -> Regime {
        Regime {
            insts: self
                .insts
                .iter()
                .map(|(form, args)| (*form, args.iter().map(|&x| f(x)).collect()))
                .collect(),
            reqs: self.reqs.iter().map(|&(a, b)| (f(a), f(b))).collect(),
            ..self.clone()
        }
    }

    /// DER-140, `BinaryVisibility.lean`, `Binary`: every form has arity two.
    pub fn is_binary(&self) -> bool {
        self.forms.iter().all(|&a| a == 2)
    }

    /// DER-140, `BinaryVisibility.lean`, `Visible`: some form's
    /// self-instance, row at an admitted datum, or column at an admitted
    /// datum reads `u` and `v` differently.
    pub fn visible(&self, u: usize, v: usize) -> bool {
        (0..self.forms.len()).any(|f| {
            let d = |x: usize, y: usize| self.derivable(&(f, vec![x, y]));
            d(u, u) != d(v, v) || (0..self.data).any(|w| d(u, w) != d(v, w) || d(w, u) != d(w, v))
        })
    }

    /// DER-140, `BinaryVisibility.lean`, `visible_iff_rows_columns`, right
    /// side: a row or column difference at an admitted datum.
    pub fn visible_by_rows_columns(&self, u: usize, v: usize) -> bool {
        (0..self.forms.len()).any(|f| {
            let d = |x: usize, y: usize| self.derivable(&(f, vec![x, y]));
            (0..self.data).any(|w| d(u, w) != d(v, w) || d(w, u) != d(w, v))
        })
    }
}

/// DER-140, `BinaryVisibility.lean`, `pairRegime`: two points, one binary
/// form, the given instances.
pub fn pair_regime(insts: &[Inst]) -> Regime {
    Regime { data: 2, forms: vec![2], insts: insts.to_vec(), rules: Vec::new(), reqs: Vec::new() }
}

/// DER-124, `Regime4Uncollapse.lean`, `collapsedIn4`: collapsed in every
/// member of a family, comparing the same raw indices.
pub fn collapsed_in(family: &[Regime], d: usize, d2: usize) -> bool {
    family.iter().all(|r| r.collapsed(d, d2))
}

/// DER-124, `Regime4Uncollapse.lean`, `collapsedInR4`: collapse in a family
/// whose members carry a map from the family's indices to their own
/// presentation.
pub fn collapsed_in_relative(family: &[(Regime, fn(usize) -> usize)], d: usize, d2: usize) -> bool {
    family.iter().all(|(r, rho)| r.collapsed(rho(d), rho(d2)))
}

/// `MinimalSeparation.swap01_4`: exchange the data 0 and 1.
pub fn swap01(d: usize) -> usize {
    match d {
        0 => 1,
        1 => 0,
        other => other,
    }
}

// ---------------------------------------------------------------------------
// DER-104: rule coverage blindness
// ---------------------------------------------------------------------------

/// DER-104, `RuleCoverageBlindness.lean`, `coveredRegime`: two data, one
/// unary form, one instance carrying datum 0.
pub fn covered_regime() -> Regime {
    Regime::regime4(2, &[1], &[(0, vec![0])], &[])
}

/// DER-104, `RuleCoverageBlindness.lean`, `holeCtx`.
pub fn hole_ctx() -> Ctx {
    Ctx { form: 0, slots: vec![None] }
}

/// DER-104, `RuleCoverageBlindness.lean`: separation of `d`, `d2` under
/// `derivableWithRules r rules` at some well-formed context
/// (`full_coverage_no_rule_separation`, `covered_not_rule_separated`,
/// `no_rules_separates`, `uncovered_rule_still_separates`).
pub fn rule_separated(r: &Regime, rules: &[usize], d: usize, d2: usize) -> bool {
    r.with_rules(rules).separable(d, d2)
}

/// DER-104, `RuleCoverageBlindness.lean`, Bool level, `sealedDerivable`.
pub fn sealed_derivable(coverage: bool, admission: bool) -> bool {
    coverage || admission
}

/// DER-104, `RuleCoverageBlindness.lean`, Bool level, `admissionOnly`.
pub fn admission_only(_coverage: bool, admission: bool) -> bool {
    admission
}

/// DER-104, `RuleCoverageBlindness.lean`, Bool level, `separatesAt`.
pub fn separates_at(b: impl Fn(bool, bool) -> bool, coverage: bool, bi: bool, bj: bool) -> bool {
    b(coverage, bi) != b(coverage, bj)
}

/// DER-104, `RuleCoverageBlindness.lean`, Bool level, `readsAt`.
pub fn reads_at(b: impl Fn(bool, bool) -> bool, coverage: bool) -> bool {
    b(coverage, false) != b(coverage, true)
}

/// DER-104, `RuleCoverageBlindness.lean`, Bool level, `behaviour`.
pub fn behaviour(b: impl Fn(bool, bool) -> bool) -> (bool, bool) {
    (b(false, false) != b(false, true), b(true, false) != b(true, true))
}

/// DER-104, `RuleCoverageBlindness.lean`, Bool level, `reading4`: the
/// reading with truth table `[t00, t01, t10, t11]` over
/// `(coverage, admission)`.
pub fn reading4(t: [bool; 4]) -> impl Fn(bool, bool) -> bool {
    move |coverage, admission| t[2 * usize::from(coverage) + usize::from(admission)]
}

/// DER-104, `RuleCoverageBlindness.lean`, Bool level, `tables`: the sixteen
/// truth tables (`tables_complete_bool`).
pub fn reading_tables() -> Vec<[bool; 4]> {
    (0u8..16).map(|m| [m & 8 != 0, m & 4 != 0, m & 2 != 0, m & 1 != 0]).collect()
}

// ---------------------------------------------------------------------------
// DER-112: Horn-clause soundness transfer
// ---------------------------------------------------------------------------

/// DER-112, `HornSoundnessTransfer.lean`, `Atom`: the four `r`-atoms over
/// `x`, `y` and the identity atom `x = y`.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash, PartialOrd, Ord)]
pub enum HornAtom {
    /// `r x x`.
    Xx,
    /// `r x y`.
    Xy,
    /// `r y x`.
    Yx,
    /// `r y y`.
    Yy,
    /// `x = y`.
    Ident,
}

impl HornAtom {
    /// All five atoms.
    pub const ALL: [HornAtom; 5] =
        [HornAtom::Xx, HornAtom::Xy, HornAtom::Yx, HornAtom::Yy, HornAtom::Ident];
}

/// DER-112, `HornSoundnessTransfer.lean`, `Head`.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum HornHead {
    /// An atom.
    Atom(HornAtom),
    /// Falsum.
    Falsum,
}

/// DER-112, `HornSoundnessTransfer.lean`, `Clause`.
#[derive(Clone, PartialEq, Eq, Debug, Hash)]
pub struct TwoVarClause {
    /// Body atoms, read as a conjunction.
    pub body: Vec<HornAtom>,
    /// Head.
    pub head: HornHead,
}

/// DER-112, `HornSoundnessTransfer.lean`, `Atom.eval`.
pub fn atom_eval(r: Rel, x: usize, y: usize, a: HornAtom) -> bool {
    match a {
        HornAtom::Xx => r.holds(x, x),
        HornAtom::Xy => r.holds(x, y),
        HornAtom::Yx => r.holds(y, x),
        HornAtom::Yy => r.holds(y, y),
        HornAtom::Ident => x == y,
    }
}

/// DER-112, `HornSoundnessTransfer.lean`, `Head.eval`.
pub fn head_eval(r: Rel, x: usize, y: usize, h: HornHead) -> bool {
    match h {
        HornHead::Atom(a) => atom_eval(r, x, y, a),
        HornHead::Falsum => false,
    }
}

/// DER-112, `HornSoundnessTransfer.lean`, `ClauseHolds`.
pub fn clause_holds(r: Rel, c: &TwoVarClause) -> bool {
    let n = r.points();
    (0..n).all(|x| {
        (0..n).all(|y| !c.body.iter().all(|&a| atom_eval(r, x, y, a)) || head_eval(r, x, y, c.head))
    })
}

/// DER-112, `HornSoundnessTransfer.lean`, `Holds`.
pub fn clause_set_holds(r: Rel, phi: &[TwoVarClause]) -> bool {
    phi.iter().all(|c| clause_holds(r, c))
}

/// DER-112, `HornSoundnessTransfer.lean`, `ClausePure`.
pub fn clause_pure(c: &TwoVarClause) -> bool {
    c.head != HornHead::Atom(HornAtom::Ident) && !c.body.contains(&HornAtom::Ident)
}

/// DER-112, `HornSoundnessTransfer.lean`, `Pure`.
pub fn clause_set_pure(phi: &[TwoVarClause]) -> bool {
    phi.iter().all(clause_pure)
}

/// DER-112, `HornSoundnessTransfer.lean`, `HasFalsumClause`.
pub fn has_falsum_clause(phi: &[TwoVarClause]) -> bool {
    phi.iter().any(|c| c.head == HornHead::Falsum)
}

/// DER-112, `HornSoundnessTransfer.lean`, `irreflClause`: `r x x -> falsum`.
pub fn irrefl_clause() -> TwoVarClause {
    TwoVarClause { body: vec![HornAtom::Xx], head: HornHead::Falsum }
}

/// DER-112, `HornSoundnessTransfer.lean`, `forcesSingleton`:
/// `r x x -> x = y`.
pub fn forces_singleton() -> TwoVarClause {
    TwoVarClause { body: vec![HornAtom::Xx], head: HornHead::Atom(HornAtom::Ident) }
}

/// DER-112, `HornSoundnessTransfer.lean`, `Transfers` /
/// `TransfersAbovePoint`, bounded: a model of `phi` on a carrier of
/// `min_n..=max_n` points (`max_n <= 3`) that relates a point to itself, if
/// one exists. `Transfers` and `EntailsIrrefl` quantify over every type; this
/// search decides only the carriers it enumerates. The Lean theorems place
/// the countermodels on one point (`Unit`) and two points (`Bool`), so the
/// bound is not the limiting factor for the statements mirrored, but a `None`
/// here is not by itself a proof of transfer.
pub fn transfer_countermodel(phi: &[TwoVarClause], min_n: usize, max_n: usize) -> Option<Rel> {
    assert!(max_n <= 3);
    (min_n..=max_n)
        .flat_map(Rel::all)
        .find(|r| clause_set_holds(*r, phi) && (0..r.points()).any(|a| r.holds(a, a)))
}

/// DER-112, `HornSoundnessTransfer.lean`, `Transfers`, on carriers of one to
/// three points.
pub fn transfers_bounded(phi: &[TwoVarClause]) -> bool {
    transfer_countermodel(phi, 1, 3).is_none()
}

/// DER-112, `HornSoundnessTransfer.lean`, `TransfersAbovePoint`, on carriers
/// of two and three points (the carriers with two distinct points).
pub fn transfers_above_point_bounded(phi: &[TwoVarClause]) -> bool {
    transfer_countermodel(phi, 2, 3).is_none()
}

/// DER-112, `HornSoundnessTransfer.lean`, `EntailsIrrefl`, on carriers of one
/// to three points: every model is irreflexive.
pub fn entails_irrefl_bounded(phi: &[TwoVarClause]) -> bool {
    (1..=3usize).flat_map(Rel::all).all(|r| !clause_set_holds(r, phi) || r.is_irreflexive())
}

/// All 192 clauses of the two-variable grammar with duplicate-free sorted
/// bodies (32 bodies, 6 heads).
pub fn all_two_var_clauses() -> Vec<TwoVarClause> {
    let mut out = Vec::new();
    for mask in 0u8..32 {
        let body: Vec<HornAtom> = HornAtom::ALL
            .iter()
            .enumerate()
            .filter(|(i, _)| (mask >> i) & 1 == 1)
            .map(|(_, &a)| a)
            .collect();
        for head in
            HornAtom::ALL.iter().map(|&a| HornHead::Atom(a)).chain(std::iter::once(HornHead::Falsum))
        {
            out.push(TwoVarClause { body: body.clone(), head });
        }
    }
    out
}

// ---------------------------------------------------------------------------
// DER-166: signed-graph balance and the two-occupant exchange census
// ---------------------------------------------------------------------------

/// DER-166, `WitnessedDifference/SignedGraphBalance.lean`, `Edge`: an edge
/// `(u, v, c)` with a Boolean label.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SignedEdge {
    /// One endpoint.
    pub u: usize,
    /// Other endpoint.
    pub v: usize,
    /// Label.
    pub c: bool,
}

/// DER-166, `SignedGraphBalance.lean`, `Step`: an edge index with a
/// direction (`true` is from `u` to `v`).
pub type WalkStep = (usize, bool);

/// DER-166, `SignedGraphBalance.lean`, `Gauge`: `alpha u xor alpha v = c` on
/// every edge.
pub fn is_gauge(edges: &[SignedEdge], alpha: &[bool]) -> bool {
    edges.iter().all(|e| e.u < alpha.len() && e.v < alpha.len() && (alpha[e.u] ^ alpha[e.v]) == e.c)
}

/// DER-166, `SignedGraphBalance.lean`, `walkB` and `parity`: the label xor of
/// a nonempty closed walk from `start`, checked step by step; `None` when the
/// steps do not chain, use an unknown edge, do not close, or are empty.
pub fn closed_walk_parity(edges: &[SignedEdge], start: usize, steps: &[WalkStep]) -> Option<bool> {
    if steps.is_empty() {
        return None;
    }
    let mut here = start;
    let mut parity = false;
    for &(k, fwd) in steps {
        let e = edges.get(k)?;
        let (src, dst) = if fwd { (e.u, e.v) } else { (e.v, e.u) };
        if src != here {
            return None;
        }
        here = dst;
        parity ^= e.c;
    }
    (here == start).then_some(parity)
}

/// Verdict of the balance search: a gauge, or a closed walk with odd label
/// xor (DER-166; the odd walk instantiates `odd_closed_walk_no_gauge`).
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum BalanceVerdict {
    /// A gauge, one value per vertex.
    Gauge(Vec<bool>),
    /// A closed walk with odd label xor.
    OddClosedWalk {
        /// Start vertex.
        start: usize,
        /// Steps.
        steps: Vec<WalkStep>,
    },
}

/// DER-166 certificate search on a signed graph with vertices `0..size`:
/// breadth-first propagation of a candidate gauge from one root per
/// component; a conflict yields an odd closed walk through the root. The
/// result is a certificate to be re-checked by `is_gauge` or
/// `closed_walk_parity`, not a verdict to be trusted.
pub fn balance_search(size: usize, edges: &[SignedEdge]) -> BalanceVerdict {
    let mut alpha: Vec<Option<bool>> = vec![None; size];
    let mut path: Vec<Vec<WalkStep>> = vec![Vec::new(); size];
    for root in 0..size {
        if alpha[root].is_some() {
            continue;
        }
        alpha[root] = Some(false);
        let mut queue = std::collections::VecDeque::from([root]);
        while let Some(a) = queue.pop_front() {
            let alpha_a = alpha[a].expect("queued vertices are labelled");
            for (k, e) in edges.iter().enumerate() {
                let (b, fwd) = if e.u == a {
                    (e.v, true)
                } else if e.v == a {
                    (e.u, false)
                } else {
                    continue;
                };
                let want = alpha_a ^ e.c;
                match alpha[b] {
                    None => {
                        alpha[b] = Some(want);
                        let mut p = path[a].clone();
                        p.push((k, fwd));
                        path[b] = p;
                        queue.push_back(b);
                    }
                    Some(have) if have != want => {
                        let mut steps = path[a].clone();
                        steps.push((k, fwd));
                        steps.extend(path[b].iter().rev().map(|&(kk, ff)| (kk, !ff)));
                        return BalanceVerdict::OddClosedWalk { start: root, steps };
                    }
                    Some(_) => {}
                }
            }
        }
    }
    BalanceVerdict::Gauge(alpha.into_iter().map(|x| x.unwrap_or(false)).collect())
}

/// DER-166 independent path: whether any of the `2^size` assignments is a
/// gauge (`size <= 16`).
pub fn gauge_exists_brute(size: usize, edges: &[SignedEdge]) -> bool {
    assert!(size <= 16);
    (0u32..(1u32 << size)).any(|bits| {
        let alpha: Vec<bool> = (0..size).map(|i| (bits >> i) & 1 == 1).collect();
        is_gauge(edges, &alpha)
    })
}

/// DER-166: the fundamental closed walks of a breadth-first spanning forest
/// (tree path out, one non-tree edge, tree path back), as `(start, steps)`.
/// On a graph with a gauge each has even label xor (`even_of_gauge`).
pub fn fundamental_closed_walks(size: usize, edges: &[SignedEdge]) -> Vec<(usize, Vec<WalkStep>)> {
    let mut root_of: Vec<Option<usize>> = vec![None; size];
    let mut path: Vec<Vec<WalkStep>> = vec![Vec::new(); size];
    let mut tree = vec![false; edges.len()];
    for root in 0..size {
        if root_of[root].is_some() {
            continue;
        }
        root_of[root] = Some(root);
        let mut queue = std::collections::VecDeque::from([root]);
        while let Some(a) = queue.pop_front() {
            for (k, e) in edges.iter().enumerate() {
                let (b, fwd) = if e.u == a {
                    (e.v, true)
                } else if e.v == a {
                    (e.u, false)
                } else {
                    continue;
                };
                if root_of[b].is_none() {
                    root_of[b] = Some(root);
                    let mut p = path[a].clone();
                    p.push((k, fwd));
                    path[b] = p;
                    tree[k] = true;
                    queue.push_back(b);
                }
            }
        }
    }
    let mut walks = Vec::new();
    for (k, e) in edges.iter().enumerate() {
        if tree[k] {
            continue;
        }
        let mut steps = path[e.u].clone();
        steps.push((k, true));
        steps.extend(path[e.v].iter().rev().map(|&(kk, ff)| (kk, !ff)));
        walks.push((root_of[e.u].expect("edge endpoints are reached"), steps));
    }
    walks
}

/// DER-166: every labelled simple graph on sites `0..n`, as edge lists of
/// sorted pairs (`2^(n(n-1)/2)` graphs, edgeless included, no isomorphism
/// quotient).
pub fn labelled_graphs(n: usize) -> Vec<Vec<(usize, usize)>> {
    let pairs = site_pairs(n);
    (0u32..(1u32 << pairs.len()))
        .map(|mask| {
            pairs.iter().enumerate().filter(|(i, _)| (mask >> i) & 1 == 1).map(|(_, &p)| p).collect()
        })
        .collect()
}

fn site_pairs(n: usize) -> Vec<(usize, usize)> {
    (0..n).flat_map(|a| (a + 1..n).map(move |b| (a, b))).collect()
}

/// DER-166: amplitude of a hop of one occupant from site `q` to site `p` on a
/// sorted two-occupant configuration, ordered-occupancy convention with unit
/// negative coefficient: `-1` unless the staying occupant lies strictly
/// between the two sites, where it is `+1`. `None` when the hop is not
/// allowed.
pub fn hop_amplitude(config: (usize, usize), q: usize, p: usize) -> Option<i8> {
    let (s0, s1) = config;
    if (q != s0 && q != s1) || p == s0 || p == s1 {
        return None;
    }
    let pos_q = usize::from(q == s1);
    let rest = if q == s0 { s1 } else { s0 };
    let pos_p = usize::from(rest < p);
    let sign: i8 = if (pos_q + pos_p) % 2 == 0 { 1 } else { -1 };
    Some(-sign)
}

/// DER-166: the configuration graph of two occupants on a site graph: the
/// configurations (sorted site pairs) and the labelled edges, label `true`
/// exactly when the hop amplitude is `+1`. `None` if the two directions of a
/// hop disagree (they do not; the check is kept).
pub fn config_graph(
    n: usize,
    edges: &[(usize, usize)],
) -> Option<(Vec<(usize, usize)>, Vec<SignedEdge>)> {
    let configs = site_pairs(n);
    let index = |c: (usize, usize)| configs.iter().position(|&x| x == c);
    let mut found: std::collections::BTreeMap<(usize, usize), i8> = std::collections::BTreeMap::new();
    for &(a, b) in edges {
        for (q, p) in [(a, b), (b, a)] {
            for (i, &src) in configs.iter().enumerate() {
                let Some(amp) = hop_amplitude(src, q, p) else {
                    continue;
                };
                let rest = if q == src.0 { src.1 } else { src.0 };
                let dst = (rest.min(p), rest.max(p));
                let j = index(dst)?;
                let key = (i.min(j), i.max(j));
                if *found.entry(key).or_insert(amp) != amp {
                    return None;
                }
            }
        }
    }
    let ledges =
        found.into_iter().map(|((u, v), amp)| SignedEdge { u, v, c: amp == 1 }).collect();
    Some((configs, ledges))
}

/// DER-166: whether a site graph is bipartite (two-colourable).
pub fn is_bipartite(n: usize, edges: &[(usize, usize)]) -> bool {
    let unsigned: Vec<SignedEdge> =
        edges.iter().map(|&(u, v)| SignedEdge { u, v, c: true }).collect();
    matches!(balance_search(n, &unsigned), BalanceVerdict::Gauge(_))
}

/// DER-166: whether every component of a site graph is a path or an isolated
/// site (a linear forest): maximum degree two and no cycle.
pub fn is_linear_forest(n: usize, edges: &[(usize, usize)]) -> bool {
    let mut degree = vec![0usize; n];
    let mut parent: Vec<usize> = (0..n).collect();
    fn find(parent: &mut [usize], mut x: usize) -> usize {
        while parent[x] != x {
            parent[x] = parent[parent[x]];
            x = parent[x];
        }
        x
    }
    for &(a, b) in edges {
        degree[a] += 1;
        degree[b] += 1;
        let (ra, rb) = (find(&mut parent, a), find(&mut parent, b));
        if ra == rb {
            return false;
        }
        parent[ra] = rb;
    }
    degree.iter().all(|&d| d <= 2)
}

/// DER-166: counts of the bounded census (node statement and
/// `scripts/check_exchange_sign_index.py`, `EXPECTED`).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct ExchangeCensus {
    /// Graphs examined (the cost measure).
    pub graphs: usize,
    /// Bipartite site graph, rephasing found.
    pub bipartite_rephasable: usize,
    /// Bipartite site graph, odd closed walk found.
    pub bipartite_obstructed: usize,
    /// Non-bipartite site graph, odd closed walk found.
    pub nonbipartite_obstructed: usize,
    /// Non-bipartite site graph, rephasing found.
    pub nonbipartite_rephasable: usize,
    /// Verdicts whose certificate the independent checker accepted.
    pub certificates_verified: usize,
    /// Site graphs that are linear forests.
    pub linear_forest_graphs: usize,
    /// Disagreements between the search and the linear-forest condition.
    pub search_vs_linear_forest_disagreements: usize,
    /// Graphs also decided by exhaustive assignment search (at most 4 sites).
    pub brute_force_graphs: usize,
    /// Disagreements between the search and the exhaustive search.
    pub search_vs_brute_force_disagreements: usize,
    /// Graphs the condition "bipartite" alone would misjudge.
    pub bipartite_criterion_disagreements: usize,
    /// Fundamental closed walks of rephasable graphs, each checked even.
    pub even_cycles_checked: usize,
}

/// DER-166: the bounded census over every labelled simple graph on the given
/// site counts (the node uses 2, 3, 4, 5: 1,098 graphs). Each verdict's
/// certificate is re-checked by `is_gauge` or `closed_walk_parity`. Returns
/// `None` if a fundamental closed walk of a rephasable graph is odd or fails
/// to close (it does not). A pass is a statement about these graphs only: no
/// criterion for six or more sites, other occupant numbers or other
/// coefficient conventions is claimed.
pub fn exchange_sign_census(sizes: &[usize]) -> Option<ExchangeCensus> {
    let mut census = ExchangeCensus::default();
    for &n in sizes {
        for graph in labelled_graphs(n) {
            let (configs, ledges) = config_graph(n, &graph)?;
            let size = configs.len();
            let verdict = balance_search(size, &ledges);
            let rephasable = match &verdict {
                BalanceVerdict::Gauge(alpha) => {
                    if alpha.len() == size && is_gauge(&ledges, alpha) {
                        census.certificates_verified += 1;
                    }
                    for (start, steps) in fundamental_closed_walks(size, &ledges) {
                        if closed_walk_parity(&ledges, start, &steps) != Some(false) {
                            return None;
                        }
                        census.even_cycles_checked += 1;
                    }
                    true
                }
                BalanceVerdict::OddClosedWalk { start, steps } => {
                    if closed_walk_parity(&ledges, *start, steps) == Some(true) {
                        census.certificates_verified += 1;
                    }
                    false
                }
            };
            let bipartite = is_bipartite(n, &graph);
            let forest = is_linear_forest(n, &graph);
            census.graphs += 1;
            match (bipartite, rephasable) {
                (true, true) => census.bipartite_rephasable += 1,
                (true, false) => census.bipartite_obstructed += 1,
                (false, false) => census.nonbipartite_obstructed += 1,
                (false, true) => census.nonbipartite_rephasable += 1,
            }
            census.linear_forest_graphs += usize::from(forest);
            census.search_vs_linear_forest_disagreements += usize::from(forest != rephasable);
            census.bipartite_criterion_disagreements += usize::from(bipartite != rephasable);
            if n <= 4 {
                census.brute_force_graphs += 1;
                census.search_vs_brute_force_disagreements +=
                    usize::from(gauge_exists_brute(size, &ledges) != rephasable);
            }
        }
    }
    Some(census)
}

// ---------------------------------------------------------------------------
// DER-183: Boole from the two-slot carrier, NAND completeness
// ---------------------------------------------------------------------------

/// DER-183, `Computation/BooleFromDifference.lean`, `toBool`: `a` reads
/// `false`, every other point reads `true`.
pub fn two_slot_to_bool(a: usize, x: usize) -> bool {
    x != a
}

/// DER-183, `BooleFromDifference.lean`, `ofBool`.
pub fn two_slot_of_bool(a: usize, c: &[usize], b: bool) -> usize {
    if b {
        c[a]
    } else {
        a
    }
}

/// DER-183, `BooleFromDifference.lean`, `toBool_ofBool`, `ofBool_toBool`,
/// `toBool_counterpart`, on the finite carrier `0..c.len()` with counterpart
/// table `c` and base point `a`. `None` when the hypotheses fail (`c` has a
/// fixed point, or some point is neither `a` nor `c a`); otherwise whether
/// the reading is a bijection with `Bool` carrying `c` to negation.
pub fn two_slot_reading_laws(a: usize, c: &[usize]) -> Option<bool> {
    let n = c.len();
    let fixed_point_free = (0..n).all(|x| c[x] != x);
    let two_slot = (0..n).all(|x| x == a || x == c[a]);
    if a >= n || !fixed_point_free || !two_slot {
        return None;
    }
    let to_of = [false, true].iter().all(|&b| two_slot_to_bool(a, two_slot_of_bool(a, c, b)) == b);
    let of_to = (0..n).all(|x| two_slot_of_bool(a, c, two_slot_to_bool(a, x)) == x);
    let counterpart = (0..n).all(|x| two_slot_to_bool(a, c[x]) == !two_slot_to_bool(a, x));
    Some(to_of && of_to && counterpart)
}

/// DER-183, `BooleFromDifference.lean`, `boole_laws`, decided over all cases
/// for supplied operations: commutativity, associativity, both
/// distributivities, complement, De Morgan, absorption, idempotence.
pub fn boole_laws(
    and: impl Fn(bool, bool) -> bool,
    or: impl Fn(bool, bool) -> bool,
    not: impl Fn(bool) -> bool,
) -> bool {
    let v = [false, true];
    v.iter().all(|&a| {
        v.iter().all(|&b| {
            v.iter().all(|&c| {
                and(a, b) == and(b, a)
                    && or(a, b) == or(b, a)
                    && and(and(a, b), c) == and(a, and(b, c))
                    && or(or(a, b), c) == or(a, or(b, c))
                    && and(a, or(b, c)) == or(and(a, b), and(a, c))
                    && or(a, and(b, c)) == and(or(a, b), or(a, c))
                    && !and(a, not(a))
                    && or(a, not(a))
                    && not(and(a, b)) == or(not(a), not(b))
                    && not(or(a, b)) == and(not(a), not(b))
                    && and(a, or(a, b)) == a
                    && or(a, and(a, b)) == a
                    && and(a, a) == a
                    && or(a, a) == a
            })
        })
    })
}

/// A Boolean function of `n <= 5` inputs as a truth table: bit `i` is the
/// value at the input whose variable `j` is bit `j` of `i`.
pub type TruthTable = u32;

/// Mask of the `2^n` table bits.
pub fn tt_mask(n: usize) -> TruthTable {
    assert!(n <= 5);
    if n == 5 {
        u32::MAX
    } else {
        (1u32 << (1usize << n)) - 1
    }
}

/// Truth table of variable `i` among `n` inputs.
pub fn tt_var(n: usize, i: usize) -> TruthTable {
    (0..(1usize << n)).filter(|x| (x >> i) & 1 == 1).fold(0, |t, x| t | (1 << x))
}

fn close_under(seed: BTreeSet<TruthTable>, ops: &[&dyn Fn(TruthTable, TruthTable) -> TruthTable]) -> BTreeSet<TruthTable> {
    let mut closed = seed;
    loop {
        let current: Vec<TruthTable> = closed.iter().copied().collect();
        let before = closed.len();
        for &f in &current {
            for &g in &current {
                for op in ops {
                    closed.insert(op(f, g));
                }
            }
        }
        if closed.len() == before {
            return closed;
        }
    }
}

fn seed_tables(n: usize, constants: &[bool]) -> BTreeSet<TruthTable> {
    let mut seed: BTreeSet<TruthTable> = (0..n).map(|i| tt_var(n, i)).collect();
    for &b in constants {
        seed.insert(if b { tt_mask(n) } else { 0 });
    }
    seed
}

/// DER-183, `BooleFromDifference.lean`, `XorForm`: every function of `n`
/// inputs expressible from constants, variables and the difference (`xor`),
/// by closure (`xorForm_affine`, `and_not_xor_expressible`).
pub fn xor_expressible(n: usize) -> BTreeSet<TruthTable> {
    close_under(seed_tables(n, &[false, true]), &[&|f, g| f ^ g])
}

/// DER-183, `BooleFromDifference.lean`, `Affine`:
/// `f (x ^ y ^ z) = f x ^ f y ^ f z` for all inputs.
pub fn is_affine_table(n: usize, f: TruthTable) -> bool {
    let at = |x: usize| (f >> x) & 1;
    let size = 1usize << n;
    (0..size).all(|x| (0..size).all(|y| (0..size).all(|z| at(x ^ y ^ z) == at(x) ^ at(y) ^ at(z))))
}

/// DER-183, `BooleFromDifference.lean`, `MonoForm`: every function of `n`
/// inputs expressible from constants, variables, `and` and `or`, by closure
/// (`monoForm_monotone`, `not_monotone_expressible`).
pub fn mono_expressible(n: usize) -> BTreeSet<TruthTable> {
    close_under(seed_tables(n, &[false, true]), &[&|f, g| f & g, &|f, g| f | g])
}

/// DER-183, `BooleFromDifference.lean`, `LeB`-monotonicity of a table:
/// raising inputs never lowers the output.
pub fn is_monotone_table(n: usize, f: TruthTable) -> bool {
    let size = 1usize << n;
    (0..size).all(|x| (0..size).all(|y| x & !y != 0 || (f >> x) & 1 <= (f >> y) & 1))
}

/// DER-183: every function of `n` inputs reachable from the constant `true`
/// and the variables by NAND alone, by closure. An enumeration independent of
/// the Shannon construction of `nand_synthesize`.
pub fn nand_closure(n: usize) -> BTreeSet<TruthTable> {
    let mask = tt_mask(n);
    close_under(seed_tables(n, &[true]), &[&move |f, g| !(f & g) & mask])
}

/// DER-183, `BooleFromDifference.lean`, `NandForm`: NAND formulas with a
/// constant-true leaf.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum NandForm {
    /// The constant `true`.
    Tru,
    /// A variable.
    Var(usize),
    /// NAND of two formulas.
    Nand(Box<NandForm>, Box<NandForm>),
}

impl NandForm {
    /// `NandForm.eval`: variable `i` is bit `i` of `x`.
    pub fn eval(&self, x: u32) -> bool {
        match self {
            NandForm::Tru => true,
            NandForm::Var(i) => (x >> i) & 1 == 1,
            NandForm::Nand(p, q) => !(p.eval(x) && q.eval(x)),
        }
    }

    /// `NandForm.size`: leaves and gates.
    pub fn size(&self) -> u64 {
        match self {
            NandForm::Tru | NandForm::Var(_) => 1,
            NandForm::Nand(p, q) => p.size() + q.size() + 1,
        }
    }

    /// `NandForm.lift`: read a formula in one more variable, shifting every
    /// variable up by one (`NandForm.eval_lift`, `NandForm.size_lift`).
    pub fn lift(&self) -> NandForm {
        match self {
            NandForm::Tru => NandForm::Tru,
            NandForm::Var(i) => NandForm::Var(i + 1),
            NandForm::Nand(p, q) => NandForm::Nand(Box::new(p.lift()), Box::new(q.lift())),
        }
    }

    /// The truth table of the formula on `n` inputs.
    pub fn truth_table(&self, n: usize) -> TruthTable {
        (0..(1u32 << n)).filter(|&x| self.eval(x)).fold(0, |t, x| t | (1 << x))
    }
}

fn nand(p: NandForm, q: NandForm) -> NandForm {
    NandForm::Nand(Box::new(p), Box::new(q))
}

/// DER-183, `BooleFromDifference.lean`, `mux` (`eval_mux`): Shannon's
/// selector `nand (nand s a) (nand (nand s s) b)`.
pub fn nand_mux(s: NandForm, a: NandForm, b: NandForm) -> NandForm {
    nand(nand(s.clone(), a), nand(nand(s.clone(), s), b))
}

/// DER-183, `BooleFromDifference.lean`, `fls`: `nand tru tru`.
pub fn nand_fls() -> NandForm {
    nand(NandForm::Tru, NandForm::Tru)
}

/// DER-183, `BooleFromDifference.lean`, `budget`: `B 0 = 3`,
/// `B (n+1) = 2 B n + 7` (`budget_closed`: `10 * 2^n - 7`).
pub fn nand_budget(n: u32) -> u64 {
    (0..n).fold(3u64, |b, _| 2 * b + 7)
}

/// The cofactor of a table of `n >= 1` inputs at variable 0: the table of
/// `y -> f (cons b y)` on `n - 1` inputs.
pub fn cofactor0(n: usize, f: TruthTable, b: bool) -> TruthTable {
    (0..(1usize << (n - 1)))
        .filter(|y| (f >> ((y << 1) | usize::from(b))) & 1 == 1)
        .fold(0, |t, y| t | (1 << y))
}

/// DER-183, `BooleFromDifference.lean`, `shannon_expansion`, at one table:
/// `f x = (x0 && f (cons true x')) || (!x0 && f (cons false x'))`.
pub fn shannon_expansion_holds(n: usize, f: TruthTable) -> bool {
    let (f1, f0) = (cofactor0(n, f, true), cofactor0(n, f, false));
    (0..(1usize << n)).all(|x| {
        let x0 = x & 1 == 1;
        let rest = x >> 1;
        let value = (f >> x) & 1 == 1;
        value == ((x0 && (f1 >> rest) & 1 == 1) || (!x0 && (f0 >> rest) & 1 == 1))
    })
}

/// DER-183, `BooleFromDifference.lean`, `nand_complete`: the NAND formula the
/// Lean proof constructs for a function of `n` inputs, by Shannon expansion
/// on the first variable. The theorem says it computes `f` with size at most
/// `nand_budget n`; the tests check that on every function of up to three
/// inputs.
pub fn nand_synthesize(n: usize, f: TruthTable) -> NandForm {
    if n == 0 {
        return if f & 1 == 1 { NandForm::Tru } else { nand_fls() };
    }
    let p1 = nand_synthesize(n - 1, cofactor0(n, f, true));
    let p0 = nand_synthesize(n - 1, cofactor0(n, f, false));
    nand_mux(NandForm::Var(0), p1.lift(), p0.lift())
}

/// DER-183, `BooleFromDifference.lean`, `revEmbed`: `(x, y) -> (x, y xor f x)`
/// (`revEmbed_involutive`, `revEmbed_injective`, `revEmbed_reads_f`).
pub fn rev_embed(f: &[bool], p: (usize, bool)) -> (usize, bool) {
    (p.0, p.1 ^ f[p.0])
}

// ---------------------------------------------------------------------------
// DER-330: characters of the two-point exchange
// ---------------------------------------------------------------------------

/// DER-330, `WitnessedDifference/ExchangeSignCharacter.lean`, `Polarity`.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash, PartialOrd, Ord)]
pub enum Polarity {
    /// `+1`.
    Positive,
    /// `-1`.
    Negative,
}

impl Polarity {
    /// Both polarities.
    pub const ALL: [Polarity; 2] = [Polarity::Positive, Polarity::Negative];
}

/// DER-330, `ExchangeSignCharacter.lean`, `Polarity.mul`.
pub fn polarity_mul(a: Polarity, b: Polarity) -> Polarity {
    if a == b {
        Polarity::Positive
    } else {
        Polarity::Negative
    }
}

/// DER-330, `ExchangeSignCharacter.lean`, `Polarity.neg`.
pub fn polarity_neg(a: Polarity) -> Polarity {
    match a {
        Polarity::Positive => Polarity::Negative,
        Polarity::Negative => Polarity::Positive,
    }
}

/// DER-330, `ExchangeSignCharacter.lean`, `Polarity.toInt` (`toInt_mul`): a
/// chosen integer calibration.
pub fn polarity_to_int(a: Polarity) -> i64 {
    match a {
        Polarity::Positive => 1,
        Polarity::Negative => -1,
    }
}

/// A map `C2 -> Polarity` as the table `[map E, map R]`.
pub type CharacterMap = [Polarity; 2];

fn apply_character(map: CharacterMap, g: C2) -> Polarity {
    match g {
        C2::E => map[0],
        C2::R => map[1],
    }
}

/// DER-330, `ExchangeSignCharacter.lean`, `ExchangeCharacter`: the two law
/// fields `identity` and `multiplicative`, decided for a table.
pub fn is_exchange_character(map: CharacterMap) -> bool {
    map[0] == Polarity::Positive
        && C2::ALL.iter().all(|&a| {
            C2::ALL.iter().all(|&b| {
                apply_character(map, c2_mul(a, b))
                    == polarity_mul(apply_character(map, a), apply_character(map, b))
            })
        })
}

/// DER-330, `ExchangeSignCharacter.lean`, `exactly_two_characters` /
/// `character_classification`: all tables `C2 -> Polarity` (four of them)
/// that satisfy the character laws. The theorem says there are exactly two.
pub fn exchange_characters() -> Vec<CharacterMap> {
    let mut out = Vec::new();
    for e in Polarity::ALL {
        for r in Polarity::ALL {
            if is_exchange_character([e, r]) {
                out.push([e, r]);
            }
        }
    }
    out
}

/// DER-330, `ExchangeSignCharacter.lean`, `trivialCharacter`.
pub fn trivial_character() -> CharacterMap {
    [Polarity::Positive, Polarity::Positive]
}

/// DER-330, `ExchangeSignCharacter.lean`, `signCharacter`.
pub fn sign_character() -> CharacterMap {
    [Polarity::Positive, Polarity::Negative]
}

/// DER-330, `ExchangeSignCharacter.lean`, `OperationalNontrivial`: the
/// exchange is not sent to `positive`. This is a supplied hypothesis in the
/// Lean statements, not something the character laws force
/// (`character_laws_do_not_force_nontrivial`).
pub fn operational_nontrivial(map: CharacterMap) -> bool {
    map[1] != Polarity::Positive
}

/// DER-330, `ExchangeSignCharacter.lean`, `characterIndex`: 0 for the trivial
/// character, 1 for the sign.
pub fn character_index(map: CharacterMap) -> usize {
    match map[1] {
        Polarity::Positive => 0,
        Polarity::Negative => 1,
    }
}

/// DER-330, `ExchangeSignCharacter.lean`, `indexCharacter`.
pub fn index_character(k: usize) -> CharacterMap {
    if k % 2 == 0 {
        trivial_character()
    } else {
        sign_character()
    }
}

/// DER-330, `ExchangeSignCharacter.lean`, `relativeValue`: the character of
/// the displacement from a basepoint.
pub fn relative_value(map: CharacterMap, base: bool, x: bool) -> Polarity {
    apply_character(map, c2_displacement(base, x))
}

/// A label `Bool -> Polarity` as the table `[label false, label true]`.
pub type RelativeLabel = [Polarity; 2];

/// DER-330, `ExchangeSignCharacter.lean`, `IsRelativeLabel`: the counterpart
/// negates the label.
pub fn is_relative_label(label: RelativeLabel) -> bool {
    [false, true].iter().all(|&x| label[usize::from(!x)] == polarity_neg(label[usize::from(x)]))
}

/// DER-330, `ExchangeSignCharacter.lean`, `relative_label_classification`:
/// all four tables that are relative labels. The theorem says there are
/// exactly two, `falsePositive` and `falseNegative`.
pub fn relative_labels() -> Vec<RelativeLabel> {
    let mut out = Vec::new();
    for f in Polarity::ALL {
        for t in Polarity::ALL {
            if is_relative_label([f, t]) {
                out.push([f, t]);
            }
        }
    }
    out
}

/// DER-330, `ExchangeSignCharacter.lean`, `falsePositive`.
pub fn false_positive() -> RelativeLabel {
    [Polarity::Positive, Polarity::Negative]
}

/// DER-330, `ExchangeSignCharacter.lean`, `falseNegative`.
pub fn false_negative() -> RelativeLabel {
    [Polarity::Negative, Polarity::Positive]
}

/// DER-330, `ExchangeSignCharacter.lean`, `no_free_three_involution` and
/// `three_involution_has_fixed_point`: the fixed-point-free involutions of
/// `0..n`. The theorem says there is none for `n = 3`.
pub fn free_involutions(n: usize) -> Vec<Vec<usize>> {
    maps(n, n)
        .into_iter()
        .filter(|f| (0..n).all(|x| f[f[x]] == x && f[x] != x))
        .collect()
}

/// DER-330, `ExchangeSignCharacter.lean`,
/// `der174_character_has_exchange_character`, finite side only: the additive
/// maps `Z/2 -> Z/2` as tables `[phi 0, phi 1]`. The DER-174 `Character`
/// structure is not imported here; this lists the maps with
/// `phi (x + y) = phi x + phi y` so the tests can match them with the index
/// pairing `x -> k * x mod 2`.
pub fn z2_additive_maps() -> Vec<[usize; 2]> {
    let mut out = Vec::new();
    for a in 0..2usize {
        for b in 0..2usize {
            let phi = [a, b];
            if (0..2).all(|x| (0..2).all(|y| phi[(x + y) % 2] == (phi[x] + phi[y]) % 2)) {
                out.push(phi);
            }
        }
    }
    out
}
