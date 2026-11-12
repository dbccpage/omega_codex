import WitnessedDifference.GeneralBoundaryCancellation
import WitnessedDifference.SignedGraphBalance
import WitnessedDifference.DiscreteGaussBonnet

/-!
# Cochain algebra and torsion fixtures: the Alexander-Whitney cup and its Leibniz rule, the
curved cochain algebra with Bianchi, Z2 group cocycles, Z/n graph balance with a closed-walk
witness and the gauge torsor, Q/Z Regge turns, a winding countermodel, and bivector simplicity

Sources (read-only references; this module is a Lean 4.33 core-only reconstruction from the
statements, not a copy of any legacy proof):
* PFP (proposal_fidelity_protocol_pfp) at revision `8050c66900899771766f33e8f5fdd200b7dd9120`:
  `code/rust/core_homology/src/cup_product.rs` (`cup_product_f2` and the test
  `alexander_whitney_product_obeys_the_cochain_leibniz_rule_over_f2`),
  `code/rust/governance/contracts/contracts_oe/mathematics/homology/exact_f2_cup_product.contract.yaml`,
  `code/rust/core_homology/src/restriction_dga.rs`, `code/rust/tests/core_homology/restriction_dga.rs`,
  `code/rust/tests/core_homology/observed_incidence.rs`,
  `code/rust/core_homology/src/cyclic_phase.rs` (`check_coboundary_triviality`),
  `code/rust/core_holonomy/src/signed_transport.rs` (`compare_realizing_gauges`),
  `code/rust/core_general_relativity/src/regge_deficit_holonomy.rs`,
  `code/rust/tests/core_general_relativity/test_regge_deficit_holonomy.rs`,
  `code/rust/core_general_relativity/src/metric_hinge_transport.rs`,
  `code/rust/tests/core_general_relativity/metric_hinge_transport.rs`,
  `code/rust/core_general_relativity/src/simplicial_dynamics.rs` and
  `code/rust/tests/core_general_relativity/finite_physics.rs`.
* TFQM at revision `127b1519ded2786543d727ecb666dcdf079c1795`:
  `code/python/src/majorana/test_phase_fiber_cocycle.py`,
  `dag/derivations/independent/fsp-bf-2group-sign-claim.md`,
  `dag/derivations/24_dressing_field/sources/dressing_field_proofs.md` (section 2.2),
  `dag/derivations/24_dressing_field/hierarchical_nonabelian_dfm_finite_map.md`,
  `dag/derivations/24_dressing_field/tfq_0400_dfm_hierarchical_borel.md`,
  `code/rust/src/wdp/derivation_controls/wdp_appm_t4.rs` and
  `code/rust/src/general_relativity/simplicial_dynamics.rs`.
The Conf_2 torsion census of the same slice is a Python check,
`scripts/check_cochain_torsion_fixtures.py`, not a Lean statement.

Layer: formal distinction for the cochain identities (cup, coboundary, interior differential,
curvature, closure); structural obstruction for the non-coboundary statements, the Z/n
gauge-or-witness statement, the Q/Z pairing and the winding countermodel. Nothing here is an
operational specification or a performed witnessing, and nothing is read as a statement about
a physical system (no gauge field, no gravity, no BF amplitude).

Content.
* Carriers. `AddCommGrp` and `NCRing` (an associative ring with unit, multiplication not
  assumed commutative), stated by their laws; cochains are functions `List Nat → R` on ordered
  vertex lists, with the pointwise group `funGrp`. `isum`, the sign `sg i x = (-1)^i x`.
  Instances: `f2Ring` on `F2` (Bool with xor and and); `intRing` on `Int`, local to fixtures.
* Alexander-Whitney cup and full coboundary (`cup`, `cob`): `cob_cup`, in every pair of
  degrees and over every ring, `δ(f ∪ g) = δf ∪ g + (-1)^p f ∪ δg`; `f2_cup_leibniz`, the same
  over F2, where the sign disappears; `f2_cob_apply`, the F2 coboundary is the plain xor.
* Curved cochain algebra with the interior differential `bint` (deletions of interior
  vertices only, endpoints kept): `cup_assoc`, `cup_unit_left`, `cup_unit_right` (on lists of
  `p + 1` vertices), `bint_bint` (`b² = 0` in every degree, by the deletion-order pairing
  `GeneralBoundaryCancellation.eraseIdx_swap` and `isum_rect_cancel`), `bint_cup` (graded
  Leibniz for `b`), `covD_sq` (`d_A² f = K ∪ f - f ∪ K` in every degree, with
  `d_A f = A ∪ f + b f - (-1)^p f ∪ A` and `K = b A + A ∪ A`), `bianchi` (`d_A K = 0`),
  `covD_cup` (`d_A` is a graded derivation of the cup), `curv_flat_residual`
  (`K(F + r) = F ∪ r + r ∪ F + r ∪ r + b r` when `K(F) = 0`). The proofs use associativity and
  distributivity only, never commutativity, so the statements hold for matrix-valued and other
  noncommutative coefficients.
* Z2 group cocycles (`gd1`, `gd2`, `gd3` on `(Bool, xor)` with trivial coefficients):
  `and_cocycle`, `and_not_coboundary`, `and3_cocycle`, `and3_not_coboundary`.
* Z/n balance (`ZEdge` with integer phase read modulo `n`, `ZGauge`, `ZeroClosed`,
  `ZRootPaths`): `zgauge_walk`, `zero_closed_of_gauge`, `nonzero_closed_walk_no_gauge`,
  `zedge_loop`, `zgauge_or_witness` (a gauge, or an edge whose fundamental closed walk has
  phase sum not divisible by `n`), `zgauge_iff_zero_closed`; torsor: `zgauge_torsor`,
  `zgauge_shift`, and over Bool `signed_gauge_torsor`, `signed_gauge_shift` (from
  `SignedGraphBalance.gauge_walk_parity`).
* Regge turns (DiscreteGaussBonnet's `Cochain1`, `Cochain2`, `d1`, `bianchiCycleSum`, in units
  of `1/N` turn): `oriented_pairing_integral` (deficits lifting `d1 w` modulo `N` pair to a
  multiple of `N` with the oriented boundary cycle of the tetrahedron, so the boundary holonomy
  is 0 in Q/Z).
* Winding (`M2`, `quarterRot`, `rotPow`): `rotPow_add_four`, `rotPow_mod`,
  `holonomy_iff_mod_four` (the holonomy of `k` quarter-turn sectors determines `k` only modulo
  4), `holonomy_forgets_winding`.
* Bivectors (`V4`, `BV` in Plücker coordinates, `wedge`, `pf`, `faceBV`): `pf_wedge` (every
  wedge is simple), `wedge_add_right`, `shared_factor_sum_simple`, `tet_closure` (closure of any
  integer tetrahedron), `pent_weighted_zero` and `weighted_bivector_bianchi` (weighted boundary
  nilpotency on the 4-simplex for arbitrary weights), and the coordinate-simplex census
  `hinge_counts`, `nonsimple_pair_census`, `opposite_hinges_pf`, `intra_tet_pairs_simple`.

Admissions, by name: `S0_lean_core_host` (Lean 4.33 core as host logic); the chosen carriers
(cochains on all ordered lists `List Nat`, not only on the simplices of a declared complex;
`F2` as Bool; integer phases read modulo `n`; turns as integer numerators over a fixed
denominator `N`; integer vectors and Plücker coordinates); `ZRootPaths` and
`SignedGraphBalance.RootPaths` (root map and supplied root walks, for sufficiency and for the
torsor); `DecidableEq` on the edge, step, matrix and bivector records, derived. Cleared
denominators: the TFQM face bivector carries a factor 1/2 and the PFP turns are rationals;
here both are integers after clearing a fixed denominator. That covers rational data only; no
real-valued statement is made.

Restated.
* The PFP F2 test checks Leibniz for degrees (0, 1) on `Δ³` (1024 pairs); `f2_cup_leibniz`
  states it in every pair of degrees, on every ordered list, and `cob_cup` states the signed
  version over any ring.
* The TFQM Bianchi statement is for commutative rings and degree one; `bianchi` and `covD_sq`
  are stated for any `NCRing` and, for `covD_sq`, in every degree. The PFP DGA tests are on
  posets with at most 8 elements; here the identities hold on every ordered list (a chain of a
  poset is one), with values in any ring, so matrix blocks `Hom(V_last, V_first)` are covered
  by taking `R` a matrix ring (no matrix instance is built here).
* `and_not_coboundary`: a reading of the TFQM test states `δf(1,1) = 0` for all four `f`; in fact
  `δf(1,1) = f(0)`, so the equation at `(0,0)` is used too. `and3_not_coboundary` is stronger
  than the TFQM claim (no normalization of the 2-cochain is assumed).
* The PFP Z/n check returns only a mismatch residue when the cochain is not exact;
  `zgauge_or_witness` returns a closed walk on the graph with phase sum not divisible by `n`.
  `n = 0` is allowed and gives the integer case.
* PFP `compare_realizing_gauges` checks the torsor statement on a given pair of forests;
  `signed_gauge_torsor` and `zgauge_torsor` state it for any two gauges, per root class.
* The PFP boundary cycle is `(-1, 1, -1, 1)`; DiscreteGaussBonnet's `bianchiCycleSum` has the
  opposite orientation, so the lift pairing is `-4` quarter turns here and `1` turn there.
* The TFQM pentachoron census fields for area, outer area squared, Regge action and Cayley
  trace are literals in the source and are not carried. The weighted single-tetrahedron sum
  of the source is not zero in general; only the alternating boundary sum is
  (`pent_weighted_zero`), and it does not depend on the weights.

Left out: the gauge covariance `K(A^g) = g K(A) ḡ` and the source-only dressing countermodel
(they belong with the non-abelian holonomy material and with DER-197); the graded Jacobi identity
of the graded bracket; Hodge decompositions (DER-199) and frustration indices (DER-192,
SignedGraphBalance), which are not repeated; spanning-forest construction and connectivity
(supplied by the root-path admissions); the Regge geometry (lengths to angles, the Regge action,
continuum bounds); `SO(4)` transports; the Conf_2 census (Python check).

Negative fixtures: `f2_cup_not_commutative` (`[01] ∪ [12] ≠ [12] ∪ [01]` on `Δ²`);
`leibniz_sign_needed` (over Int the unsigned Leibniz sum is wrong for `p = q = 1`);
`curv_nonzero_fixture`, `covD_sq_nonzero_fixture` (the curvature identity is not vacuous);
`curv_constant_flat_fixture`; `proj_not_cocycle`; `zTri_mod4_no_gauge`, `zTri_mod3_gauge`,
`zTri_integer_no_gauge` (the same triangle, three moduli); `signed_torsor_per_class_fixture`
(two gauges on a two-class graph differ by a function that is constant only per class);
`unsigned_sum_not_quantized` (the unsigned deficit sum is a half turn while the oriented pairing
is 0); `integer_lift_pairing_nonzero` (an integer lift keeps the Q/Z holonomy and moves the
pairing by a full turn); `holonomy_forgets_winding` (4 and 8 right-angle sectors).

No minimum or bound is claimed.
-/

set_option linter.unusedSimpArgs false
set_option warn.classDefReducibility false

namespace WitnessedDifference.CochainTorsionFixtures

/-! ## 1. Additive groups, rings without commutativity, finite sums and signs -/

/-- An additive commutative group, stated by its laws. -/
class AddCommGrp (R : Type) extends Add R, Neg R where
  zero : R
  add_assoc : ∀ a b c : R, a + b + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  zero_add : ∀ a : R, zero + a = a
  neg_add_cancel : ∀ a : R, -a + a = zero

/-- An associative ring with unit; multiplication need not commute. -/
class NCRing (R : Type) extends AddCommGrp R, Mul R where
  one : R
  mul_assoc : ∀ a b c : R, a * b * c = a * (b * c)
  one_mul : ∀ a : R, one * a = a
  mul_one : ∀ a : R, a * one = a
  mul_add : ∀ a b c : R, a * (b + c) = a * b + a * c
  add_mul : ∀ a b c : R, (a + b) * c = a * c + b * c

namespace AddCommGrp
variable {R : Type} [AddCommGrp R]

local notation "𝟎" => (AddCommGrp.zero : R)

instance addAssocInst : Std.Associative (α := R) (· + ·) := ⟨add_assoc⟩
instance addCommInst : Std.Commutative (α := R) (· + ·) := ⟨add_comm⟩

theorem add_zero (a : R) : a + 𝟎 = a := by rw [add_comm, zero_add]
theorem add_neg_cancel (a : R) : a + -a = 𝟎 := by rw [add_comm, neg_add_cancel]
theorem neg_add_cancel_left (a b : R) : -a + (a + b) = b := by
  rw [← add_assoc, neg_add_cancel, zero_add]
theorem add_right_cancel {a b c : R} (h : a + c = b + c) : a = b := by
  have := congrArg (· + -c) h
  simp only [add_assoc, add_neg_cancel, add_zero] at this
  exact this
theorem neg_eq_of_add_eq_zero {a b : R} (h : a + b = 𝟎) : -a = b := by
  have := neg_add_cancel_left a b
  rw [h, add_zero] at this
  exact this
theorem neg_neg (a : R) : -(-a) = a := neg_eq_of_add_eq_zero (neg_add_cancel a)
theorem neg_zero : -(𝟎 : R) = 𝟎 := neg_eq_of_add_eq_zero (add_zero _)
theorem neg_add (a b : R) : -(a + b) = -a + -b := by
  apply neg_eq_of_add_eq_zero
  rw [add_assoc, ← add_assoc b, add_comm b, add_assoc, add_neg_cancel, add_zero,
    add_neg_cancel]

/-- Pointwise additive group on functions; cochains are functions on vertex lists. -/
instance funGrp {α : Type} : AddCommGrp (α → R) where
  add f g := fun x => f x + g x
  neg f := fun x => -(f x)
  zero := fun _ => 𝟎
  add_assoc f g h := funext fun x => add_assoc (f x) (g x) (h x)
  add_comm f g := funext fun x => add_comm (f x) (g x)
  zero_add f := funext fun x => zero_add (f x)
  neg_add_cancel f := funext fun x => neg_add_cancel (f x)

private theorem fadd_apply {α : Type} (f g : α → R) (x : α) : (f + g) x = f x + g x := rfl
private theorem fneg_apply {α : Type} (f : α → R) (x : α) : (-f) x = -(f x) := rfl
private theorem fzero_apply {α : Type} (x : α) : (AddCommGrp.zero : α → R) x = 𝟎 := rfl

/-- `isum n F = F 0 + ... + F (n - 1)`. -/
def isum : Nat → (Nat → R) → R
  | 0, _ => 𝟎
  | n + 1, F => isum n F + F n

theorem isum_congr (n : Nat) (F G : Nat → R) (h : ∀ i, i < n → F i = G i) :
    isum n F = isum n G := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show isum n F + F n = isum n G + G n
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem isum_add (n : Nat) (F G : Nat → R) :
    isum n (fun i => F i + G i) = isum n F + isum n G := by
  induction n with
  | zero => exact (add_zero _).symm
  | succ n ih =>
    show isum n (fun i => F i + G i) + (F n + G n) = isum n F + F n + (isum n G + G n)
    rw [ih]; ac_rfl

theorem isum_neg (n : Nat) (F : Nat → R) : isum n (fun i => -F i) = -(isum n F) := by
  induction n with
  | zero => exact neg_zero.symm
  | succ n ih =>
    show isum n (fun i => -F i) + -F n = -(isum n F + F n)
    rw [ih, neg_add]

theorem isum_split (m k : Nat) (F : Nat → R) :
    isum (m + k) F = isum m F + isum k (fun j => F (m + j)) := by
  induction k with
  | zero => exact (add_zero _).symm
  | succ k ih =>
    show isum (m + k) F + F (m + k) = isum m F + (isum k (fun j => F (m + j)) + F (m + k))
    rw [ih, add_assoc]

theorem isum_shift (k : Nat) (F : Nat → R) :
    isum (k + 1) F = F 0 + isum k (fun j => F (j + 1)) := by
  rw [Nat.add_comm, isum_split 1 k F]
  show 𝟎 + F 0 + _ = _
  rw [zero_add]
  congr 1
  apply isum_congr; intro j _; rw [Nat.add_comm]

/-- The sign `(-1)^i` acting on a group element. -/
def sg (i : Nat) (x : R) : R := if i % 2 = 0 then x else -x

private theorem sg_zero (x : R) : sg 0 x = x := rfl
theorem sg_succ (i : Nat) (x : R) : sg (i + 1) x = -(sg i x) := by
  unfold sg
  by_cases h : i % 2 = 0
  · have h1 : ¬ (i + 1) % 2 = 0 := by omega
    rw [if_neg h1, if_pos h]
  · have h1 : (i + 1) % 2 = 0 := by omega
    rw [if_pos h1, if_neg h, neg_neg]
theorem sg_add (i j : Nat) (x : R) : sg (i + j) x = sg i (sg j x) := by
  induction i with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih => rw [Nat.succ_add, sg_succ, ih, sg_succ]
theorem sg_sg (i : Nat) (x : R) : sg i (sg i x) = x := by
  unfold sg; by_cases h : i % 2 = 0
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, neg_neg]
theorem sg_add_distrib (i : Nat) (x y : R) : sg i (x + y) = sg i x + sg i y := by
  unfold sg; by_cases h : i % 2 = 0
  · rw [if_pos h, if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, if_neg h, neg_add]
theorem sg_neg (i : Nat) (x : R) : sg i (-x) = -(sg i x) := by
  unfold sg; by_cases h : i % 2 = 0
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
private theorem sg_one (x : R) : sg 1 x = -x := rfl
private theorem sg_two (x : R) : sg 2 x = x := rfl
theorem sg_apply {α : Type} (i : Nat) (f : α → R) (x : α) : (sg i f) x = sg i (f x) := by
  unfold sg; by_cases h : i % 2 = 0
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]; rfl
theorem isum_sg (i n : Nat) (F : Nat → R) : sg i (isum n F) = isum n (fun k => sg i (F k)) := by
  induction n with
  | zero => unfold sg; by_cases h : i % 2 = 0
            · rw [if_pos h]; rfl
            · rw [if_neg h]; exact neg_zero
  | succ n ih =>
    show sg i (isum n F + F n) = isum n (fun k => sg i (F k)) + sg i (F n)
    rw [sg_add_distrib, ih]

end AddCommGrp

namespace NCRing
open AddCommGrp
variable {R : Type} [NCRing R]

local notation "𝟎" => (AddCommGrp.zero : R)

theorem mul_zero (a : R) : a * 𝟎 = 𝟎 := by
  apply add_right_cancel (c := a * 𝟎)
  rw [← mul_add, zero_add, zero_add]
theorem zero_mul (a : R) : 𝟎 * a = 𝟎 := by
  apply add_right_cancel (c := 𝟎 * a)
  rw [← add_mul, zero_add, zero_add]
theorem neg_mul (a b : R) : -a * b = -(a * b) := by
  apply (neg_eq_of_add_eq_zero _).symm
  rw [← add_mul, add_neg_cancel, zero_mul]
theorem mul_neg (a b : R) : a * -b = -(a * b) := by
  apply (neg_eq_of_add_eq_zero _).symm
  rw [← mul_add, add_neg_cancel, mul_zero]
theorem sg_mul (i : Nat) (a b : R) : sg i a * b = sg i (a * b) := by
  unfold sg; by_cases h : i % 2 = 0
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, neg_mul]
theorem mul_sg (i : Nat) (a b : R) : a * sg i b = sg i (a * b) := by
  unfold sg; by_cases h : i % 2 = 0
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, mul_neg]
theorem isum_mul (n : Nat) (F : Nat → R) (b : R) :
    isum n F * b = isum n (fun i => F i * b) := by
  induction n with
  | zero => exact zero_mul b
  | succ n ih =>
    show (isum n F + F n) * b = isum n (fun i => F i * b) + F n * b
    rw [add_mul, ih]
theorem mul_isum (n : Nat) (a : R) (F : Nat → R) :
    a * isum n F = isum n (fun i => a * F i) := by
  induction n with
  | zero => exact mul_zero a
  | succ n ih =>
    show a * (isum n F + F n) = isum n (fun i => a * F i) + a * F n
    rw [mul_add, ih]

end NCRing

/-! ## 2. List surgery on ordered vertex lists -/

theorem take_eraseIdx_le {α : Type} : ∀ (l : List α) (i k : Nat), i ≤ k →
    (l.eraseIdx i).take k = (l.take (k + 1)).eraseIdx i
  | [], _, _, _ => by simp
  | _ :: _, 0, _, _ => rfl
  | _ :: _, _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | x :: t, i + 1, k + 1, h => by
    show x :: (t.eraseIdx i).take k = x :: (t.take (k + 1)).eraseIdx i
    rw [take_eraseIdx_le t i k (Nat.le_of_succ_le_succ h)]

theorem drop_eraseIdx_le {α : Type} : ∀ (l : List α) (i k : Nat), i ≤ k →
    (l.eraseIdx i).drop k = l.drop (k + 1)
  | [], _, _, _ => by simp
  | _ :: _, 0, _, _ => rfl
  | _ :: _, _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: t, i + 1, k + 1, h => drop_eraseIdx_le t i k (Nat.le_of_succ_le_succ h)

theorem take_eraseIdx_ge {α : Type} : ∀ (l : List α) (i k : Nat), k ≤ i →
    (l.eraseIdx i).take k = l.take k
  | _, _, 0, _ => rfl
  | [], _, _ + 1, _ => rfl
  | _ :: _, 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | x :: t, i + 1, k + 1, h => by
    show x :: (t.eraseIdx i).take k = x :: t.take k
    rw [take_eraseIdx_ge t i k (Nat.le_of_succ_le_succ h)]

theorem drop_eraseIdx_ge {α : Type} : ∀ (l : List α) (i k : Nat), k ≤ i →
    (l.eraseIdx i).drop k = (l.drop k).eraseIdx (i - k)
  | _, i, 0, _ => by rw [Nat.sub_zero]; rfl
  | [], _, _ + 1, _ => rfl
  | _ :: _, 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: t, i + 1, k + 1, h => by
    show (t.eraseIdx i).drop k = (t.drop k).eraseIdx (i + 1 - (k + 1))
    rw [Nat.add_sub_add_right, drop_eraseIdx_ge t i k (Nat.le_of_succ_le_succ h)]

theorem eraseIdx_take_last {α : Type} (l : List α) (k : Nat) :
    (l.take (k + 1)).eraseIdx k = l.take k := by
  rw [← take_eraseIdx_le l k k (Nat.le_refl k), take_eraseIdx_ge l k k (Nat.le_refl k)]

theorem drop_eraseIdx_zero {α : Type} : ∀ (l : List α) (k : Nat),
    (l.drop k).eraseIdx 0 = l.drop (k + 1)
  | [], _ => by simp
  | _ :: _, 0 => rfl
  | _ :: t, k + 1 => drop_eraseIdx_zero t k

theorem take_take_front {α : Type} : ∀ (l : List α) (p q : Nat),
    (l.take (p + q + 1)).take (p + 1) = l.take (p + 1)
  | [], _, _ => rfl
  | x :: t, 0, q => by
    show x :: (t.take (q)).take 0 = x :: t.take 0
    rfl
  | x :: t, p + 1, q => by
    have e : p + 1 + q + 1 = (p + q + 1) + 1 := by omega
    rw [e]
    show x :: (t.take (p + q + 1)).take (p + 1) = x :: t.take (p + 1)
    rw [take_take_front t p q]

theorem drop_take_mid {α : Type} : ∀ (l : List α) (p q : Nat),
    (l.take (p + q + 1)).drop p = (l.drop p).take (q + 1)
  | [], _, _ => by simp
  | x :: t, 0, q => by rw [Nat.zero_add]; rfl
  | x :: t, p + 1, q => by
    have e : p + 1 + q + 1 = (p + q + 1) + 1 := by omega
    rw [e]
    exact drop_take_mid t p q

theorem drop_drop_add {α : Type} : ∀ (l : List α) (p q : Nat),
    l.drop (p + q) = (l.drop p).drop q
  | l, 0, q => by rw [Nat.zero_add]; rfl
  | [], _ + 1, q => by cases q <;> rfl
  | _ :: t, p + 1, q => by
    rw [Nat.succ_add]
    exact drop_drop_add t p q

theorem take_of_length_le {α : Type} : ∀ (l : List α) (n : Nat), l.length ≤ n → l.take n = l
  | [], _, _ => by cases ‹Nat› <;> rfl
  | _ :: _, 0, h => absurd h (by simp)
  | x :: t, n + 1, h => by
    show x :: t.take n = x :: t
    rw [take_of_length_le t n (by simp at h; omega)]

/-! ## 3. Alexander-Whitney cup and the full coboundary over any ring -/

section Cup
open AddCommGrp NCRing
variable {R : Type} [NCRing R]

/-- Alexander-Whitney cup with front degree `p`: front face `σ[0..p]`, back face `σ[p..]`. -/
def cup (p : Nat) (f g : List Nat → R) : List Nat → R :=
  fun σ => f (σ.take (p + 1)) * g (σ.drop p)

/-- Full simplicial coboundary from degree `p`: alternating sum over all `p + 2` deletions. -/
def cob (p : Nat) (f : List Nat → R) : List Nat → R :=
  fun σ => isum (p + 1 + 1) (fun i => sg i (f (σ.eraseIdx i)))

theorem cob_cup (p q : Nat) (f g : List Nat → R) :
    cob (p + q) (cup p f g) = cup (p + 1) (cob p f) g + sg p (cup p f (cob q g)) := by
  funext σ
  rw [fadd_apply, sg_apply]
  show isum (p + q + 1 + 1)
      (fun i => sg i (f ((σ.eraseIdx i).take (p + 1)) * g ((σ.eraseIdx i).drop p))) =
    isum (p + 1 + 1) (fun i => sg i (f ((σ.take (p + 1 + 1)).eraseIdx i))) * g (σ.drop (p + 1)) +
    sg p (f (σ.take (p + 1)) * isum (q + 1 + 1) (fun j => sg j (g ((σ.drop p).eraseIdx j))))
  have e : p + q + 1 + 1 = (p + 1) + (q + 1) := by omega
  rw [e, isum_split]
  rw [isum_congr (p + 1) _
    (fun i => sg i (f ((σ.take (p + 1 + 1)).eraseIdx i) * g (σ.drop (p + 1)))) (by
      intro i hi
      rw [take_eraseIdx_le σ i (p + 1) (by omega), drop_eraseIdx_le σ i p (by omega)])]
  rw [isum_congr (q + 1) _
    (fun j => sg (p + 1 + j) (f (σ.take (p + 1)) * g ((σ.drop p).eraseIdx (j + 1)))) (by
      intro j _
      show sg (p + 1 + j) (f ((σ.eraseIdx (p + 1 + j)).take (p + 1)) *
        g ((σ.eraseIdx (p + 1 + j)).drop p)) = _
      rw [take_eraseIdx_ge σ (p + 1 + j) (p + 1) (by omega),
        drop_eraseIdx_ge σ (p + 1 + j) p (by omega)]
      have : p + 1 + j - p = j + 1 := by omega
      rw [this])]
  have R1 : isum (p + 1 + 1) (fun i => sg i (f ((σ.take (p + 1 + 1)).eraseIdx i))) *
      g (σ.drop (p + 1)) =
      isum (p + 1) (fun i => sg i (f ((σ.take (p + 1 + 1)).eraseIdx i) * g (σ.drop (p + 1)))) +
      sg (p + 1) (f (σ.take (p + 1)) * g (σ.drop (p + 1))) := by
    show (isum (p + 1) (fun i => sg i (f ((σ.take (p + 1 + 1)).eraseIdx i))) +
      sg (p + 1) (f ((σ.take (p + 1 + 1)).eraseIdx (p + 1)))) * g (σ.drop (p + 1)) = _
    rw [add_mul, isum_mul, eraseIdx_take_last, sg_mul]
    congr 1
    apply isum_congr; intro i _; rw [sg_mul]
  have R2 : sg p (f (σ.take (p + 1)) *
      isum (q + 1 + 1) (fun j => sg j (g ((σ.drop p).eraseIdx j)))) =
      sg p (f (σ.take (p + 1)) * g (σ.drop (p + 1))) +
      isum (q + 1) (fun j => sg (p + 1 + j) (f (σ.take (p + 1)) *
        g ((σ.drop p).eraseIdx (j + 1)))) := by
    rw [isum_shift (q + 1), mul_add, sg_add_distrib, mul_isum, isum_sg]
    congr 1
    · show sg p (f (σ.take (p + 1)) * sg 0 (g ((σ.drop p).eraseIdx 0))) = _
      rw [drop_eraseIdx_zero]; rfl
    · apply isum_congr; intro j _
      rw [mul_sg, ← sg_add]
      have : p + (j + 1) = p + 1 + j := by omega
      rw [this]
  rw [R1, R2, sg_succ, add_assoc, ← add_assoc (-(sg p _)), neg_add_cancel, zero_add]

/-- Unfolding the cup at a list. -/
private theorem cup_apply (p : Nat) (f g : List Nat → R) (σ : List Nat) :
    cup p f g σ = f (σ.take (p + 1)) * g (σ.drop p) := rfl

end Cup

/-! ## 4. Interior differential, curvature and Bianchi over any ring -/

section DGA
open AddCommGrp NCRing
variable {R : Type} [NCRing R]

local notation "𝟎" => (AddCommGrp.zero : R)

/-- Interior differential from degree `p`: alternating sum over the interior deletions
`1..p` of a list with `p + 2` vertices (endpoints kept). -/
def bint (p : Nat) (f : List Nat → R) : List Nat → R :=
  fun σ => isum p (fun k => sg (k + 1) (f (σ.eraseIdx (k + 1))))

theorem cup_add_left (p : Nat) (f₁ f₂ g : List Nat → R) :
    cup p (f₁ + f₂) g = cup p f₁ g + cup p f₂ g :=
  funext fun σ => add_mul (f₁ (σ.take (p + 1))) (f₂ (σ.take (p + 1))) (g (σ.drop p))
theorem cup_add_right (p : Nat) (f g₁ g₂ : List Nat → R) :
    cup p f (g₁ + g₂) = cup p f g₁ + cup p f g₂ :=
  funext fun σ => mul_add (f (σ.take (p + 1))) (g₁ (σ.drop p)) (g₂ (σ.drop p))
theorem cup_neg_left (p : Nat) (f g : List Nat → R) : cup p (-f) g = -(cup p f g) :=
  funext fun σ => neg_mul (f (σ.take (p + 1))) (g (σ.drop p))
theorem cup_neg_right (p : Nat) (f g : List Nat → R) : cup p f (-g) = -(cup p f g) :=
  funext fun σ => mul_neg (f (σ.take (p + 1))) (g (σ.drop p))
theorem cup_sg_left (p i : Nat) (f g : List Nat → R) : cup p (sg i f) g = sg i (cup p f g) := by
  funext σ; rw [sg_apply, cup_apply, cup_apply, sg_apply, sg_mul]
theorem cup_sg_right (p i : Nat) (f g : List Nat → R) : cup p f (sg i g) = sg i (cup p f g) := by
  funext σ; rw [sg_apply, cup_apply, cup_apply, sg_apply, mul_sg]

theorem bint_add (p : Nat) (f g : List Nat → R) : bint p (f + g) = bint p f + bint p g := by
  funext σ
  show isum p (fun k => sg (k + 1) (f (σ.eraseIdx (k + 1)) + g (σ.eraseIdx (k + 1)))) = _
  simp only [sg_add_distrib]
  exact isum_add p _ _
theorem bint_neg (p : Nat) (f : List Nat → R) : bint p (-f) = -(bint p f) := by
  funext σ
  show isum p (fun k => sg (k + 1) (-(f (σ.eraseIdx (k + 1))))) = _
  simp only [sg_neg]
  exact isum_neg p _
theorem bint_sg (p i : Nat) (f : List Nat → R) : bint p (sg i f) = sg i (bint p f) := by
  funext σ
  rw [sg_apply]
  show isum p (fun k => sg (k + 1) ((sg i f) (σ.eraseIdx (k + 1)))) = _
  simp only [sg_apply]
  show _ = sg i (isum p (fun k => sg (k + 1) (f (σ.eraseIdx (k + 1)))))
  rw [isum_sg]
  apply isum_congr; intro k _
  rw [← sg_add, ← sg_add, Nat.add_comm]

/-- The interior differential in degree one on a triple is `(b A)[u, v, w] = -A[u, w]`, the
TFQM convention. -/
example (A : List Nat → R) (u v w : Nat) : bint 1 A [u, v, w] = 𝟎 + -(A [u, w]) := rfl

theorem cup_assoc (p q : Nat) (f g h : List Nat → R) :
    cup (p + q) (cup p f g) h = cup p f (cup q g h) := by
  funext σ
  show f ((σ.take (p + q + 1)).take (p + 1)) * g ((σ.take (p + q + 1)).drop p) *
      h (σ.drop (p + q)) = f (σ.take (p + 1)) * (g ((σ.drop p).take (q + 1)) *
      h ((σ.drop p).drop q))
  rw [take_take_front, drop_take_mid, drop_drop_add, mul_assoc]

theorem cup_unit_left (f : List Nat → R) : cup 0 (fun _ => NCRing.one) f = f := by
  funext σ; exact one_mul (f σ)

theorem cup_unit_right (p : Nat) (f : List Nat → R) (σ : List Nat) (h : σ.length = p + 1) :
    cup p f (fun _ => NCRing.one) σ = f σ := by
  rw [cup_apply, mul_one, take_of_length_le σ (p + 1) (Nat.le_of_eq h)]

theorem isum_rect_cancel (n : Nat) (F : Nat → Nat → R)
    (h : ∀ k m, m < k → k ≤ n → F k m = -(F m (k - 1))) :
    isum (n + 1) (fun k => isum n (fun m => F k m)) = 𝟎 := by
  induction n with
  | zero => exact zero_add _
  | succ n ih =>
    have ih' := ih (fun k m hmk hkn => h k m hmk (Nat.le_succ_of_le hkn))
    show isum (n + 1) (fun k => isum n (fun m => F k m) + F k n) +
      isum (n + 1) (fun m => F (n + 1) m) = 𝟎
    rw [isum_add, ih', zero_add,
      isum_congr (n + 1) (fun m => F (n + 1) m) (fun m => -(F m n)) (fun m hm => by
        rw [h (n + 1) m hm (Nat.le_refl _)]; rfl),
      isum_neg, add_neg_cancel]

theorem bint_bint (p : Nat) (f : List Nat → R) :
    bint (p + 1) (bint p f) = (AddCommGrp.zero : List Nat → R) := by
  funext σ
  show isum (p + 1) (fun k => sg (k + 1)
    (isum p (fun m => sg (m + 1) (f ((σ.eraseIdx (k + 1)).eraseIdx (m + 1)))))) = 𝟎
  simp only [isum_sg]
  apply isum_rect_cancel p
  intro k m hmk _
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  show sg (k' + 1 + 1) (sg (m + 1) (f ((σ.eraseIdx (k' + 1 + 1)).eraseIdx (m + 1)))) =
    -(sg (m + 1) (sg (k' + 1 - 1 + 1) (f ((σ.eraseIdx (m + 1)).eraseIdx (k' + 1 - 1 + 1)))))
  rw [Nat.add_sub_cancel,
    WitnessedDifference.GeneralBoundaryCancellation.eraseIdx_swap σ (m + 1) (k' + 1 + 1) (by omega),
    Nat.add_sub_cancel, ← sg_add, ← sg_add, ← sg_succ]
  have : k' + 1 + 1 + (m + 1) = m + 1 + (k' + 1) + 1 := by omega
  rw [this]

theorem bint_cup (p q : Nat) (f g : List Nat → R) :
    bint (p + q) (cup p f g) = cup (p + 1) (bint p f) g + sg p (cup p f (bint q g)) := by
  funext σ
  rw [fadd_apply, sg_apply]
  show isum (p + q) (fun k => sg (k + 1) (f ((σ.eraseIdx (k + 1)).take (p + 1)) *
      g ((σ.eraseIdx (k + 1)).drop p))) =
    isum p (fun k => sg (k + 1) (f ((σ.take (p + 1 + 1)).eraseIdx (k + 1)))) *
      g (σ.drop (p + 1)) +
    sg p (f (σ.take (p + 1)) * isum q (fun j => sg (j + 1) (g ((σ.drop p).eraseIdx (j + 1)))))
  rw [isum_split, isum_mul, mul_isum, isum_sg]
  congr 1
  · apply isum_congr; intro k hk
    rw [take_eraseIdx_le σ (k + 1) (p + 1) (by omega), drop_eraseIdx_le σ (k + 1) p (by omega),
      sg_mul]
  · apply isum_congr; intro j _
    show sg (p + j + 1) (f ((σ.eraseIdx (p + j + 1)).take (p + 1)) *
      g ((σ.eraseIdx (p + j + 1)).drop p)) = _
    rw [take_eraseIdx_ge σ (p + j + 1) (p + 1) (by omega),
      drop_eraseIdx_ge σ (p + j + 1) p (by omega), mul_sg, ← sg_add]
    have : p + j + 1 - p = j + 1 := by omega
    rw [this]; rfl

end DGA

section Curved
open AddCommGrp NCRing
variable {R : Type} [NCRing R]

/-- Covariant differential from degree `p`: `d_A f = A ∪ f + b f - (-1)^p f ∪ A`. -/
def covD (p : Nat) (A f : List Nat → R) : List Nat → R :=
  cup 1 A f + bint p f + -(sg p (cup p f A))

/-- Curvature of a 1-cochain: `K = b A + A ∪ A`. -/
def curv (A : List Nat → R) : List Nat → R := bint 1 A + cup 1 A A

theorem covD_sq (p : Nat) (A f : List Nat → R) :
    covD (p + 1) A (covD p A f) = cup 2 (curv A) f + -(cup p f (curv A)) := by
  have a1 : cup 2 (cup 1 A A) f = cup 1 A (cup 1 A f) := cup_assoc 1 1 A A f
  have a2 : cup (p + 1) (cup 1 A f) A = cup 1 A (cup p f A) := by
    have := cup_assoc 1 p A f A; rwa [Nat.add_comm 1 p] at this
  have a3 : cup (p + 1) (cup p f A) A = cup p f (cup 1 A A) := cup_assoc p 1 f A A
  have l1 : bint (p + 1) (cup 1 A f) = cup 2 (bint 1 A) f + sg 1 (cup 1 A (bint p f)) := by
    have := bint_cup 1 p A f; rwa [Nat.add_comm 1 p] at this
  have l2 : bint (p + 1) (cup p f A) = cup (p + 1) (bint p f) A + sg p (cup p f (bint 1 A)) :=
    bint_cup p 1 f A
  unfold covD curv
  simp only [cup_add_left, cup_add_right, cup_neg_left, cup_neg_right, cup_sg_left, cup_sg_right,
    bint_add, bint_neg, bint_sg, bint_bint, a1, a2, a3, l1, l2, sg_succ, sg_zero, sg_sg,
    sg_add_distrib, sg_neg, neg_add, neg_neg, add_zero]
  generalize cup 1 A (cup 1 A f) = x1
  generalize cup 1 A (bint p f) = x2
  generalize cup 1 A (cup p f A) = x3
  generalize cup 2 (bint 1 A) f = x4
  generalize cup (p + 1) (bint p f) A = x5
  generalize cup p f (bint 1 A) = x6
  generalize cup p f (cup 1 A A) = x7
  calc _ = (x4 + x1 + (-x6 + -x7)) + ((x2 + -x2) + (sg p x3 + -sg p x3) + (sg p x5 + -sg p x5)) := by
        ac_rfl
    _ = _ := by simp only [add_neg_cancel, add_zero]

/-- Bianchi identity in every degree-one setting: `d_A K = b K + A ∪ K - K ∪ A = 0`. -/
theorem bianchi (A : List Nat → R) : covD 2 A (curv A) = (AddCommGrp.zero : List Nat → R) := by
  have a1 : cup 2 (cup 1 A A) A = cup 1 A (cup 1 A A) := cup_assoc 1 1 A A A
  have l1 : bint 2 (cup 1 A A) = cup 2 (bint 1 A) A + sg 1 (cup 1 A (bint 1 A)) :=
    bint_cup 1 1 A A
  have l0 : bint 2 (bint 1 A) = (AddCommGrp.zero : List Nat → R) := bint_bint 1 A
  unfold covD curv
  simp only [cup_add_left, cup_add_right, bint_add, l0, l1, a1, sg_two, sg_one, neg_add,
    zero_add]
  generalize cup 1 A (bint 1 A) = y1
  generalize cup 1 A (cup 1 A A) = y2
  generalize cup 2 (bint 1 A) A = y3
  calc _ = (y1 + -y1) + (y2 + -y2) + (y3 + -y3) := by ac_rfl
    _ = _ := by simp only [add_neg_cancel, add_zero]

/-- The covariant differential is a graded derivation of the cup product. -/
theorem covD_cup (p q : Nat) (A f g : List Nat → R) :
    covD (p + q) A (cup p f g) = cup (p + 1) (covD p A f) g + sg p (cup p f (covD q A g)) := by
  have a1 : cup (p + 1) (cup 1 A f) g = cup 1 A (cup p f g) := by
    have := cup_assoc 1 p A f g; rwa [Nat.add_comm 1 p] at this
  have a2 : cup (p + 1) (cup p f A) g = cup p f (cup 1 A g) := cup_assoc p 1 f A g
  have a3 : cup (p + q) (cup p f g) A = cup p f (cup q g A) := cup_assoc p q f g A
  unfold covD
  simp only [cup_add_left, cup_add_right, cup_neg_left, cup_neg_right, cup_sg_left, cup_sg_right,
    bint_cup, a1, a2, a3, sg_add, sg_add_distrib, sg_neg]
  generalize cup 1 A (cup p f g) = z1
  generalize cup (p + 1) (bint p f) g = z2
  generalize sg p (cup p f (bint q g)) = z3
  generalize cup p f (cup 1 A g) = z4
  generalize sg p (sg q (cup p f (cup q g A))) = z5
  calc _ = z1 + z2 + z3 + -z5 := by ac_rfl
    _ = z1 + z2 + z3 + -z5 + (-sg p z4 + sg p z4) := by rw [neg_add_cancel, add_zero]
    _ = _ := by ac_rfl

/-- Curvature of a flat part plus a residual keeps both mixed terms. -/
theorem curv_flat_residual (F r : List Nat → R) (hF : curv F = (AddCommGrp.zero : List Nat → R)) :
    curv (F + r) = cup 1 F r + cup 1 r F + cup 1 r r + bint 1 r := by
  have e : curv (F + r) = curv F + (cup 1 F r + cup 1 r F + cup 1 r r + bint 1 r) := by
    unfold curv
    simp only [bint_add, cup_add_left, cup_add_right]
    ac_rfl
  rw [e, hF, zero_add]

end Curved

/-! ## 5. The field F2, the F2 cup Leibniz rule, and fixtures over F2 and Int -/

/-- The field with two elements, carried by `Bool` with xor and and. -/
def F2 : Type := Bool

instance : DecidableEq F2 := inferInstanceAs (DecidableEq Bool)

instance f2Ring : NCRing F2 where
  add a b := Bool.xor a b
  neg a := a
  mul a b := Bool.and a b
  zero := false
  one := true
  add_assoc := (by decide : ∀ a b c : Bool, ((a ^^ b) ^^ c) = (a ^^ (b ^^ c)))
  add_comm := (by decide : ∀ a b : Bool, (a ^^ b) = (b ^^ a))
  zero_add := (by decide : ∀ a : Bool, (false ^^ a) = a)
  neg_add_cancel := (by decide : ∀ a : Bool, (a ^^ a) = false)
  mul_assoc := (by decide : ∀ a b c : Bool, (a && b && c) = (a && (b && c)))
  one_mul := (by decide : ∀ a : Bool, (true && a) = a)
  mul_one := (by decide : ∀ a : Bool, (a && true) = a)
  mul_add := (by decide : ∀ a b c : Bool, (a && (b ^^ c)) = ((a && b) ^^ (a && c)))
  add_mul := (by decide : ∀ a b c : Bool, ((a ^^ b) && c) = ((a && c) ^^ (b && c)))

theorem f2_sg (i : Nat) (x : F2) : AddCommGrp.sg i x = x := by
  unfold AddCommGrp.sg; by_cases h : i % 2 = 0
  · rw [if_pos h]
  · rw [if_neg h]; rfl

/-- Over F2 the coboundary is the plain xor over all deletions. -/
theorem f2_cob_apply (p : Nat) (f : List Nat → F2) (σ : List Nat) :
    cob p f σ = AddCommGrp.isum (p + 1 + 1) (fun i => f (σ.eraseIdx i)) := by
  unfold cob
  apply AddCommGrp.isum_congr; intro i _; exact f2_sg i _

/-- The F2 Leibniz rule for the Alexander-Whitney cup, in every pair of degrees. -/
theorem f2_cup_leibniz (p q : Nat) (f g : List Nat → F2) :
    cob (p + q) (cup p f g) = cup (p + 1) (cob p f) g + cup p f (cob q g) := by
  rw [cob_cup]
  congr 1
  funext σ
  rw [AddCommGrp.sg_apply, f2_sg]

/-- The underlying bit of an F2 value. -/
def F2.val (x : F2) : Bool := x

/-- Indicator cochain of one ordered simplex, valued in F2. -/
def ind (s : List Nat) : List Nat → F2 := fun t => decide (t = s)

/-- On `Δ²`, `[01] ∪ [12] ≠ [12] ∪ [01]`: the cup is not commutative on cochains. -/
theorem f2_cup_not_commutative :
    F2.val (cup 1 (ind [0, 1]) (ind [1, 2]) [0, 1, 2]) = true ∧
      F2.val (cup 1 (ind [1, 2]) (ind [0, 1]) [0, 1, 2]) = false := by decide

/-- The integers as a ring, used only as a local instance for fixtures. -/
def intRing : NCRing Int where
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  zero := 0
  one := 1
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  neg_add_cancel := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  mul_add := Int.mul_add
  add_mul := Int.add_mul

section IntFixtures
attribute [local instance] intRing

/-- Integer indicator cochain of one ordered simplex. -/
def zind (s : List Nat) : List Nat → Int := fun t => if t = s then 1 else 0

/-- A non-flat connection: `A = [02]` has `K[0, 1, 2] = -1`. -/
theorem curv_nonzero_fixture : curv (zind [0, 2]) [0, 1, 2] = -1 := by decide

/-- The constant connection `A = 1` is flat on a triple. -/
theorem curv_constant_flat_fixture : curv (fun _ => (1 : Int)) [0, 1, 2] = 0 := by decide

/-- `d_A² f ≠ 0` for `A = [02]`, `f = [23]`: the curvature identity is not vacuous. -/
theorem covD_sq_nonzero_fixture :
    covD 2 (zind [0, 2]) (covD 1 (zind [0, 2]) (zind [2, 3])) [0, 1, 2, 3] = -1 := by decide

/-- Over Int the sign `(-1)^p` in the Leibniz rule is needed: for `p = q = 1` the unsigned
sum differs from the coboundary of the cup. -/
theorem leibniz_sign_needed :
    cob 2 (cup 1 (zind [0, 1]) (zind [1, 3])) [0, 1, 2, 3] = 1 ∧
      cup 2 (cob 1 (zind [0, 1])) (zind [1, 3]) [0, 1, 2, 3] +
        cup 1 (zind [0, 1]) (cob 1 (zind [1, 3])) [0, 1, 2, 3] = -1 := by decide

end IntFixtures

/-! ## 6. Group cocycles on Z2 with trivial Z2 coefficients -/

/-- Group coboundary of a 1-cochain on `Z2 = (Bool, xor)`. -/
def gd1 (f : Bool → Bool) (a b : Bool) : Bool := f b ^^ f (a ^^ b) ^^ f a
/-- Group coboundary of a 2-cochain. -/
def gd2 (s : Bool → Bool → Bool) (a b c : Bool) : Bool :=
  s b c ^^ s (a ^^ b) c ^^ s a (b ^^ c) ^^ s a b
/-- Group coboundary of a 3-cochain. -/
def gd3 (w : Bool → Bool → Bool → Bool) (a b c d : Bool) : Bool :=
  w b c d ^^ w (a ^^ b) c d ^^ w a (b ^^ c) d ^^ w a b (c ^^ d) ^^ w a b c

/-- `σ(a, b) = ab` is a normalized 2-cocycle. -/
theorem and_cocycle :
    (∀ a b c : Bool, gd2 (fun a b => a && b) a b c = false) ∧
      ∀ a : Bool, (false && a) = false ∧ (a && false) = false := by decide

/-- `σ(a, b) = ab` is not the coboundary of any 1-cochain, normalized or not. -/
theorem and_not_coboundary : ∀ f : Bool → Bool, ¬ ∀ a b, gd1 f a b = (a && b) := by
  intro f h
  have h1 : (f true ^^ f false ^^ f true) = true := h true true
  have h0 : (f false ^^ f false ^^ f false) = false := h false false
  revert h1 h0
  generalize f true = x
  generalize f false = y
  revert x y
  decide

/-- `ω(a, b, c) = abc` is a normalized 3-cocycle. -/
theorem and3_cocycle :
    (∀ a b c d : Bool, gd3 (fun a b c => a && b && c) a b c d = false) ∧
      ∀ a b : Bool, (false && a && b) = false ∧ (a && false && b) = false ∧
        (a && b && false) = false := by decide

/-- `ω(a, b, c) = abc` is not the coboundary of any 2-cochain, normalized or not: the
values at `(1,1,1)`, `(0,1,1)` and `(1,1,0)` are inconsistent. -/
theorem and3_not_coboundary :
    ∀ s : Bool → Bool → Bool, ¬ ∀ a b c, gd2 s a b c = (a && b && c) := by
  intro s h
  have h1 : (s true true ^^ s false true ^^ s true false ^^ s true true) = true :=
    h true true true
  have h2 : (s true true ^^ s true true ^^ s false false ^^ s false true) = false :=
    h false true true
  have h3 : (s true false ^^ s false false ^^ s true true ^^ s true true) = false :=
    h true true false
  revert h1 h2 h3
  generalize s true true = x
  generalize s false true = y
  generalize s true false = z
  generalize s false false = w
  revert x y z w
  decide

/-- Negative fixture: `σ(a, b) = a` fails the cocycle identity, so the check is not vacuous. -/
theorem proj_not_cocycle : gd2 (fun a _ => a) true false false = true := by decide

/-! ## 7. Z/n balance on graphs with a closed-walk witness, and the gauge torsor -/

/-- An edge `u -> v` carrying an integer phase read modulo `n`. -/
structure ZEdge where
  u : Nat
  v : Nat
  θ : Int
  deriving DecidableEq

structure ZStep where
  e : ZEdge
  fwd : Bool
  deriving DecidableEq

def ZStep.src (s : ZStep) : Nat := if s.fwd then s.e.u else s.e.v
def ZStep.dst (s : ZStep) : Nat := if s.fwd then s.e.v else s.e.u
def ZStep.ph (s : ZStep) : Int := if s.fwd then s.e.θ else -s.e.θ

def zwalk : Nat → Nat → List ZStep → Bool
  | a, b, [] => a == b
  | a, b, s :: t => s.src == a && zwalk s.dst b t

def zphase : List ZStep → Int
  | [] => 0
  | s :: t => s.ph + zphase t

def zrev : List ZStep → List ZStep
  | [] => []
  | s :: t => zrev t ++ [{ e := s.e, fwd := !s.fwd }]

def ZOnGraph (es : List ZEdge) (w : List ZStep) : Prop := ∀ s ∈ w, s.e ∈ es
instance (es : List ZEdge) (w : List ZStep) : Decidable (ZOnGraph es w) := by
  unfold ZOnGraph
  infer_instance
/-- A Z/n gauge: `f v - f u = θ (mod n)` on every edge. -/
def ZGauge (n : Int) (es : List ZEdge) (f : Nat → Int) : Prop :=
  ∀ e ∈ es, n ∣ f e.v - f e.u - e.θ
/-- Every closed walk on the graph has phase sum zero modulo `n`. -/
def ZeroClosed (n : Int) (es : List ZEdge) : Prop :=
  ∀ a w, ZOnGraph es w → zwalk a a w = true → n ∣ zphase w
def ZOccurs (es : List ZEdge) (v : Nat) : Prop := ∃ e ∈ es, e.u = v ∨ e.v = v
/-- Supplied root map and root walks, one root per component (as `RootPaths`). -/
def ZRootPaths (es : List ZEdge) (rt : Nat → Nat) (path : Nat → List ZStep) : Prop :=
  (∀ e ∈ es, rt e.u = rt e.v) ∧
    ∀ v, ZOccurs es v → ZOnGraph es (path v) ∧ zwalk (rt v) v (path v) = true

theorem zwalk_append : ∀ (w1 w2 : List ZStep) (a m b : Nat),
    zwalk a m w1 = true → zwalk m b w2 = true → zwalk a b (w1 ++ w2) = true := by
  intro w1
  induction w1 with
  | nil =>
    intro w2 a m b h1 h2
    have : a = m := beq_iff_eq.1 h1
    subst this; exact h2
  | cons s t ih =>
    intro w2 a m b h1 h2
    simp only [List.cons_append, zwalk, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, ih w2 _ m b h1.2 h2⟩

theorem zwalk_rev : ∀ (w : List ZStep) (a b : Nat),
    zwalk a b w = true → zwalk b a (zrev w) = true := by
  intro w
  induction w with
  | nil =>
    intro a b h
    have : a = b := beq_iff_eq.1 h
    subst this; exact beq_iff_eq.2 rfl
  | cons s t ih =>
    intro a b h
    simp only [zwalk, Bool.and_eq_true] at h
    have h1 : s.src = a := beq_iff_eq.1 h.1
    refine zwalk_append (zrev t) _ b s.dst a (ih _ b h.2) ?_
    simp only [zwalk, Bool.and_eq_true]
    refine ⟨beq_iff_eq.2 ?_, beq_iff_eq.2 ?_⟩
    · cases s with | mk e f => cases f <;> rfl
    · rw [← h1]; cases s with | mk e f => cases f <;> rfl

theorem zonGraph_rev (es : List ZEdge) : ∀ w, ZOnGraph es w → ZOnGraph es (zrev w) := by
  intro w
  induction w with
  | nil => intro _ s hs; simp [zrev] at hs
  | cons x t ih =>
    intro h s hs
    rcases List.mem_append.1 hs with h1 | h1
    · exact ih (fun s' hs' => h s' (List.mem_cons_of_mem _ hs')) s h1
    · have : s = { e := x.e, fwd := !x.fwd } := List.mem_singleton.1 h1
      subst this
      exact h x (List.mem_cons_self ..)

theorem zphase_append : ∀ w1 w2 : List ZStep, zphase (w1 ++ w2) = zphase w1 + zphase w2 := by
  intro w1 w2
  induction w1 with
  | nil => simp [zphase]
  | cons s t ih => simp only [List.cons_append, zphase, ih]; omega

theorem zphase_rev : ∀ w : List ZStep, zphase (zrev w) = -zphase w := by
  intro w
  induction w with
  | nil => rfl
  | cons s t ih =>
    rw [zrev, zphase_append, ih]
    cases s with
    | mk e f => cases f <;> simp [zphase, ZStep.ph] <;> omega

/-- Necessity: along any walk from `a` to `b`, a gauge gives `f b - f a = phase (mod n)`. -/
theorem zgauge_walk (n : Int) (es : List ZEdge) (f : Nat → Int) (hg : ZGauge n es f) :
    ∀ (w : List ZStep) (a b : Nat), ZOnGraph es w → zwalk a b w = true →
      n ∣ f b - f a - zphase w := by
  intro w
  induction w with
  | nil =>
    intro a b _ h
    have := beq_iff_eq.1 h
    subst this
    exact ⟨0, by simp [zphase]⟩
  | cons s t ih =>
    intro a b hon h
    simp only [zwalk, Bool.and_eq_true] at h
    have hsrc : s.src = a := beq_iff_eq.1 h.1
    have hs := hg s.e (hon s (List.mem_cons_self ..))
    have h2 := ih s.dst b (fun x hx => hon x (List.mem_cons_of_mem _ hx)) h.2
    subst hsrc
    cases s with
    | mk e fw =>
      cases fw
      · have h2' : n ∣ f b - f e.u - zphase t := h2
        show n ∣ f b - f e.v - (-e.θ + zphase t)
        have e1 : f b - f e.v - (-e.θ + zphase t) =
            (f b - f e.u - zphase t) + -(f e.v - f e.u - e.θ) := by omega
        rw [e1]
        exact Int.dvd_add h2' (Int.dvd_neg.2 hs)
      · have h2' : n ∣ f b - f e.v - zphase t := h2
        show n ∣ f b - f e.u - (e.θ + zphase t)
        have e1 : f b - f e.u - (e.θ + zphase t) =
            (f b - f e.v - zphase t) + (f e.v - f e.u - e.θ) := by omega
        rw [e1]
        exact Int.dvd_add h2' hs

theorem zero_closed_of_gauge (n : Int) (es : List ZEdge) (f : Nat → Int)
    (hg : ZGauge n es f) : ZeroClosed n es := by
  intro a w hon h
  have := zgauge_walk n es f hg w a a hon h
  have e : f a - f a - zphase w = -zphase w := by omega
  rw [e] at this
  exact Int.dvd_neg.1 this

/-- One closed walk with nonzero phase modulo `n` rules out every Z/n gauge. -/
theorem nonzero_closed_walk_no_gauge (n : Int) (es : List ZEdge) (a : Nat) (w : List ZStep)
    (hon : ZOnGraph es w) (hw : zwalk a a w = true) (hne : ¬ n ∣ zphase w) :
    ¬ ∃ f, ZGauge n es f :=
  fun ⟨f, hg⟩ => hne (zero_closed_of_gauge n es f hg a w hon hw)

/-- The fundamental closed walk of an edge: root walk, the edge, the reversed root walk. -/
def zloop (path : Nat → List ZStep) (e : ZEdge) : List ZStep :=
  path e.u ++ ({ e := e, fwd := true } :: zrev (path e.v))

theorem zedge_loop (es : List ZEdge) (rt : Nat → Nat) (path : Nat → List ZStep)
    (hp : ZRootPaths es rt path) (e : ZEdge) (he : e ∈ es) :
    ZOnGraph es (zloop path e) ∧ zwalk (rt e.u) (rt e.u) (zloop path e) = true ∧
      zphase (zloop path e) = zphase (path e.u) + e.θ - zphase (path e.v) := by
  have hu := hp.2 e.u ⟨e, he, Or.inl rfl⟩
  have hv := hp.2 e.v ⟨e, he, Or.inr rfl⟩
  have hr := hp.1 e he
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    rcases List.mem_append.1 hs with h1 | h1
    · exact hu.1 s h1
    · rcases List.mem_cons.1 h1 with h2 | h2
      · subst h2; exact he
      · exact zonGraph_rev es _ hv.1 s h2
  · apply zwalk_append _ _ (rt e.u) e.u (rt e.u) hu.2
    simp only [zwalk, Bool.and_eq_true]
    refine ⟨beq_iff_eq.2 rfl, ?_⟩
    rw [hr]
    exact zwalk_rev _ _ _ hv.2
  · unfold zloop
    rw [zphase_append]
    simp only [zphase, ZStep.ph, zphase_rev, if_true]
    omega

/-- Gauge or witness: under `ZRootPaths`, the root-walk potential is a Z/n gauge, or some
edge's fundamental closed walk has phase sum not divisible by `n`. -/
theorem zgauge_or_witness (n : Int) (es : List ZEdge) (rt : Nat → Nat) (path : Nat → List ZStep)
    (hp : ZRootPaths es rt path) :
    ZGauge n es (fun v => zphase (path v)) ∨
      ∃ e ∈ es, ZOnGraph es (zloop path e) ∧ zwalk (rt e.u) (rt e.u) (zloop path e) = true ∧
        ¬ n ∣ zphase (zloop path e) := by
  have key : ∀ l : List ZEdge,
      (∀ e ∈ l, ((zphase (path e.v) - zphase (path e.u) - e.θ) % n == 0) = true) ∨
      ∃ e ∈ l, ((zphase (path e.v) - zphase (path e.u) - e.θ) % n == 0) = false := by
    intro l
    induction l with
    | nil => exact Or.inl (fun e he => by simp at he)
    | cons x t ih =>
      cases hx : ((zphase (path x.v) - zphase (path x.u) - x.θ) % n == 0) with
      | true =>
        rcases ih with h | ⟨e, he, h⟩
        · refine Or.inl (fun e he => ?_)
          rcases List.mem_cons.1 he with h2 | h2
          · subst h2; exact hx
          · exact h e h2
        · exact Or.inr ⟨e, List.mem_cons_of_mem _ he, h⟩
      | false => exact Or.inr ⟨x, List.mem_cons_self .., hx⟩
  rcases key es with h | ⟨e, he, h⟩
  · exact Or.inl (fun e he => Int.dvd_iff_emod_eq_zero.2 (beq_iff_eq.1 (h e he)))
  · obtain ⟨h1, h2, h3⟩ := zedge_loop es rt path hp e he
    refine Or.inr ⟨e, he, h1, h2, fun hd => ?_⟩
    rw [h3] at hd
    have hd' : n ∣ zphase (path e.v) - zphase (path e.u) - e.θ := by
      have e1 : zphase (path e.v) - zphase (path e.u) - e.θ =
          -(zphase (path e.u) + e.θ - zphase (path e.v)) := by omega
      rw [e1]; exact Int.dvd_neg.2 hd
    have := Int.dvd_iff_emod_eq_zero.1 hd'
    rw [this] at h
    exact absurd h (by decide)

/-- Z/n balance: under `ZRootPaths`, a gauge exists iff every closed walk sums to 0 mod n. -/
theorem zgauge_iff_zero_closed (n : Int) (es : List ZEdge) (rt : Nat → Nat)
    (path : Nat → List ZStep) (hp : ZRootPaths es rt path) :
    (∃ f, ZGauge n es f) ↔ ZeroClosed n es := by
  constructor
  · exact fun ⟨f, hg⟩ => zero_closed_of_gauge n es f hg
  · intro hz
    rcases zgauge_or_witness n es rt path hp with h | ⟨e, _, h1, h2, h3⟩
    · exact ⟨_, h⟩
    · exact absurd (hz _ _ h1 h2) h3

/-- Torsor: two Z/n gauges differ by one constant (mod n) on each root class. -/
theorem zgauge_torsor (n : Int) (es : List ZEdge) (rt : Nat → Nat) (path : Nat → List ZStep)
    (hp : ZRootPaths es rt path) (f g : Nat → Int) (hf : ZGauge n es f) (hg : ZGauge n es g)
    (v : Nat) (hv : ZOccurs es v) :
    n ∣ (f v - g v) - (f (rt v) - g (rt v)) := by
  obtain ⟨hon, hw⟩ := hp.2 v hv
  have a := zgauge_walk n es f hf _ _ _ hon hw
  have b := zgauge_walk n es g hg _ _ _ hon hw
  have e : (f v - g v) - (f (rt v) - g (rt v)) =
      (f v - f (rt v) - zphase (path v)) - (g v - g (rt v) - zphase (path v)) := by omega
  rw [e]
  exact Int.dvd_sub a b

/-- The torsor acts: a gauge shifted by a constant on each root class is a gauge. -/
theorem zgauge_shift (n : Int) (es : List ZEdge) (rt : Nat → Nat)
    (hrt : ∀ e ∈ es, rt e.u = rt e.v) (f : Nat → Int) (hf : ZGauge n es f) (c : Nat → Int) :
    ZGauge n es (fun v => f v + c (rt v)) := by
  intro e he
  have e1 : f e.v + c (rt e.v) - (f e.u + c (rt e.u)) - e.θ = f e.v - f e.u - e.θ := by
    rw [hrt e he]; omega
  show n ∣ f e.v + c (rt e.v) - (f e.u + c (rt e.u)) - e.θ
  rw [e1]; exact hf e he

/-- The triangle with phases `1, 1, 1`. -/
def zTri : List ZEdge := [⟨0, 1, 1⟩, ⟨1, 2, 1⟩, ⟨2, 0, 1⟩]
def zTriWalk : List ZStep := [⟨⟨0, 1, 1⟩, true⟩, ⟨⟨1, 2, 1⟩, true⟩, ⟨⟨2, 0, 1⟩, true⟩]

/-- The triangle `[1, 1, 1]` is not exact mod 4: its closed walk has phase 3. -/
theorem zTri_mod4_no_gauge : ¬ ∃ f, ZGauge 4 zTri f :=
  nonzero_closed_walk_no_gauge 4 zTri 0 zTriWalk (by decide) (by decide) (by decide)

/-- The same triangle is exact mod 3, with potential `(0, 1, 2)`. -/
theorem zTri_mod3_gauge : ZGauge 3 zTri (fun v => (v : Int)) := by
  intro e he
  simp only [zTri, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> decide

/-- Over Z (`n = 0`) the same triangle has no gauge: the phase 3 is not zero. -/
theorem zTri_integer_no_gauge : ¬ ∃ f, ZGauge 0 zTri f :=
  nonzero_closed_walk_no_gauge 0 zTri 0 zTriWalk (by decide) (by decide) (by decide)

/-- Z/2 torsor over `Bool`, from `SignedGraphBalance.gauge_walk_parity`: two gauges of a signed
graph differ by one constant on each root class. -/
theorem signed_gauge_torsor (es : List SignedGraphBalance.Edge) (rt : Nat → Nat)
    (path : Nat → List SignedGraphBalance.Step) (hp : SignedGraphBalance.RootPaths es rt path)
    (α β : Nat → Bool) (hα : SignedGraphBalance.Gauge es α)
    (hβ : SignedGraphBalance.Gauge es β) (v : Nat) (hv : SignedGraphBalance.Occurs es v) :
    (α v ^^ β v) = (α (rt v) ^^ β (rt v)) := by
  obtain ⟨hon, hw⟩ := hp.2 v hv
  have a := SignedGraphBalance.gauge_walk_parity es α hα _ _ _ hon hw
  have b := SignedGraphBalance.gauge_walk_parity es β hβ _ _ _ hon hw
  rw [a] at b
  revert b
  generalize α v = x; generalize β v = y; generalize α (rt v) = z; generalize β (rt v) = w
  revert x y z w
  decide

/-- The Z/2 torsor acts: flipping a gauge by a constant on each root class gives a gauge. -/
theorem signed_gauge_shift (es : List SignedGraphBalance.Edge) (rt : Nat → Nat)
    (hrt : ∀ e ∈ es, rt e.u = rt e.v) (α : Nat → Bool) (hα : SignedGraphBalance.Gauge es α)
    (κ : Nat → Bool) : SignedGraphBalance.Gauge es (fun v => α v ^^ κ (rt v)) := by
  intro e he
  show ((α e.u ^^ κ (rt e.u)) ^^ (α e.v ^^ κ (rt e.v))) = e.c
  rw [hrt e he, ← hα e he]
  generalize α e.u = x; generalize α e.v = y; generalize κ (rt e.v) = z
  revert x y z
  decide

/-- Negative fixture for the torsor: on the two-loop graph (two root classes) the gauges
`false` and `fun v => v == 1` differ by a non-constant function; it is constant only per class. -/
theorem signed_torsor_per_class_fixture :
    SignedGraphBalance.Gauge SignedGraphBalance.twoLoops (fun _ => false) ∧
      SignedGraphBalance.Gauge SignedGraphBalance.twoLoops (fun v => v == 1) ∧
      ((false ^^ (0 == 1)) ≠ (false ^^ (1 == 1))) := by
  refine ⟨?_, ?_, by decide⟩ <;> (unfold SignedGraphBalance.Gauge SignedGraphBalance.twoLoops; decide)

/-! ## 8. Regge turns in Q/Z on the tetrahedron boundary, and a winding countermodel -/

section Regge
open WitnessedDifference.DiscreteGaussBonnet

/-- Deficits `D` (in units of `1/N` turn) lift the cochain curvature `d1 w` modulo `N`. -/
def LiftsCurvature (N : Int) (w : Cochain1) (D : Cochain2) : Prop :=
  N ∣ D.f012 - (d1 w).f012 ∧ N ∣ D.f013 - (d1 w).f013 ∧
    N ∣ D.f023 - (d1 w).f023 ∧ N ∣ D.f123 - (d1 w).f123

/-- Oriented boundary holonomy is zero in Q/Z: if the deficits lift `d1 w` modulo `N`, the
pairing with the oriented boundary 2-cycle of the tetrahedron is a multiple of `N` (an
integer number of turns). -/
theorem oriented_pairing_integral (N : Int) (w : Cochain1) (D : Cochain2)
    (h : LiftsCurvature N w D) : N ∣ bianchiCycleSum D := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hb := tetrahedral_bianchi_identity w
  have e : bianchiCycleSum D =
      (D.f012 - (d1 w).f012) - (D.f013 - (d1 w).f013) + (D.f023 - (d1 w).f023) -
        (D.f123 - (d1 w).f123) := by
    dsimp [bianchiCycleSum] at hb ⊢
    omega
  rw [e]
  exact Int.dvd_sub (Int.dvd_add (Int.dvd_sub h1 h2) h3) h4

/-- Unsigned sum of the four face deficits. -/
def unsignedSum (D : Cochain2) : Int := D.f012 + D.f013 + D.f023 + D.f123

/-- The connection `w = 1/4` turn on edge `01`, zero elsewhere (quarter-turn units). -/
def quarterConn : Cochain1 := { e01 := 1, e02 := 0, e03 := 0, e12 := 0, e13 := 0, e23 := 0 }
/-- Deficits equal to the curvature representatives `(1/4, 1/4, 0, 0)`. -/
def defRep : Cochain2 := { f012 := 1, f013 := 1, f023 := 0, f123 := 0 }
/-- The integer lift `-3/4` at face `012`. -/
def defLift : Cochain2 := { f012 := -3, f013 := 1, f023 := 0, f123 := 0 }

/-- Fixture: the representative deficits lift the curvature, their oriented pairing is 0,
and their unsigned sum is a half turn (2 quarter turns), not a multiple of a full turn. -/
theorem unsigned_sum_not_quantized :
    LiftsCurvature 4 quarterConn defRep ∧ bianchiCycleSum defRep = 0 ∧
      unsignedSum defRep = 2 ∧ ¬ (4 : Int) ∣ unsignedSum defRep := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, by decide, by decide, by decide⟩ <;> decide

/-- Fixture: the lift `-3/4` keeps the Q/Z holonomy but the oriented pairing is a full turn,
`-4` quarter turns, not `0`. -/
theorem integer_lift_pairing_nonzero :
    LiftsCurvature 4 quarterConn defLift ∧ bianchiCycleSum defLift = -4 ∧
      bianchiCycleSum defLift ≠ 0 := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, by decide, by decide⟩ <;> decide

end Regge

/-- Integer 2 x 2 matrices for planar rotations by quarter turns. -/
structure M2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

def M2.mul (x y : M2) : M2 :=
  ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d, x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩
def M2.one : M2 := ⟨1, 0, 0, 1⟩
/-- The quarter-turn rotation `[[0, -1], [1, 0]]` (cos 0, sin 1). -/
def quarterRot : M2 := ⟨0, -1, 1, 0⟩
/-- Transport around a hinge star of `k` right-angle sectors. -/
def rotPow : Nat → M2
  | 0 => M2.one
  | k + 1 => M2.mul quarterRot (rotPow k)

theorem rotPow_add_four (k : Nat) : rotPow (k + 4) = rotPow k := by
  show M2.mul quarterRot (M2.mul quarterRot (M2.mul quarterRot (M2.mul quarterRot (rotPow k))))
    = rotPow k
  generalize rotPow k = x
  cases x
  simp only [M2.mul, quarterRot, M2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem rotPow_mod (k : Nat) : rotPow k = rotPow (k % 4) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk : k < 4
    · rw [Nat.mod_eq_of_lt hk]
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
      rw [rotPow_add_four, ih j (by omega), Nat.add_mod_right]

/-- The holonomy of `k` quarter-turn sectors determines `k` only modulo 4. -/
theorem holonomy_iff_mod_four (j k : Nat) : rotPow j = rotPow k ↔ j % 4 = k % 4 := by
  rw [rotPow_mod j, rotPow_mod k]
  have hj : j % 4 < 4 := Nat.mod_lt _ (by decide)
  have hk : k % 4 < 4 := Nat.mod_lt _ (by decide)
  generalize j % 4 = x at hj ⊢
  generalize k % 4 = y at hk ⊢
  revert x y
  decide

/-- Deficit, in quarter turns, of a hinge star of `k` right-angle sectors: `4 - k`. -/
def quarterDeficit (k : Nat) : Int := 4 - k

/-- Winding countermodel: 4 and 8 right-angle sectors have the same (trivial) holonomy,
while the deficits are 0 and -4 quarter turns (0 and -1 full turn). -/
theorem holonomy_forgets_winding :
    rotPow 4 = M2.one ∧ rotPow 8 = M2.one ∧ quarterDeficit 4 = 0 ∧ quarterDeficit 8 = -4 := by
  decide

/-! ## 9. Bivectors on the 4-simplex: closure, weighted boundary nilpotency, simplicity -/

structure V4 where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
  deriving DecidableEq

/-- Bivectors in Plücker coordinates `(01, 02, 03, 12, 13, 23)`. -/
structure BV where
  b01 : Int
  b02 : Int
  b03 : Int
  b12 : Int
  b13 : Int
  b23 : Int
  deriving DecidableEq

def V4.sub (p q : V4) : V4 := ⟨p.x0 - q.x0, p.x1 - q.x1, p.x2 - q.x2, p.x3 - q.x3⟩
def wedge (u w : V4) : BV :=
  ⟨u.x0 * w.x1 - u.x1 * w.x0, u.x0 * w.x2 - u.x2 * w.x0, u.x0 * w.x3 - u.x3 * w.x0,
   u.x1 * w.x2 - u.x2 * w.x1, u.x1 * w.x3 - u.x3 * w.x1, u.x2 * w.x3 - u.x3 * w.x2⟩
def BV.add (B C : BV) : BV :=
  ⟨B.b01 + C.b01, B.b02 + C.b02, B.b03 + C.b03, B.b12 + C.b12, B.b13 + C.b13, B.b23 + C.b23⟩
def BV.sub (B C : BV) : BV :=
  ⟨B.b01 - C.b01, B.b02 - C.b02, B.b03 - C.b03, B.b12 - C.b12, B.b13 - C.b13, B.b23 - C.b23⟩
def BV.smul (k : Int) (B : BV) : BV :=
  ⟨k * B.b01, k * B.b02, k * B.b03, k * B.b12, k * B.b13, k * B.b23⟩
def BV.zero : BV := ⟨0, 0, 0, 0, 0, 0⟩
/-- Pfaffian (Plücker quadric): `B ∧ B = 2 pf(B) vol`; `pf B = 0` iff `B` is simple. -/
def pf (B : BV) : Int := B.b01 * B.b23 - B.b02 * B.b13 + B.b03 * B.b12

/-- Face bivector `(x_b - x_a) ∧ (x_c - x_a)` (twice the oriented area bivector). -/
def faceBV (a b c : V4) : BV := wedge (b.sub a) (c.sub a)

macro "cta_ring" : tactic =>
  `(tactic| (simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.sub_eq_add_neg,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero,
    Int.add_zero, Int.zero_add]; try omega))

/-- Every wedge of two vectors is simple: `pf (u ∧ w) = 0` for all integer `u, w`. -/
theorem pf_wedge (u w : V4) : pf (wedge u w) = 0 := by
  cases u; cases w
  simp only [pf, wedge]
  cta_ring

theorem wedge_add_right (u w z : V4) :
    wedge u ⟨w.x0 + z.x0, w.x1 + z.x1, w.x2 + z.x2, w.x3 + z.x3⟩ = (wedge u w).add (wedge u z) := by
  cases u; cases w; cases z
  simp only [wedge, BV.add, BV.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cta_ring

/-- Two bivectors sharing a factor (two triangles sharing an edge) add to a simple bivector. -/
theorem shared_factor_sum_simple (u w z : V4) : pf ((wedge u w).add (wedge u z)) = 0 := by
  rw [← wedge_add_right]; exact pf_wedge _ _

/-- Closure (Gauss constraint) of a tetrahedron with arbitrary integer vertices: the
alternating sum of its four face bivectors is zero. -/
theorem tet_closure (p0 p1 p2 p3 : V4) :
    (((faceBV p1 p2 p3).sub (faceBV p0 p2 p3)).add (faceBV p0 p1 p3)).sub (faceBV p0 p1 p2) =
      BV.zero := by
  cases p0; cases p1; cases p2; cases p3
  simp only [faceBV, wedge, V4.sub, BV.add, BV.sub, BV.zero, BV.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cta_ring

/-- Alternating face sum of the tetrahedron `[a, b, c, d]` for a triangle-valued function. -/
def tetSum (g : Nat → Nat → Nat → Int) (a b c d : Nat) : Int :=
  g b c d - g a c d + g a b d - g a b c

/-- Alternating sum over the five boundary tetrahedra of the 4-simplex `[0..4]`. -/
def pentSum (g : Nat → Nat → Nat → Int) : Int :=
  tetSum g 1 2 3 4 - tetSum g 0 2 3 4 + tetSum g 0 1 3 4 - tetSum g 0 1 2 4 + tetSum g 0 1 2 3

/-- Weighted boundary nilpotency: for any value on the ten triangles (weights included), the
double alternating sum vanishes, since each triangle occurs twice with opposite signs. -/
theorem pent_weighted_zero (g : Nat → Nat → Nat → Int) : pentSum g = 0 := by
  unfold pentSum tetSum; omega

/-- The bivector form: weights `w` on triangles and the face bivectors of any integer
vertices `X`, component by component. -/
theorem weighted_bivector_bianchi (w : Nat → Nat → Nat → Int) (X : Nat → V4) :
    pentSum (fun a b c => (BV.smul (w a b c) (faceBV (X a) (X b) (X c))).b01) = 0 ∧
    pentSum (fun a b c => (BV.smul (w a b c) (faceBV (X a) (X b) (X c))).b02) = 0 ∧
    pentSum (fun a b c => (BV.smul (w a b c) (faceBV (X a) (X b) (X c))).b03) = 0 ∧
    pentSum (fun a b c => (BV.smul (w a b c) (faceBV (X a) (X b) (X c))).b12) = 0 ∧
    pentSum (fun a b c => (BV.smul (w a b c) (faceBV (X a) (X b) (X c))).b13) = 0 ∧
    pentSum (fun a b c => (BV.smul (w a b c) (faceBV (X a) (X b) (X c))).b23) = 0 :=
  ⟨pent_weighted_zero _, pent_weighted_zero _, pent_weighted_zero _, pent_weighted_zero _,
    pent_weighted_zero _, pent_weighted_zero _⟩

/-- Vertices of the coordinate 4-simplex: `0, e1, e2, e3, e4`. -/
def coordV : Nat → V4
  | 1 => ⟨1, 0, 0, 0⟩
  | 2 => ⟨0, 1, 0, 0⟩
  | 3 => ⟨0, 0, 1, 0⟩
  | 4 => ⟨0, 0, 0, 1⟩
  | _ => ⟨0, 0, 0, 0⟩

def hingeBV (h : Nat × Nat × Nat) : BV := faceBV (coordV h.1) (coordV h.2.1) (coordV h.2.2)

/-- The ten triangles (hinges) of the 4-simplex, in lexicographic order. -/
def hinges : List (Nat × Nat × Nat) :=
  [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 3), (0, 2, 4), (0, 3, 4),
   (1, 2, 3), (1, 2, 4), (1, 3, 4), (2, 3, 4)]

/-- Unordered pairs of distinct hinges (45 pairs). -/
def hingePairs : List ((Nat × Nat × Nat) × (Nat × Nat × Nat)) :=
  (List.range 10).flatMap fun i => ((List.range 10).filter (fun j => i < j)).map fun j =>
    (hinges.getD i (0, 0, 0), hinges.getD j (0, 0, 0))

def verts (h : Nat × Nat × Nat) : List Nat := [h.1, h.2.1, h.2.2]
/-- Number of vertices shared by two hinges. -/
def shared (h k : Nat × Nat × Nat) : Nat := ((verts h).filter (fun x => x ∈ verts k)).length

theorem hinge_counts : hinges.length = 10 ∧ hingePairs.length = 45 := by decide

/-- Census: exactly 15 of the 45 hinge pairs have a non-simple sum, and a pair is non-simple
exactly when the two triangles share a single vertex. -/
theorem nonsimple_pair_census :
    (hingePairs.filter (fun p => pf ((hingeBV p.1).add (hingeBV p.2)) != 0)).length = 15 ∧
      ∀ p ∈ hingePairs, (pf ((hingeBV p.1).add (hingeBV p.2)) ≠ 0 ↔ shared p.1 p.2 = 1) := by
  decide

/-- The opposite hinges `[0,1,2]` and `[0,3,4]` have Pfaffian 1. -/
theorem opposite_hinges_pf : pf ((hingeBV (0, 1, 2)).add (hingeBV (0, 3, 4))) = 1 := by decide

/-- Within one boundary tetrahedron every pair of faces shares an edge, so every pair sum is
simple. -/
theorem intra_tet_pairs_simple :
    ∀ p ∈ hingePairs, shared p.1 p.2 = 2 → pf ((hingeBV p.1).add (hingeBV p.2)) = 0 := by
  decide

end WitnessedDifference.CochainTorsionFixtures
