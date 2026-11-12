import WitnessedDifference.Interference
import WitnessedDifference.FiniteHermitianization
import OmegaCodex.Bridge
import LocalGlobalObstruction

/-!
# Born power rule, trace form and readout selection

Core-only reconstruction, from the statements, of these sources.

TFQM@127b1519ded2786543d727ecb666dcdf079c1795:
- `dag/derivations/10_finite_qm_core/tfq_1012_fq_power_rule_p2_selection.md`,
  `code/python/src/qm/structure_exact.py` (power rule, frame witness);
- `dag/derivations/10_finite_qm_core/sources/finite_quantum_mechanics_proofs.md`
  sections 2.1 and 2.2 (Sorkin term of `α t² + β t⁴`);
- `code/python/src/qm/born_effect_valuation.py`, `code/rust/src/qm/born_effect_valuation.rs`,
  `code/python/src/qm/born_hermitian_valuation.py`,
  `code/rust/src/qm/born_hermitian_valuation.rs`, `code/rust/src/qm/campaigns/busch_effects.rs`
  (effect-additive trace form, cubic countermodel);
- `dag/derivations/08_l1_to_l2/tfq_1001_l1_imp_sector_symmetry_law.md`,
  `lean4/L1SectorSymmetry.lean`, `lean4/SectorFormUniqueness.lean`,
  `code/python/src/qm/inner_product_uniqueness.py`, `code/rust/src/qm/inner_product_uniqueness.rs`
  (sector-form uniqueness);
- `code/rust/src/qm/campaigns/embedding_relativity.rs` (conjugate state over `Z[√2]`);
- `dag/derivations/10_finite_qm_core/sources/foundational_derivation_closure_finite_map.md`
  (readouts on `Z[ζ₁₂]`).

PFP@8050c66900899771766f33e8f5fdd200b7dd9120:
- `code/rust/core_quantum_physics/src/power_rule_outcomes.rs`,
  `code/rust/tests/core_quantum_physics/synthesis/born_power_rule_pairing.rs` (context
  dependence of the first power, `d = 2` fit);
- `code/rust/core_quantum_physics/src/quantum_import_finite_maps/foundational_derivation_closure.rs`
  (the `Z[ζ₁₂]` part).

Layer: formal distinction and structural obstruction; no physical reading. Every statement
is over `Nat`, `Int`, `Z[√2]`, `Z[ζ₁₂]` or the constructive rationals `Q` of
`FiniteHermitianization`, with denominators cleared where a rational weight is compared.

Contents.
1. Power rules. `3^p + 4^p = 5^p ↔ p = 2` (`three_four_five_iff`, from
   `27 + 64 < 125` by induction). On two declared orthonormal contexts of `Z³` sharing the
   ray `e1`, the power-`p` weight of `e1` for `ψ = (1, 1, 0)` is the same in both contexts
   exactly when `p = 2` (`shared_ray_context_free_iff`, `p ≥ 1`; the exponent `0` is
   context free and uniform, `power_zero_uniform`); the frame sum on the context
   `(3, 4, 0), (-4, 3, 0), (0, 0, 5)` equals `5^p` exactly when `p = 2`
   (`frame_sum_iff`), with deficit `288/625` at `p = 4` (`quartic_frame_deficit`).
2. Sorkin terms. `t ↦ t²` has `I₃ = 0` (`quadratic_sorkin_zero`, from
   `Interference.sorkin_I3_biadditive`) and `I₂(a, b) = 2ab` (`quadratic_sorkin_I2`);
   `I₃(α t² + β t⁴)(a, b, c) = 12 β a b c (a + b + c)` (`sorkin_quadratic_quartic`), so `I₃`
   vanishes on every triple iff `β = 0` (`sorkin_selects_quadratic`); `I₃(t⁴)(1, 1, 1) = 36`.
   For `|t|^p` with `p ≥ 1`, `I₃(1, 1, 1) = 3^p - 3·2^p + 3` vanishes iff `p ∈ {1, 2}`
   (`powR_unit_triple_zero_iff`) and the triples `(1, 1, 1)`, `(1, 1, -1)` together select
   `p = 2` (`sorkin_two_triples_select_square`).
3. Dimension two. No symmetric `ρ` and nonzero scale reproduce the first-power weights
   on `e1`, `e2`, `(3, 4)/5` and `(4, 3)/5` (`first_power_not_born`); the three-point fit
   is `[[1, 1/14], [1/14, 0]]`, scaled by `14`, which gives `(4, 3)/5` the value `124/175`
   (`first_power_fit`); the squares fit with `ρ = e1 e1ᵀ` (`square_fit_born`).
4. Embedding relativity. The `Z[√2]` state `[[1, -2 + 2√2], [-2 + 2√2, 1]]` is positive
   definite under `√2 ↦ +√2` (`twist_state_positive`) and its Galois conjugate is not
   (`twist_conjugate_not_positive`); the determinant of the conjugate is the conjugate
   determinant, positive in one embedding only (`twist_embedding_relative`).
5. `Z[ζ₁₂]` readouts. `x x̄ = N0 x + N1 x · √3` (`norm_real`); `N0`, `N1` are
   invariant under `x ↦ ζ x` (`norms_phase_blind`); `ζ ↦ ζ⁵` fixes `N0` and negates `N1`
   (`sigma_norms`); on the units `2 ± √3` the readout `A N0 + B N1` takes values with
   `R₁₁ = 11, 3` and is Galois invariant iff `B = 0` (`galois_selects_trace_form`).
6. Sector forms. On `Fin n → Int` with explicit permutations: a symmetric Gram array that
   is sector additive and invariant under a list of permutations whose reach relation is
   transitive is `G 0 0 · I` (`sector_form_scalar`, `sector_readout_scalar`); without
   transitivity the diagonal is constant on orbits (`diag_const_on_orbit`); an iterate
   witness as in `LocalGlobalObstruction` gives transitivity (`transitive_of_iterEdge`).
   Countermodels for each hypothesis: `diag(1, 2)` and `diag(1, 1, 2)` (transitivity),
   `[[2, 1], [1, 2]]` (additivity), `[[0, 1], [-1, 0]]` (symmetry). Over `Z[i]`, sector
   additivity on two sectors kills both parts of the off-diagonal entry
   (`herm_sector_additive_offdiag`), and `[[1, i], [-i, 1]]` is additive only along the real
   directions (`imag_leak_countermodel`).
7. Effects on `2 × 2` rational symmetric matrices. A valuation additive on effects
   (`v(E + F) = v E + v F` whenever `E`, `F`, `E + F` are effects) is `E ↦ tr(ρ E)` with
   `ρ` read from `E00`, `E11` and the two half projectors `P±`
   (`effect_additive_trace_form`); `ρ` is unique (`pair_unique`), has trace one when
   `v I = 1` (`repr_trace`) and is positive semidefinite when `v ≥ 0` on effects
   (`repr_psd`). Controls, one per axiom: `E00²` (additivity), `2 E00` (unit),
   `2 E00 - E11` (nonnegativity). The cubic valuation `t/2 + z³/(2t²)` (`t = tr E`,
   `z = E00 - E11`) satisfies `w(P) + w(I - P) = 1` on every trace-one record and is not
   effect additive (`cubic_projector_pairs`, `cubic_not_effect_additive`), so additivity on
   projector pairs does not give the trace form in dimension two.

Restatements. The source states the effect trace form in every dimension `n`; it is
carried here at `n = 2` only, and checked on finite instances at `n = 2, 3` in
`scripts/check_born_power_trace_form.py`. The cubic countermodel is stated in the source on
`Q(i)`-Hermitian effects; it reads only `tr E` and `E00 - E11`, and is carried on real
symmetric records. The selection of `p = 2` by the Sorkin term on the unit triple alone is
false (`p = 1` also gives `0`); two triples are used. As in the source, `diag(1, 2)` is
the sector-symmetry (invariance) control; the skew array is an added control for the matrix
symmetry `G = Gᵀ`, and the additivity control is `[[2, 1], [1, 2]]` in place of the source's
`[[1, 1], [1, 1]]`. The sector statement uses `Int` Gram arrays and lists of explicit
permutation pairs with an inductive reach relation in place of rational matrices and
permutation groups.

Admissions: `S0_lean_core_host`; the carriers `Int`, `Q`, `Z[√2]` (`OmegaCodex.Bridge`
`Rt2`), `Z[ζ₁₂]`; cleared denominators (rational data only); the declared contexts and the
power family `|t|^p` with `p : Nat`; the sector carrier `Fin n → Int` with explicit
permutations; the effect order `0 ≤ E ≤ I` by the `2 × 2` determinant test; the choice of
real embedding `√2 ↦ +√2`.

Not carried: any real-valued statement (no real exponents, no continuity, no Gleason
theorem); the trace form for `n ≥ 3` (OWED); the Hermitian `Q(i)` twin of the trace form
and the rank-`8` invariance computation on `Z[ζ₁₂]`, which are Python checks; closure of
invariance under products and inverses (only used through the forward and backward steps of
the reach relation); the uniform `[[1, 1], [1, 1]]` control; that every power rule is a
probability vector on every rational orthonormal context; that every power rule is context
free in dimension two. No minimum or bound is claimed.
-/

namespace WitnessedDifference.BornPowerTraceForm

open WitnessedDifference.FiniteHermitianization

/-! ## 1. Power rules on two declared contexts in dimension three -/

/-- For every exponent `p ≥ 3`, `3^p + 4^p < 5^p` (induction from `27 + 64 < 125`). -/
theorem three_four_five_lt (p : Nat) (hp : 3 ≤ p) : 3 ^ p + 4 ^ p < 5 ^ p := by
  induction p with
  | zero => omega
  | succ k ih =>
    if hk : 3 ≤ k then
      have h := ih hk
      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
      omega
    else
      have hk3 : k = 2 := by omega
      subst hk3
      decide

/-- Over `Nat`, `3^p + 4^p = 5^p` exactly when `p = 2`. -/
theorem three_four_five_iff (p : Nat) : 3 ^ p + 4 ^ p = 5 ^ p ↔ p = 2 := by
  constructor
  · intro h
    match p, h with
    | 0, h => exact absurd h (by decide)
    | 1, h => exact absurd h (by decide)
    | 2, _ => rfl
    | k + 3, h =>
      have := three_four_five_lt (k + 3) (by omega)
      omega
  · intro h
    subst h
    decide

/-- Integer vectors in dimension three. -/
abbrev V3 := Int × Int × Int

def dot3 (u v : V3) : Int := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

/-- A context scaled by `5`: three integer vectors with pairwise dot products `25 δ`. -/
def Orthonormal5 (c : List V3) : Prop :=
  ∀ u ∈ c, ∀ v ∈ c, dot3 u v = if u = v then 25 else 0

instance (c : List V3) : Decidable (Orthonormal5 c) := by
  unfold Orthonormal5; exact inferInstance

/-- The standard context, scaled by `5`. -/
def stdContext : List V3 := [(5, 0, 0), (0, 5, 0), (0, 0, 5)]

/-- The `(3, 4, 5)` rotation fixing the first axis, scaled by `5`. -/
def rotContext : List V3 := [(5, 0, 0), (0, 3, 4), (0, -4, 3)]

/-- The `(3, 4, 5)` rotation fixing the third axis, scaled by `5`. -/
def frameContext : List V3 := [(3, 4, 0), (-4, 3, 0), (0, 0, 5)]

theorem contexts_orthonormal :
    Orthonormal5 stdContext ∧ Orthonormal5 rotContext ∧ Orthonormal5 frameContext := by
  decide

/-- Numerators `|⟨b, ψ⟩|^p` of the power rule on a context; the weight of the `k`-th vector
is the `k`-th numerator over their sum. -/
def powerNums (p : Nat) (c : List V3) (psi : V3) : List Nat :=
  c.map fun b => (dot3 b psi).natAbs ^ p

def powerDen (p : Nat) (c : List V3) (psi : V3) : Nat := (powerNums p c psi).sum

/-- The state `ψ = (1, 1, 0)`. -/
def psi110 : V3 := (1, 1, 0)

/-- The state `e1 = (1, 0, 0)`. -/
def e1 : V3 := (1, 0, 0)

private theorem sum3 (x y z : Nat) : [x, y, z].sum = x + (y + (z + 0)) := rfl

theorem std_nums (p : Nat) (hp : 1 ≤ p) :
    powerNums p stdContext psi110 = [5 ^ p, 5 ^ p, 0] := by
  have h0 : (0 : Nat) ^ p = 0 := Nat.zero_pow (by omega)
  simp only [powerNums, stdContext, psi110, List.map_cons, List.map_nil]
  rw [show (dot3 (5, 0, 0) (1, 1, 0)).natAbs = 5 by decide,
    show (dot3 (0, 5, 0) (1, 1, 0)).natAbs = 5 by decide,
    show (dot3 (0, 0, 5) (1, 1, 0)).natAbs = 0 by decide, h0]

theorem rot_nums (p : Nat) :
    powerNums p rotContext psi110 = [5 ^ p, 3 ^ p, 4 ^ p] := by
  simp only [powerNums, rotContext, psi110, List.map_cons, List.map_nil]
  rw [show (dot3 (5, 0, 0) (1, 1, 0)).natAbs = 5 by decide,
    show (dot3 (0, 3, 4) (1, 1, 0)).natAbs = 3 by decide,
    show (dot3 (0, -4, 3) (1, 1, 0)).natAbs = 4 by decide]

/-- The shared ray `e1` of the two contexts gets one weight under the power rule
(cross-multiplied: `num_std · den_rot = num_rot · den_std`) exactly when `p = 2`, for every
exponent `p ≥ 1`. -/
theorem shared_ray_context_free_iff (p : Nat) (hp : 1 ≤ p) :
    (powerNums p stdContext psi110).head! * powerDen p rotContext psi110 =
        (powerNums p rotContext psi110).head! * powerDen p stdContext psi110 ↔ p = 2 := by
  simp only [powerDen, std_nums p hp, rot_nums p, List.head!]
  rw [sum3, sum3, ← three_four_five_iff p]
  simp only [Nat.add_zero]
  have h5 : 0 < 5 ^ p := Nat.pow_pos (by decide)
  constructor
  · intro h
    have := Nat.eq_of_mul_eq_mul_left h5 h
    omega
  · intro h
    rw [h]

/-- At `p = 0` (with `0^0 = 1`) the rule is uniform and both contexts give `e1` the weight
`1/3`: the exponent `0` is context free but is not the Born rule. -/
theorem power_zero_uniform :
    powerNums 0 stdContext psi110 = [1, 1, 1] ∧ powerNums 0 rotContext psi110 = [1, 1, 1] := by
  decide

/-- The two first-power weights of `e1`: `1/2` on the standard context, `5/12` on the
rotated one. -/
theorem first_power_weights :
    powerNums 1 stdContext psi110 = [5, 5, 0] ∧ powerNums 1 rotContext psi110 = [5, 3, 4] := by
  decide

/-- Frame additivity of the power rule `u ↦ |⟨u, e1⟩|^p` on the two frames: on the standard
frame the cleared sum is `5^p`; on the frame rotated about the third axis it is `5^p`
exactly when `p = 2` (every `p ≥ 1`). -/
theorem frame_sum_iff (p : Nat) (hp : 1 ≤ p) :
    powerDen p stdContext e1 = 5 ^ p ∧ (powerDen p frameContext e1 = 5 ^ p ↔ p = 2) := by
  have h0 : (0 : Nat) ^ p = 0 := Nat.zero_pow (by omega)
  simp only [powerDen, powerNums, stdContext, frameContext, e1, List.map_cons, List.map_nil]
  rw [show (dot3 (5, 0, 0) (1, 0, 0)).natAbs = 5 by decide,
    show (dot3 (0, 5, 0) (1, 0, 0)).natAbs = 0 by decide,
    show (dot3 (0, 0, 5) (1, 0, 0)).natAbs = 0 by decide,
    show (dot3 (3, 4, 0) (1, 0, 0)).natAbs = 3 by decide,
    show (dot3 (-4, 3, 0) (1, 0, 0)).natAbs = 4 by decide, h0]
  rw [sum3, sum3]
  constructor
  · omega
  · simp only [Nat.add_zero]
    exact three_four_five_iff p

/-- The quartic rule on the rotated frame: `81 + 256 = 337` against `625`, a deficit of
`288/625`. -/
theorem quartic_frame_deficit :
    powerDen 4 frameContext e1 = 337 ∧ 5 ^ 4 - powerDen 4 frameContext e1 = 288 := by
  decide

/-! ## 2. Sorkin third-order term of power readouts -/

/-- The Sorkin term `I₃`, including the empty-set term `f 0`. -/
def sorkinI3 (f : Int → Int) (a b c : Int) : Int :=
  f (a + b + c) - f (a + b) - f (a + c) - f (b + c) + f a + f b + f c - f 0

/-- The power readout `t ↦ |t|^p`. -/
def powR (p : Nat) (t : Int) : Int := ((t.natAbs ^ p : Nat) : Int)

/-- The quadratic readout `t ↦ t²` has `I₃ = 0` on every triple; this is
`Interference.sorkin_I3_biadditive` for the product pairing on `Int`. -/
theorem quadratic_sorkin_zero (a b c : Int) : sorkinI3 (fun t => t * t) a b c = 0 := by
  have h := WitnessedDifference.Interference.sorkin_I3_biadditive (α := Int) (· + ·) (· * ·)
    (fun x y z => Int.add_mul x y z) (fun x y z => Int.mul_add x y z) a b c
  simp only [sorkinI3, Int.mul_zero]
  omega

/-- The second-order Sorkin term `I₂`, including the empty-set term `f 0`. -/
def sorkinI2 (f : Int → Int) (a b : Int) : Int := f (a + b) - f a - f b + f 0

/-- The quadratic readout has second-order term `I₂(a, b) = 2ab`, so it is not additive:
interference stops at second order and does not vanish there. -/
theorem quadratic_sorkin_I2 (a b : Int) :
    sorkinI2 (fun t => t * t) a b = a * b + a * b ∧ sorkinI2 (fun t => t * t) 1 1 ≠ 0 := by
  refine ⟨?_, by decide⟩
  simp only [sorkinI2, Int.mul_zero, Int.add_zero, Int.add_mul, Int.mul_add]
  rw [Int.mul_comm b a]
  omega

private def tm (be a b c : Int) : Int := be * (a * (b * (c * (a + b + c))))

/-- For `R(t) = α t² + β t⁴`, `I₃(a, b, c) = 12 β a b c (a + b + c)`. -/
theorem sorkin_quadratic_quartic (al be a b c : Int) :
    sorkinI3 (fun t => al * (t * t) + be * (t * t * t * t)) a b c =
      12 * (be * (a * (b * (c * (a + b + c))))) := by
  have hq := quadratic_sorkin_zero a b c
  simp only [sorkinI3] at hq
  have h4 : be * ((a + b + c) * (a + b + c) * (a + b + c) * (a + b + c)
      - (a + b) * (a + b) * (a + b) * (a + b) - (a + c) * (a + c) * (a + c) * (a + c)
      - (b + c) * (b + c) * (b + c) * (b + c) + a * a * a * a + b * b * b * b + c * c * c * c) =
      tm be a b c + tm be a b c + tm be a b c + tm be a b c + tm be a b c + tm be a b c +
      tm be a b c + tm be a b c + tm be a b c + tm be a b c + tm be a b c + tm be a b c := by
    simp only [tm]; int_ring
  have h2 : al * ((a + b + c) * (a + b + c) - (a + b) * (a + b) - (a + c) * (a + c)
      - (b + c) * (b + c) + a * a + b * b + c * c) = 0 := by
    have : (a + b + c) * (a + b + c) - (a + b) * (a + b) - (a + c) * (a + c)
      - (b + c) * (b + c) + a * a + b * b + c * c = 0 := by omega
    rw [this, Int.mul_zero]
  simp only [sorkinI3, Int.mul_zero, Int.add_zero]
  simp only [tm] at h4
  have e1 : al * ((a + b + c) * (a + b + c) - (a + b) * (a + b) - (a + c) * (a + c)
      - (b + c) * (b + c) + a * a + b * b + c * c) =
      al * ((a + b + c) * (a + b + c)) - al * ((a + b) * (a + b)) - al * ((a + c) * (a + c))
      - al * ((b + c) * (b + c)) + al * (a * a) + al * (b * b) + al * (c * c) := by
    simp only [Int.mul_add, Int.mul_sub]
  have e2 : be * ((a + b + c) * (a + b + c) * (a + b + c) * (a + b + c)
      - (a + b) * (a + b) * (a + b) * (a + b) - (a + c) * (a + c) * (a + c) * (a + c)
      - (b + c) * (b + c) * (b + c) * (b + c) + a * a * a * a + b * b * b * b + c * c * c * c) =
      be * ((a + b + c) * (a + b + c) * (a + b + c) * (a + b + c))
      - be * ((a + b) * (a + b) * (a + b) * (a + b)) - be * ((a + c) * (a + c) * (a + c) * (a + c))
      - be * ((b + c) * (b + c) * (b + c) * (b + c)) + be * (a * a * a * a)
      + be * (b * b * b * b) + be * (c * c * c * c) := by
    simp only [Int.mul_add, Int.mul_sub]
  omega

/-- A readout `α t² + β t⁴` has `I₃ = 0` on every triple exactly when `β = 0`. -/
theorem sorkin_selects_quadratic (al be : Int) :
    (∀ a b c, sorkinI3 (fun t => al * (t * t) + be * (t * t * t * t)) a b c = 0) ↔ be = 0 := by
  constructor
  · intro h
    have := h 1 1 1
    rw [sorkin_quadratic_quartic] at this
    have e : (1 + 1 + 1 : Int) = 3 := rfl
    rw [e, Int.one_mul, Int.one_mul, Int.one_mul] at this
    omega
  · intro h a b c
    rw [sorkin_quadratic_quartic, h, Int.zero_mul, Int.mul_zero]

/-- The quartic readout: `I₃(1, 1, 1) = 81 - 3·16 + 3 = 36`. -/
theorem quartic_sorkin_value : sorkinI3 (powR 4) 1 1 1 = 36 := by decide

theorem powR_unit_triple (p : Nat) (hp : 1 ≤ p) :
    sorkinI3 (powR p) 1 1 1 = (3 ^ p : Nat) - 3 * ((2 ^ p : Nat) : Int) + 3 := by
  have h0 : (0 : Nat) ^ p = 0 := Nat.zero_pow (by omega)
  simp only [sorkinI3, powR]
  rw [show ((1 : Int) + 1 + 1).natAbs = 3 by decide, show ((1 : Int) + 1).natAbs = 2 by decide,
    show (1 : Int).natAbs = 1 by decide, show (0 : Int).natAbs = 0 by decide, h0, Nat.one_pow]
  omega

theorem powR_mixed_triple (p : Nat) (hp : 1 ≤ p) :
    sorkinI3 (powR p) 1 1 (-1) = 4 - ((2 ^ p : Nat) : Int) := by
  have h0 : (0 : Nat) ^ p = 0 := Nat.zero_pow (by omega)
  simp only [sorkinI3, powR]
  rw [show ((1 : Int) + 1 + -1).natAbs = 1 by decide, show ((1 : Int) + 1).natAbs = 2 by decide,
    show ((1 : Int) + -1).natAbs = 0 by decide, show (1 : Int).natAbs = 1 by decide,
    show (-1 : Int).natAbs = 1 by decide, show (0 : Int).natAbs = 0 by decide, h0, Nat.one_pow]
  omega

private theorem three_pow_ge (p : Nat) (hp : 3 ≤ p) : 3 * 2 ^ p ≤ 3 ^ p := by
  induction p with
  | zero => omega
  | succ k ih =>
    if hk : 3 ≤ k then
      have h := ih hk
      rw [Nat.pow_succ, Nat.pow_succ]
      omega
    else
      have hk3 : k = 2 := by omega
      subst hk3
      decide

/-- On the unit triple the power readout has `I₃ = 0` exactly for `p = 1` and `p = 2`
(every `p ≥ 1`): the unit triple alone does not select the square. -/
theorem powR_unit_triple_zero_iff (p : Nat) (hp : 1 ≤ p) :
    sorkinI3 (powR p) 1 1 1 = 0 ↔ p = 1 ∨ p = 2 := by
  rw [powR_unit_triple p hp]
  constructor
  · intro h
    match p, hp, h with
    | 1, _, _ => exact Or.inl rfl
    | 2, _, _ => exact Or.inr rfl
    | k + 3, _, h =>
      have := three_pow_ge (k + 3) (by omega)
      omega
  · rintro (rfl | rfl) <;> decide

/-- The two triples `(1, 1, 1)` and `(1, 1, -1)` together give `I₃ = 0` exactly when
`p = 2` (every `p ≥ 1`). -/
theorem sorkin_two_triples_select_square (p : Nat) (hp : 1 ≤ p) :
    (sorkinI3 (powR p) 1 1 1 = 0 ∧ sorkinI3 (powR p) 1 1 (-1) = 0) ↔ p = 2 := by
  rw [powR_unit_triple_zero_iff p hp, powR_mixed_triple p hp]
  constructor
  · rintro ⟨h | h, h2⟩
    · subst h; exact absurd h2 (by decide)
    · exact h
  · intro h
    subst h
    exact ⟨Or.inr rfl, by decide⟩

/-! ## 3. Dimension two: the first power is not a Born weight -/

/-- The quadratic form `⟨x, ρ x⟩` of a symmetric `ρ = (r00, r01, r11)` on `(x0, x1)`. -/
def form2 (r00 r01 r11 x0 x1 : Int) : Int := x0 * x0 * r00 + 2 * (x0 * x1 * r01) + x1 * x1 * r11

/-- The determinant `r00 r11 - r01²` of the symmetric array read by `form2`. -/
def det2 (r00 r01 r11 : Int) : Int := r00 * r11 - r01 * r01

/-- The state `e1` read with the first power on the rays `e1, e2, r = (3, 4)/5, s = (4, 3)/5`
gives `1, 0, 3/7, 4/7`. No symmetric rational `ρ = (r00, r01, r11)/k` (`k ≠ 0`) reproduces the
four values: on the rays scaled by `5`, `7 ⟨5x, ρ 5x⟩ = 25 · 7 · weight · k` fails. -/
theorem first_power_not_born (r00 r01 r11 k : Int) (hk : k ≠ 0) :
    ¬ (form2 r00 r01 r11 5 0 = 25 * k ∧ form2 r00 r01 r11 0 5 = 0 ∧
        7 * form2 r00 r01 r11 3 4 = 25 * 3 * k ∧ 7 * form2 r00 r01 r11 4 3 = 25 * 4 * k) := by
  rintro ⟨h1, h2, h3, h4⟩
  simp only [form2] at h1 h2 h3 h4
  omega

/-- The fit on `e1, e2, r` is `ρ = [[1, 1/14], [1/14, 0]]` (cleared by `14`), it gives `s` the
value `124/175` instead of `4/7 = 100/175`, and its determinant is `-1/196` (cleared by
`14² = 196`: `det2 14 1 0 = -1`). -/
theorem first_power_fit :
    form2 14 1 0 5 0 = 25 * 14 ∧ form2 14 1 0 0 5 = 0 ∧ 7 * form2 14 1 0 3 4 = 25 * 3 * 14 ∧
      175 * form2 14 1 0 4 3 = 25 * 124 * 14 ∧ det2 14 1 0 = -1 := by
  decide

/-- The square passes the same test: `ρ = |e1⟩⟨e1|` gives `e1, e2, r, s` the weights
`1, 0, 9/25, 16/25`. -/
theorem square_fit_born :
    form2 1 0 0 5 0 = 25 ∧ form2 1 0 0 0 5 = 0 ∧ form2 1 0 0 3 4 = 9 ∧ form2 1 0 0 4 3 = 16 := by
  decide

/-! ## 4. A conjugate state over `Z[√2]`: positivity depends on the embedding -/

open OmegaCodex.Bridge in
/-- A symmetric `2 × 2` record over `Z[√2]`. -/
structure Sym2R where
  a : Rt2
  b : Rt2
  d : Rt2
  deriving DecidableEq

namespace Sym2R
open OmegaCodex.Bridge

def conj (m : Sym2R) : Sym2R := ⟨rt2conj m.a, rt2conj m.b, rt2conj m.d⟩
def det (m : Sym2R) : Rt2 := rt2sub (rt2mul m.a m.d) (rt2mul m.b m.b)
def trace (m : Sym2R) : Rt2 := rt2add m.a m.d
/-- `tr(m n) = m00 n00 + 2 m01 n01 + m11 n11`. -/
def pair (m n : Sym2R) : Rt2 :=
  rt2add (rt2add (rt2mul m.a n.a) (rt2double (rt2mul m.b n.b))) (rt2mul m.d n.d)
/-- Positive semidefinite at the embedding `√2 > 0`, decided by integer comparisons. -/
def PosAt (m : Sym2R) : Prop := rt2pos m.a ∧ rt2pos m.d ∧ rt2pos (det m)

instance (m : Sym2R) : Decidable (PosAt m) := by unfold PosAt; exact inferInstance

theorem det_conj (m : Sym2R) : det (conj m) = rt2conj (det m) := by
  cases m with
  | mk a b d =>
    cases a; cases b; cases d
    simp only [det, conj, rt2sub, rt2mul, rt2conj, Rt2.mk.injEq]
    constructor <;> int_ring

end Sym2R

open OmegaCodex.Bridge in
/-- `2ρ` for `ρ = [[1/2, √2 - 1], [√2 - 1, 1/2]]`. -/
def twistRho2 : Sym2R := ⟨⟨1, 0⟩, ⟨-2, 2⟩, ⟨1, 0⟩⟩

/-- `2 P₊` for the projector `P₊ = [[1/2, 1/2], [1/2, 1/2]]`, rational, so fixed by the
conjugation `√2 ↦ -√2`. -/
def plus2 : Sym2R := ⟨⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩

/-- `2 (I - P₊) = [[1, -1], [-1, 1]]`. -/
def minus2 : Sym2R := ⟨⟨1, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩⟩

open OmegaCodex.Bridge in
/-- At the embedding `√2 > 0`, `ρ` is a state: positive semidefinite (`det 2ρ = 8√2 - 11 > 0`),
trace `1`, and `0 < tr(ρ P₊) = √2 - 1/2 < 1` (cleared: `0 < 4 tr(ρ P₊) < 4`). -/
theorem twist_state_positive :
    Sym2R.PosAt twistRho2 ∧ Sym2R.trace twistRho2 = ⟨2, 0⟩ ∧
      rt2pos (Sym2R.pair twistRho2 plus2) ∧ rt2lt (Sym2R.pair twistRho2 plus2) ⟨4, 0⟩ := by
  decide

open OmegaCodex.Bridge in
/-- The conjugate `σρ` (off-diagonal `-1 - √2`) has trace `1` but is not positive at the same
embedding: `det 2σρ = -11 - 8√2`, `4 tr(σρ P₊) = -2 - 4√2 < 0` and
`4 tr(σρ (I - P₊)) = 6 + 4√2 > 4`, evaluated on the record `2 (I - P₊)`: the effect
`P₊` gets a negative value and `I - P₊` a value above `1`. -/
theorem twist_conjugate_not_positive :
    Sym2R.trace (Sym2R.conj twistRho2) = ⟨2, 0⟩ ∧ ¬ Sym2R.PosAt (Sym2R.conj twistRho2) ∧
      rt2pos (rt2sub rt2zero (Sym2R.pair (Sym2R.conj twistRho2) plus2)) ∧
      rt2lt ⟨4, 0⟩ (Sym2R.pair (Sym2R.conj twistRho2) minus2) := by
  decide

open OmegaCodex.Bridge in
/-- Embedding relativity: the determinant of `σρ` is the conjugate of the determinant of `ρ`,
so one algebraic number is positive at one real embedding and negative at the other. -/
theorem twist_embedding_relative :
    Sym2R.det (Sym2R.conj twistRho2) = rt2conj (Sym2R.det twistRho2) ∧
      rt2pos (Sym2R.det twistRho2) ∧ ¬ rt2pos (rt2conj (Sym2R.det twistRho2)) :=
  ⟨Sym2R.det_conj twistRho2, by decide, by decide⟩

/-! ## 5. Readouts on `Z[ζ₁₂]` and the Galois selection -/

/-- `x0 + x1 ζ + x2 ζ² + x3 ζ³` in `Z[ζ₁₂]`, with `ζ⁴ = ζ² - 1`. -/
structure Z12 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  deriving DecidableEq, Repr

namespace Z12

def one : Z12 := ⟨1, 0, 0, 0⟩
def zeta : Z12 := ⟨0, 1, 0, 0⟩
def sub (x y : Z12) : Z12 := ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3⟩

/-- Product, reduced with `ζ⁴ = ζ² - 1`, `ζ⁵ = ζ³ - ζ`, `ζ⁶ = -1`. -/
def mul (x y : Z12) : Z12 :=
  let p0 := x.c0 * y.c0
  let p1 := x.c0 * y.c1 + x.c1 * y.c0
  let p2 := x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0
  let p3 := x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0
  let p4 := x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1
  let p5 := x.c2 * y.c3 + x.c3 * y.c2
  let p6 := x.c3 * y.c3
  ⟨p0 - p4 - p6, p1 - p5, p2 + p4, p3 + p5⟩

/-- Complex conjugation `ζ ↦ ζ⁻¹ = ζ - ζ³`. -/
def bar (x : Z12) : Z12 := ⟨x.c0 + x.c2, x.c1, -x.c2, -x.c1 - x.c3⟩

/-- The Galois automorphism `ζ ↦ ζ⁵ = ζ³ - ζ`, which sends `√3 = 2ζ - ζ³` to `-√3`. -/
def sigma (x : Z12) : Z12 := ⟨x.c0 + x.c2, -x.c1, -x.c2, x.c1 + x.c3⟩

/-- `x x̄ = N0(x) + N1(x) √3` with `√3 = 2ζ - ζ³`; here `N0` and `N1` are read off the
reduced product, whose `ζ` and `ζ³` parts are `2 N1` and `-N1`. -/
def N0 (x : Z12) : Int := (mul x (bar x)).c0
def N1 (x : Z12) : Int := -(mul x (bar x)).c3

/-- The product `x x̄` lies in `Z[√3]`: its `ζ²` part vanishes and its `ζ` part is twice
`N1`. -/
theorem norm_real (x : Z12) :
    (mul x (bar x)).c2 = 0 ∧ (mul x (bar x)).c1 = 2 * N1 x := by
  cases x with
  | mk a b c d =>
    simp only [mul, bar, N1]
    constructor
    · int_ring
    · have : 2 * -(a * (-b - d) + b * -c + c * b + d * (a + c) + (c * (-b - d) + d * -c)) =
          -(a * (-b - d) + b * -c + c * b + d * (a + c) + (c * (-b - d) + d * -c)) +
          -(a * (-b - d) + b * -c + c * b + d * (a + c) + (c * (-b - d) + d * -c)) := by omega
      rw [this]; int_ring

/-- `ζ - 1` is a unit: `(ζ - 1)(-ζ² - ζ³) = 1`. -/
theorem zeta_sub_one_unit : mul (sub zeta one) ⟨0, 0, -1, -1⟩ = one := by decide

/-- The readouts `N0`, `N1` are phase blind: multiplying by `ζ` changes neither. -/
theorem norms_phase_blind (x : Z12) : N0 (mul zeta x) = N0 x ∧ N1 (mul zeta x) = N1 x := by
  cases x with
  | mk a b c d =>
    simp only [N0, N1, mul, bar, zeta]
    constructor <;> int_ring

/-- The Galois automorphism fixes `N0` and negates `N1`. -/
theorem sigma_norms (x : Z12) : N0 (sigma x) = N0 x ∧ N1 (sigma x) = -N1 x := by
  cases x with
  | mk a b c d =>
    simp only [N0, N1, mul, bar, sigma]
    constructor <;> int_ring

/-- `v₊ = 2 + √3 = 2 + 2ζ - ζ³` and `v₋ = 2 - √3`. -/
def vplus : Z12 := ⟨2, 2, 0, -1⟩
def vminus : Z12 := ⟨2, -2, 0, 1⟩

/-- `v₊ v̄₊ = 7 + 4√3`, `v₋ v̄₋ = 7 - 4√3`, `v₊ v₋ = 1`, and `σ v₊ = v₋`. -/
theorem unit_norms :
    (N0 vplus, N1 vplus) = (7, 4) ∧ (N0 vminus, N1 vminus) = (7, -4) ∧
      mul vplus vminus = one ∧ sigma vplus = vminus := by
  decide

/-- The readout `R_{A,B} = A N0 + B N1`. -/
def readout (A B : Int) (x : Z12) : Int := A * N0 x + B * N1 x

/-- `R_{1,1}(v₊) = 11` and `R_{1,1}(v₋) = 3`: unequal weights on two units. -/
theorem readout_unit_values : readout 1 1 vplus = 11 ∧ readout 1 1 vminus = 3 := by decide

/-- Galois invariance selects `B = 0`: `R_{A,B} ∘ σ = R_{A,B}` exactly when `B = 0`. -/
theorem galois_selects_trace_form (A B : Int) :
    (∀ x, readout A B (sigma x) = readout A B x) ↔ B = 0 := by
  constructor
  · intro h
    have h1 := h vplus
    rw [(unit_norms).2.2.2] at h1
    have hm : readout A B vminus = 7 * A - 4 * B := by
      simp only [readout]; rw [(unit_norms).2.1 |> fun h => (Prod.mk.inj h).1,
        (unit_norms).2.1 |> fun h => (Prod.mk.inj h).2]; int_ring
    have hp : readout A B vplus = 7 * A + 4 * B := by
      simp only [readout]; rw [(unit_norms).1 |> fun h => (Prod.mk.inj h).1,
        (unit_norms).1 |> fun h => (Prod.mk.inj h).2]; int_ring
    omega
  · intro hB x
    subst hB
    simp only [readout, (sigma_norms x).1]
    int_ring

end Z12

/-! ## 6. Sector forms: additivity and transitive symmetry select a scalar form -/

namespace Sector

/-- `Σ_{k < n} f k`. -/
def sumN : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => sumN k f + f k

/-- The bilinear pairing `Σ_i Σ_j x_i G_ij y_j` of a Gram array on sectors `0..n-1`. -/
def bil (n : Nat) (G : Nat → Nat → Int) (x y : Nat → Int) : Int :=
  sumN n (fun i => sumN n (fun j => x i * G i j * y j))

/-- The quadratic readout `x ↦ Σ_i Σ_j x_i G_ij x_j`. -/
def qf (n : Nat) (G : Nat → Nat → Int) (x : Nat → Int) : Int := bil n G x x

/-- The sector unit vector `e_i`. -/
def unit (i : Nat) : Nat → Int := fun k => if k = i then 1 else 0

def vadd (x y : Nat → Int) : Nat → Int := fun k => x k + y k

theorem sumN_congr (n : Nat) (f g : Nat → Int) (h : ∀ k, k < n → f k = g k) :
    sumN n f = sumN n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumN]
    rw [ih (fun k hk => h k (by omega)), h m (by omega)]

theorem sumN_add (n : Nat) (f g : Nat → Int) :
    sumN n (fun k => f k + g k) = sumN n f + sumN n g := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumN]; rw [ih]; omega

theorem sumN_zero (n : Nat) : sumN n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumN]; rw [ih]; rfl

theorem sumN_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumN n (fun k => c * f k) = c * sumN n f := by
  induction n with
  | zero => simp only [sumN, Int.mul_zero]
  | succ m ih => simp only [sumN]; rw [ih, Int.mul_add]

theorem sumN_single (n i : Nat) (f : Nat → Int) (hi : i < n)
    (h : ∀ k, k < n → k ≠ i → f k = 0) : sumN n f = f i := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumN]
    if him : i < m then
      rw [ih him (fun k hk hki => h k (by omega) hki), h m (by omega) (by omega)]
      omega
    else
      have hmi : i = m := by omega
      subst hmi
      have h0 : sumN i f = 0 := by
        have := sumN_congr i f (fun _ => 0) (fun k hk => h k (by omega) (by omega))
        rw [this]
        clear this ih h hi him
        induction i with
        | zero => rfl
        | succ j ihj => simp only [sumN]; rw [ihj]; rfl
      omega

theorem bil_congr (n : Nat) (G : Nat → Nat → Int) (x x' y y' : Nat → Int)
    (hx : ∀ k, k < n → x k = x' k) (hy : ∀ k, k < n → y k = y' k) :
    bil n G x y = bil n G x' y' := by
  simp only [bil]
  apply sumN_congr
  intro i hi
  apply sumN_congr
  intro j hj
  rw [hx i hi, hy j hj]

theorem bil_unit (n : Nat) (G : Nat → Nat → Int) (i j : Nat) (hi : i < n) (hj : j < n) :
    bil n G (unit i) (unit j) = G i j := by
  simp only [bil]
  rw [sumN_single n i _ hi]
  · rw [sumN_single n j _ hj]
    · simp [unit]
    · intro k _ hkj
      simp [unit, hkj]
  · intro k _ hki
    exact Eq.trans (sumN_congr n _ (fun _ => 0) (fun l _ => by simp [unit, hki])) (sumN_zero n)

theorem bil_add_left (n : Nat) (G : Nat → Nat → Int) (x x' y : Nat → Int) :
    bil n G (vadd x x') y = bil n G x y + bil n G x' y := by
  simp only [bil, vadd]
  rw [← sumN_add]
  apply sumN_congr
  intro i _
  rw [← sumN_add]
  apply sumN_congr
  intro j _
  int_ring

theorem bil_add_right (n : Nat) (G : Nat → Nat → Int) (x y y' : Nat → Int) :
    bil n G x (vadd y y') = bil n G x y + bil n G x y' := by
  simp only [bil, vadd]
  rw [← sumN_add]
  apply sumN_congr
  intro i _
  rw [← sumN_add]
  apply sumN_congr
  intro j _
  int_ring

theorem qf_add (n : Nat) (G : Nat → Nat → Int) (x y : Nat → Int) :
    qf n G (vadd x y) = qf n G x + bil n G x y + bil n G y x + qf n G y := by
  simp only [qf]
  rw [bil_add_left, bil_add_right, bil_add_right]
  omega

theorem qf_unit (n : Nat) (G : Nat → Nat → Int) (i : Nat) (hi : i < n) :
    qf n G (unit i) = G i i := bil_unit n G i i hi hi

/-- Disjoint sector supports on `0..n-1`. -/
def Disjoint (n : Nat) (u v : Nat → Int) : Prop := ∀ k, k < n → u k = 0 ∨ v k = 0

/-- Sector additivity of the readout. -/
def SectorAdditive (n : Nat) (G : Nat → Nat → Int) : Prop :=
  ∀ u v, Disjoint n u v → qf n G (vadd u v) = qf n G u + qf n G v

/-- Sector additivity forces `G_ij + G_ji = 0` off the diagonal (no symmetry assumed). -/
theorem offdiag_pair_sum (n : Nat) (G : Nat → Nat → Int) (hA : SectorAdditive n G)
    (i j : Nat) (hi : i < n) (hj : j < n) (hij : i ≠ j) : G i j + G j i = 0 := by
  have hd : Disjoint n (unit i) (unit j) := by
    intro k _
    if hk : k = i then
      right; simp [unit, hk, hij]
    else
      left; simp [unit, hk]
  have h := hA _ _ hd
  rw [qf_add, bil_unit n G i j hi hj, bil_unit n G j i hj hi] at h
  omega

/-- A sector permutation of `0..n-1`, given with its inverse. -/
structure Perm (n : Nat) where
  fwd : Nat → Nat
  inv : Nat → Nat
  fwd_lt : ∀ i, i < n → fwd i < n
  inv_lt : ∀ i, i < n → inv i < n
  inv_fwd : ∀ i, i < n → inv (fwd i) = i
  fwd_inv : ∀ i, i < n → fwd (inv i) = i

/-- The coordinate action `(σ x)_i = x_{σ⁻¹ i}`, so that `σ e_j = e_{σ j}`. -/
def permute {n : Nat} (σ : Perm n) (x : Nat → Int) : Nat → Int := fun i => x (σ.inv i)

/-- Invariance of the readout under a sector permutation. -/
def Invariant (n : Nat) (G : Nat → Nat → Int) (σ : Perm n) : Prop :=
  ∀ x, qf n G (permute σ x) = qf n G x

theorem permute_unit {n : Nat} (σ : Perm n) (j : Nat) (hj : j < n) :
    ∀ k, k < n → permute σ (unit j) k = unit (σ.fwd j) k := by
  intro k hk
  simp only [permute, unit]
  if h : σ.inv k = j then
    have : k = σ.fwd j := by rw [← h, σ.fwd_inv k hk]
    rw [if_pos h, if_pos this]
  else
    have : k ≠ σ.fwd j := by
      intro e; apply h; rw [e, σ.inv_fwd j hj]
    simp [h, this]

theorem diag_invariant (n : Nat) (G : Nat → Nat → Int) (σ : Perm n) (hσ : Invariant n G σ)
    (j : Nat) (hj : j < n) : G (σ.fwd j) (σ.fwd j) = G j j := by
  have h := hσ (unit j)
  simp only [qf] at h
  rw [bil_congr n G _ (unit (σ.fwd j)) _ (unit (σ.fwd j)) (permute_unit σ j hj)
    (permute_unit σ j hj)] at h
  rw [← bil_unit n G _ _ (σ.fwd_lt j hj) (σ.fwd_lt j hj), ← bil_unit n G j j hj hj]
  exact h

/-- The orbit relation of the group generated by a list of sector permutations: start at
`i` and apply members of `S` or their inverses. -/
inductive Reach {n : Nat} (S : List (Perm n)) (i : Nat) : Nat → Prop
  | refl : Reach S i i
  | fwd {σ : Perm n} {j : Nat} : σ ∈ S → Reach S i j → Reach S i (σ.fwd j)
  | bwd {σ : Perm n} {j : Nat} : σ ∈ S → Reach S i j → Reach S i (σ.inv j)

theorem reach_lt {n : Nat} {S : List (Perm n)} {i j : Nat} (hi : i < n) (h : Reach S i j) :
    j < n := by
  induction h with
  | refl => exact hi
  | fwd _ _ ih => exact Perm.fwd_lt _ _ ih
  | bwd _ _ ih => exact Perm.inv_lt _ _ ih

/-- Invariance makes the diagonal constant on each orbit of the generated group. -/
theorem diag_const_on_orbit (n : Nat) (G : Nat → Nat → Int) (S : List (Perm n))
    (hS : ∀ σ ∈ S, Invariant n G σ) {i j : Nat} (hi : i < n) (h : Reach S i j) :
    G j j = G i i := by
  induction h with
  | refl => rfl
  | @fwd σ k hσ hr ih =>
    rw [diag_invariant n G σ (hS σ hσ) k (reach_lt hi hr)]; exact ih
  | @bwd σ k hσ hr ih =>
    have hk := reach_lt hi hr
    have e := diag_invariant n G σ (hS σ hσ) (σ.inv k) (σ.inv_lt k hk)
    rw [σ.fwd_inv k hk] at e
    rw [← e]; exact ih

/-- The generated group acts transitively: every sector is reached from sector `0`. -/
def Transitive (n : Nat) (S : List (Perm n)) : Prop := ∀ j, j < n → Reach S 0 j

/-- Sector-form uniqueness: a symmetric Gram array whose readout is sector additive and
invariant under a list of sector permutations generating a transitive group is `G 0 0`
times the identity. -/
theorem sector_form_scalar (n : Nat) (G : Nat → Nat → Int) (S : List (Perm n))
    (hsym : ∀ i j, i < n → j < n → G i j = G j i) (hA : SectorAdditive n G)
    (hS : ∀ σ ∈ S, Invariant n G σ) (hT : Transitive n S) :
    ∀ i j, i < n → j < n → G i j = if i = j then G 0 0 else 0 := by
  intro i j hi hj
  if hij : i = j then
    subst hij
    simp only [if_true]
    exact diag_const_on_orbit n G S hS (by omega) (hT i hi)
  else
    simp only [hij, if_false]
    have h1 := offdiag_pair_sum n G hA i j hi hj hij
    have h2 := hsym i j hi hj
    omega

/-- The readout of a selected form is `c Σ x_i²` with `c = G 0 0`. -/
theorem sector_readout_scalar (n : Nat) (G : Nat → Nat → Int) (S : List (Perm n))
    (hsym : ∀ i j, i < n → j < n → G i j = G j i) (hA : SectorAdditive n G)
    (hS : ∀ σ ∈ S, Invariant n G σ) (hT : Transitive n S) (x : Nat → Int) :
    qf n G x = G 0 0 * sumN n (fun i => x i * x i) := by
  have hG := sector_form_scalar n G S hsym hA hS hT
  simp only [qf, bil]
  have : ∀ i, i < n → sumN n (fun j => x i * G i j * x j) = G 0 0 * (x i * x i) := by
    intro i hi
    rw [sumN_single n i _ hi]
    · rw [hG i i hi hi]; simp only [if_true]; int_ring
    · intro k hk hki
      rw [hG i k hi hk, if_neg (Ne.symm hki)]; int_ring
  rw [sumN_congr n _ _ this, sumN_mul_left]

/-- A transitivity witness in the iterate form of
`LocalGlobalObstruction.transitive_action_forces_uniform_weights_general` (every sector is
`σ^k 0` for some `k`) is a transitivity witness here. -/
theorem transitive_of_iterEdge {n : Nat} (S : List (Perm n)) (σ : Perm n) (hσ : σ ∈ S)
    (h : ∀ e, e < n → ∃ k, OmegaCodex.LocalGlobalObstruction.iterEdge σ.fwd k 0 = e) :
    Transitive n S := by
  intro j hj
  obtain ⟨k, hk⟩ := h j hj
  rw [← hk]
  clear hk
  induction k with
  | zero => exact Reach.refl
  | succ m ih => exact Reach.fwd hσ ih

/-! ### Countermodels: each hypothesis of `sector_form_scalar` is needed -/

/-- The swap of sectors `0` and `1`. -/
def swap01 (n : Nat) (h : 2 ≤ n) : Perm n where
  fwd := fun i => if i = 0 then 1 else if i = 1 then 0 else i
  inv := fun i => if i = 0 then 1 else if i = 1 then 0 else i
  fwd_lt := by intro i hi; split <;> (try split) <;> omega
  inv_lt := by intro i hi; split <;> (try split) <;> omega
  inv_fwd := by intro i _; split <;> (try split) <;> simp_all
  fwd_inv := by intro i _; split <;> (try split) <;> simp_all

def diag12 : Nat → Nat → Int := fun i j => if i = j then (if i = 0 then 1 else 2) else 0
def diag112 : Nat → Nat → Int := fun i j => if i = j then (if i = 2 then 2 else 1) else 0
def unif12 : Nat → Nat → Int := fun i j => if i = j then 2 else 1
def skew12 : Nat → Nat → Int := fun i j => if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0

theorem qf_two (G : Nat → Nat → Int) (x : Nat → Int) :
    qf 2 G x = x 0 * G 0 0 * x 0 + x 0 * G 0 1 * x 1 + (x 1 * G 1 0 * x 0 + x 1 * G 1 1 * x 1) := by
  simp only [qf, bil, sumN]; omega

theorem qf_three (G : Nat → Nat → Int) (x : Nat → Int) :
    qf 3 G x = x 0 * G 0 0 * x 0 + x 0 * G 0 1 * x 1 + x 0 * G 0 2 * x 2 +
      (x 1 * G 1 0 * x 0 + x 1 * G 1 1 * x 1 + x 1 * G 1 2 * x 2) +
      (x 2 * G 2 0 * x 0 + x 2 * G 2 1 * x 1 + x 2 * G 2 2 * x 2) := by
  simp only [qf, bil, sumN]; omega

/-- A diagonal array is sector additive. -/
theorem diagonal_sectorAdditive (n : Nat) (d : Nat → Int) :
    SectorAdditive n (fun i j => if i = j then d i else 0) := by
  intro u v huv
  have hq : ∀ x : Nat → Int, qf n (fun i j => if i = j then d i else 0) x =
      sumN n (fun i => d i * (x i * x i)) := by
    intro x
    simp only [qf, bil]
    apply sumN_congr
    intro i hi
    rw [sumN_single n i _ hi]
    · simp only [if_true]; int_ring
    · intro k _ hki; simp only [if_neg (Ne.symm hki)]; int_ring
  rw [hq, hq, hq, ← sumN_add]
  apply sumN_congr
  intro k hk
  simp only [vadd]
  rcases huv k hk with h | h <;> rw [h] <;> int_ring

/-- `diag(1, 2)` with no permutation: symmetric, sector additive, vacuously invariant, not a
scalar form (the transitivity hypothesis is needed); it is not invariant under the swap. -/
theorem diag12_countermodel :
    SectorAdditive 2 diag12 ∧ (∀ i j, diag12 i j = diag12 j i) ∧ diag12 1 1 ≠ diag12 0 0 ∧
      ¬ Invariant 2 diag12 (swap01 2 (by decide)) := by
  refine ⟨?_, ?_, by decide, ?_⟩
  · have : diag12 = fun i j => if i = j then (if i = 0 then 1 else 2) else 0 := rfl
    rw [this]; exact diagonal_sectorAdditive 2 _
  · intro i j; simp only [diag12]; split <;> split <;> simp_all
  · intro h
    have := h (unit 0)
    rw [qf_two, qf_two] at this
    simp [permute, swap01, unit, diag12] at this

/-- `diag(1, 1, 2)` with the swap of sectors `0, 1`: invariant, the diagonal is constant on
the orbit `{0, 1}` and differs on the orbit `{2}`. -/
theorem diag112_countermodel :
    SectorAdditive 3 diag112 ∧ Invariant 3 diag112 (swap01 3 (by decide)) ∧
      diag112 0 0 = diag112 1 1 ∧ diag112 2 2 ≠ diag112 0 0 := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · have : diag112 = fun i j => if i = j then (if i = 2 then 2 else 1) else 0 := rfl
    rw [this]; exact diagonal_sectorAdditive 3 _
  · intro x
    rw [qf_three, qf_three]
    simp [permute, swap01, diag112]
    omega

/-- `[[2, 1], [1, 2]] = 1 + J`: symmetric and invariant under the transitive swap, not sector
additive, not a scalar form. -/
theorem unif12_countermodel :
    Invariant 2 unif12 (swap01 2 (by decide)) ∧ Transitive 2 [swap01 2 (by decide)] ∧
      (∀ i j, unif12 i j = unif12 j i) ∧ ¬ SectorAdditive 2 unif12 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    rw [qf_two, qf_two]
    simp [permute, swap01, unif12]
    int_ring
  · intro j hj
    match j, hj with
    | 0, _ => exact Reach.refl
    | 1, _ => exact Reach.fwd (List.mem_singleton.mpr rfl) Reach.refl
  · intro i j; simp only [unif12]; split <;> split <;> simp_all
  · intro h
    have := offdiag_pair_sum 2 unif12 h 0 1 (by decide) (by decide) (by decide)
    simp [unif12] at this

/-- The skew array `[[0, 1], [-1, 0]]` has the zero readout: sector additive and invariant
under the transitive swap, yet not of the form `c I`; the symmetry hypothesis is needed. -/
theorem skew12_countermodel :
    SectorAdditive 2 skew12 ∧ Invariant 2 skew12 (swap01 2 (by decide)) ∧ skew12 0 1 ≠ 0 := by
  have hz : ∀ x, qf 2 skew12 x = 0 := by
    intro x; rw [qf_two]; simp [skew12]; int_ring
  refine ⟨?_, ?_, by decide⟩
  · intro u v _; rw [hz, hz, hz]; rfl
  · intro x; rw [hz, hz]

/-! ### Two Hermitian sectors over `Z[i]` -/

/-- The readout `re(x* H x)` of a Hermitian `2 × 2` form `H = [[h00, p + qi], [p - qi, h11]]`
on `x = (a0 + b0 i, a1 + b1 i)`. -/
def hermReadout (h00 h11 p q : Int) (a0 b0 a1 b1 : Int) : Int :=
  h00 * (a0 * a0 + b0 * b0) + h11 * (a1 * a1 + b1 * b1) +
    2 * (p * (a0 * a1 + b0 * b1) - q * (a0 * b1 - a1 * b0))

/-- Sector additivity on the two Gaussian sectors forces the off-diagonal entry to vanish:
real part along the direction `1`, imaginary part along the direction `i`. -/
theorem herm_sector_additive_offdiag (h00 h11 p q : Int)
    (hA : ∀ a0 b0 a1 b1, hermReadout h00 h11 p q a0 b0 a1 b1 =
      hermReadout h00 h11 p q a0 b0 0 0 + hermReadout h00 h11 p q 0 0 a1 b1) :
    p = 0 ∧ q = 0 := by
  have h1 := hA 1 0 1 0
  have h2 := hA 1 0 0 1
  simp only [hermReadout] at h1 h2
  exact ⟨by omega, by omega⟩

/-- The imaginary leak `[[1, i], [-i, 1]]` is additive along the real directions and not
along `(e0, i e1)`. -/
theorem imag_leak_countermodel :
    (∀ a0 a1, hermReadout 1 1 0 1 a0 0 a1 0 =
      hermReadout 1 1 0 1 a0 0 0 0 + hermReadout 1 1 0 1 0 0 a1 0) ∧
    hermReadout 1 1 0 1 1 0 0 1 ≠ hermReadout 1 1 0 1 1 0 0 0 + hermReadout 1 1 0 1 0 0 0 1 := by
  refine ⟨?_, by decide⟩
  intro a0 a1
  simp only [hermReadout]
  int_ring

end Sector

/-! ## 7. Effects on `2 × 2` rational symmetric matrices -/

namespace Effect2

/-- A rational symmetric `2 × 2` matrix `[[a, b], [b, d]]`. -/
structure Sym2 where
  a : Rat
  b : Rat
  d : Rat
  deriving DecidableEq

theorem sym2_ext {x y : Sym2} (ha : x.a = y.a) (hb : x.b = y.b) (hd : x.d = y.d) : x = y := by
  cases x; cases y; simp only at ha hb hd; subst ha; subst hb; subst hd; rfl

instance : Add Sym2 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.d + y.d⟩⟩

@[simp] private theorem add_a (x y : Sym2) : (x + y).a = x.a + y.a := rfl
@[simp] private theorem add_b (x y : Sym2) : (x + y).b = x.b + y.b := rfl
@[simp] private theorem add_d (x y : Sym2) : (x + y).d = x.d + y.d := rfl

def smul (t : Rat) (x : Sym2) : Sym2 := ⟨t * x.a, t * x.b, t * x.d⟩

/-- The order unit `I`. -/
def one : Sym2 := ⟨1, 0, 1⟩

/-- `I - x`. -/
def compl (x : Sym2) : Sym2 := ⟨1 - x.a, -x.b, 1 - x.d⟩

/-- Positive semidefinite in the quadratic-form order: `a ≥ 0`, `d ≥ 0`, `b² ≤ a d`. -/
def PSD (x : Sym2) : Prop := 0 ≤ x.a ∧ 0 ≤ x.d ∧ x.b * x.b ≤ x.a * x.d

/-- An effect: `0 ≤ E ≤ I`. -/
def Effect (x : Sym2) : Prop := PSD x ∧ PSD (compl x)

instance (x : Sym2) : Decidable (PSD x) := by unfold PSD; exact inferInstance
instance (x : Sym2) : Decidable (Effect x) := by unfold Effect; exact inferInstance

/-- The rational `1/2`. -/
def half : Rat := Q.mk ⟨1, 2, by decide⟩

def E00 : Sym2 := ⟨1, 0, 0⟩
def E11 : Sym2 := ⟨0, 0, 1⟩
/-- The projector onto `(1, 1)/√2`. -/
def Pp : Sym2 := ⟨half, half, half⟩
/-- The projector onto `(1, -1)/√2`. -/
def Pm : Sym2 := ⟨half, -half, half⟩

/-- `tr(r E) = r00 E00 + 2 r01 E01 + r11 E11`. -/
def pair (r e : Sym2) : Rat := r.a * e.a + (r.b * e.b + r.b * e.b) + r.d * e.d

/-- Effect additivity: `v(E + F) = v(E) + v(F)` whenever `E`, `F` and `E + F` are effects. -/
def Additive (v : Sym2 → Rat) : Prop :=
  ∀ E F, Effect E → Effect F → Effect (E + F) → v (E + F) = v E + v F

/-- The representing matrix read off the valuation: `ρ00 = v(E00)`, `ρ11 = v(E11)`,
`ρ01 = (v(P₊) - v(P₋))/2`. -/
def repr (v : Sym2 → Rat) : Sym2 := ⟨v E00, (v Pp - v Pm) * half, v E11⟩

theorem basis_effects : Effect E00 ∧ Effect E11 ∧ Effect Pp ∧ Effect Pm ∧ Effect one := by
  decide

/-! ### Rational order facts -/

private theorem nn_of_eq {x y : Rat} (h : x = y) (hy : 0 ≤ y) : 0 ≤ x := h ▸ hy

private theorem le_of_nn {x y : Rat} (h : 0 ≤ y - x) : x ≤ y := (Q.le_iff_sub_nonneg x y).mpr h

private theorem nn_of_le {x y : Rat} (h : x ≤ y) : 0 ≤ y - x := (Q.le_iff_sub_nonneg x y).mp h

private theorem nn_add {x y : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x + y := Q.add_nonneg hx hy

private theorem nn_mul {x y : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := Q.mul_nonneg hx hy

private theorem nn_of_double {x : Rat} (h : 0 ≤ x + x) : 0 ≤ x := by
  induction x using Quotient.ind with
  | _ r =>
    change 0 * (r.den * r.den) ≤ (r.num * r.den + r.num * r.den) * 1 at h
    change 0 * r.den ≤ r.num * 1
    have hd := r.den_pos
    have h0 : (0 : Int) * (r.den * r.den) = 0 := Int.zero_mul _
    have h1 : 0 ≤ r.num * r.den := by omega
    if hn : 0 ≤ r.num then omega
    else
      have : r.num * r.den < 0 := Int.mul_neg_of_neg_of_pos (by omega) hd
      omega

private theorem sign_cases (x : Rat) : 0 ≤ x ∨ 0 ≤ -x := by
  induction x using Quotient.ind with
  | _ r =>
    change 0 * r.den ≤ r.num * 1 ∨ 0 * r.den ≤ (-r.num) * 1
    have h0 : (0 : Int) * r.den = 0 := Int.zero_mul _
    omega

private theorem nn_of_pos {x : Rat} (h : 0 < x) : 0 ≤ x := by
  induction x using Quotient.ind with
  | _ r => change 0 * r.den < r.num * 1 at h; change 0 * r.den ≤ r.num * 1; omega

private theorem half_add_half : half + half = 1 := by decide

private theorem mul_cancel_left {c x y : Rat} (hc : c ≠ 0) (h : c * x = c * y) : x = y := by
  have h1 : c * (x - y) = 0 := by
    have : c * (x - y) = c * x - c * y := Q.mul_sub c x y
    rw [this, h, Q.sub_self]
  rcases Q.mul_eq_zero.mp h1 with h2 | h2
  · exact absurd h2 hc
  · exact Q.eq_of_sub_eq_zero h2

/-! ### The unit axiom gives trace one -/

/-- The unit axiom gives trace one: `tr ρ = v(I) = 1`. -/
theorem repr_trace (v : Sym2 → Rat) (hv : Additive v) (hu : v one = 1) :
    (repr v).a + (repr v).d = 1 := by
  obtain ⟨h00, h11, _, _, hone⟩ := basis_effects
  have e : E00 + E11 = one := by decide
  have := hv E00 E11 h00 h11 (e ▸ hone)
  rw [e, hu] at this
  simp only [repr]
  exact this.symm

/-! ### Controls: each axiom of the valuation is used -/

/-- `E ↦ E00²` is unital and nonnegative but not additive (`v(I/2 + I/2) = 1 ≠ 1/4 + 1/4`). -/
def squareVal (E : Sym2) : Rat := E.a * E.a

theorem squareVal_control :
    squareVal one = 1 ∧ (∀ E, 0 ≤ squareVal E) ∧ ¬ Additive squareVal := by
  refine ⟨by decide, fun E => rat_square_nonnegative _, ?_⟩
  intro h
  have := h (smul half one) (smul half one) (by decide) (by decide) (by decide)
  revert this
  decide

/-- `E ↦ 2 E00 - E11` is additive and unital but negative on `E11`; its representing matrix
`diag(2, -1)` is not positive semidefinite. -/
def tiltVal (E : Sym2) : Rat := E.a + E.a - E.d

theorem tiltVal_control :
    Additive tiltVal ∧ tiltVal one = 1 ∧ tiltVal E11 < 0 ∧ ¬ PSD (repr tiltVal) := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro E F _ _ _
  simp only [tiltVal, add_a, add_d]
  rat_ring

/-- `E ↦ 2 E00` is additive and nonnegative on effects but not unital; its representing
matrix has trace `2`. -/
def doubleVal (E : Sym2) : Rat := E.a + E.a

theorem doubleVal_control :
    Additive doubleVal ∧ (∀ E, Effect E → 0 ≤ doubleVal E) ∧ (repr doubleVal).a +
      (repr doubleVal).d = 2 := by
  refine ⟨?_, ?_, by decide⟩
  · intro E F _ _ _
    simp only [doubleVal, add_a]
    rat_ring
  · intro E hE
    exact nn_add hE.1.1 hE.1.1

/-! ### Additivity on projector pairs does not suffice in dimension two -/

/-- `w(E) = t/2 + z³/(2t²)` with `t = tr E`, `z = E00 - E11` (and `w = 0` at `t = 0`). -/
def cubicVal (E : Sym2) : Rat :=
  (E.a + E.d) * half + (E.a - E.d) * (E.a - E.d) * (E.a - E.d) * half *
    ((E.a + E.d) * (E.a + E.d))⁻¹

/-- `w(P) + w(I - P) = 1` for every trace-one matrix `P`, in particular for every rank-one
projector, and `w(I) = 1`. -/
theorem cubic_projector_pairs (E : Sym2) (h : E.a + E.d = 1) :
    cubicVal E + cubicVal (compl E) = 1 := by
  have hc : (compl E).a + (compl E).d = 1 := by
    simp only [compl]
    have : (1 - E.a) + (1 - E.d) = (1 + 1) - (E.a + E.d) := by rat_ring
    rw [this, h]; decide
  simp only [cubicVal]
  rw [hc, h, show ((1 : Rat) * 1)⁻¹ = 1 by decide]
  simp only [compl]
  have : (1 - E.a) - (1 - E.d) = -(E.a - E.d) := by rat_ring
  rw [this]
  generalize E.a - E.d = z
  have e : 1 * half + z * z * z * half * 1 + (1 * half + -z * -z * -z * half * 1) =
      half + half := by
    rat_ring
  rw [e, half_add_half]

/-- `e1 = P0/2`, `e2 = P₊/2`: both are effects with an effect sum, and
`w(e1) + w(e2) = 1/2 + 1/4 ≠ 9/16 = w(e1 + e2)`. -/
theorem cubic_not_effect_additive :
    cubicVal one = 1 ∧ Effect (smul half E00) ∧ Effect (smul half Pp) ∧
      Effect (smul half E00 + smul half Pp) ∧ cubicVal (smul half E00) = half ∧
      cubicVal (smul half Pp) = half * half ∧
      cubicVal (smul half E00 + smul half Pp) = Q.mk ⟨9, 16, by decide⟩ ∧
      ¬ Additive cubicVal := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro h
  have := h (smul half E00) (smul half Pp) (by decide) (by decide) (by decide)
  revert this
  decide

/-! ### Scalar multiples of an effect -/

private theorem smul_det_identity (u t x y b : Rat) :
    (u + t * x) * (u + t * y) - t * b * (t * b) =
      u * u + u * t * x + u * t * y + t * t * (x * y - b * b) := by
  rat_ring

theorem effect_smul (t : Rat) (E : Sym2) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hE : Effect E) :
    Effect (smul t E) := by
  obtain ⟨⟨ha, hd, hdet⟩, ⟨hca, hcd, hcdet⟩⟩ := hE
  have hu := nn_of_le ht1
  have hdet' := nn_of_le hdet
  have hcdet' := nn_of_le hcdet
  simp only [compl] at hca hcd hcdet'
  refine ⟨⟨nn_mul ht0 ha, nn_mul ht0 hd, le_of_nn ?_⟩, ⟨?_, ?_, le_of_nn ?_⟩⟩
  · exact nn_of_eq (by simp only [smul]; rat_ring) (nn_mul (nn_mul ht0 ht0) hdet')
  · exact nn_of_eq (show 1 - t * E.a = (1 - t) + t * (1 - E.a) by rat_ring)
      (nn_add hu (nn_mul ht0 hca))
  · exact nn_of_eq (show 1 - t * E.d = (1 - t) + t * (1 - E.d) by rat_ring)
      (nn_add hu (nn_mul ht0 hcd))
  · simp only [compl, smul]
    have e1 : 1 - t * E.a = (1 - t) + t * (1 - E.a) := by rat_ring
    have e2 : 1 - t * E.d = (1 - t) + t * (1 - E.d) := by rat_ring
    have e3 : ∀ z : Rat, -z * -z = z * z := fun z => by rat_ring
    simp only [e3] at hcdet' ⊢
    rw [e1, e2]
    exact nn_of_eq (smul_det_identity (1 - t) t (1 - E.a) (1 - E.d) E.b)
      (nn_add (nn_add (nn_add (nn_mul hu hu) (nn_mul (nn_mul hu ht0) hca))
        (nn_mul (nn_mul hu ht0) hcd)) (nn_mul (nn_mul ht0 ht0) hcdet'))

/-! ### Additivity on an interval of rationals is linear -/

private def kq (m : Int) (hm : 0 < m) (k : Nat) : Rat := Q.mk ⟨(k : Int), m, hm⟩
private def natQ (k : Nat) : Rat := Q.mk ⟨(k : Int), 1, by decide⟩

private theorem kq_succ (m : Int) (hm : 0 < m) (k : Nat) :
    kq m hm (k + 1) = kq m hm k + Q.mk ⟨1, m, hm⟩ := by
  apply Quotient.sound
  change ((k + 1 : Nat) : Int) * (m * m) = ((k : Int) * m + 1 * m) * m
  rw [Int.natCast_add, show ((1 : Nat) : Int) = 1 from rfl]; int_ring

private theorem natQ_succ (k : Nat) : natQ (k + 1) = natQ k + 1 := by
  apply Quotient.sound
  change ((k + 1 : Nat) : Int) * (1 * 1) = ((k : Int) * 1 + 1 * 1) * 1
  rw [Int.natCast_add, show ((1 : Nat) : Int) = 1 from rfl]; int_ring

private theorem kq_eq (m : Int) (hm : 0 < m) (k : Nat) :
    kq m hm k = natQ k * Q.mk ⟨1, m, hm⟩ := by
  apply Quotient.sound
  change (k : Int) * (1 * m) = ((k : Int) * 1) * m
  int_ring

private theorem kq_nonneg (m : Int) (hm : 0 < m) (k : Nat) : 0 ≤ kq m hm k := by
  change 0 * m ≤ (k : Int) * 1
  have : (0 : Int) * m = 0 := Int.zero_mul _
  omega

private theorem kq_le_one (m : Int) (hm : 0 < m) (k : Nat) (hk : (k : Int) ≤ m) :
    kq m hm k ≤ 1 := by
  change (k : Int) * 1 ≤ 1 * m
  omega

/-- A map `f : Q → Q` additive on pairs of nonnegative rationals with sum at most `1` is
`f x = x f(1)` on `[0, 1]`. -/
theorem interval_additive_linear (f : Rat → Rat)
    (hf : ∀ x y, 0 ≤ x → 0 ≤ y → x + y ≤ 1 → f (x + y) = f x + f y)
    (x : Rat) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : f x = x * f 1 := by
  induction x using Quotient.ind with
  | _ r =>
    obtain ⟨n, m, hm⟩ := r
    change 0 * m ≤ n * 1 at hx0
    change n * 1 ≤ 1 * m at hx1
    have h0m : (0 : Int) * m = 0 := Int.zero_mul _
    have hn : 0 ≤ n := by omega
    let u : Rat := Q.mk ⟨1, m, hm⟩
    have hf0 : f 0 = 0 := by
      have := hf 0 0 (by decide) (by decide) (by decide)
      rw [Q.add_zero] at this
      have h2 : f 0 + f 0 - f 0 = f 0 := by rat_ring
      rw [← this, Q.sub_self] at h2
      exact h2.symm
    have hu0 : 0 ≤ u := by change 0 * m ≤ 1 * 1; omega
    have step : ∀ k : Nat, (k : Int) ≤ m → f (kq m hm k) = natQ k * f u := by
      intro k
      induction k with
      | zero =>
        intro _
        have e : kq m hm 0 = 0 := Quotient.sound (by change (0 : Int) * 1 = 0 * m; omega)
        have e2 : natQ 0 = 0 := rfl
        rw [e, hf0, e2, Q.zero_mul]
      | succ k ih =>
        intro hk
        have hk' : (k : Int) ≤ m := by omega
        rw [kq_succ, hf _ _ (kq_nonneg m hm k) hu0 (by rw [← kq_succ]; exact kq_le_one m hm _ hk),
          ih hk', natQ_succ]
        rat_ring
    have hmn : (m.toNat : Int) = m := Int.toNat_of_nonneg (by omega)
    have hnn : (n.toNat : Int) = n := Int.toNat_of_nonneg hn
    have hone : kq m hm m.toNat = 1 :=
      Quotient.sound (by change ((m.toNat : Nat) : Int) * 1 = 1 * m; omega)
    have hx : Q.mk ⟨n, m, hm⟩ = kq m hm n.toNat := by
      apply Quotient.sound; change n * m = ((n.toNat : Nat) : Int) * m; rw [hnn]
    have hum : natQ m.toNat * u = 1 := by rw [← kq_eq, hone]
    have h1 := step m.toNat (by omega)
    rw [hone] at h1
    show f (Q.mk ⟨n, m, hm⟩) = Q.mk ⟨n, m, hm⟩ * f 1
    rw [hx, step n.toNat (by omega), kq_eq, h1]
    calc natQ n.toNat * f u = natQ n.toNat * ((natQ m.toNat * u) * f u) := by rw [hum, Q.one_mul]
      _ = natQ n.toNat * u * (natQ m.toNat * f u) := by rat_ring

/-- An additive valuation is homogeneous on scalar multiples `t E`, `0 ≤ t ≤ 1`, of an
effect. -/
theorem val_smul (v : Sym2 → Rat) (hv : Additive v) (E : Sym2) (hE : Effect E) (t : Rat)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : v (smul t E) = t * v E := by
  have h := interval_additive_linear (fun s => v (smul s E)) (by
    intro x y hx hy hxy
    have hx1 : x ≤ 1 := le_of_nn (nn_of_eq (show 1 - x = (1 - (x + y)) + y by rat_ring)
      (nn_add (nn_of_le hxy) hy))
    have hy1 : y ≤ 1 := le_of_nn (nn_of_eq (show 1 - y = (1 - (x + y)) + x by rat_ring)
      (nn_add (nn_of_le hxy) hx))
    have e : smul (x + y) E = smul x E + smul y E := by
      apply sym2_ext <;> simp only [smul, add_a, add_b, add_d] <;> rat_ring
    simp only [e]
    exact hv _ _ (effect_smul x E hx hx1 hE) (effect_smul y E hy hy1 hE)
      (e ▸ effect_smul (x + y) E (nn_add hx hy) hxy hE)) t ht0 ht1
  have e1 : smul 1 E = E := by apply sym2_ext <;> simp only [smul] <;> rat_ring
  simp only [e1] at h
  exact h

/-! ### Rank-one squares -/

private theorem pair_smul (r e : Sym2) (t : Rat) : pair r (smul t e) = t * pair r e := by
  simp only [pair, smul]; rat_ring

/-- A symmetric record that is nonnegative on every rank-one square is positive semidefinite. -/
private theorem psd_of_rank_one (r : Sym2)
    (hq : ∀ x0 x1 : Rat, 0 ≤ pair r ⟨x0 * x0, x0 * x1, x1 * x1⟩) : PSD r := by
  obtain ⟨a, b, d⟩ := r
  have ha : 0 ≤ a := nn_of_eq (by simp only [pair]; rat_ring) (hq 1 0)
  have hd : 0 ≤ d := nn_of_eq (by simp only [pair]; rat_ring) (hq 0 1)
  refine ⟨ha, hd, le_of_nn ?_⟩
  if hd0 : d = 0 then
    subst hd0
    have h := hq (b + b) (-(a + 1))
    have e : pair ⟨a, b, 0⟩ ⟨(b + b) * (b + b), (b + b) * -(a + 1), -(a + 1) * -(a + 1)⟩ =
        ((-(b * b) + -(b * b)) + (-(b * b) + -(b * b))) := by
      simp only [pair]; rat_ring
    rw [e] at h
    exact nn_of_eq (by rat_ring) (nn_of_double (nn_of_double h))
  else
    have hdp : 0 < d := Q.pos_of_nonneg_of_ne_zero hd hd0
    have h := hq d (-b)
    have e : pair ⟨a, b, d⟩ ⟨d * d, d * -b, -b * -b⟩ = d * (a * d - b * b) := by
      simp only [pair]; rat_ring
    rw [e] at h
    exact Q.le_of_mul_le_mul_left (by rw [Q.mul_zero]; exact h) hdp

/-! ### The trace form -/

/-- `q = 1/4`. -/
private def qq : Rat := half * half

private theorem qq_facts : 0 ≤ qq ∧ qq ≤ 1 ∧ qq ≠ 0 ∧ 0 ≤ half ∧
    0 ≤ 1 - qq - qq * half ∧ 0 ≤ (1 - qq - qq * half) - qq * half := by decide

private theorem det_corner (al be c A B s : Rat) (hal : al = c + A) (hbe : be = c + B)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hcs : 0 ≤ c - s) (hcs2 : 0 ≤ c + s) :
    0 ≤ al * be - -s * -s := by
  have hc : 0 ≤ c := nn_of_double (nn_of_eq (show c + c = (c - s) + (c + s) by rat_ring)
    (nn_add hcs hcs2))
  rw [hal, hbe]
  exact nn_of_eq (show (c + A) * (c + B) - -s * -s = A * B + c * A + c * B + (c - s) * (c + s)
    by rat_ring) (nn_add (nn_add (nn_add (nn_mul hA hB) (nn_mul hc hA)) (nn_mul hc hB))
      (nn_mul hcs hcs2))

/-- A matrix `[[x + s, s], [s, y + s]]` with `0 ≤ x, y ≤ 1/4` and `0 ≤ s ≤ 1/8` is an effect. -/
private theorem effect_corner (x y s : Rat) (hx : 0 ≤ x) (hxq : x ≤ qq) (hy : 0 ≤ y)
    (hyq : y ≤ qq) (hs : 0 ≤ s) (hsq : s ≤ qq * half) : Effect ⟨x + s, s, y + s⟩ := by
  obtain ⟨_, _, _, _, hc0, hc1⟩ := qq_facts
  have hA : 0 ≤ (qq - x) + (qq * half - s) := nn_add (nn_of_le hxq) (nn_of_le hsq)
  have hB : 0 ≤ (qq - y) + (qq * half - s) := nn_add (nn_of_le hyq) (nn_of_le hsq)
  have hcs : 0 ≤ (1 - qq - qq * half) - s :=
    nn_of_eq (show (1 - qq - qq * half) - s = ((1 - qq - qq * half) - qq * half) + (qq * half - s)
      by rat_ring) (nn_add hc1 (nn_of_le hsq))
  have hcs2 : 0 ≤ (1 - qq - qq * half) + s := nn_add hc0 hs
  refine ⟨⟨nn_add hx hs, nn_add hy hs, le_of_nn ?_⟩, ⟨?_, ?_, le_of_nn ?_⟩⟩
  · exact nn_of_eq (show (x + s) * (y + s) - s * s = x * y + x * s + s * y by rat_ring)
      (nn_add (nn_add (nn_mul hx hy) (nn_mul hx hs)) (nn_mul hs hy))
  · simp only [compl]
    exact nn_of_eq (show 1 - (x + s) = (1 - qq - qq * half) + ((qq - x) + (qq * half - s))
      by rat_ring) (nn_add hc0 hA)
  · simp only [compl]
    exact nn_of_eq (show 1 - (y + s) = (1 - qq - qq * half) + ((qq - y) + (qq * half - s))
      by rat_ring) (nn_add hc0 hB)
  · simp only [compl]
    exact det_corner _ _ _ _ _ s (by rat_ring) (by rat_ring) hA hB hcs hcs2

private theorem effect_bounds (E : Sym2) (hE : Effect E) :
    0 ≤ E.a ∧ E.a ≤ 1 ∧ 0 ≤ E.d ∧ E.d ≤ 1 ∧ E.b ≤ 1 := by
  obtain ⟨⟨ha, hd, hdet⟩, ⟨hca, hcd, _⟩⟩ := hE
  simp only [compl] at hca hcd
  have hb2 : 0 ≤ 1 - E.b * E.b := nn_of_eq
    (show 1 - E.b * E.b = (1 - E.a) + E.a * (1 - E.d) + (E.a * E.d - E.b * E.b) by rat_ring)
    (nn_add (nn_add hca (nn_mul ha hcd)) (nn_of_le hdet))
  have hb1 : 0 ≤ 1 - E.b := nn_of_double (nn_of_eq
    (show (1 - E.b) + (1 - E.b) = (1 - E.b) * (1 - E.b) + (1 - E.b * E.b) by rat_ring)
    (nn_add (rat_square_nonnegative _) hb2))
  exact ⟨ha, le_of_nn hca, hd, le_of_nn hcd, le_of_nn hb1⟩

/-- The case `b ≥ 0` of the trace form. -/
private theorem trace_form_nonneg_b (v : Sym2 → Rat) (hv : Additive v) (E : Sym2)
    (hE : Effect E) (hb : 0 ≤ E.b) :
    v E = E.a * v E00 + E.d * v E11 + E.b * (v Pp - v Pm) := by
  obtain ⟨hq0, hq1, hqne, hh0, _, _⟩ := qq_facts
  obtain ⟨ha0, ha1, hd0, hd1, hb1⟩ := effect_bounds E hE
  obtain ⟨h00, h11, hpp, hpm, _⟩ := basis_effects
  have hle : ∀ z : Rat, 0 ≤ z → z ≤ 1 → qq * z ≤ qq := fun z _ hz1 =>
    le_of_nn (nn_of_eq (show qq - qq * z = qq * (1 - z) by rat_ring) (nn_mul hq0 (nn_of_le hz1)))
  have hle1 : ∀ z : Rat, 0 ≤ z → z ≤ 1 → qq * z ≤ 1 := fun z hz0 hz1 =>
    le_of_nn (nn_of_eq (show 1 - qq * z = (1 - qq) + (qq - qq * z) by rat_ring)
      (nn_add (nn_of_le hq1) (nn_of_le (hle z hz0 hz1))))
  have hbh : qq * E.b * half ≤ qq * half :=
    le_of_nn (nn_of_eq (show qq * half - qq * E.b * half = qq * half * (1 - E.b) by rat_ring)
      (nn_mul (nn_mul hq0 hh0) (nn_of_le hb1)))
  let X := smul (qq * E.a) E00
  let Y := smul (qq * E.d) E11
  let Z := smul (qq * E.b) Pp
  have hYZ : Y + Z = ⟨0 + qq * E.b * half, qq * E.b * half, qq * E.d + qq * E.b * half⟩ := by
    apply sym2_ext <;> simp only [Y, Z, smul, add_a, add_b, add_d, E11, Pp] <;> rat_ring
  have hb' : qq * E.b - qq * E.b * half = qq * E.b * half := by
    have : qq * E.b - qq * E.b * half - qq * E.b * half = qq * E.b * (1 - (half + half)) := by
      rat_ring
    rw [half_add_half, Q.sub_self, Q.mul_zero] at this
    have h2 := Q.eq_of_sub_eq_zero this
    exact h2
  have hXYZ : X + (Y + Z) = ⟨qq * E.a + qq * E.b * half, qq * E.b * half,
      qq * E.d + qq * E.b * half⟩ := by
    apply sym2_ext <;> simp only [X, Y, Z, smul, add_a, add_b, add_d, E00, E11, Pp] <;> rat_ring
  have hL : smul qq E + smul (qq * E.b) Pm = X + (Y + Z) := by
    rw [hXYZ]
    apply sym2_ext
    · simp only [smul, add_a, Pm]
    · exact (show qq * E.b + qq * E.b * -half = qq * E.b - qq * E.b * half by rat_ring).trans hb'
    · simp only [smul, add_d, Pm]
  have hsn : 0 ≤ qq * E.b * half := nn_mul (nn_mul hq0 hb) hh0
  have eYZ : Effect (Y + Z) := by
    rw [hYZ]
    exact effect_corner 0 (qq * E.d) _ (by decide) hq0 (nn_mul hq0 hd0) (hle _ hd0 hd1) hsn hbh
  have eXYZ : Effect (X + (Y + Z)) := by
    rw [hXYZ]
    exact effect_corner _ _ _ (nn_mul hq0 ha0) (hle _ ha0 ha1) (nn_mul hq0 hd0) (hle _ hd0 hd1)
      hsn hbh
  have eX : Effect X := effect_smul _ _ (nn_mul hq0 ha0) (hle1 _ ha0 ha1) h00
  have eY : Effect Y := effect_smul _ _ (nn_mul hq0 hd0) (hle1 _ hd0 hd1) h11
  have eZ : Effect Z := effect_smul _ _ (nn_mul hq0 hb) (hle1 _ hb hb1) hpp
  have eqE : Effect (smul qq E) := effect_smul _ _ hq0 hq1 hE
  have eqP : Effect (smul (qq * E.b) Pm) := effect_smul _ _ (nn_mul hq0 hb) (hle1 _ hb hb1) hpm
  have h1 := hv _ _ eqE eqP (hL ▸ eXYZ)
  have h2 := hv _ _ eX eYZ eXYZ
  have h3 := hv _ _ eY eZ eYZ
  rw [hL, h2, h3] at h1
  rw [val_smul v hv E hE qq hq0 hq1, val_smul v hv Pm hpm _ (nn_mul hq0 hb) (hle1 _ hb hb1),
    val_smul v hv E00 h00 _ (nn_mul hq0 ha0) (hle1 _ ha0 ha1),
    val_smul v hv E11 h11 _ (nn_mul hq0 hd0) (hle1 _ hd0 hd1),
    val_smul v hv Pp hpp _ (nn_mul hq0 hb) (hle1 _ hb hb1)] at h1
  apply mul_cancel_left hqne
  have : qq * v E = qq * E.a * v E00 + (qq * E.d * v E11 + qq * E.b * v Pp) - qq * E.b * v Pm := by
    rw [h1]; rat_ring
  rw [this]; rat_ring

/-- The reflection `b ↦ -b`. -/
def refl (x : Sym2) : Sym2 := ⟨x.a, -x.b, x.d⟩

private theorem refl_effect (E : Sym2) (hE : Effect E) : Effect (refl E) := by
  obtain ⟨⟨ha, hd, hdet⟩, ⟨hca, hcd, hcdet⟩⟩ := hE
  refine ⟨⟨ha, hd, ?_⟩, ⟨hca, hcd, ?_⟩⟩
  · simp only [refl]
    exact le_of_nn (nn_of_eq (show E.a * E.d - -E.b * -E.b = E.a * E.d - E.b * E.b by rat_ring)
      (nn_of_le hdet))
  · simp only [refl, compl] at hcdet ⊢
    exact le_of_nn (nn_of_eq (show (1 - E.a) * (1 - E.d) - - -E.b * - -E.b =
      (1 - E.a) * (1 - E.d) - -E.b * -E.b by rat_ring) (nn_of_le hcdet))

private theorem refl_refl (x : Sym2) : refl (refl x) = x := by
  apply sym2_ext <;> simp only [refl]; rat_ring

private theorem refl_add (x y : Sym2) : refl (x + y) = refl x + refl y := by
  apply sym2_ext <;> simp only [refl, add_a, add_b, add_d]; rat_ring

/-- Effect additivity alone gives the trace form: every effect `E` has
`v(E) = tr(ρ E)` with `ρ = repr v`. -/
theorem effect_additive_trace_form (v : Sym2 → Rat) (hv : Additive v) (E : Sym2)
    (hE : Effect E) : v E = pair (repr v) E := by
  have hpair : pair (repr v) E = E.a * v E00 + E.d * v E11 + E.b * (v Pp - v Pm) := by
    simp only [pair, repr]
    have : (v Pp - v Pm) * half * E.b + (v Pp - v Pm) * half * E.b =
        E.b * (v Pp - v Pm) * (half + half) := by rat_ring
    rw [this, half_add_half]; rat_ring
  rw [hpair]
  rcases sign_cases E.b with hb | hb
  · exact trace_form_nonneg_b v hv E hE hb
  · let w : Sym2 → Rat := fun x => v (refl x)
    have hw : Additive w := by
      intro F G hF hG hFG
      simp only [w]
      rw [refl_add]
      exact hv _ _ (refl_effect F hF) (refl_effect G hG) (refl_add F G ▸ refl_effect _ hFG)
    have h := trace_form_nonneg_b w hw (refl E) (refl_effect E hE) hb
    simp only [w, refl_refl] at h
    have e00 : refl E00 = E00 := by apply sym2_ext <;> simp only [refl, E00]; decide
    have e11 : refl E11 = E11 := by apply sym2_ext <;> simp only [refl, E11]; decide
    have epp : refl Pp = Pm := rfl
    have epm : refl Pm = Pp := by apply sym2_ext <;> simp only [refl, Pm, Pp]; rat_ring
    rw [e00, e11, epp, epm] at h
    rw [h]; simp only [refl]; rat_ring

private theorem quad_nonneg (v : Sym2 → Rat) (hv : Additive v)
    (hpos : ∀ E, Effect E → 0 ≤ v E) (x0 x1 : Rat) :
    0 ≤ pair (repr v) ⟨x0 * x0, x0 * x1, x1 * x1⟩ := by
  have hn0 : 0 ≤ x0 * x0 + x1 * x1 :=
    nn_add (rat_square_nonnegative x0) (rat_square_nonnegative x1)
  if hz : x0 * x0 + x1 * x1 = 0 then
    obtain ⟨h0, h1⟩ := rat_two_squares_zero x0 x1 hz
    subst h0; subst h1
    exact nn_of_eq (show pair (repr v) ⟨0 * 0, 0 * 0, 0 * 0⟩ = 0 by simp only [pair]; rat_ring)
      (show (0 : Rat) ≤ 0 by decide)
  else
    have hnp : 0 < x0 * x0 + x1 * x1 := Q.pos_of_nonneg_of_ne_zero hn0 hz
    let t := (x0 * x0 + x1 * x1)⁻¹
    have htp : 0 < t := Q.inv_pos.mpr hnp
    have ht0 : 0 ≤ t := nn_of_pos htp
    have htn : t * (x0 * x0 + x1 * x1) = 1 := Q.inv_mul_cancel _ hz
    have eff : Effect (smul t ⟨x0 * x0, x0 * x1, x1 * x1⟩) := by
      have hc0 : 1 - t * (x0 * x0) = t * (x1 * x1) := by
        rw [← htn]; rat_ring
      have hc1 : 1 - t * (x1 * x1) = t * (x0 * x0) := by
        rw [← htn]; rat_ring
      refine ⟨⟨nn_mul ht0 (rat_square_nonnegative x0), nn_mul ht0 (rat_square_nonnegative x1),
        le_of_nn ?_⟩, ⟨?_, ?_, le_of_nn ?_⟩⟩
      · exact nn_of_eq (by simp only [smul]; rat_ring) (show (0 : Rat) ≤ 0 by decide)
      · simp only [compl, smul]; rw [hc0]; exact nn_mul ht0 (rat_square_nonnegative x1)
      · simp only [compl, smul]; rw [hc1]; exact nn_mul ht0 (rat_square_nonnegative x0)
      · simp only [compl, smul]; rw [hc0, hc1]
        exact nn_of_eq (by rat_ring) (show (0 : Rat) ≤ 0 by decide)
    have h := hpos _ eff
    rw [effect_additive_trace_form v hv _ eff] at h
    rw [pair_smul] at h
    exact Q.le_of_mul_le_mul_left (by rw [Q.mul_zero]; exact h) htp

/-- Nonnegativity on effects makes the representing matrix positive semidefinite. -/
theorem repr_psd (v : Sym2 → Rat) (hv : Additive v) (hpos : ∀ E, Effect E → 0 ≤ v E) :
    PSD (repr v) :=
  psd_of_rank_one (repr v) (quad_nonneg v hv hpos)

/-- Conversely every matrix gives an additive valuation `E ↦ tr(ρ E)`. -/
theorem pair_additive (r : Sym2) : Additive (pair r) := by
  intro E F _ _ _
  simp only [pair, add_a, add_b, add_d]
  rat_ring

/-- The representing matrix is unique: two matrices with equal traces against every effect
are equal. -/
theorem pair_unique (r r' : Sym2) (h : ∀ E, Effect E → pair r E = pair r' E) : r = r' := by
  obtain ⟨h00, h11, hpp, _, _⟩ := basis_effects
  have ea := h E00 h00
  have ed := h E11 h11
  have ep := h Pp hpp
  simp only [pair, E00, E11, Pp] at ea ed ep
  have ea' : r.a = r'.a := by
    have : r.a = r.a * 1 + (r.b * 0 + r.b * 0) + r.d * 0 := by rat_ring
    rw [this, ea]; rat_ring
  have ed' : r.d = r'.d := by
    have : r.d = r.a * 0 + (r.b * 0 + r.b * 0) + r.d * 1 := by rat_ring
    rw [this, ed]; rat_ring
  have hb : r.b * (half + half) = r'.b * (half + half) := by
    have e1 : r.b * (half + half) = r.a * half + (r.b * half + r.b * half) + r.d * half - r.a * half
        - r.d * half := by rat_ring
    have e2 : r'.b * (half + half) = r'.a * half + (r'.b * half + r'.b * half) + r'.d * half
        - r'.a * half - r'.d * half := by rat_ring
    rw [e1, e2, ep, ea', ed']
  rw [half_add_half, Q.mul_one, Q.mul_one] at hb
  exact sym2_ext ea' hb ed'

end Effect2

end WitnessedDifference.BornPowerTraceForm
