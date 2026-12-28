import WitnessedDifference.ComponentQuantum
import Aleph.«1.2.0.0.67.StagingBridge»

/-!
# Tsirelson's bound by an operator sum of hermitian squares

Sources (read-only; reconstructed from the stated claims, nothing copied):
- PFP (proposal_fidelity_protocol_pfp) at `8050c66900899771766f33e8f5fdd200b7dd9120`:
  `code/rust/core_quantum_physics/src/composition_quantum_bound.rs` (module doc: for
  Hermitian involutions with tensor legs, `S² = 4I - C_A ⊗ C_B` and `8I - S²` is a sum of
  hermitian squares, so `s² ≤ tr(ρ S²) ≤ 8`; `QuantumChshCertificate::from_tensor_model`
  checks the identity and positivity on given instances only),
  `code/rust/tests/core_quantum_physics/composition_quantum_bound.rs` (the exact `Q(i)`
  instance `Z, X, (3Z ± 4X)/5` on `Φ⁺` with CHSH `14/5`, the PR box refused, `2X` refused),
  `code/rust/core_quantum_physics/src/quantum_import_finite_maps/page_wootters_tsirelson_wigner.rs`
  (QM-218 part (b), the `Q(ζ₈)` SOS certificate).
- TFQM (tfqm) at `127b1519ded2786543d727ecb666dcdf079c1795`:
  `code/python/src/qm/page_wootters.py` (QM-218 part (b), `QZeta8`, the Landau identity and
  the SOS `4I - s₂ B = W1†W1 + W2†W2`), its finite-map note
  `dag/derivations/24_dressing_field/sources/page_wootters_tsirelson_wigner_finite_map.md`,
  `dag/derivations/10_finite_qm_core/sources/finite_quantum_mechanics_proofs.md` (the written
  identity `2√2 I - B = (1/√2)[(A0 - (B0+B1)/√2)² + (A1 - (B0-B1)/√2)²]`),
  `dag/derivations/10_finite_qm_core/tfq_2621_chsh_norm_admission_comparison.md` (the vector
  form `S² ≤ 8` from the parallelogram law, with `ℓ₁` and `ℓ∞` controls reaching `4`).

Layer: formal distinction (identities in any ring with a star map) and structural
obstruction (the bound on states). It is not a reconstruction of Hilbert space, of the
tensor product or of the Born rule; the ring, the star map, the commuting legs and the
positive functional are admitted data. No performed witnessing.

Content.
- `StarRingLaws`: an associative ring with unit and a map `star` that is additive,
  reverses products and fixes `1`. `star (star x) = x` is not a law and is not needed;
  there is no commutativity of multiplication, no scalars and no order. `chsh a0 a1 b0 b1 = a0 (b0 + b1) + a1 (b0 - b1)`, `comm x y = x y - y x`.
- `landau_identity`: if `a_i² = 1`, `b_j² = 1` and every `a_i` commutes with every `b_j`,
  then `S² + [a0, a1][b0, b1] = 4`. The proof is a hand-written rewrite chain from the ring
  laws (no normaliser).
- `chsh_sos_eight`, `tsirelson_sos`: with `p = a0 a1 b0 b1`, `q = a0 a1 b1 b0`,
  `S*S + (1 + p)*(1 + p) + (1 - q)*(1 - q) = 8`; `star_sos_words` and `star_chsh` identify
  `star(1 + p) = 1 + a1 a0 b1 b0` and `star S = S` for hermitian settings. This is a
  `√2`-free and `i`-free form of the source certificate
  `8I - S² = ½[(2I + iC_A)(2I - iC_B) + (2I - iC_A)(2I + iC_B)]`: here `2 + p + p*` and
  `2 - q - q*` are the two squares.
- `chsh_sqrt2_sos`: for a central `s` with `s² = 2`,
  `V1² + V2² + 2 s S = 8` with `V1 = (a0 + a1) - s b0`, `V2 = (a0 - a1) - s b1`; this is the
  source identity `2√2 - B = (1/√2)(W1² + W2²)` with the denominators cleared (`V = s W`).
  `rt2StarRing` makes `OmegaCodex.Bridge.Rt2` (`Z[√2]`, `star = id`) a model, and
  `sqrt2_pauli_sos` applies the identity to the Pauli settings over `M₂(M₂(Z[√2]))` with
  `s = √2`, so its hypotheses are satisfiable.
- `IntState`: an integer-valued functional, additive and nonnegative on every `x* x`.
  `IntState.cauchy_schwarz`: `φ(x)² ≤ φ(1) φ(x²)` for hermitian `x`.
  `tsirelson_state_square`: `φ(S²) ≤ 8 φ(1)`. `tsirelson_state_value`:
  `φ(S)² ≤ 8 φ(1)²`, the squared form of `|⟨S⟩| ≤ 2√2`. `pr_value_refused`: `φ(S) = 4 φ(1)`
  forces `φ(1) = 0`.
- Models. `intStarRing` (commutative, `star = id`) with `classical_values` (every `±1`
  assignment gives `±2`); `Mat2 R` (2 × 2 matrices over any `StarRingLaws R`, conjugate
  transpose) with all laws, so `M₂(M₂(ℤ))` is a noncommutative model; `pauli_settings`
  (integer settings `Z, X` for both parties meet all twelve hypotheses),
  `pauli_commutators_nonzero`, `bellState` (the vector functional at `e₀₀ - e₁₁`, the
  state `Φ⁻`, positive), `pauli_square_tight` (at `Φ⁻`, `φ(S²) = 8 φ(1)`, so the bound
  `tsirelson_state_square` is attained, while `φ(S) = 4 = 2 φ(1)` is the classical value:
  all the slack of `tsirelson_state_value` sits in Cauchy-Schwarz there), `pauli_sos` (the
  abstract certificate applied to the model). `rational_instance`: the PFP instance with
  denominators cleared, decided as literals on an explicit operator model (`(5B_j)² = 25`,
  the scaled Landau identity, `vᵀ(5S)v = 28` with `vᵀv = 2` at `Φ⁺`, and `28 > 20`,
  `28² < 800`, that is `14/5 > 2` and `(14/5)² < 8`). Bob's settings there square to `25`,
  not to `1`, so the abstract theorems are not applied to this instance.
- `perm_settings`, `perm_words_differ`, `perm_sos`: Alice's two hermitian involutions are
  the integer permutation matrices of the transpositions `(0 1)` and `(1 2)` in `M₄(ℤ)`,
  which neither commute nor anticommute; Bob's are `1` and `-1`. There `p' ≠ p`, which the
  Pauli and `Z[ζ₈]` models (both pairs anticommute, so `p' = p`) cannot show.
- `hermiticity_needed`: `J = [[1, -3], [0, -1]]` is an involution that is not hermitian;
  with `a0 = J` on Alice's factor and the other Pauli settings, the sum-of-squares identity
  fails and `φ(S) = 7 φ(1) / 2` at `Φ⁻`, so `φ(S)² = 49 > 32 = 8 φ(1)²`.
- `Z[ζ₈]` instance (QM-218), decided entry by entry; `Z8` and `ZMat` are not
  `StarRingLaws` instances, so the abstract theorems are not applied to them: `Z8` (`Z[z]/(z⁴ + 1)`), `s₂ = z - z³` (`s2_facts`), `4 × 4`
  matrices `ZMat`, `A0 = Z ⊗ I`, `A1 = X ⊗ I`, `B_j = I ⊗ (Z ± X)/s₂` stored as `2 B_j`.
  `zeta8_settings`, `zeta8_landau`, `zeta8_sos` (the source SOS, scaled by 4),
  `zeta8_sos_integral` (the integral form with `V = s₂ W`), `zeta8_bell`
  (`B Φ⁺ = 2 s₂ Φ⁺`, `W1 Φ⁺ = W2 Φ⁺ = 0`, `⟨00|B|00⟩ = s₂`), and `zeta8_bridge`:
  `2B = 2 s₂ (Z⊗Z + X⊗X)` and `V1 = F0 + F1`, `V2 = F0 - F1` for
  `ComponentQuantum.chshBs`, `sosF0`, `sosF1`, so `ComponentQuantum.sos_identity` is this
  certificate after dividing by `√2`.
- Vector model. `dot` on integer vectors, `parallelogram` (any length),
  `quad_tsirelson`, `vector_tsirelson` (`S² ≤ 4 c (‖y0‖² + ‖y1‖²)` from squared effect bounds
  `f_i(v)² ≤ c ‖v‖²` at the two vectors used), `vector_chsh_correlators`,
  `plane_cauchy_schwarz` (the Euclidean effect bound in the plane), `l2_witness_tight`.

Bound. Task: bound the CHSH value. Comparison class: settings in a ring with a star map
satisfying `a_i² = b_j² = 1`, hermitian, with commuting legs, read by integer-valued
positive functionals (operator form), or vectors with an inner product and squared effect
bounds (vector form). Measure: `φ(S)²` against `8 φ(1)²`; `φ(S²)` against `8 φ(1)`. No
minimum is claimed.

Admissions: `S0_lean_core_host`; the ring laws and the star-map laws of `StarRingLaws`
as data; settings as elements with the twelve equations as hypotheses; positivity of the
functional on hermitian squares as the meaning of a state; integer values for the
functional (a rational state becomes one after clearing denominators only on a ring with
integral entries); `Z[ζ₈]` as integer quadruples with `z⁴ = -1`; `DecidableEq` on `Int`.

Restated. (1) The sources state `8I - S² ⪰ 0` and `(Tr ρ S)² ≤ Tr(ρ S²) ≤ 8` over `C` in
finite dimension. Here the operator statement is an exact sum-of-hermitian-squares identity
in any ring with a star map, and the state statement is carried for integer-valued positive
functionals; no positivity order on the ring is built, and real or complex states are not
claimed. (2) The source certificate uses `i` and `½`; the certificate here uses neither.
(3) The source `Q(ζ₈)` identities involve `s₂⁻¹`; they are decided after scaling by `2` or
`4`, which over a ring without zero divisors on these entries is equivalent. (4) The vector
form is carried with squared norms; `|S| ≤ ‖y0 + y1‖ + ‖y0 - y1‖` is not stated because
`ℤ` has no square roots.

Negative fixtures: `non_involution_breaks_landau` (`a0 = 2` in `ℤ`),
`noncommuting_legs_break_landau` (`a0 = Z`, `b0 = X` in `M₂(ℤ)`, all other hypotheses
true), `hermiticity_needed`, `pr_box_exceeds` (the PR correlator arithmetic `1 + 1 + 1 + 1
= 4` and `4² > 8` as literals; the refusal on states is `pr_value_refused`),
`parallelogram_needed` (the scalar quadratic step without the parallelogram relation is
false; its data are scalars, and the `ℓ₁` instance is `l1_pr_control`), `l1_pr_control` and
`linf_pr_control` (both reach `S = 4`, both fail the parallelogram relation).

Not carried: the operator inequality `S² ≤ 8` as an order statement; states with rational
or complex values on rational rings; the conductor statement (`√2 ∈ Q(ζ_n)` iff `8 ∣ n`) and
the deficit polynomial `25x² + 140x - 4` of `2√2 - 14/5`, which are checked in
`scripts/check_tsirelson_sos.py`; the PFP matrix-unit tensor classification; the claim that
the CHSH ceiling characterises Hilbert spaces (not made by the sources either).
-/

namespace WitnessedDifference.TsirelsonOperatorSOS

set_option linter.unusedSimpArgs false

class StarRingLaws (R : Type) extends Add R, Mul R, Neg R where
  zero : R
  one : R
  star : R → R
  add_assoc : ∀ a b c : R, a + b + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  zero_add : ∀ a : R, zero + a = a
  neg_add_cancel : ∀ a : R, -a + a = zero
  mul_assoc : ∀ a b c : R, a * b * c = a * (b * c)
  one_mul : ∀ a : R, one * a = a
  mul_one : ∀ a : R, a * one = a
  mul_add : ∀ a b c : R, a * (b + c) = a * b + a * c
  add_mul : ∀ a b c : R, (a + b) * c = a * c + b * c
  star_add : ∀ a b : R, star (a + b) = star a + star b
  star_mul : ∀ a b : R, star (a * b) = star b * star a
  star_one : star one = one

namespace StarRingLaws
variable {R : Type} [StarRingLaws R]

local notation "𝟘" => (StarRingLaws.zero : R)
local notation "𝟙" => (StarRingLaws.one : R)

theorem add_zero (a : R) : a + 𝟘 = a := by rw [add_comm, zero_add]
theorem add_neg_cancel (a : R) : a + -a = 𝟘 := by rw [add_comm, neg_add_cancel]
theorem neg_add_cancel_left (a b : R) : -a + (a + b) = b := by
  rw [← add_assoc, neg_add_cancel, zero_add]
theorem add_neg_cancel_left (a b : R) : a + (-a + b) = b := by
  rw [← add_assoc, add_neg_cancel, zero_add]
theorem add_left_comm (a b c : R) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc, add_comm a b, add_assoc]
theorem neg_eq_of_add_eq_zero {a b : R} (h : a + b = 𝟘) : -a = b := by
  have := neg_add_cancel_left a b
  rw [h, add_zero] at this
  exact this
theorem neg_neg (a : R) : -(-a) = a := neg_eq_of_add_eq_zero (neg_add_cancel a)
theorem neg_add (a b : R) : -(a + b) = -a + -b := by
  apply neg_eq_of_add_eq_zero
  rw [add_assoc, add_left_comm b, add_neg_cancel, add_zero, add_neg_cancel]
theorem add_right_cancel {a b c : R} (h : a + c = b + c) : a = b := by
  have := congrArg (· + -c) h
  simp only [add_assoc, add_neg_cancel, add_zero] at this
  exact this
theorem mul_zero (a : R) : a * 𝟘 = 𝟘 := by
  apply add_right_cancel (c := a * 𝟘)
  rw [← mul_add, zero_add, zero_add]
theorem zero_mul (a : R) : 𝟘 * a = 𝟘 := by
  apply add_right_cancel (c := 𝟘 * a)
  rw [← add_mul, zero_add, zero_add]
theorem neg_mul (a b : R) : -a * b = -(a * b) := by
  apply Eq.symm; apply neg_eq_of_add_eq_zero
  rw [← add_mul, add_neg_cancel, zero_mul]
theorem mul_neg (a b : R) : a * -b = -(a * b) := by
  apply Eq.symm; apply neg_eq_of_add_eq_zero
  rw [← mul_add, add_neg_cancel, mul_zero]
theorem star_zero : star (𝟘 : R) = 𝟘 := by
  apply add_right_cancel (c := star (𝟘 : R))
  rw [← star_add, zero_add, zero_add]
theorem star_neg (a : R) : star (-a) = -(star a) := by
  apply Eq.symm; apply neg_eq_of_add_eq_zero
  rw [← star_add, add_neg_cancel, star_zero]

instance addAssoc : Std.Associative (α := R) (· + ·) := ⟨add_assoc⟩
instance addComm : Std.Commutative (α := R) (· + ·) := ⟨add_comm⟩

/-- Additive lemmas over atoms. -/
theorem par_atoms (e u v : R) :
    e + u + (v + e) + (e + -u + (-v + e)) = e + e + (e + e) := by
  calc _ = e + e + (e + e) + ((u + -u) + (v + -v)) := by ac_rfl
    _ = _ := by rw [add_neg_cancel, add_neg_cancel, add_zero, add_zero]

theorem cancel_pair (x y : R) : -x + y + (x + -y) = 𝟘 := by
  calc _ = (-x + x) + (y + -y) := by ac_rfl
    _ = 𝟘 := by rw [neg_add_cancel, add_neg_cancel, add_zero]

theorem mid_swap {x y z w : R} (h : y * z = z * y) : x * y * (z * w) = x * z * (y * w) := by
  rw [mul_assoc, ← mul_assoc y, h, mul_assoc, ← mul_assoc]

/-- Two involutions: `(u+v)² + (u-v)² = 4`. -/
theorem par_involutions {u v : R} (hu : u * u = 𝟙) (hv : v * v = 𝟙) :
    (u + v) * (u + v) + (u + -v) * (u + -v) = 𝟙 + 𝟙 + (𝟙 + 𝟙) := by
  simp only [mul_add, add_mul, neg_mul, mul_neg, neg_neg, neg_add, hu, hv]
  calc _ = 𝟙 + 𝟙 + (𝟙 + 𝟙) + ((u * v + -(u * v)) + (v * u + -(v * u))) := by ac_rfl
    _ = _ := by rw [add_neg_cancel, add_neg_cancel, add_zero, add_zero]

theorem sum_diff {u v : R} (hu : u * u = 𝟙) (hv : v * v = 𝟙) :
    (u + v) * (u + -v) = -(u * v + -(v * u)) := by
  simp only [mul_add, add_mul, neg_mul, mul_neg, neg_neg, neg_add, hu, hv]
  calc _ = (𝟙 + -𝟙) + (-(u * v) + v * u) := by ac_rfl
    _ = _ := by rw [add_neg_cancel, zero_add]

theorem diff_sum {u v : R} (hu : u * u = 𝟙) (hv : v * v = 𝟙) :
    (u + -v) * (u + v) = u * v + -(v * u) := by
  simp only [mul_add, add_mul, neg_mul, mul_neg, neg_neg, neg_add, hu, hv]
  calc _ = (𝟙 + -𝟙) + (u * v + -(v * u)) := by ac_rfl
    _ = _ := by rw [add_neg_cancel, zero_add]

/-- The CHSH element `S = a0 (b0 + b1) + a1 (b0 - b1)`. -/
def chsh (a0 a1 b0 b1 : R) : R := a0 * (b0 + b1) + a1 * (b0 + -b1)

/-- The commutator `[x, y] = x y - y x`. -/
def comm (x y : R) : R := x * y + -(y * x)

theorem landau_identity {a0 a1 b0 b1 : R}
    (ha0 : a0 * a0 = 𝟙) (ha1 : a1 * a1 = 𝟙) (hb0 : b0 * b0 = 𝟙) (hb1 : b1 * b1 = 𝟙)
    (c00 : a0 * b0 = b0 * a0) (c01 : a0 * b1 = b1 * a0)
    (c10 : a1 * b0 = b0 * a1) (c11 : a1 * b1 = b1 * a1) :
    chsh a0 a1 b0 b1 * chsh a0 a1 b0 b1 + comm a0 a1 * comm b0 b1 = 𝟙 + 𝟙 + (𝟙 + 𝟙) := by
  have hX0 : (b0 + b1) * a0 = a0 * (b0 + b1) := by rw [add_mul, mul_add, c00, c01]
  have hX1 : (b0 + b1) * a1 = a1 * (b0 + b1) := by rw [add_mul, mul_add, c10, c11]
  have hY0 : (b0 + -b1) * a0 = a0 * (b0 + -b1) := by
    rw [add_mul, mul_add, neg_mul, mul_neg, c00, c01]
  have hY1 : (b0 + -b1) * a1 = a1 * (b0 + -b1) := by
    rw [add_mul, mul_add, neg_mul, mul_neg, c10, c11]
  have hS : chsh a0 a1 b0 b1 * chsh a0 a1 b0 b1 =
      (b0 + b1) * (b0 + b1) + (b0 + -b1) * (b0 + -b1) +
        (a0 * a1 * ((b0 + b1) * (b0 + -b1)) + a1 * a0 * ((b0 + -b1) * (b0 + b1))) := by
    unfold chsh
    rw [mul_add, add_mul, add_mul, mid_swap hX0, mid_swap hY0, mid_swap hX1, mid_swap hY1,
      ha0, ha1, one_mul, one_mul]
    ac_rfl
  rw [hS, par_involutions hb0 hb1, sum_diff hb0 hb1, diff_sum hb0 hb1, mul_neg]
  unfold comm
  rw [add_mul, neg_mul, add_assoc, cancel_pair, add_zero]

/-- `x y` commutes with `z w` when each of `x, y` commutes with each of `z, w`. -/
theorem pair_comm {x y z w : R} (hxz : x * z = z * x) (hxw : x * w = w * x)
    (hyz : y * z = z * y) (hyw : y * w = w * y) : x * y * (z * w) = z * w * (x * y) := by
  rw [mul_assoc, ← mul_assoc y, hyz, mul_assoc, hyw, ← mul_assoc, ← mul_assoc, hxz,
    mul_assoc z, hxw, ← mul_assoc, mul_assoc]

/-- The four Alice-Bob words `p, p', q, q'` of the sum-of-squares certificate. -/
def sosP (a0 a1 b0 b1 : R) : R := a0 * a1 * (b0 * b1)
def sosP' (a0 a1 b0 b1 : R) : R := a1 * a0 * (b1 * b0)
def sosQ (a0 a1 b0 b1 : R) : R := a0 * a1 * (b1 * b0)
def sosQ' (a0 a1 b0 b1 : R) : R := a1 * a0 * (b0 * b1)

/-- The certificate `(1 + p')(1 + p) + (1 - q')(1 - q)`. -/
def sosCert (a0 a1 b0 b1 : R) : R :=
  (𝟙 + sosP' a0 a1 b0 b1) * (𝟙 + sosP a0 a1 b0 b1) +
    (𝟙 + -sosQ' a0 a1 b0 b1) * (𝟙 + -sosQ a0 a1 b0 b1)

theorem chsh_sos_eight {a0 a1 b0 b1 : R}
    (ha0 : a0 * a0 = 𝟙) (ha1 : a1 * a1 = 𝟙) (hb0 : b0 * b0 = 𝟙) (hb1 : b1 * b1 = 𝟙)
    (c00 : a0 * b0 = b0 * a0) (c01 : a0 * b1 = b1 * a0)
    (c10 : a1 * b0 = b0 * a1) (c11 : a1 * b1 = b1 * a1) :
    chsh a0 a1 b0 b1 * chsh a0 a1 b0 b1 + sosCert a0 a1 b0 b1 =
      𝟙 + 𝟙 + (𝟙 + 𝟙) + (𝟙 + 𝟙 + (𝟙 + 𝟙)) := by
  have hL := landau_identity ha0 ha1 hb0 hb1 c00 c01 c10 c11
  -- the products `p' p` and `q' q` are the identity
  have hAA : a1 * a0 * (a0 * a1) = 𝟙 := by
    rw [mul_assoc, ← mul_assoc a0, ha0, one_mul, ha1]
  have hBB : b1 * b0 * (b0 * b1) = 𝟙 := by
    rw [mul_assoc, ← mul_assoc b0, hb0, one_mul, hb1]
  have hBB' : b0 * b1 * (b1 * b0) = 𝟙 := by
    rw [mul_assoc, ← mul_assoc b1, hb1, one_mul, hb0]
  have hAB : b1 * b0 * (a0 * a1) = a0 * a1 * (b1 * b0) := by
    rw [pair_comm (x := a0) (y := a1) (z := b1) (w := b0) c01 c00 c11 c10]
  have hAB' : b0 * b1 * (a0 * a1) = a0 * a1 * (b0 * b1) := by
    rw [pair_comm (x := a0) (y := a1) (z := b0) (w := b1) c00 c01 c10 c11]
  have hpp : sosP' a0 a1 b0 b1 * sosP a0 a1 b0 b1 = 𝟙 := by
    unfold sosP' sosP
    rw [mid_swap hAB, hAA, hBB, one_mul]
  have hqq : sosQ' a0 a1 b0 b1 * sosQ a0 a1 b0 b1 = 𝟙 := by
    unfold sosQ' sosQ
    rw [mid_swap hAB', hAA, hBB', one_mul]
  have hC : comm a0 a1 * comm b0 b1 =
      sosP a0 a1 b0 b1 + -sosQ a0 a1 b0 b1 + (-sosQ' a0 a1 b0 b1 + sosP' a0 a1 b0 b1) := by
    unfold comm sosP sosQ sosQ' sosP'
    simp only [mul_add, add_mul, neg_mul, mul_neg, neg_neg, neg_add]
    ac_rfl
  have hT : sosCert a0 a1 b0 b1 = 𝟙 + 𝟙 + (𝟙 + 𝟙) + comm a0 a1 * comm b0 b1 := by
    unfold sosCert
    simp only [mul_add, add_mul, neg_mul, mul_neg, neg_neg, neg_add, one_mul, mul_one, hpp, hqq,
      hC]
    ac_rfl
  have hS : chsh a0 a1 b0 b1 * chsh a0 a1 b0 b1 =
      𝟙 + 𝟙 + (𝟙 + 𝟙) + -(comm a0 a1 * comm b0 b1) := by
    rw [← hL, add_assoc, add_neg_cancel, add_zero]
  rw [hS, hT]
  calc _ = 𝟙 + 𝟙 + (𝟙 + 𝟙) + (𝟙 + 𝟙 + (𝟙 + 𝟙)) +
        (-(comm a0 a1 * comm b0 b1) + comm a0 a1 * comm b0 b1) := by ac_rfl
    _ = _ := by rw [neg_add_cancel, add_zero]

theorem star_chsh {a0 a1 b0 b1 : R}
    (sa0 : star a0 = a0) (sa1 : star a1 = a1) (sb0 : star b0 = b0) (sb1 : star b1 = b1)
    (c00 : a0 * b0 = b0 * a0) (c01 : a0 * b1 = b1 * a0)
    (c10 : a1 * b0 = b0 * a1) (c11 : a1 * b1 = b1 * a1) :
    star (chsh a0 a1 b0 b1) = chsh a0 a1 b0 b1 := by
  unfold chsh
  simp only [star_add, star_mul, star_neg, sa0, sa1, sb0, sb1, add_mul, neg_mul, mul_add,
    mul_neg, c00, c01, c10, c11]

theorem star_sos_words {a0 a1 b0 b1 : R}
    (sa0 : star a0 = a0) (sa1 : star a1 = a1) (sb0 : star b0 = b0) (sb1 : star b1 = b1)
    (c00 : a0 * b0 = b0 * a0) (c01 : a0 * b1 = b1 * a0)
    (c10 : a1 * b0 = b0 * a1) (c11 : a1 * b1 = b1 * a1) :
    star (𝟙 + sosP a0 a1 b0 b1) = 𝟙 + sosP' a0 a1 b0 b1 ∧
      star (𝟙 + -sosQ a0 a1 b0 b1) = 𝟙 + -sosQ' a0 a1 b0 b1 := by
  unfold sosP sosP' sosQ sosQ'
  simp only [star_add, star_mul, star_neg, star_one, sa0, sa1, sb0, sb1]
  constructor
  · rw [← pair_comm (x := a1) (y := a0) (z := b1) (w := b0) c11 c10 c01 c00]
  · rw [← pair_comm (x := a1) (y := a0) (z := b0) (w := b1) c10 c11 c00 c01]

/-- Tsirelson's sum of hermitian squares: `S² + (1+p)*(1+p) + (1-q)*(1-q) = 8`. -/
theorem tsirelson_sos {a0 a1 b0 b1 : R}
    (ha0 : a0 * a0 = 𝟙) (ha1 : a1 * a1 = 𝟙) (hb0 : b0 * b0 = 𝟙) (hb1 : b1 * b1 = 𝟙)
    (sa0 : star a0 = a0) (sa1 : star a1 = a1) (sb0 : star b0 = b0) (sb1 : star b1 = b1)
    (c00 : a0 * b0 = b0 * a0) (c01 : a0 * b1 = b1 * a0)
    (c10 : a1 * b0 = b0 * a1) (c11 : a1 * b1 = b1 * a1) :
    star (chsh a0 a1 b0 b1) * chsh a0 a1 b0 b1 +
      (star (𝟙 + sosP a0 a1 b0 b1) * (𝟙 + sosP a0 a1 b0 b1) +
        star (𝟙 + -sosQ a0 a1 b0 b1) * (𝟙 + -sosQ a0 a1 b0 b1)) =
      𝟙 + 𝟙 + (𝟙 + 𝟙) + (𝟙 + 𝟙 + (𝟙 + 𝟙)) := by
  obtain ⟨h1, h2⟩ := star_sos_words sa0 sa1 sb0 sb1 c00 c01 c10 c11
  rw [star_chsh sa0 sa1 sb0 sb1 c00 c01 c10 c11, h1, h2]
  exact chsh_sos_eight ha0 ha1 hb0 hb1 c00 c01 c10 c11

/-- The `√2` witnesses `V1 = (a0 + a1) - s b0`, `V2 = (a0 - a1) - s b1`. -/
def sqrtV1 (a0 a1 b0 s : R) : R := a0 + a1 + -(s * b0)
def sqrtV2 (a0 a1 b1 s : R) : R := a0 + -a1 + -(s * b1)

theorem sqrt2_square {P b s : R} (hb : b * b = 𝟙) (hs : s * s = 𝟙 + 𝟙)
    (hPs : P * s = s * P) (hbP : b * P = P * b) (hbs : b * s = s * b) :
    (P + -(s * b)) * (P + -(s * b)) = P * P + -(s * (P * b)) + -(s * (P * b)) + (𝟙 + 𝟙) := by
  have e1 : P * (s * b) = s * (P * b) := by rw [← mul_assoc, hPs, mul_assoc]
  have e2 : s * b * P = s * (P * b) := by rw [mul_assoc, hbP]
  have e3 : s * b * (s * b) = 𝟙 + 𝟙 := by rw [mid_swap hbs, hs, hb, mul_one]
  rw [mul_add, add_mul, add_mul, neg_mul, mul_neg, neg_mul, mul_neg, neg_neg, e1, e2, e3]
  ac_rfl

theorem chsh_sqrt2_sos {a0 a1 b0 b1 s : R}
    (ha0 : a0 * a0 = 𝟙) (ha1 : a1 * a1 = 𝟙) (hb0 : b0 * b0 = 𝟙) (hb1 : b1 * b1 = 𝟙)
    (c00 : a0 * b0 = b0 * a0) (c01 : a0 * b1 = b1 * a0)
    (c10 : a1 * b0 = b0 * a1) (c11 : a1 * b1 = b1 * a1)
    (hs : s * s = 𝟙 + 𝟙) (s0 : a0 * s = s * a0) (s1 : a1 * s = s * a1)
    (t0 : b0 * s = s * b0) (t1 : b1 * s = s * b1) :
    sqrtV1 a0 a1 b0 s * sqrtV1 a0 a1 b0 s + sqrtV2 a0 a1 b1 s * sqrtV2 a0 a1 b1 s +
      (s * chsh a0 a1 b0 b1 + s * chsh a0 a1 b0 b1) =
      𝟙 + 𝟙 + (𝟙 + 𝟙) + (𝟙 + 𝟙 + (𝟙 + 𝟙)) := by
  have hPs : (a0 + a1) * s = s * (a0 + a1) := by rw [add_mul, mul_add, s0, s1]
  have hQs : (a0 + -a1) * s = s * (a0 + -a1) := by
    rw [add_mul, mul_add, neg_mul, mul_neg, s0, s1]
  have hbP : b0 * (a0 + a1) = (a0 + a1) * b0 := by rw [add_mul, mul_add, c00, c10]
  have hbQ : b1 * (a0 + -a1) = (a0 + -a1) * b1 := by
    rw [add_mul, mul_add, neg_mul, mul_neg, c01, c11]
  have hM : (a0 + a1) * b0 + (a0 + -a1) * b1 = chsh a0 a1 b0 b1 := by
    unfold chsh
    simp only [add_mul, mul_add, neg_mul, mul_neg]
    ac_rfl
  unfold sqrtV1 sqrtV2
  rw [sqrt2_square hb0 hs hPs hbP t0, sqrt2_square hb1 hs hQs hbQ t1, ← hM, mul_add s]
  have hP := par_involutions ha0 ha1
  calc _ = ((a0 + a1) * (a0 + a1) + (a0 + -a1) * (a0 + -a1)) + (𝟙 + 𝟙 + (𝟙 + 𝟙)) +
        ((-(s * ((a0 + a1) * b0)) + s * ((a0 + a1) * b0)) +
          (-(s * ((a0 + a1) * b0)) + s * ((a0 + a1) * b0)) +
          ((-(s * ((a0 + -a1) * b1)) + s * ((a0 + -a1) * b1)) +
            (-(s * ((a0 + -a1) * b1)) + s * ((a0 + -a1) * b1)))) := by ac_rfl
    _ = _ := by rw [hP, neg_add_cancel, neg_add_cancel, add_zero, add_zero, add_zero]

/-! ## Integer-valued positive functionals -/

/-- Natural multiples `n • x`. -/
def nsmul : Nat → R → R
  | 0, _ => 𝟘
  | n + 1, x => nsmul n x + x

theorem nsmul_mul (n : Nat) (x y : R) : nsmul n x * y = nsmul n (x * y) := by
  induction n with
  | zero => exact zero_mul y
  | succ n ih => simp only [nsmul, add_mul, ih]

theorem mul_nsmul (n : Nat) (x y : R) : x * nsmul n y = nsmul n (x * y) := by
  induction n with
  | zero => exact mul_zero x
  | succ n ih => simp only [nsmul, mul_add, ih]

theorem star_nsmul (n : Nat) (x : R) : star (nsmul n x) = nsmul n (star x) := by
  induction n with
  | zero => exact star_zero
  | succ n ih => simp only [nsmul, star_add, ih]

/-- A positive functional with integer values: additive and nonnegative on every
hermitian square `x* x`. -/
structure IntState (R : Type) [StarRingLaws R] where
  φ : R → Int
  map_add : ∀ x y : R, φ (x + y) = φ x + φ y
  pos : ∀ x : R, 0 ≤ φ (star x * x)

namespace IntState
variable (w : IntState R)

theorem map_zero : w.φ 𝟘 = 0 := by
  have := w.map_add 𝟘 𝟘
  rw [zero_add] at this
  omega

theorem map_neg (x : R) : w.φ (-x) = -w.φ x := by
  have := w.map_add (-x) x
  rw [neg_add_cancel, map_zero] at this
  omega

theorem map_nsmul (n : Nat) (x : R) : w.φ (nsmul n x) = n * w.φ x := by
  induction n with
  | zero => simp [nsmul, map_zero]
  | succ n ih => rw [nsmul, w.map_add, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

theorem one_nonneg : 0 ≤ w.φ 𝟙 := by
  have := w.pos 𝟙
  rwa [star_one, one_mul] at this

theorem nsmul_sq (m : Nat) (x : R) :
    w.φ (nsmul m x * nsmul m x) = (m : Int) * (m * w.φ (x * x)) := by
  rw [nsmul_mul, mul_nsmul, w.map_nsmul, w.map_nsmul]

theorem nsmul_cross (m k : Nat) (x : R) :
    w.φ (nsmul m x * nsmul k 𝟙) = (m : Int) * (k * w.φ x) ∧
      w.φ (nsmul k 𝟙 * nsmul m x) = (m : Int) * (k * w.φ x) := by
  constructor
  · rw [nsmul_mul, mul_nsmul, mul_one, w.map_nsmul, w.map_nsmul]
  · rw [nsmul_mul, mul_nsmul, one_mul, w.map_nsmul, w.map_nsmul, Int.mul_left_comm]

/-- `m² φ(x x) - 2 m k φ(x) + k² φ(1) ≥ 0` for a hermitian `x`. -/
theorem quad_minus {x : R} (hx : star x = x) (m k : Nat) :
    0 ≤ (m : Int) * (m * w.φ (x * x)) - 2 * ((m : Int) * (k * w.φ x)) +
      (k : Int) * (k * w.φ 𝟙) := by
  have h := w.pos (nsmul m x + -(nsmul k 𝟙))
  rw [star_add, star_neg, star_nsmul, star_nsmul, hx, star_one, mul_add, add_mul, add_mul,
    neg_mul, mul_neg, neg_mul, mul_neg, neg_neg, w.map_add, w.map_add, w.map_add, w.map_neg,
    w.map_neg, nsmul_sq, nsmul_sq, (nsmul_cross w m k x).1, (nsmul_cross w m k x).2, one_mul] at h
  omega

/-- `m² φ(x x) + 2 m k φ(x) + k² φ(1) ≥ 0` for a hermitian `x`. -/
theorem quad_plus {x : R} (hx : star x = x) (m k : Nat) :
    0 ≤ (m : Int) * (m * w.φ (x * x)) + 2 * ((m : Int) * (k * w.φ x)) +
      (k : Int) * (k * w.φ 𝟙) := by
  have h := w.pos (nsmul m x + nsmul k 𝟙)
  rw [star_add, star_nsmul, star_nsmul, hx, star_one, mul_add, add_mul, add_mul,
    w.map_add, w.map_add, w.map_add, nsmul_sq, nsmul_sq, (nsmul_cross w m k x).1,
    (nsmul_cross w m k x).2, one_mul] at h
  omega

theorem quad_int {x : R} (hx : star x = x) (m : Nat) (k : Int) :
    0 ≤ (m : Int) * (m * w.φ (x * x)) - 2 * ((m : Int) * (k * w.φ x)) + k * (k * w.φ 𝟙) := by
  cases k with
  | ofNat k => exact w.quad_minus hx m k
  | negSucc k =>
    have h := w.quad_plus hx m (k + 1)
    have e1 : Int.negSucc k = -((k + 1 : Nat) : Int) := rfl
    rw [e1]
    simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.sub_neg]
    omega

/-- Cauchy-Schwarz for an integer-valued positive functional: `φ(x)² ≤ φ(1) φ(x²)`. -/
theorem cauchy_schwarz {x : R} (hx : star x = x) :
    w.φ x * w.φ x ≤ w.φ 𝟙 * w.φ (x * x) := by
  have hd := w.one_nonneg
  have hA : 0 ≤ w.φ (x * x) := by have := w.pos x; rwa [hx] at this
  cases Int.lt_or_eq_of_le hd with
  | inl hpos =>
    have h := w.quad_int hx (w.φ 𝟙).toNat (w.φ x)
    rw [Int.toNat_of_nonneg hd] at h
    have e : w.φ x * (w.φ x * w.φ 𝟙) = w.φ 𝟙 * (w.φ x * w.φ x) := by
      rw [← Int.mul_assoc, Int.mul_comm]
    have e2 : w.φ 𝟙 * (w.φ x * w.φ x) ≤ w.φ 𝟙 * (w.φ 𝟙 * w.φ (x * x)) := by omega
    exact Int.le_of_mul_le_mul_left e2 hpos
  | inr hzero =>
    -- `φ(1) = 0` forces `φ(x) = 0`
    rw [← hzero, Int.zero_mul]
    have h := w.quad_int hx 1 (w.φ x * (w.φ (x * x) + 1))
    rw [← hzero] at h
    simp only [Int.natCast_one, Int.one_mul, Int.mul_zero, Int.add_zero] at h
    have hsq : 0 ≤ w.φ x * w.φ x := by
      cases Int.le_total 0 (w.φ x) with
      | inl h0 => exact Int.mul_nonneg h0 h0
      | inr h0 => have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h0) (Int.neg_nonneg_of_nonpos h0)
                  rwa [Int.neg_mul, Int.mul_neg, Int.neg_neg] at this
    have e : w.φ x * (w.φ (x * x) + 1) * w.φ x = (w.φ x * w.φ x) * (w.φ (x * x) + 1) := by
      rw [Int.mul_assoc, Int.mul_comm (w.φ (x * x) + 1), ← Int.mul_assoc]
    rw [e] at h
    cases Int.lt_or_eq_of_le hsq with
    | inl hp =>
      have : (w.φ (x * x) + 1) ≤ (w.φ x * w.φ x) * (w.φ (x * x) + 1) := by
        have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ w.φ x * w.φ x by omega)
          (show (0 : Int) ≤ w.φ (x * x) + 1 by omega)
        rwa [Int.one_mul] at this
      omega
    | inr hz => omega

theorem map_eight : w.φ (𝟙 + 𝟙 + (𝟙 + 𝟙) + (𝟙 + 𝟙 + (𝟙 + 𝟙))) = 8 * w.φ 𝟙 := by
  simp only [w.map_add]
  omega

/-- Tsirelson for states: `φ(S²) ≤ 8 φ(1)`. -/
theorem tsirelson_state_square {a0 a1 b0 b1 : R}
    (ha0 : a0 * a0 = 𝟙) (ha1 : a1 * a1 = 𝟙) (hb0 : b0 * b0 = 𝟙) (hb1 : b1 * b1 = 𝟙)
    (sa0 : star a0 = a0) (sa1 : star a1 = a1) (sb0 : star b0 = b0) (sb1 : star b1 = b1)
    (c00 : a0 * b0 = b0 * a0) (c01 : a0 * b1 = b1 * a0)
    (c10 : a1 * b0 = b0 * a1) (c11 : a1 * b1 = b1 * a1) :
    w.φ (chsh a0 a1 b0 b1 * chsh a0 a1 b0 b1) ≤ 8 * w.φ 𝟙 := by
  have h := congrArg w.φ (tsirelson_sos ha0 ha1 hb0 hb1 sa0 sa1 sb0 sb1 c00 c01 c10 c11)
  rw [w.map_add, w.map_add, map_eight, star_chsh sa0 sa1 sb0 sb1 c00 c01 c10 c11] at h
  have p1 := w.pos (𝟙 + sosP a0 a1 b0 b1)
  have p2 := w.pos (𝟙 + -sosQ a0 a1 b0 b1)
  omega

/-- Tsirelson for states: `φ(S)² ≤ 8 φ(1)²`, the squared form of `|⟨S⟩| ≤ 2√2`. -/
theorem tsirelson_state_value {a0 a1 b0 b1 : R}
    (ha0 : a0 * a0 = 𝟙) (ha1 : a1 * a1 = 𝟙) (hb0 : b0 * b0 = 𝟙) (hb1 : b1 * b1 = 𝟙)
    (sa0 : star a0 = a0) (sa1 : star a1 = a1) (sb0 : star b0 = b0) (sb1 : star b1 = b1)
    (c00 : a0 * b0 = b0 * a0) (c01 : a0 * b1 = b1 * a0)
    (c10 : a1 * b0 = b0 * a1) (c11 : a1 * b1 = b1 * a1) :
    w.φ (chsh a0 a1 b0 b1) * w.φ (chsh a0 a1 b0 b1) ≤ 8 * (w.φ 𝟙 * w.φ 𝟙) := by
  have hcs := w.cauchy_schwarz (star_chsh sa0 sa1 sb0 sb1 c00 c01 c10 c11)
  have hsq := w.tsirelson_state_square ha0 ha1 hb0 hb1 sa0 sa1 sb0 sb1 c00 c01 c10 c11
  have := Int.mul_le_mul_of_nonneg_left hsq w.one_nonneg
  rw [Int.mul_left_comm] at this
  omega

/-- The PR value `φ(S) = 4 φ(1)` is reached only by the zero functional. -/
theorem pr_value_refused {a0 a1 b0 b1 : R}
    (ha0 : a0 * a0 = 𝟙) (ha1 : a1 * a1 = 𝟙) (hb0 : b0 * b0 = 𝟙) (hb1 : b1 * b1 = 𝟙)
    (sa0 : star a0 = a0) (sa1 : star a1 = a1) (sb0 : star b0 = b0) (sb1 : star b1 = b1)
    (c00 : a0 * b0 = b0 * a0) (c01 : a0 * b1 = b1 * a0)
    (c10 : a1 * b0 = b0 * a1) (c11 : a1 * b1 = b1 * a1)
    (hpr : w.φ (chsh a0 a1 b0 b1) = 4 * w.φ 𝟙) : w.φ 𝟙 = 0 := by
  have h := w.tsirelson_state_value ha0 ha1 hb0 hb1 sa0 sa1 sb0 sb1 c00 c01 c10 c11
  rw [hpr] at h
  have e : 4 * w.φ 𝟙 * (4 * w.φ 𝟙) = 16 * (w.φ 𝟙 * w.φ 𝟙) := by
    rw [Int.mul_assoc, Int.mul_left_comm (w.φ 𝟙), ← Int.mul_assoc]; rfl
  rw [e] at h
  have hsq : 0 ≤ w.φ 𝟙 * w.φ 𝟙 := Int.mul_nonneg w.one_nonneg w.one_nonneg
  have h0 : w.φ 𝟙 * w.φ 𝟙 = 0 := by omega
  exact (Int.mul_eq_zero.mp h0).elim id id

end IntState


end StarRingLaws

/-! ## Models -/

/-- `ℤ` with `star = id`; scoped, so importers keep their own `ℤ` structure. -/
scoped instance intStarRing : StarRingLaws Int where
  zero := 0
  one := 1
  star := id
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  neg_add_cancel := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  mul_add := Int.mul_add
  add_mul := Int.add_mul
  star_add := fun _ _ => rfl
  star_mul := fun a b => Int.mul_comm a b
  star_one := rfl

/-- `2 × 2` matrices over a `StarRingLaws` ring; `star` is the conjugate transpose. -/
structure Mat2 (R : Type) where
  a : R
  b : R
  c : R
  d : R
  deriving DecidableEq, Repr

namespace Mat2
open StarRingLaws
variable {R : Type} [StarRingLaws R]

instance : Add (Mat2 R) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩⟩
instance : Mul (Mat2 R) :=
  ⟨fun x y => ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d,
    x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩⟩
instance : Neg (Mat2 R) := ⟨fun x => ⟨-x.a, -x.b, -x.c, -x.d⟩⟩

section
variable (x y : Mat2 R)
theorem add_a : (x + y).a = x.a + y.a := rfl
theorem add_b : (x + y).b = x.b + y.b := rfl
theorem add_c : (x + y).c = x.c + y.c := rfl
theorem add_d : (x + y).d = x.d + y.d := rfl
theorem mul_a : (x * y).a = x.a * y.a + x.b * y.c := rfl
theorem mul_b : (x * y).b = x.a * y.b + x.b * y.d := rfl
theorem mul_c : (x * y).c = x.c * y.a + x.d * y.c := rfl
theorem mul_d : (x * y).d = x.c * y.b + x.d * y.d := rfl
end

omit [StarRingLaws R] in
theorem mat2_ext {x y : Mat2 R} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c)
    (hd : x.d = y.d) : x = y := by
  cases x; cases y; cases ha; cases hb; cases hc; cases hd; rfl

instance instStarRing : StarRingLaws (Mat2 R) where
  zero := ⟨zero, zero, zero, zero⟩
  one := ⟨one, zero, zero, one⟩
  star x := ⟨star x.a, star x.c, star x.b, star x.d⟩
  add_assoc x y z := mat2_ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  add_comm x y := mat2_ext (add_comm _ _) (add_comm _ _) (add_comm _ _) (add_comm _ _)
  zero_add x := mat2_ext (zero_add _) (zero_add _) (zero_add _) (zero_add _)
  neg_add_cancel x := mat2_ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
    (neg_add_cancel _)
  mul_assoc x y z := by
    apply mat2_ext <;> simp only [mul_a, mul_b, mul_c, mul_d, mul_add, add_mul, mul_assoc] <;> ac_rfl
  one_mul x := by
    apply mat2_ext <;> simp only [mul_a, mul_b, mul_c, mul_d, one_mul, zero_mul, add_zero, zero_add]
  mul_one x := by
    apply mat2_ext <;> simp only [mul_a, mul_b, mul_c, mul_d, mul_one, mul_zero, add_zero, zero_add]
  mul_add x y z := by
    apply mat2_ext <;> simp only [mul_a, mul_b, mul_c, mul_d, add_a, add_b, add_c, add_d, mul_add] <;>
      ac_rfl
  add_mul x y z := by
    apply mat2_ext <;> simp only [mul_a, mul_b, mul_c, mul_d, add_a, add_b, add_c, add_d, add_mul] <;>
      ac_rfl
  star_add x y := mat2_ext (star_add _ _) (star_add _ _) (star_add _ _) (star_add _ _)
  star_mul x y := by
    apply mat2_ext <;> simp only [mul_a, mul_b, mul_c, mul_d, star_add, star_mul] <;> ac_rfl
  star_one := mat2_ext star_one star_zero star_zero star_one

end Mat2

abbrev M2I := Mat2 Int
abbrev M4I := Mat2 M2I


namespace Mat2
open StarRingLaws
variable {R : Type} [StarRingLaws R] (x : Mat2 R)
theorem star_a : (star x).a = star x.a := rfl
theorem star_b : (star x).b = star x.c := rfl
theorem star_c : (star x).c = star x.b := rfl
theorem star_d : (star x).d = star x.d := rfl
end Mat2

open StarRingLaws

/-! ## The classical corner: commuting `±1` values -/

/-- The sign `±1` of a Boolean. -/
def sgn (b : Bool) : Int := if b then 1 else -1

/-- Every deterministic `±1` assignment gives the CHSH value `2` or `-2`. -/
theorem classical_values (a0 a1 b0 b1 : Bool) :
    chsh (sgn a0) (sgn a1) (sgn b0) (sgn b1) = 2 ∨
      chsh (sgn a0) (sgn a1) (sgn b0) (sgn b1) = -2 := by
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> decide

/-! ## A noncommutative model: integer Pauli settings on `M₂(M₂(ℤ))` -/

/-- `Z` and `X` over any `StarRingLaws R`. -/
def gz (R : Type) [StarRingLaws R] : Mat2 R := ⟨one, zero, zero, -one⟩
def gx (R : Type) [StarRingLaws R] : Mat2 R := ⟨zero, one, one, zero⟩

/-- Alice acts on the inner factor of `M₂(M₂(R))`. -/
def alice {R : Type} [StarRingLaws R] (x : Mat2 R) : Mat2 (Mat2 R) := ⟨x, zero, zero, x⟩
/-- Bob acts on the outer factor of `M₂(M₂(R))`. -/
def bob {R : Type} [StarRingLaws R] (x : Mat2 R) : Mat2 (Mat2 R) :=
  ⟨⟨x.a, zero, zero, x.a⟩, ⟨x.b, zero, zero, x.b⟩, ⟨x.c, zero, zero, x.c⟩,
    ⟨x.d, zero, zero, x.d⟩⟩

abbrev pz : M2I := gz Int
abbrev px : M2I := gx Int

/-- Integer Pauli settings `A0 = Z, A1 = X` (Alice), `B0 = Z, B1 = X` (Bob). -/
abbrev pA0 : M4I := alice pz
abbrev pA1 : M4I := alice px
abbrev pB0 : M4I := bob pz
abbrev pB1 : M4I := bob px

/-- The twelve hypotheses of the Tsirelson theorems hold for the Pauli settings. -/
theorem pauli_settings :
    pA0 * pA0 = one ∧ pA1 * pA1 = one ∧ pB0 * pB0 = one ∧ pB1 * pB1 = one ∧
    star pA0 = pA0 ∧ star pA1 = pA1 ∧ star pB0 = pB0 ∧ star pB1 = pB1 ∧
    pA0 * pB0 = pB0 * pA0 ∧ pA0 * pB1 = pB1 * pA0 ∧
    pA1 * pB0 = pB0 * pA1 ∧ pA1 * pB1 = pB1 * pA1 := by
  decide

/-- Both local commutators are nonzero, so the model is not classical. -/
theorem pauli_commutators_nonzero :
    comm pA0 pA1 ≠ StarRingLaws.zero ∧ comm pB0 pB1 ≠ StarRingLaws.zero := by
  decide

/-- The vector functional `X ↦ vᵀ X v` with `v = e₀₀ - e₁₁` (the state `Φ⁻`). -/
def bellφ (X : M4I) : Int := X.a.a - X.b.b - X.c.c + X.d.d

theorem bellφ_pos (X : M4I) : 0 ≤ bellφ (star X * X) := by
  obtain ⟨⟨p0, p1, p2, p3⟩, ⟨q0, q1, q2, q3⟩, ⟨r0, r1, r2, r3⟩, ⟨t0, t1, t2, t3⟩⟩ := X
  have e : bellφ (star (⟨⟨p0, p1, p2, p3⟩, ⟨q0, q1, q2, q3⟩, ⟨r0, r1, r2, r3⟩,
      ⟨t0, t1, t2, t3⟩⟩ : M4I) * ⟨⟨p0, p1, p2, p3⟩, ⟨q0, q1, q2, q3⟩, ⟨r0, r1, r2, r3⟩,
      ⟨t0, t1, t2, t3⟩⟩) =
      (p0 - q1) * (p0 - q1) + (p2 - q3) * (p2 - q3) + (r0 - t1) * (r0 - t1) +
        (r2 - t3) * (r2 - t3) := by
    show (p0 * p0 + p2 * p2 + (r0 * r0 + r2 * r2)) - (p0 * q1 + p2 * q3 + (r0 * t1 + r2 * t3)) -
      (q1 * p0 + q3 * p2 + (t1 * r0 + t3 * r2)) + (q1 * q1 + q3 * q3 + (t1 * t1 + t3 * t3)) = _
    int_ring
  rw [e]
  have h1 := ComponentQuantum.sq_nonneg (p0 - q1)
  have h2 := ComponentQuantum.sq_nonneg (p2 - q3)
  have h3 := ComponentQuantum.sq_nonneg (r0 - t1)
  have h4 := ComponentQuantum.sq_nonneg (r2 - t3)
  omega

/-- The `Φ⁻` vector functional as an integer-valued positive functional. -/
def bellState : IntState M4I where
  φ := bellφ
  map_add X Y := by
    show (X.a.a + Y.a.a) - (X.b.b + Y.b.b) - (X.c.c + Y.c.c) + (X.d.d + Y.d.d) = _
    unfold bellφ; omega
  pos := bellφ_pos

/-- At `v = e₀₀ - e₁₁` the square bound is attained, `vᵀ S² v = 8 vᵀ v`, while the value
`vᵀ S v = 4 = 2 vᵀ v` is classical. -/
theorem pauli_square_tight :
    bellState.φ (chsh pA0 pA1 pB0 pB1 * chsh pA0 pA1 pB0 pB1) = 8 * bellState.φ one ∧
      bellState.φ one = 2 ∧ bellState.φ (chsh pA0 pA1 pB0 pB1) = 2 * bellState.φ one := by
  decide

/-- The Tsirelson theorems applied to the Pauli model: `S² + certificate = 8`. -/
theorem pauli_sos :
    star (chsh pA0 pA1 pB0 pB1) * chsh pA0 pA1 pB0 pB1 +
      (star (one + sosP pA0 pA1 pB0 pB1) * (one + sosP pA0 pA1 pB0 pB1) +
        star (one + -sosQ pA0 pA1 pB0 pB1) * (one + -sosQ pA0 pA1 pB0 pB1)) =
      (one + one + (one + one) + (one + one + (one + one)) : M4I) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := pauli_settings
  exact tsirelson_sos h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12

/-! ## Settings that neither commute nor anticommute -/

/-- Alice: the permutation matrices of `(0 1)` and `(1 2)` in `M₄(ℤ)` (index `2 i + j`). -/
def qA0 : M4I := ⟨px, zero, zero, one⟩
def qA1 : M4I := ⟨⟨1, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 1⟩⟩
/-- Bob: `1` and `-1`. -/
def qB1 : M4I := -one

/-- Alice's settings are hermitian involutions that neither commute nor anticommute; Bob's
settings `1, -1` are hermitian involutions commuting with them. -/
theorem perm_settings :
    qA0 * qA0 = one ∧ qA1 * qA1 = one ∧ (one : M4I) * one = one ∧ qB1 * qB1 = one ∧
    star qA0 = qA0 ∧ star qA1 = qA1 ∧ star (one : M4I) = one ∧ star qB1 = qB1 ∧
    qA0 * one = one * qA0 ∧ qA0 * qB1 = qB1 * qA0 ∧
    qA1 * one = one * qA1 ∧ qA1 * qB1 = qB1 * qA1 ∧
    qA0 * qA1 ≠ qA1 * qA0 ∧ qA0 * qA1 ≠ -(qA1 * qA0) := by
  decide

/-- In this model the words `p` and `p'` differ (so `star (1 + p) ≠ 1 + p`). -/
theorem perm_words_differ : sosP' qA0 qA1 one qB1 ≠ sosP qA0 qA1 one qB1 := by
  decide

/-- The certificate of `tsirelson_sos` in the permutation model. -/
theorem perm_sos :
    star (chsh qA0 qA1 one qB1) * chsh qA0 qA1 one qB1 +
      (star (one + sosP qA0 qA1 one qB1) * (one + sosP qA0 qA1 one qB1) +
        star (one + -sosQ qA0 qA1 one qB1) * (one + -sosQ qA0 qA1 one qB1)) =
      (one + one + (one + one) + (one + one + (one + one)) : M4I) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, _, _⟩ := perm_settings
  exact tsirelson_sos h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12

/-! ## Hermiticity is needed -/

/-- `J = [[1, -3], [0, -1]]`: `J² = 1`, `J* ≠ J`. -/
def jA : M2I := ⟨1, -3, 0, -1⟩

/-- With the non-hermitian involution `a0 = J ⊗ 1` and the other Pauli settings (all other
eleven hypotheses hold) the sum of squares is not `8`, and at `Φ⁻` the value is
`φ(S) = 7` with `φ(1) = 2`, so `φ(S)² = 49 > 32 = 8 φ(1)²`. -/
theorem hermiticity_needed :
    alice jA * alice jA = one ∧ star (alice jA) ≠ alice jA ∧
    alice jA * pB0 = pB0 * alice jA ∧ alice jA * pB1 = pB1 * alice jA ∧
    star (chsh (alice jA) pA1 pB0 pB1) * chsh (alice jA) pA1 pB0 pB1 +
      (star (one + sosP (alice jA) pA1 pB0 pB1) * (one + sosP (alice jA) pA1 pB0 pB1) +
        star (one + -sosQ (alice jA) pA1 pB0 pB1) * (one + -sosQ (alice jA) pA1 pB0 pB1)) ≠
      (one + one + (one + one) + (one + one + (one + one)) : M4I) ∧
    bellState.φ (chsh (alice jA) pA1 pB0 pB1) = 7 ∧ bellState.φ one = 2 := by
  decide

/-! ## The rational instance (denominator 5 cleared) -/

/-- Bob's rational settings `5 B0 = 3Z + 4X`, `5 B1 = 3Z - 4X` (not involutions: square `25`). -/
def rB0 : M4I := bob ⟨3, 4, 4, -3⟩
def rB1 : M4I := bob ⟨3, -4, -4, -3⟩

/-- `5 S` for the rational settings. -/
def rS5 : M4I := chsh pA0 pA1 rB0 rB1

/-- The vector functional at `Φ⁺ = e₀₀ + e₁₁`, the state of the sources. -/
def plusφ (X : M4I) : Int := X.a.a + X.b.b + X.c.c + X.d.d

def scal (k : Int) : M4I := ⟨⟨k, 0, 0, k⟩, StarRingLaws.zero, StarRingLaws.zero, ⟨k, 0, 0, k⟩⟩

/-- The scaled rational instance, decided as literals: `(5B_j)² = 25`, the scaled Landau
identity `(5S)² = 100 - [A0,A1][5B0,5B1]`, and the `Φ⁺` value `vᵀ(5S)v = 28` with
`vᵀv = 2`, that is CHSH `14/5`; `14/5 > 2` and `(14/5)² < 8` as integer literals. The
abstract bound is not applied here (Bob's settings square to `25`). -/
theorem rational_instance :
    rB0 * rB0 = scal 25 ∧ rB1 * rB1 = scal 25 ∧
    rS5 * rS5 + comm pA0 pA1 * comm rB0 rB1 = scal 100 ∧
    plusφ rS5 = 28 ∧ plusφ one = 2 ∧
    (28 : Int) > 2 * 10 ∧ (28 : Int) * 28 < 8 * (10 * 10) := by
  decide

/-! ## Negative fixtures: each hypothesis family is needed -/

/-- Without `a0² = 1` the Landau identity fails (commutative model, `a0 = 2`). -/
theorem non_involution_breaks_landau :
    chsh (2 : Int) 1 1 1 * chsh (2 : Int) 1 1 1 + comm (2 : Int) 1 * comm (1 : Int) 1 ≠
      1 + 1 + (1 + 1) := by
  decide

/-- Without `a0 b0 = b0 a0` the Landau identity fails, although the other seven
hypotheses hold (`a0 = Z`, `b0 = X`, `a1 = b1 = 1` in `M₂(ℤ)`). -/
theorem noncommuting_legs_break_landau :
    pz * pz = one ∧ (one : M2I) * one = one ∧ px * px = one ∧
    pz * one = one * pz ∧ one * px = px * one ∧ (one : M2I) * one = one * one ∧
    pz * px ≠ px * pz ∧
    chsh pz one px one * chsh pz one px one + comm pz one * comm px one ≠
      one + one + (one + one) := by
  decide

/-- Arithmetic literal: the PR correlations `(1, 1, 1, -1)` have CHSH `4`, and
`4² = 16 > 8`. No model is involved; the refusal on states is `pr_value_refused`. -/
theorem pr_box_exceeds : (1 : Int) + 1 + 1 - (-1) = 4 ∧ (4 : Int) * 4 > 8 := by decide

/-! ## The `√2` form on `Z[√2]` (the carrier `OmegaCodex.Bridge.Rt2`) -/

namespace Rt2Laws
open OmegaCodex.Bridge

def rt2neg (x : Rt2) : Rt2 := ⟨-x.a, -x.b⟩

variable (x y z : Rt2)
theorem add_assoc : rt2add (rt2add x y) z = rt2add x (rt2add y z) := by
  cases x; cases y; cases z
  simp only [rt2add, rt2mul, rt2neg, rt2zero, rt2one, Rt2.mk.injEq]
  constructor <;> (try simp only [Int.two_mul]) <;> first | omega | int_ring
theorem add_comm : rt2add x y = rt2add y x := by
  cases x; cases y
  simp only [rt2add, rt2mul, rt2neg, rt2zero, rt2one, Rt2.mk.injEq]
  constructor <;> (try simp only [Int.two_mul]) <;> first | omega | int_ring
theorem zero_add : rt2add rt2zero x = x := by
  cases x
  simp only [rt2add, rt2mul, rt2neg, rt2zero, rt2one, Rt2.mk.injEq]
  constructor <;> (try simp only [Int.two_mul]) <;> first | omega | int_ring
theorem neg_add_cancel : rt2add (rt2neg x) x = rt2zero := by
  cases x
  simp only [rt2add, rt2mul, rt2neg, rt2zero, rt2one, Rt2.mk.injEq]
  constructor <;> (try simp only [Int.two_mul]) <;> first | omega | int_ring
theorem mul_assoc : rt2mul (rt2mul x y) z = rt2mul x (rt2mul y z) := by
  cases x; cases y; cases z
  simp only [rt2add, rt2mul, rt2neg, rt2zero, rt2one, Rt2.mk.injEq]
  constructor <;> (try simp only [Int.two_mul]) <;> first | omega | int_ring
theorem one_mul : rt2mul rt2one x = x := by
  cases x
  simp only [rt2add, rt2mul, rt2neg, rt2zero, rt2one, Rt2.mk.injEq]
  constructor <;> (try simp only [Int.two_mul]) <;> first | omega | int_ring
theorem mul_one : rt2mul x rt2one = x := by
  cases x
  simp only [rt2add, rt2mul, rt2neg, rt2zero, rt2one, Rt2.mk.injEq]
  constructor <;> (try simp only [Int.two_mul]) <;> first | omega | int_ring
theorem mul_add : rt2mul x (rt2add y z) = rt2add (rt2mul x y) (rt2mul x z) := by
  cases x; cases y; cases z
  simp only [rt2add, rt2mul, rt2neg, rt2zero, rt2one, Rt2.mk.injEq]
  constructor <;> (try simp only [Int.two_mul]) <;> first | omega | int_ring
theorem add_mul : rt2mul (rt2add x y) z = rt2add (rt2mul x z) (rt2mul y z) := by
  cases x; cases y; cases z
  simp only [rt2add, rt2mul, rt2neg, rt2zero, rt2one, Rt2.mk.injEq]
  constructor <;> (try simp only [Int.two_mul]) <;> first | omega | int_ring
theorem mul_comm : rt2mul x y = rt2mul y x := by
  cases x; cases y
  simp only [rt2add, rt2mul, rt2neg, rt2zero, rt2one, Rt2.mk.injEq]
  constructor <;> (try simp only [Int.two_mul]) <;> first | omega | int_ring
end Rt2Laws

/-- `Z[√2]` with `star = id` (the real embedding), a commutative model. Scoped, so that
importers of this module do not get `+` and `*` on `Rt2` from it. -/
scoped instance rt2StarRing : StarRingLaws OmegaCodex.Bridge.Rt2 where
  add := OmegaCodex.Bridge.rt2add
  mul := OmegaCodex.Bridge.rt2mul
  neg := Rt2Laws.rt2neg
  zero := OmegaCodex.Bridge.rt2zero
  one := OmegaCodex.Bridge.rt2one
  star := id
  add_assoc := Rt2Laws.add_assoc
  add_comm := Rt2Laws.add_comm
  zero_add := Rt2Laws.zero_add
  neg_add_cancel := Rt2Laws.neg_add_cancel
  mul_assoc := Rt2Laws.mul_assoc
  one_mul := Rt2Laws.one_mul
  mul_one := Rt2Laws.mul_one
  mul_add := Rt2Laws.mul_add
  add_mul := Rt2Laws.add_mul
  star_add _ _ := rfl
  star_mul x y := Rt2Laws.mul_comm x y
  star_one := rfl

abbrev M4R := Mat2 (Mat2 OmegaCodex.Bridge.Rt2)

/-- The scalar `√2` in `M₂(M₂(Z[√2]))`. -/
def sR : M4R :=
  ⟨⟨OmegaCodex.Bridge.sqrt2, zero, zero, OmegaCodex.Bridge.sqrt2⟩, zero, zero,
    ⟨OmegaCodex.Bridge.sqrt2, zero, zero, OmegaCodex.Bridge.sqrt2⟩⟩

/-- The hypotheses of `chsh_sqrt2_sos` hold for the Pauli settings over `Z[√2]` with
`s = √2`, so the `√2` identity is not vacuous. -/
theorem sqrt2_pauli_sos :
    sqrtV1 (alice (gz _)) (alice (gx _)) (bob (gz _)) sR *
        sqrtV1 (alice (gz _)) (alice (gx _)) (bob (gz _)) sR +
      sqrtV2 (alice (gz _)) (alice (gx _)) (bob (gx _)) sR *
        sqrtV2 (alice (gz _)) (alice (gx _)) (bob (gx _)) sR +
      (sR * chsh (alice (gz _)) (alice (gx _)) (bob (gz _)) (bob (gx _)) +
        sR * chsh (alice (gz _)) (alice (gx _)) (bob (gz _)) (bob (gx _))) =
      (one + one + (one + one) + (one + one + (one + one)) : M4R) := by
  exact chsh_sqrt2_sos (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ## The `Z[ζ₈]` instance of the sources (QM-218) -/

/-- `Z[ζ₈] = Z[z]/(z⁴ + 1)` as coefficient quadruples. -/
structure Z8 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  deriving DecidableEq, Repr

namespace Z8
def zero : Z8 := ⟨0, 0, 0, 0⟩
def ofInt (n : Int) : Z8 := ⟨n, 0, 0, 0⟩
def add (x y : Z8) : Z8 := ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩
def neg (x : Z8) : Z8 := ⟨-x.c0, -x.c1, -x.c2, -x.c3⟩
/-- Multiplication with `z⁴ = -1`. -/
def mul (x y : Z8) : Z8 :=
  ⟨x.c0 * y.c0 - x.c1 * y.c3 - x.c2 * y.c2 - x.c3 * y.c1,
   x.c0 * y.c1 + x.c1 * y.c0 - x.c2 * y.c3 - x.c3 * y.c2,
   x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 - x.c3 * y.c3,
   x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0⟩
/-- Complex conjugation `z ↦ z⁻¹ = -z³`. -/
def conj (x : Z8) : Z8 := ⟨x.c0, -x.c3, -x.c2, -x.c1⟩
/-- `s₂ = z - z³`. -/
def s2 : Z8 := ⟨0, 1, 0, -1⟩
end Z8

/-- `s₂² = 2`, `s₂* = s₂`, and `s₂ · (s₂ / 2) = 1` in cleared form. -/
theorem s2_facts : Z8.mul Z8.s2 Z8.s2 = Z8.ofInt 2 ∧ Z8.conj Z8.s2 = Z8.s2 := by decide

/-- `4 × 4` matrices over `Z[ζ₈]`. -/
abbrev ZMat := Fin 4 → Fin 4 → Z8

def ZMat.Eq (x y : ZMat) : Prop := ∀ i j : Fin 4, x i j = y i j

instance (x y : ZMat) : Decidable (ZMat.Eq x y) := by unfold ZMat.Eq; exact inferInstance

namespace ZMat
def mul (x y : ZMat) : ZMat := fun i j =>
  Z8.add (Z8.add (Z8.mul (x i 0) (y 0 j)) (Z8.mul (x i 1) (y 1 j)))
    (Z8.add (Z8.mul (x i 2) (y 2 j)) (Z8.mul (x i 3) (y 3 j)))
def add (x y : ZMat) : ZMat := fun i j => Z8.add (x i j) (y i j)
def sub (x y : ZMat) : ZMat := fun i j => Z8.add (x i j) (Z8.neg (y i j))
def smul (k : Z8) (x : ZMat) : ZMat := fun i j => Z8.mul k (x i j)
def dagger (x : ZMat) : ZMat := fun i j => Z8.conj (x j i)
def eye : ZMat := fun i j => if i = j then Z8.ofInt 1 else Z8.zero
def comm (x y : ZMat) : ZMat := sub (mul x y) (mul y x)
def apply (x : ZMat) (v : Fin 4 → Z8) : Fin 4 → Z8 := fun i =>
  Z8.add (Z8.add (Z8.mul (x i 0) (v 0)) (Z8.mul (x i 1) (v 1)))
    (Z8.add (Z8.mul (x i 2) (v 2)) (Z8.mul (x i 3) (v 3)))
end ZMat

/-- The Kronecker product of two integer `2 × 2` matrices, index `2 i + j`. -/
def kronZ (x y : M2I) : ZMat := fun i j =>
  Z8.ofInt ((ComponentQuantum.M2.entry ⟨x.a, x.b, x.c, x.d⟩ (i.val / 2) (j.val / 2)) *
    (ComponentQuantum.M2.entry ⟨y.a, y.b, y.c, y.d⟩ (i.val % 2) (j.val % 2)))

def i2 : M2I := ⟨1, 0, 0, 1⟩

/-- `A0 = Z ⊗ I`, `A1 = X ⊗ I`. -/
def zA0 : ZMat := kronZ pz i2
def zA1 : ZMat := kronZ px i2
/-- `2 B0 = I ⊗ s₂(Z + X)`, `2 B1 = I ⊗ s₂(Z - X)`, since `B_j = I ⊗ (Z ± X)/s₂`. -/
def zB0h : ZMat := ZMat.smul Z8.s2 (ZMat.add (kronZ i2 pz) (kronZ i2 px))
def zB1h : ZMat := ZMat.smul Z8.s2 (ZMat.sub (kronZ i2 pz) (kronZ i2 px))
/-- `2 B = A0 (2B0 + 2B1) + A1 (2B0 - 2B1)`. -/
def zChsh2 : ZMat :=
  ZMat.add (ZMat.mul zA0 (ZMat.add zB0h zB1h)) (ZMat.mul zA1 (ZMat.sub zB0h zB1h))
/-- `2 W1 = s₂(A0 + A1) - 2B0`, `2 W2 = s₂(A0 - A1) - 2B1`, `W_k` the source witnesses. -/
def zW1h : ZMat := ZMat.sub (ZMat.smul Z8.s2 (ZMat.add zA0 zA1)) zB0h
def zW2h : ZMat := ZMat.sub (ZMat.smul Z8.s2 (ZMat.sub zA0 zA1)) zB1h
/-- `V_k = s₂ W_k = (A0 ± A1) - I ⊗ (Z ± X)`, integral. -/
def zV1 : ZMat := ZMat.sub (ZMat.add zA0 zA1) (ZMat.add (kronZ i2 pz) (kronZ i2 px))
def zV2 : ZMat := ZMat.sub (ZMat.sub zA0 zA1) (ZMat.sub (kronZ i2 pz) (kronZ i2 px))

def zScal (k : Int) : ZMat := ZMat.smul (Z8.ofInt k) ZMat.eye

/-- Hermitian involutions (`(2B_j)² = 4`) with commuting legs. -/
theorem zeta8_settings :
    ZMat.Eq (ZMat.mul zA0 zA0) ZMat.eye ∧ ZMat.Eq (ZMat.mul zA1 zA1) ZMat.eye ∧
    ZMat.Eq (ZMat.mul zB0h zB0h) (zScal 4) ∧ ZMat.Eq (ZMat.mul zB1h zB1h) (zScal 4) ∧
    ZMat.Eq (ZMat.dagger zA0) zA0 ∧ ZMat.Eq (ZMat.dagger zA1) zA1 ∧
    ZMat.Eq (ZMat.dagger zB0h) zB0h ∧ ZMat.Eq (ZMat.dagger zB1h) zB1h ∧
    ZMat.Eq (ZMat.mul zA0 zB0h) (ZMat.mul zB0h zA0) ∧
    ZMat.Eq (ZMat.mul zA0 zB1h) (ZMat.mul zB1h zA0) ∧
    ZMat.Eq (ZMat.mul zA1 zB0h) (ZMat.mul zB0h zA1) ∧
    ZMat.Eq (ZMat.mul zA1 zB1h) (ZMat.mul zB1h zA1) := by
  decide

/-- Landau, scaled by `4`: `(2B)² = 16 - [A0, A1][2B0, 2B1]`. -/
theorem zeta8_landau :
    ZMat.Eq (ZMat.mul zChsh2 zChsh2)
      (ZMat.sub (zScal 16) (ZMat.mul (ZMat.comm zA0 zA1) (ZMat.comm zB0h zB1h))) := by
  decide

/-- The source SOS `4 - s₂ B = W1†W1 + W2†W2`, scaled by `4`:
`(2W1)†(2W1) + (2W2)†(2W2) = 16 - 2 s₂ (2B)`. Equivalently `2 s₂ - B = s₂⁻¹ (W1†W1 + W2†W2)`. -/
theorem zeta8_sos :
    ZMat.Eq (ZMat.add (ZMat.mul (ZMat.dagger zW1h) zW1h) (ZMat.mul (ZMat.dagger zW2h) zW2h))
      (ZMat.sub (zScal 16) (ZMat.smul (Z8.mul (Z8.ofInt 2) Z8.s2) zChsh2)) := by
  decide

/-- The integral form `V1†V1 + V2†V2 = 2(4 - s₂ B) = 8 - s₂ (2B)` with `V_k = s₂ W_k`. -/
theorem zeta8_sos_integral :
    ZMat.Eq (ZMat.add (ZMat.mul (ZMat.dagger zV1) zV1) (ZMat.mul (ZMat.dagger zV2) zV2))
      (ZMat.sub (zScal 8) (ZMat.smul Z8.s2 zChsh2)) ∧
    ZMat.Eq (ZMat.smul Z8.s2 zW1h) (ZMat.smul (Z8.ofInt 2) zV1) ∧
    ZMat.Eq (ZMat.smul Z8.s2 zW2h) (ZMat.smul (Z8.ofInt 2) zV2) := by
  decide

/-- `Φ⁺ = (1, 0, 0, 1)`. -/
def phiPlus : Fin 4 → Z8 := fun i => if i.val = 0 ∨ i.val = 3 then Z8.ofInt 1 else Z8.zero
def ket00 : Fin 4 → Z8 := fun i => if i.val = 0 then Z8.ofInt 1 else Z8.zero

/-- `B Φ⁺ = 2 s₂ Φ⁺` (as `(2B) Φ⁺ = 4 s₂ Φ⁺`), `W1 Φ⁺ = W2 Φ⁺ = 0`, and `⟨00|B|00⟩ = s₂`
(as `⟨00|2B|00⟩ = 2 s₂`). -/
theorem zeta8_bell :
    (∀ i, ZMat.apply zChsh2 phiPlus i = Z8.mul (Z8.mul (Z8.ofInt 4) Z8.s2) (phiPlus i)) ∧
    (∀ i, ZMat.apply zW1h phiPlus i = Z8.zero) ∧ (∀ i, ZMat.apply zW2h phiPlus i = Z8.zero) ∧
    ZMat.apply zChsh2 ket00 0 = Z8.mul (Z8.ofInt 2) Z8.s2 := by
  decide

/-- Bridge to `ComponentQuantum`: `2B = 2 s₂ (Z⊗Z + X⊗X)`, `V1 = F0 + F1`, `V2 = F0 - F1`. -/
theorem zeta8_bridge :
    (∀ i j : Fin 4, zChsh2 i j =
      Z8.mul (Z8.mul (Z8.ofInt 2) Z8.s2) (Z8.ofInt (ComponentQuantum.chshBs i.val j.val))) ∧
    (∀ i j : Fin 4, zV1 i j =
      Z8.ofInt (ComponentQuantum.sosF0 i.val j.val + ComponentQuantum.sosF1 i.val j.val)) ∧
    (∀ i j : Fin 4, zV2 i j =
      Z8.ofInt (ComponentQuantum.sosF0 i.val j.val - ComponentQuantum.sosF1 i.val j.val)) := by
  decide

/-! ## The vector model: Tsirelson as the parallelogram law -/

/-- Integer dot product on the first `n` coordinates. -/
def dot : Nat → (Nat → Int) → (Nat → Int) → Int
  | 0, _, _ => 0
  | n + 1, x, y => dot n x y + x n * y n

def vadd (x y : Nat → Int) : Nat → Int := fun i => x i + y i
def vsub (x y : Nat → Int) : Nat → Int := fun i => x i - y i

theorem dot_add (n : Nat) (f x y : Nat → Int) :
    dot n f (vadd x y) = dot n f x + dot n f y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [dot, vadd] at *; rw [ih]; int_ring

theorem dot_sub (n : Nat) (f x y : Nat → Int) :
    dot n f (vsub x y) = dot n f x - dot n f y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [dot, vsub] at *; rw [ih]; int_ring

/-- The parallelogram law for the integer dot product. -/
theorem parallelogram (n : Nat) (x y : Nat → Int) :
    dot n (vadd x y) (vadd x y) + dot n (vsub x y) (vsub x y) = 2 * dot n x x + 2 * dot n y y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [dot, vadd, vsub] at *
    have e : (x n + y n) * (x n + y n) + (x n - y n) * (x n - y n) =
        x n * x n + x n * x n + (y n * y n + y n * y n) := by int_ring
    omega

/-- The quadratic step: effect bounds `u² ≤ c P`, `w² ≤ c M` and the parallelogram
relation `P + M = 2 N0 + 2 N1` give `(u + w)² ≤ 4 c (N0 + N1)`. -/
theorem quad_tsirelson (u w P M N0 N1 c : Int) (hu : u * u ≤ c * P) (hw : w * w ≤ c * M)
    (hpar : P + M = 2 * N0 + 2 * N1) : (u + w) * (u + w) ≤ 4 * c * (N0 + N1) := by
  have hsq := ComponentQuantum.sq_nonneg (u - w)
  have e1 : (u + w) * (u + w) + (u - w) * (u - w) = u * u + u * u + (w * w + w * w) := by
    int_ring
  have e2 : c * P + c * M = 2 * (c * N0) + 2 * (c * N1) := by
    rw [← Int.mul_add, hpar, Int.mul_add, Int.mul_left_comm c 2 N0, Int.mul_left_comm c 2 N1]
  have e3 : 4 * c * (N0 + N1) = 4 * (c * N0) + 4 * (c * N1) := by
    rw [Int.mul_assoc, Int.mul_add, Int.mul_add]
  omega

/-- Vector Tsirelson: `S = f0(y0 + y1) + f1(y0 - y1)` with squared effect bounds
`f_i(v)² ≤ c ‖v‖²` at the two vectors used satisfies `S² ≤ 4 c (‖y0‖² + ‖y1‖²)`; with
`c = 1` and `‖y_j‖² ≤ 1` this is `S² ≤ 8`. -/
theorem vector_tsirelson (n : Nat) (y0 y1 f0 f1 : Nat → Int) (c : Int)
    (h0 : dot n f0 (vadd y0 y1) * dot n f0 (vadd y0 y1) ≤ c * dot n (vadd y0 y1) (vadd y0 y1))
    (h1 : dot n f1 (vsub y0 y1) * dot n f1 (vsub y0 y1) ≤ c * dot n (vsub y0 y1) (vsub y0 y1)) :
    (dot n f0 (vadd y0 y1) + dot n f1 (vsub y0 y1)) *
        (dot n f0 (vadd y0 y1) + dot n f1 (vsub y0 y1)) ≤
      4 * c * (dot n y0 y0 + dot n y1 y1) :=
  quad_tsirelson _ _ _ _ _ _ c h0 h1 (parallelogram n y0 y1)

/-- `S` is the correlator combination `E00 + E01 + E10 - E11` with `E_ij = f_i(y_j)`. -/
theorem vector_chsh_correlators (n : Nat) (y0 y1 f0 f1 : Nat → Int) :
    dot n f0 (vadd y0 y1) + dot n f1 (vsub y0 y1) =
      dot n f0 y0 + dot n f0 y1 + dot n f1 y0 - dot n f1 y1 := by
  rw [dot_add, dot_sub]; omega

/-- In the plane the Euclidean effect bound holds with `c = ‖f‖²` (Lagrange identity). -/
theorem plane_cauchy_schwarz (f v : Nat → Int) :
    dot 2 f v * dot 2 f v ≤ dot 2 f f * dot 2 v v := by
  have e : dot 2 f f * dot 2 v v = dot 2 f v * dot 2 f v + (f 0 * v 1 - f 1 * v 0) *
      (f 0 * v 1 - f 1 * v 0) := by
    simp only [dot]; int_ring
  have := ComponentQuantum.sq_nonneg (f 0 * v 1 - f 1 * v 0)
  omega

/-- Absolute value on `Int`. -/
def iabs (x : Int) : Int := if 0 ≤ x then x else -x

/-- A plane vector from its two coordinates. -/
def vec2 (p q : Int) : Nat → Int := fun i => if i = 0 then p else if i = 1 then q else 0

/-- Squared `ℓ₁` and `ℓ∞` norms in the plane. -/
def l1sq (v : Nat → Int) : Int := (iabs (v 0) + iabs (v 1)) * (iabs (v 0) + iabs (v 1))
def linfsq (v : Nat → Int) : Int := max (iabs (v 0)) (iabs (v 1)) * max (iabs (v 0)) (iabs (v 1))

/-- The `ℓ₁` PR control: `y = (1,0), (0,1)`, `f = v₀ + v₁, v₀ - v₁`. The effects obey the
`ℓ₁` effect bound `|f(v)| ≤ |v₀| + |v₁|` for every `v`, the states have `‖y_j‖₁ = 1`,
`S = 4`, and the squared `ℓ₁` norm has parallelogram defect `4` at `y`. -/
theorem l1_pr_control :
    (∀ v0 v1 : Int, iabs (v0 + v1) ≤ iabs v0 + iabs v1 ∧ iabs (v0 - v1) ≤ iabs v0 + iabs v1) ∧
    l1sq (vec2 1 0) = 1 ∧ l1sq (vec2 0 1) = 1 ∧
    dot 2 (vec2 1 1) (vadd (vec2 1 0) (vec2 0 1)) +
      dot 2 (vec2 1 (-1)) (vsub (vec2 1 0) (vec2 0 1)) = 4 ∧
    l1sq (vadd (vec2 1 0) (vec2 0 1)) + l1sq (vsub (vec2 1 0) (vec2 0 1)) -
      (2 * l1sq (vec2 1 0) + 2 * l1sq (vec2 0 1)) = 4 := by
  refine ⟨fun v0 v1 => ?_, by decide, by decide, by decide, by decide⟩
  unfold iabs
  constructor <;> split <;> split <;> split <;> omega

/-- The `ℓ∞` PR control: `y = (1,1), (1,-1)`, `f = v₀, v₁`. The effects obey
`|v_i| ≤ max(|v₀|, |v₁|)` for every `v`, `‖y_j‖∞ = 1`, `S = 4`, and the squared `ℓ∞`
norm has parallelogram defect `4` at `y`. -/
theorem linf_pr_control :
    (∀ v0 v1 : Int, iabs v0 ≤ max (iabs v0) (iabs v1) ∧ iabs v1 ≤ max (iabs v0) (iabs v1)) ∧
    linfsq (vec2 1 1) = 1 ∧ linfsq (vec2 1 (-1)) = 1 ∧
    dot 2 (vec2 1 0) (vadd (vec2 1 1) (vec2 1 (-1))) +
      dot 2 (vec2 0 1) (vsub (vec2 1 1) (vec2 1 (-1))) = 4 ∧
    linfsq (vadd (vec2 1 1) (vec2 1 (-1))) + linfsq (vsub (vec2 1 1) (vec2 1 (-1))) -
      (2 * linfsq (vec2 1 1) + 2 * linfsq (vec2 1 (-1))) = 4 := by
  refine ⟨fun v0 v1 => ⟨Int.le_max_left _ _, Int.le_max_right _ _⟩, by decide, by decide,
    by decide, by decide⟩

/-- The Euclidean witness in the same interface needs `√2`: with `f = (1,1), (1,-1)`
(that is `√2` times the unit effects) and `y = (1,0), (0,1)`, `S = 4 = √2 · 2√2`, and
`S² = 16 = 4 c (‖y0‖² + ‖y1‖²)` with `c = ‖f‖² = 2`: the vector bound is attained. -/
theorem l2_witness_tight :
    dot 2 (vec2 1 1) (vadd (vec2 1 0) (vec2 0 1)) +
      dot 2 (vec2 1 (-1)) (vsub (vec2 1 0) (vec2 0 1)) = 4 ∧
    dot 2 (vec2 1 1) (vec2 1 1) = 2 ∧ dot 2 (vec2 1 (-1)) (vec2 1 (-1)) = 2 ∧
    (4 : Int) * 4 = 4 * 2 * (dot 2 (vec2 1 0) (vec2 1 0) + dot 2 (vec2 0 1) (vec2 0 1)) := by
  decide

/-- The scalar quadratic step without the parallelogram relation is false: `u = w = 2`,
`P = M = 4`, `N0 = N1 = 1`, `c = 1` meet both effect bounds but `(u + w)² = 16 > 8`.
This is the scalar step only (`N0`, `N1` are unconstrained); the `ℓ₁` norms with the same
numbers are in `l1_pr_control`. -/
theorem parallelogram_needed :
    ¬ ∀ u w P M N0 N1 c : Int, u * u ≤ c * P → w * w ≤ c * M →
      (u + w) * (u + w) ≤ 4 * c * (N0 + N1) := by
  intro h
  have := h 2 2 4 4 1 1 1 (by decide) (by decide)
  exact absurd this (by decide)

end WitnessedDifference.TsirelsonOperatorSOS
