import WitnessedDifference.GaussianReadout
import WitnessedDifference.GaussianIntQuantumReadout

/-!
# Inner Bookkeeping, Quarter-Turn Symmetry, and Isotropic Norm Selection on `ℤ[i]` and `ℤ[i]^2`

Lean 4.33.0 core formalization (`zero placeholders`, `zero Classical.choice`, axioms strictly
within `propext` and `Quot.sound`) testing and establishing which additional symmetries and inner
bookkeeping agreements single out the isotropic norm readout `α (|a|^2 + |b|^2)` (`DER-12307`):

1. **Two inner-mixing conventions (`M` vs `M'`):**
   - `single_M_classification`: `CovariantTwo (qForm A B C) M ↔ C = A - 2 * B` (leaves nonsquare
     forms such as `qStar(m, n) = 3m^2 + 2mn + n^2`, certified by `qStar_nonsquare_certificate`).
   - `rational_boundary_pos_def`: in `Q = t I + b M`, `2 * b^2 = t^2` has only the zero rational
     solution (`rat_sq_ne_two_sq`, from 2-adic parity descent `int_two_mul_sq_ne_sq`), so every
     nonzero rational member with `t ≥ 0` and `2 b^2 ≤ t^2` is strictly positive definite.
   - `single_Mprime_classification` & `mprime_iff_quarter_turn_on_qForm`:
     `CovariantTwo (qForm A B C) Mprime ↔ Isotropic A B C ↔ (∀ z, qForm A B C (J z) = qForm A B C z)`.
2. **Generated operators and integral partial-inverse quarter-turn walk:**
   - `operator_identities` & `integral_quarter_turn_walk`: `M' = K ∘ M = M ∘ D`, `M^2 = 2I`,
     `M'^2 = 2J`, `M ∘ M' = 2D`, `M' ∘ M = 2K`, and exact integral decoding
     `I_in (I_in (M' (M' z))) = J z`.
3. **Inner separability (`IntrinsicSplit`) without prior quadraticity:**
   - `intrinsic_split_eigen_classification`: for arbitrary `q : G → Rat` (`q ≥ 0`, no prior `(Par)`),
     `IntrinsicSplit q` plus `∀ z, q (M z) = c * q z` (`0 < c`) holds iff `q = 0` or
     `c = 2 ∧ ∃ w > 0, ∀ m n, q (m, n) = w * (m^2 + n^2)`.
4. **Finite certificate, label equality, four-slot exchange, and one-probe lower bound:**
   - `finite_bookkeeping_certificate`, `output_label_classification`,
     `four_slot_exchange_classification`, `middle_exchange_iff_common_scalar`, and
     `one_linear_probe_is_insufficient`.
5. **Arbitrary-depth nonsquare survival (`depth_k_nonsquare_survives`) and mod-3 nonquadratic
   counterexample (`mod3_nonquadratic_counterexample`).**
6. **Lifted `G^2 = ℤ[i]^2` isotropic norm theorems:**
   - `quarter_turn_selects_isotropic_on_G2` (`R(i a, i b) = R(a, b)` under `Mix + Swap + Par`)
   - `inner_split_selects_isotropic_on_G2` (`Mix + AddAxes + inner Split`, without `Par` or `Swap`).

Scope fence: conditional algebraic characterizations only; no physical probability bridge.
AuthorityEffect: None.
-/

namespace WitnessedDifference.InnerBookkeeping

open WitnessedDifference.FiniteHermitianization
open WitnessedDifference.ConstructiveRationalHost
open WitnessedDifference.GaussianReadout

set_option linter.unusedSimpArgs false

abbrev G := Int × Int

def qForm (A B C : Rat) (z : G) : Rat :=
  A * Q.ofInt (z.1 * z.1) + 2 * B * Q.ofInt (z.1 * z.2) + C * Q.ofInt (z.2 * z.2)

def M (z : G) : G := (z.1 + z.2, z.1 - z.2)
def Mprime (z : G) : G := (z.1 - z.2, z.1 + z.2)
def D_op (z : G) : G := (z.1, -z.2)
def K_op (z : G) : G := (z.2, z.1)
def J_op (z : G) : G := (-z.2, z.1)
def I_in (z : G) : G := ((z.1 + z.2) / 2, (z.1 - z.2) / 2)

def CovariantTwo (q : G → Rat) (T : G → G) : Prop :=
  ∀ z : G, q (T z) = 2 * q z

def IntrinsicSplit (q : G → Rat) : Prop :=
  ∀ m n : Int, q (m, n) = q (m, 0) + q (0, n)

def Isotropic (A B C : Rat) : Prop := A = C ∧ B = 0

def MiddleExchange (q : G → Rat) : Prop :=
  ∀ a b c d : Int, q (a, b) + q (c, d) = q (a, c) + q (b, d)

theorem qForm_eq_binQ (A B C : Rat) (z : G) :
    qForm A B C z = binQ A B C z := by
  dsimp [qForm, binQ]
  rw [zRat_eq_ofInt, zRat_eq_ofInt, ofInt_mul, ofInt_mul, ofInt_mul]
  rat_ring

theorem qForm_one_zero (A B C : Rat) : qForm A B C (1, 0) = A := by
  dsimp [qForm]
  change A * 1 + 2 * B * 0 + C * 0 = A
  rat_ring

theorem qForm_zero_one (A B C : Rat) : qForm A B C (0, 1) = C := by
  dsimp [qForm]
  change A * 0 + 2 * B * 0 + C * 1 = C
  rat_ring

theorem qForm_one_one (A B C : Rat) : qForm A B C (1, 1) = A + 2 * B + C := by
  dsimp [qForm]
  change A * 1 + 2 * B * 1 + C * 1 = A + 2 * B + C
  rat_ring

theorem qForm_one_neg_one (A B C : Rat) : qForm A B C (1, -1) = A - 2 * B + C := by
  dsimp [qForm]
  change A * 1 + 2 * B * (-1) + C * 1 = A - 2 * B + C
  rat_ring

theorem qForm_neg_one_one (A B C : Rat) : qForm A B C (-1, 1) = A - 2 * B + C := by
  dsimp [qForm]
  change A * 1 + 2 * B * (-1) + C * 1 = A - 2 * B + C
  rat_ring

/-! ## 1. Exact Classification of the Two Inner Conventions (`M` vs `M'`) and Rational Boundary -/

theorem qForm_M_poly (A B rx ry : Rat) :
    A * ((rx + ry) * (rx + ry)) + 2 * B * ((rx + ry) * (rx - ry)) +
      (A - 2 * B) * ((rx - ry) * (rx - ry)) =
    2 * (A * (rx * rx) + 2 * B * (rx * ry) + (A - 2 * B) * (ry * ry)) := by
  have hA : A * ((rx + ry) * (rx + ry)) + A * ((rx - ry) * (rx - ry)) =
      2 * A * (rx * rx) + 2 * A * (ry * ry) := by
    have hs : (rx + ry) * (rx + ry) + (rx - ry) * (rx - ry) = 2 * (rx * rx + ry * ry) := by
      rat_ring
    calc A * ((rx + ry) * (rx + ry)) + A * ((rx - ry) * (rx - ry))
      _ = A * ((rx + ry) * (rx + ry) + (rx - ry) * (rx - ry)) := by
            generalize (rx + ry) * (rx + ry) = u
            generalize (rx - ry) * (rx - ry) = w
            rat_ring
      _ = A * (2 * (rx * rx + ry * ry)) := by rw [hs]
      _ = 2 * A * (rx * rx) + 2 * A * (ry * ry) := by
            generalize rx * rx = u2
            generalize ry * ry = w2
            rat_ring
  have hB : 2 * B * ((rx + ry) * (rx - ry)) - 2 * B * ((rx - ry) * (rx - ry)) =
      4 * B * (rx * ry) - 4 * B * (ry * ry) := by
    have hd : (rx + ry) * (rx - ry) - (rx - ry) * (rx - ry) = 2 * (rx * ry) - 2 * (ry * ry) := by
      rat_ring
    have c4 : (4 : Rat) = 2 * 2 := rfl
    calc 2 * B * ((rx + ry) * (rx - ry)) - 2 * B * ((rx - ry) * (rx - ry))
      _ = 2 * B * ((rx + ry) * (rx - ry) - (rx - ry) * (rx - ry)) := by
            generalize (rx + ry) * (rx - ry) = v
            generalize (rx - ry) * (rx - ry) = w
            rat_ring
      _ = 2 * B * (2 * (rx * ry) - 2 * (ry * ry)) := by rw [hd]
      _ = 4 * B * (rx * ry) - 4 * B * (ry * ry) := by
            generalize rx * ry = v2
            generalize ry * ry = w2
            rw [c4]
            rat_ring
  have splitL :
      A * ((rx + ry) * (rx + ry)) + 2 * B * ((rx + ry) * (rx - ry)) +
        (A - 2 * B) * ((rx - ry) * (rx - ry)) =
      (A * ((rx + ry) * (rx + ry)) + A * ((rx - ry) * (rx - ry))) +
      (2 * B * ((rx + ry) * (rx - ry)) - 2 * B * ((rx - ry) * (rx - ry))) := by
    generalize (rx + ry) * (rx + ry) = u
    generalize (rx + ry) * (rx - ry) = v
    generalize (rx - ry) * (rx - ry) = w
    rat_ring
  rw [splitL, hA, hB]
  generalize rx * rx = u2
  generalize rx * ry = v2
  generalize ry * ry = w2
  have c4 : (4 : Rat) = 2 * 2 := rfl
  rw [c4]
  rat_ring

theorem single_M_classification (A B C : Rat) :
    CovariantTwo (qForm A B C) M ↔ C = A - 2 * B := by
  constructor
  · intro h
    have h10 := h (1, 0)
    change qForm A B C (1, 1) = 2 * qForm A B C (1, 0) at h10
    rw [qForm_one_one, qForm_one_zero] at h10
    apply Q.eq_of_sub_eq_zero
    have hlin : C - (A - 2 * B) = (A + 2 * B + C) - 2 * A := by rat_ring
    rw [hlin, h10, Q.sub_self]
  · intro hC z
    rcases z with ⟨x, y⟩
    rw [hC]
    dsimp [qForm, M]
    simp only [ofInt_mul, ConstructiveRationalHost.ofInt_add, ofInt_sub]
    exact qForm_M_poly A B (Q.ofInt x) (Q.ofInt y)

theorem qForm_Mprime_iso_poly (A rx ry : Rat) :
    A * ((rx - ry) * (rx - ry)) + 2 * 0 * ((rx - ry) * (rx + ry)) +
      A * ((rx + ry) * (rx + ry)) =
    2 * (A * (rx * rx) + 2 * 0 * (rx * ry) + A * (ry * ry)) := by
  have hz : (2 : Rat) * 0 = 0 := by decide
  rw [hz, Q.zero_mul, Q.zero_mul, Q.add_zero, Q.add_zero]
  have hs : (rx - ry) * (rx - ry) + (rx + ry) * (rx + ry) = 2 * (rx * rx + ry * ry) := by
    rat_ring
  calc A * ((rx - ry) * (rx - ry)) + A * ((rx + ry) * (rx + ry))
    _ = A * ((rx - ry) * (rx - ry) + (rx + ry) * (rx + ry)) := by
          generalize (rx - ry) * (rx - ry) = u
          generalize (rx + ry) * (rx + ry) = w
          rat_ring
    _ = A * (2 * (rx * rx + ry * ry)) := by rw [hs]
    _ = 2 * (A * (rx * rx) + A * (ry * ry)) := by
          generalize rx * rx = u2
          generalize ry * ry = w2
          rat_ring

theorem single_Mprime_classification (A B C : Rat) :
    CovariantTwo (qForm A B C) Mprime ↔ Isotropic A B C := by
  constructor
  · intro h
    have h10 := h (1, 0)
    have h11 := h (1, 1)
    change qForm A B C (1, 1) = 2 * qForm A B C (1, 0) at h10
    change qForm A B C (0, 2) = 2 * qForm A B C (1, 1) at h11
    rw [qForm_one_one] at h11
    rw [qForm_one_one, qForm_one_zero] at h10
    have h02 : qForm A B C (0, 2) = 4 * C := by
      dsimp [qForm]
      change A * 0 + 2 * B * 0 + C * 4 = 4 * C
      rat_ring
    rw [h02, h10] at h11
    have hAC : A = C := by
      apply rat_mul_left_cancel four_pos_rat
      apply Q.eq_of_sub_eq_zero
      have c4 : (4 : Rat) = 2 * 2 := rfl
      have hlin : 4 * A - 4 * C = 2 * (2 * A) - 4 * C := by rw [c4]; rat_ring
      rw [hlin, ← h11, Q.sub_self]
    have hB0 : B = 0 := by
      rw [← hAC] at h10
      apply rat_mul_left_cancel two_pos_rat
      apply Q.eq_of_sub_eq_zero
      have hlin : 2 * B - 2 * 0 = (A + 2 * B + A) - 2 * A := by rat_ring
      rw [hlin, h10, Q.sub_self]
    exact ⟨hAC, hB0⟩
  · rintro ⟨rfl, rfl⟩ z
    rcases z with ⟨x, y⟩
    dsimp [qForm, Mprime]
    simp only [ofInt_mul, ConstructiveRationalHost.ofInt_add, ofInt_sub]
    exact qForm_Mprime_iso_poly A (Q.ofInt x) (Q.ofInt y)

theorem quarter_turn_on_qForm (A B C : Rat) :
    (∀ z : G, qForm A B C (J_op z) = qForm A B C z) ↔ Isotropic A B C := by
  constructor
  · intro h
    have h10 := h (1, 0)
    change qForm A B C (0, 1) = qForm A B C (1, 0) at h10
    rw [qForm_zero_one, qForm_one_zero] at h10
    have h11 := h (1, 1)
    change qForm A B C (-1, 1) = qForm A B C (1, 1) at h11
    rw [qForm_neg_one_one, qForm_one_one] at h11
    have hB0 : B = 0 := by
      apply rat_mul_left_cancel four_pos_rat
      apply Q.eq_of_sub_eq_zero
      have hlin : 4 * B - 4 * 0 = (A + 2 * B + C) - (A - 2 * B + C) := by
        have c4 : (4 : Rat) = 2 * 2 := rfl
        rw [c4]; rat_ring
      rw [hlin, h11, Q.sub_self]
    exact ⟨h10.symm, hB0⟩
  · rintro ⟨rfl, rfl⟩ ⟨x, y⟩
    dsimp [qForm, J_op]
    simp only [ofInt_mul, ConstructiveRationalHost.ofInt_neg]
    rat_ring

theorem mprime_iff_both_iff_quarter_turn (A B C : Rat) :
    (CovariantTwo (qForm A B C) Mprime ↔
      (CovariantTwo (qForm A B C) M ∧ CovariantTwo (qForm A B C) Mprime)) ∧
    (CovariantTwo (qForm A B C) Mprime ↔
      (∀ z : G, qForm A B C (J_op z) = qForm A B C z)) := by
  refine ⟨⟨?_, fun h => h.2⟩, ?_⟩
  · intro hm'
    rcases (single_Mprime_classification A B C).mp hm' with ⟨rfl, rfl⟩
    refine ⟨(single_M_classification A 0 A).mpr (by rat_ring), hm'⟩
  · rw [single_Mprime_classification, quarter_turn_on_qForm]

/-- Rational `√2` obstruction: `t^2 = 2 b^2` over `Rat` forces `t = 0 ∧ b = 0`. -/
theorem rat_sq_ne_two_sq {t b : Rat} (h : t * t = 2 * (b * b)) : t = 0 ∧ b = 0 := by
  have ht0 : t = 0 := by
    induction t using Quotient.ind with
    | _ rt =>
      induction b using Quotient.ind with
      | _ rb =>
        have heq := Quotient.exact h
        change (rt.num * rt.num) * (1 * (rb.den * rb.den)) =
          (2 * (rb.num * rb.num)) * (rt.den * rt.den) at heq
        have hsq : 2 * ((rb.num * rt.den) * (rb.num * rt.den)) =
            (rt.num * rb.den) * (rt.num * rb.den) := by
          have hl : (rt.num * rt.num) * (1 * (rb.den * rb.den)) =
              (rt.num * rb.den) * (rt.num * rb.den) := by int_ring
          have hr : (2 * (rb.num * rb.num)) * (rt.den * rt.den) =
              2 * ((rb.num * rt.den) * (rb.num * rt.den)) := by int_ring
          rw [hl, hr] at heq
          exact heq.symm
        if hnum : rt.num = 0 then
          exact (Q.mk_eq_zero_iff rt).mpr hnum
        else
          exfalso
          have hden_ne : rb.den ≠ 0 := by have := rb.den_pos; omega
          have hprod_ne : rt.num * rb.den ≠ 0 := fun hz =>
            (int_mul_eq_zero hz).elim hnum hden_ne
          exact WitnessedDifference.GaussianIntQuantumReadout.int_two_mul_sq_ne_sq
            (rb.num * rt.den) (rt.num * rb.den) hprod_ne hsq
  refine ⟨ht0, ?_⟩
  rw [ht0] at h
  have hb2 : 2 * (b * b) = 0 := h.symm
  rcases Q.mul_eq_zero.mp hb2 with h20 | hbb
  · exfalso; exact two_ne_zero_rat h20
  · rcases Q.mul_eq_zero.mp hbb with hb0 | hb0 <;> exact hb0

/-- Every nonzero rational member of `Q = t I + b M` (`t ≥ 0`, `2 b^2 ≤ t^2`) is strictly PD. -/
theorem rational_boundary_pos_def {t b : Rat}
    (ht : 0 ≤ t) (hbnd : 2 * (b * b) ≤ t * t) (hnz : ¬ (t = 0 ∧ b = 0)) :
    let A := t + b
    let B := b
    let C := t - b
    C = A - 2 * B ∧ 0 < A ∧ 0 < C ∧ 0 < A * C - B * B := by
  dsimp only
  have hneq : 2 * (b * b) ≠ t * t := fun heq => hnz (rat_sq_ne_two_sq heq.symm)
  have hdiff_nonneg : 0 ≤ t * t - 2 * (b * b) := (Q.le_iff_sub_nonneg _ _).mp hbnd
  have hdiff_ne : t * t - 2 * (b * b) ≠ 0 := fun hz => hneq (Q.eq_of_sub_eq_zero hz).symm
  have hdet_pos : 0 < t * t - 2 * (b * b) := Q.pos_of_nonneg_of_ne_zero hdiff_nonneg hdiff_ne
  have ht_ne : t ≠ 0 := by
    intro ht0
    rw [ht0] at hbnd
    have hb2_le : 2 * (b * b) ≤ 0 := by
      have hz : (0 : Rat) * 0 = 0 := Q.zero_mul 0
      rw [hz] at hbnd; exact hbnd
    have hb2_ge : 0 ≤ 2 * (b * b) := Q.mul_nonneg (by decide) (sq_nonneg_rat b)
    have hb2_0 := ConstructiveRationalHost.le_antisymm hb2_le hb2_ge
    rcases Q.mul_eq_zero.mp hb2_0 with h20 | hbb
    · exact two_ne_zero_rat h20
    · rcases Q.mul_eq_zero.mp hbb with hb0 | hb0 <;> exact hnz ⟨ht0, hb0⟩
  have ht_pos : 0 < t := Q.pos_of_nonneg_of_ne_zero ht ht_ne
  have htb_sq : 0 < t * t - b * b := by
    have hle : t * t - 2 * (b * b) ≤ t * t - b * b := by
      rw [Q.le_iff_sub_nonneg]
      have hlin : (t * t - b * b) - (t * t - 2 * (b * b)) = b * b := by rat_ring
      rw [hlin]
      exact sq_nonneg_rat b
    exact Q.pos_of_nonneg_of_ne_zero
      (ConstructiveRationalHost.le_trans ((ConstructiveRationalHost.lawfulLT.lt_iff _ _).mp hdet_pos).1 hle)
      (fun hz => by
        rw [hz] at hle
        exact (Q.ne_of_gt hdet_pos) (ConstructiveRationalHost.le_antisymm hle hdiff_nonneg))
  have hprod_pos : 0 < (t + b) * (t - b) := by
    have hf : (t + b) * (t - b) = t * t - b * b := by rat_ring
    rw [hf]; exact htb_sq
  have hsum_pos : 0 < (t + b) + (t - b) := by
    have hf : (t + b) + (t - b) = 2 * t := by rat_ring
    rw [hf]; exact Q.mul_pos two_pos_rat ht_pos
  have hA_pos : 0 < t + b := by
    rcases ConstructiveRationalHost.le_total (t + b) 0 with hle | hge
    · exfalso
      have htm_pos : 0 < t - b := by
        have hsub : 0 < (t + b) + (t - b) - (t + b) := by
          have h1 : 0 ≤ -(t + b) := by
            rw [Q.le_iff_sub_nonneg] at hle
            have h0 : 0 - (t + b) = -(t + b) := by rat_ring
            rw [h0] at hle; exact hle
          have hs : (t + b) + (t - b) - (t + b) = t - b := by rat_ring
          rw [hs]
          have heq : t - b = ((t + b) + (t - b)) + (-(t + b)) := by rat_ring
          rw [heq]
          have hnn := Q.add_nonneg ((ConstructiveRationalHost.lawfulLT.lt_iff _ _).mp hsum_pos).1 h1
          exact Q.pos_of_nonneg_of_ne_zero hnn (fun hz => by
            have := nonneg_sum_eq_zero ((ConstructiveRationalHost.lawfulLT.lt_iff _ _).mp hsum_pos).1 h1 hz
            exact (Q.ne_of_gt hsum_pos) this.1)
        have hs : (t + b) + (t - b) - (t + b) = t - b := by rat_ring
        rw [hs] at hsub; exact hsub
      have hnp : (t + b) * (t - b) ≤ 0 := by
        have h1 : 0 ≤ -(t + b) := by
          rw [Q.le_iff_sub_nonneg] at hle
          have h0 : 0 - (t + b) = -(t + b) := by rat_ring
          rw [h0] at hle; exact hle
        have hm := Q.mul_nonneg h1 ((ConstructiveRationalHost.lawfulLT.lt_iff _ _).mp htm_pos).1
        rw [Q.le_iff_sub_nonneg]
        have h0 : 0 - (t + b) * (t - b) = (-(t + b)) * (t - b) := by rat_ring
        rw [h0]; exact hm
      exact (Q.ne_of_gt hprod_pos)
        (ConstructiveRationalHost.le_antisymm hnp ((ConstructiveRationalHost.lawfulLT.lt_iff _ _).mp hprod_pos).1)
    · exact Q.pos_of_nonneg_of_ne_zero hge (fun hz => by
        rw [hz, Q.zero_mul] at hprod_pos
        exact (Q.ne_of_gt hprod_pos) rfl)
  have hC_pos : 0 < t - b := by
    rcases ConstructiveRationalHost.le_total (t - b) 0 with hle | hge
    · exfalso
      have h1 : 0 ≤ -(t - b) := by
        rw [Q.le_iff_sub_nonneg] at hle
        have h0 : 0 - (t - b) = -(t - b) := by rat_ring
        rw [h0] at hle; exact hle
      have hm := Q.mul_nonneg ((ConstructiveRationalHost.lawfulLT.lt_iff _ _).mp hA_pos).1 h1
      have hnp : (t + b) * (t - b) ≤ 0 := by
        rw [Q.le_iff_sub_nonneg]
        have h0 : 0 - (t + b) * (t - b) = (t + b) * (-(t - b)) := by rat_ring
        rw [h0]; exact hm
      exact (Q.ne_of_gt hprod_pos)
        (ConstructiveRationalHost.le_antisymm hnp ((ConstructiveRationalHost.lawfulLT.lt_iff _ _).mp hprod_pos).1)
    · exact Q.pos_of_nonneg_of_ne_zero hge (fun hz => by
        rw [hz, Q.mul_zero] at hprod_pos
        exact (Q.ne_of_gt hprod_pos) rfl)
  refine ⟨by rat_ring, hA_pos, hC_pos, ?_⟩
  have hdet_id : (t + b) * (t - b) - b * b = t * t - 2 * (b * b) := by rat_ring
  rw [hdet_id]
  exact hdet_pos

def qStar : G → Rat := qForm 3 1 1

theorem qStar_nonsquare_certificate :
    CovariantTwo qStar M ∧
    ¬ Isotropic 3 1 1 ∧
    qStar (1, 0) = 3 ∧ qStar (0, 1) = 1 ∧
    qStar (1, 1) = 6 ∧ qStar (Mprime (1, 1)) - 2 * qStar (1, 1) = -8 := by
  refine ⟨(single_M_classification 3 1 1).mpr (by decide), ?_, by decide, by decide, by decide, by decide⟩
  rintro ⟨h31, _⟩
  have hne : (3 : Rat) ≠ 1 := by decide
  exact hne h31

/-! ## 2. Operator Identities and Integral Partial-Inverse Quarter-Turn Walk -/

theorem operator_identities (z : G) :
    Mprime z = K_op (M z) ∧
    Mprime z = M (D_op z) ∧
    M (M z) = (2 * z.1, 2 * z.2) ∧
    Mprime (Mprime z) = (2 * (J_op z).1, 2 * (J_op z).2) ∧
    M (Mprime z) = (2 * (D_op z).1, 2 * (D_op z).2) ∧
    Mprime (M z) = (2 * (K_op z).1, 2 * (K_op z).2) := by
  rcases z with ⟨m0, n0⟩
  dsimp [M, Mprime, K_op, D_op, J_op]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext <;> dsimp <;> omega
  · ext <;> dsimp <;> omega
  · ext <;> dsimp <;> omega
  · ext <;> dsimp <;> omega
  · ext <;> dsimp <;> omega
  · ext <;> dsimp <;> omega

theorem integral_quarter_turn_walk (z : G) :
    I_in (Mprime (Mprime z)) = M (J_op z) ∧
    M (I_in (Mprime (Mprime z))) = Mprime (Mprime z) ∧
    I_in (I_in (Mprime (Mprime z))) = J_op z ∧
    M (J_op z) = I_in (Mprime (Mprime z)) := by
  rcases z with ⟨m0, n0⟩
  dsimp [I_in, Mprime, M, J_op]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext <;> dsimp <;> omega
  · ext <;> dsimp <;> omega
  · ext <;> dsimp <;> omega
  · ext <;> dsimp <;> omega

/-! ## 3. Inner Separability (`IntrinsicSplit`) Without Prior Quadraticity -/

theorem split_at_zero {q : G → Rat} (hSplit : IntrinsicSplit q) : q (0, 0) = 0 := by
  have h := hSplit 0 0
  apply Q.eq_of_sub_eq_zero
  have hlin : q (0, 0) - 0 = (q (0, 0) + q (0, 0)) - q (0, 0) := by rat_ring
  rw [hlin, ← h, Q.sub_self]

theorem one_dim_par_quadratic {r : Int → Rat}
    (hr0 : r 0 = 0)
    (hpar : ∀ m n : Int, r (m + n) + r (m - n) = 2 * r m + 2 * r n) :
    ∀ m : Int, r m = r 1 * Q.ofInt (m * m) := by
  have heven : ∀ n : Int, r (-n) = r n := by
    intro n
    have h := hpar 0 n
    simp only [Int.zero_add, Int.zero_sub, hr0] at h
    apply Q.eq_of_sub_eq_zero
    have hlin : r (-n) - r n = (r n + r (-n)) - (2 * 0 + 2 * r n) := by rat_ring
    rw [hlin, h, Q.sub_self]
  have hnat_pair : ∀ k : Nat,
      r (Int.ofNat k) = r 1 * Q.ofInt (Int.ofNat k * Int.ofNat k) ∧
      r (Int.ofNat (k + 1)) = r 1 * Q.ofInt (Int.ofNat (k + 1) * Int.ofNat (k + 1)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · change r 0 = r 1 * 0; rw [hr0, Q.mul_zero]
      · change r 1 = r 1 * 1; rw [Q.mul_one]
    | succ k ih =>
      rcases ih with ⟨ih0, ih1⟩
      refine ⟨ih1, ?_⟩
      have hstep := hpar (Int.ofNat (k + 1)) 1
      have hp : Int.ofNat (k + 1) + 1 = Int.ofNat (k + 2) := rfl
      have hm : Int.ofNat (k + 1) - 1 = Int.ofNat k := by
        have hk1 : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
        rw [hk1]; omega
      rw [hp, hm, ih0, ih1] at hstep
      have hsq : Q.ofInt (Int.ofNat (k + 2) * Int.ofNat (k + 2)) =
          2 * Q.ofInt (Int.ofNat (k + 1) * Int.ofNat (k + 1)) + 2 -
          Q.ofInt (Int.ofNat k * Int.ofNat k) := by
        have hi : Int.ofNat (k + 2) * Int.ofNat (k + 2) =
            2 * (Int.ofNat (k + 1) * Int.ofNat (k + 1)) + 2 - (Int.ofNat k * Int.ofNat k) := by
          have e1 : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
          have e2 : Int.ofNat (k + 2) = Int.ofNat k + 2 := rfl
          rw [e1, e2]
          have p1 : (Int.ofNat k + 2) * (Int.ofNat k + 2) =
              Int.ofNat k * Int.ofNat k + 4 * Int.ofNat k + 4 := by int_ring
          have p2 : (Int.ofNat k + 1) * (Int.ofNat k + 1) =
              Int.ofNat k * Int.ofNat k + 2 * Int.ofNat k + 1 := by int_ring
          omega
        rw [hi, ofInt_sub, ConstructiveRationalHost.ofInt_add, ofInt_mul]
        rfl
      rw [hsq]
      apply Q.eq_of_sub_eq_zero
      have hlin :
          r (Int.ofNat (k + 2)) -
          r 1 * (2 * Q.ofInt (Int.ofNat (k + 1) * Int.ofNat (k + 1)) + 2 -
                 Q.ofInt (Int.ofNat k * Int.ofNat k)) =
          (r (Int.ofNat (k + 2)) + r 1 * Q.ofInt (Int.ofNat k * Int.ofNat k)) -
          (2 * (r 1 * Q.ofInt (Int.ofNat (k + 1) * Int.ofNat (k + 1))) + 2 * r 1) := by rat_ring
      rw [hlin, hstep, Q.sub_self]
  intro m
  cases m with
  | ofNat k => exact (hnat_pair k).1
  | negSucc k =>
    have hn : Int.negSucc k = -Int.ofNat (k + 1) := rfl
    rw [hn, heven, (hnat_pair k).2]
    have hsq : (-Int.ofNat (k + 1)) * (-Int.ofNat (k + 1)) =
        Int.ofNat (k + 1) * Int.ofNat (k + 1) := by int_ring
    rw [hsq]

theorem intrinsic_split_eigen_classification (q : G → Rat)
    (hNonneg : ∀ z, 0 ≤ q z) (hSplit : IntrinsicSplit q) (c : Rat) (hc : 0 < c) :
    (∀ z, q (M z) = c * q z) ↔
    (∀ z, q z = 0) ∨
      (c = 2 ∧ ∃ w : Rat, 0 < w ∧ ∀ m n : Int, q (m, n) = w * Q.ofInt (m * m + n * n)) := by
  constructor
  · intro hM
    let r : Int → Rat := fun m => q (m, 0)
    let s : Int → Rat := fun n => q (0, n)
    have hq0 : q (0, 0) = 0 := split_at_zero hSplit
    have hr0 : r 0 = 0 := hq0
    have hs0 : s 0 = 0 := hq0
    have hmix_rs : ∀ m n : Int, r (m + n) + s (m - n) = c * (r m + s n) := by
      intro m n
      have h := hM (m, n)
      dsimp [M] at h
      rw [hSplit (m + n) (m - n), hSplit m n] at h
      exact h
    if hc2 : c = 2 then
      subst hc2
      have hsr : ∀ m : Int, s m = r m := by
        intro m
        have h := hmix_rs m 0
        simp only [Int.add_zero, Int.sub_zero, hs0] at h
        apply Q.eq_of_sub_eq_zero
        have hlin : s m - r m = (r m + s m) - 2 * (r m + 0) := by rat_ring
        rw [hlin, h, Q.sub_self]
      have hpar_r : ∀ m n : Int, r (m + n) + r (m - n) = 2 * r m + 2 * r n := by
        intro m n
        have h := hmix_rs m n
        rw [hsr (m - n), hsr n] at h
        rw [h]; rat_ring
      have hr_quad := one_dim_par_quadratic hr0 hpar_r
      let w := r 1
      have hw_nonneg : 0 ≤ w := hNonneg (1, 0)
      have hq_form : ∀ m n : Int, q (m, n) = w * Q.ofInt (m * m + n * n) := by
        intro m n
        rw [hSplit m n]
        change r m + s n = _
        rw [hsr n, hr_quad m, hr_quad n, ConstructiveRationalHost.ofInt_add]
        dsimp [w]
        rat_ring
      if hw0 : w = 0 then
        apply Or.inl
        rintro ⟨m, n⟩
        rw [hq_form m n, hw0, Q.zero_mul]
      else
        exact Or.inr ⟨rfl, w, Q.pos_of_nonneg_of_ne_zero hw_nonneg hw0, hq_form⟩
    else
      apply Or.inl
      have hrs0 : ∀ t : Int, r t = 0 ∧ s t = 0 := by
        intro t
        have e1 := hmix_rs t 0
        have e2 := hmix_rs (-t) 0
        have e3 := hmix_rs 0 t
        have e4 := hmix_rs 0 (-t)
        simp only [Int.add_zero, Int.sub_zero, Int.zero_add, Int.zero_sub, Int.neg_neg, hr0, hs0] at e1 e2 e3 e4
        let R_e := r t + r (-t)
        let S_e := s t + s (-t)
        let T := R_e + S_e
        have he12 : T = c * R_e := by
          apply Q.eq_of_sub_eq_zero
          have hlin : T - c * R_e = ((r t + s t) - c * (r t + 0)) + ((r (-t) + s (-t)) - c * (r (-t) + 0)) := by
            dsimp [T, R_e, S_e]; rat_ring
          rw [hlin, e1, e2]; rat_ring
        have he34 : T = c * S_e := by
          apply Q.eq_of_sub_eq_zero
          have hlin : T - c * S_e = ((r t + s (-t)) - c * (0 + s t)) + ((r (-t) + s t) - c * (0 + s (-t))) := by
            dsimp [T, R_e, S_e]; rat_ring
          rw [hlin, e3, e4]; rat_ring
        have hT_eq : 2 * T = c * T := by
          calc 2 * T
            _ = T + T := Q.two_mul T
            _ = c * R_e + c * S_e := congr (congrArg HAdd.hAdd he12) he34
            _ = c * (R_e + S_e) := by rat_ring
            _ = c * T := rfl
        have hc2_ne : c - 2 ≠ 0 := fun h => hc2 (Q.eq_of_sub_eq_zero h)
        have hprod : (c - 2) * T = 0 := by
          apply Q.eq_of_sub_eq_zero
          have hlin : (c - 2) * T - 0 = c * T - 2 * T := by rat_ring
          rw [hlin, ← hT_eq, Q.sub_self]
        have hT0 : T = 0 := by
          rcases Q.mul_eq_zero.mp hprod with hbad | hokT
          · exfalso; exact hc2_ne hbad
          · exact hokT
        have hrt_nn : 0 ≤ r t + r (-t) := Q.add_nonneg (hNonneg (t, 0)) (hNonneg (-t, 0))
        have hst_nn : 0 ≤ s t + s (-t) := Q.add_nonneg (hNonneg (0, t)) (hNonneg (0, -t))
        rcases nonneg_sum_eq_zero hrt_nn hst_nn hT0 with ⟨hr_sum, hs_sum⟩
        exact ⟨(nonneg_sum_eq_zero (hNonneg (t, 0)) (hNonneg (-t, 0)) hr_sum).1,
               (nonneg_sum_eq_zero (hNonneg (0, t)) (hNonneg (0, -t)) hs_sum).1⟩
      rintro ⟨m, n⟩
      rw [hSplit m n]
      change r m + s n = 0
      rw [(hrs0 m).1, (hrs0 n).2, Q.add_zero]
  · rintro (hz | ⟨rfl, w, _, hform⟩)
    · intro z; rw [hz (M z), hz z, Q.mul_zero]
    · rintro ⟨m, n⟩
      dsimp [M]
      rw [hform (m + n) (m - n), hform m n]
      have hp : (m + n) * (m + n) + (m - n) * (m - n) = 2 * (m * m + n * n) :=
        int_parseval_pair m n
      rw [hp, ofInt_mul]
      change w * (2 * Q.ofInt (m * m + n * n)) = 2 * (w * Q.ofInt (m * m + n * n))
      rat_ring

/-! ## 4. Finite Certificate, Label Equality, Four-Slot Exchange, and One-Probe Lower Bound -/

theorem finite_bookkeeping_certificate (A B C : Rat) :
    (qForm A B C (1, 1) = 2 * qForm A B C (1, 0) ∧
     qForm A B C (1, 1) = qForm A B C (1, 0) + qForm A B C (0, 1)) ↔
    Isotropic A B C := by
  rw [qForm_one_one, qForm_one_zero, qForm_zero_one]
  constructor
  · rintro ⟨h1, h2⟩
    have hAC : A = C := by
      apply Q.eq_of_sub_eq_zero
      have hlin : A - C = 2 * A - (A + C) := by rat_ring
      rw [hlin, ← h1, ← h2, Q.sub_self]
    have hB0 : B = 0 := by
      apply rat_mul_left_cancel two_pos_rat
      apply Q.eq_of_sub_eq_zero
      have hlin : 2 * B - 2 * 0 = (A + 2 * B + C) - (A + C) := by rat_ring
      rw [hlin, h2, Q.sub_self]
    exact ⟨hAC, hB0⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨by rat_ring, by rat_ring⟩

theorem qForm_label_poly (C B rx ry : Rat) :
    C * ((rx + ry) * (rx + ry)) + 2 * B * ((rx + ry) * (rx - ry)) +
      C * ((rx - ry) * (rx - ry)) =
    C * ((rx - ry) * (rx - ry)) + 2 * B * ((rx - ry) * (rx + ry)) +
      C * ((rx + ry) * (rx + ry)) := by
  have hc : (rx - ry) * (rx + ry) = (rx + ry) * (rx - ry) := Q.mul_comm _ _
  rw [hc]
  generalize (rx + ry) * (rx + ry) = u
  generalize (rx + ry) * (rx - ry) = v
  generalize (rx - ry) * (rx - ry) = w
  rat_ring

theorem output_label_classification (A B C : Rat) :
    (∀ z : G, qForm A B C (M z) = qForm A B C (Mprime z)) ↔ A = C := by
  constructor
  · intro h
    have h11 := h (1, 1)
    change A * 4 + 2 * B * 0 + C * 0 = A * 0 + 2 * B * 0 + C * 4 at h11
    apply rat_mul_left_cancel four_pos_rat
    apply Q.eq_of_sub_eq_zero
    have hlin : 4 * A - 4 * C =
        (A * 4 + 2 * B * 0 + C * 0) - (A * 0 + 2 * B * 0 + C * 4) := by rat_ring
    rw [hlin, h11, Q.sub_self]
  · intro hAC ⟨x, y⟩
    rw [hAC]
    dsimp [qForm, M, Mprime]
    simp only [ofInt_mul, ConstructiveRationalHost.ofInt_add, ofInt_sub]
    exact qForm_label_poly C B (Q.ofInt x) (Q.ofInt y)

theorem middle_exchange_iff_common_scalar {q : G → Rat} (hq0 : q (0, 0) = 0) :
    MiddleExchange q ↔ ∀ m n : Int, q (m, n) = q (m, 0) + q (n, 0) := by
  constructor
  · intro hex m n
    have h := hex m n 0 0
    rw [hq0, Q.add_zero] at h
    exact h
  · intro hform a b c d
    rw [hform a b, hform c d, hform a c, hform b d]
    rat_ring

theorem four_slot_exchange_classification (A B C : Rat) :
    MiddleExchange (qForm A B C) ↔ Isotropic A B C := by
  constructor
  · intro hex
    have h1 := hex 0 1 0 0
    have h00 : qForm A B C (0, 0) = 0 := by
      dsimp [qForm]; change A * 0 + 2 * B * 0 + C * 0 = 0; rat_ring
    rw [h00, qForm_zero_one, qForm_one_zero] at h1
    have hAC : A = C := by
      apply Q.eq_of_sub_eq_zero
      have hlin : A - C = (0 + A) - (C + 0) := by rat_ring
      rw [hlin, ← h1, Q.sub_self]
    have h2 := hex 1 1 0 0
    rw [h00, qForm_one_one, qForm_one_zero, ← hAC] at h2
    have hB0 : B = 0 := by
      apply rat_mul_left_cancel two_pos_rat
      apply Q.eq_of_sub_eq_zero
      have hlin : 2 * B - 2 * 0 = ((A + 2 * B + A) + 0) - (A + A) := by rat_ring
      rw [hlin, h2, Q.sub_self]
    exact ⟨hAC, hB0⟩
  · rintro ⟨rfl, rfl⟩ a b c d
    dsimp [qForm]
    rat_ring

def absQ (x : Rat) : Rat := if 0 ≤ x then x else -x

theorem absQ_nonneg (x : Rat) : 0 ≤ absQ x := by
  dsimp [absQ]
  if h : 0 ≤ x then
    rw [if_pos h]; exact h
  else
    rw [if_neg h]
    rcases ConstructiveRationalHost.le_total 0 x with h1 | h2
    · exfalso; exact h h1
    · rw [Q.le_iff_sub_nonneg] at h2
      have h0 : 0 - x = -x := by rat_ring
      rw [h0] at h2; exact h2

theorem absQ_sq (x : Rat) : absQ x * absQ x = x * x := by
  dsimp [absQ]
  if h : 0 ≤ x then
    rw [if_pos h]
  else
    rw [if_neg h]; rat_ring

theorem le_absQ (x : Rat) : x ≤ absQ x ∧ -x ≤ absQ x := by
  dsimp [absQ]
  if h : 0 ≤ x then
    rw [if_pos h]
    refine ⟨ConstructiveRationalHost.le_refl x, ?_⟩
    rw [Q.le_iff_sub_nonneg]
    have hs : x - -x = x + x := by rat_ring
    rw [hs]; exact Q.add_nonneg h h
  else
    rw [if_neg h]
    rcases ConstructiveRationalHost.le_total 0 x with h1 | h2
    · exfalso; exact h h1
    · have hnx : 0 ≤ -x := by
        rw [Q.le_iff_sub_nonneg] at h2
        have h0 : 0 - x = -x := by rat_ring
        rw [h0] at h2; exact h2
      refine ⟨?_, ConstructiveRationalHost.le_refl _⟩
      rw [Q.le_iff_sub_nonneg]
      have hs : -x - x = (-x) + (-x) := by rat_ring
      rw [hs]; exact Q.add_nonneg hnx hnx

theorem pos_of_pos_mul_pos {D x : Rat} (hD : 0 < D) (hDx : 0 < D * x) : 0 < x := by
  rcases ConstructiveRationalHost.le_total x 0 with hle | hge
  · exfalso
    have h1 : 0 ≤ -x := by
      have h0 := (Q.le_iff_sub_nonneg x 0).mp hle
      have hs : 0 - x = -x := by rat_ring
      rw [hs] at h0
      exact h0
    have hm := Q.mul_nonneg ((ConstructiveRationalHost.lawfulLT.lt_iff _ _).mp hD).1 h1
    have hle0 : D * x ≤ 0 := by
      apply (Q.le_iff_sub_nonneg (D * x) 0).mpr
      have hs : 0 - D * x = D * (-x) := by rat_ring
      rw [hs]
      exact hm
    exact (Q.ne_of_gt hDx)
      (ConstructiveRationalHost.le_antisymm hle0 ((ConstructiveRationalHost.lawfulLT.lt_iff _ _).mp hDx).1)
  · exact Q.pos_of_nonneg_of_ne_zero hge (fun hz => by
      rw [hz, Q.mul_zero] at hDx
      exact (Q.ne_of_gt hDx) rfl)

theorem probe_add_id (a b x : Rat) :
    2 + (b + (b + x) + 4 * a) = 2 * (1 + (b + 2 * a)) + x := by
  have c2 : (2 : Rat) = 1 + 1 := rfl
  have c4 : (4 : Rat) = (1 + 1) * (1 + 1) := rfl
  rw [c4, c2]
  rat_ring

theorem probe_sub_id (a b x : Rat) :
    2 + (b + (b - x) + 4 * a) = 2 * (1 + (b + 2 * a)) - x := by
  have c2 : (2 : Rat) = 1 + 1 := rfl
  have c4 : (4 : Rat) = (1 + 1) * (1 + 1) := rfl
  rw [c4, c2]
  rat_ring

theorem probe_diff_id (a b : Rat) :
    let S := b + 2 * a
    let D := 2 * (1 + S)
    D * D - (b * b + 4 * (a * a)) = 4 + (8 * S + 3 * (S * S) + 4 * b * a) := by
  dsimp only
  have hD2 : ∀ s : Rat, (2 * (1 + s)) * (2 * (1 + s)) = 4 + 8 * s + 4 * (s * s) := by
    intro s
    have c2 : (2 : Rat) = 1 + 1 := rfl
    have c4 : (4 : Rat) = (1 + 1) * (1 + 1) := rfl
    have c8 : (8 : Rat) = (1 + 1) * ((1 + 1) * (1 + 1)) := rfl
    rw [c8, c4, c2]
    rat_ring
  have hS2 : b * b + 4 * (a * a) = (b + 2 * a) * (b + 2 * a) - 4 * b * a := by
    have c4 : (4 : Rat) = 2 * 2 := rfl
    rw [c4]
    rat_ring
  rw [hD2 (b + 2 * a), hS2]
  generalize (b + 2 * a) * (b + 2 * a) = s2
  generalize 8 * (b + 2 * a) = s8
  generalize 4 * b * a = p
  have c43 : (4 : Rat) = 3 + 1 := rfl
  calc (4 + s8 + 4 * s2) - (s2 - p)
    _ = 4 + (s8 + (4 * s2 - s2) + p) := by rat_ring
    _ = 4 + (s8 + 3 * s2 + p) := by
          have hs : 4 * s2 - s2 = 3 * s2 := by rw [c43]; rat_ring
          rw [hs]

theorem one_linear_probe_is_insufficient (lA lB lC : Rat)
    (hAcceptsNorm : lA + lC = 0) :
    ∃ A B C : Rat,
      0 < A ∧ 0 < C ∧ B * B < A * C ∧
      lA * A + lB * B + lC * C = 0 ∧
      ¬ Isotropic A B C := by
  have hlC : lC = -lA := by
    apply Q.eq_of_sub_eq_zero
    have hlin : lC - (-lA) = lA + lC := by rat_ring
    rw [hlin, hAcceptsNorm]
  if hzero : lA = 0 ∧ lB = 0 then
    rcases hzero with ⟨hlA0, hlB0⟩
    refine ⟨2, 0, 1, by decide, by decide, by decide, ?_, ?_⟩
    · rw [hlC, hlA0, hlB0]; rat_ring
    · rintro ⟨h21, _⟩
      have hne : (2 : Rat) ≠ 1 := by decide
      exact hne h21
  else
    let S := absQ lB + 2 * absQ lA
    have hS_nn : 0 ≤ S := Q.add_nonneg (absQ_nonneg lB) (Q.mul_nonneg (by decide) (absQ_nonneg lA))
    let D := 2 * (1 + S)
    have hD_pos : 0 < D := by
      have h1S : 0 < 1 + S := by
        have hnn : 0 ≤ 1 + S := Q.add_nonneg (by decide) hS_nn
        exact Q.pos_of_nonneg_of_ne_zero hnn (fun hz =>
          ConstructiveRationalHost.zero_ne_one (nonneg_sum_eq_zero (by decide) hS_nn hz).1.symm)
      exact Q.mul_pos two_pos_rat h1S
    have hD_ne : D ≠ 0 := Q.ne_of_gt hD_pos
    let tau := 1 / D
    have htau_pos : 0 < tau := by
      dsimp [tau]
      rw [Q.div_def, Q.one_mul]
      exact Q.inv_pos.mpr hD_pos
    have htau_ne : tau ≠ 0 := Q.ne_of_gt htau_pos
    have hDtau : D * tau = 1 := Q.mul_div_cancel hD_ne
    let A := 1 + lB * tau
    let C := 1 - lB * tau
    let B := -(2 * lA * tau)
    have hDA : D * A = D + lB := by
      dsimp [A]
      calc D * (1 + lB * tau)
        _ = D + lB * (D * tau) := by rat_ring
        _ = D + lB * 1 := by rw [hDtau]
        _ = D + lB := by rat_ring
    have hDC : D * C = D - lB := by
      dsimp [C]
      calc D * (1 - lB * tau)
        _ = D - lB * (D * tau) := by rat_ring
        _ = D - lB * 1 := by rw [hDtau]
        _ = D - lB := by rat_ring
    have hDB : D * B = -(2 * lA) := by
      dsimp [B]
      calc D * -(2 * lA * tau)
        _ = -(2 * lA * (D * tau)) := by rat_ring
        _ = -(2 * lA * 1) := by rw [hDtau]
        _ = -(2 * lA) := by rat_ring
    have hA_pos : 0 < A := by
      have hpos_DA : 0 < D + lB := by
        rw [← probe_add_id (absQ lA) (absQ lB) lB]
        have h1 : 0 ≤ absQ lB + lB := by
          have hl := (Q.le_iff_sub_nonneg (-lB) (absQ lB)).mp (le_absQ lB).2
          have hs : absQ lB - -lB = absQ lB + lB := by rat_ring
          rw [hs] at hl; exact hl
        have h2 : 0 ≤ 4 * absQ lA := Q.mul_nonneg (by decide) (absQ_nonneg lA)
        have hrest : 0 ≤ (absQ lB + (absQ lB + lB)) + 4 * absQ lA :=
          Q.add_nonneg (Q.add_nonneg (absQ_nonneg lB) h1) h2
        have htot := Q.add_nonneg (by decide : (0 : Rat) ≤ 2) hrest
        exact Q.pos_of_nonneg_of_ne_zero htot (fun hz =>
          two_ne_zero_rat (nonneg_sum_eq_zero (by decide) hrest hz).1)
      rw [← hDA] at hpos_DA
      exact pos_of_pos_mul_pos hD_pos hpos_DA
    have hC_pos : 0 < C := by
      have hpos_DC : 0 < D - lB := by
        rw [← probe_sub_id (absQ lA) (absQ lB) lB]
        have h1 : 0 ≤ absQ lB - lB := (Q.le_iff_sub_nonneg _ _).mp (le_absQ lB).1
        have h2 : 0 ≤ 4 * absQ lA := Q.mul_nonneg (by decide) (absQ_nonneg lA)
        have hrest : 0 ≤ (absQ lB + (absQ lB - lB)) + 4 * absQ lA :=
          Q.add_nonneg (Q.add_nonneg (absQ_nonneg lB) h1) h2
        have htot := Q.add_nonneg (by decide : (0 : Rat) ≤ 2) hrest
        exact Q.pos_of_nonneg_of_ne_zero htot (fun hz =>
          two_ne_zero_rat (nonneg_sum_eq_zero (by decide) hrest hz).1)
      rw [← hDC] at hpos_DC
      exact pos_of_pos_mul_pos hD_pos hpos_DC
    have hdet : B * B < A * C := by
      apply (ConstructiveRationalHost.lt_iff_sub_pos _ _).mpr
      have hD2_pos : 0 < D * D := Q.mul_pos hD_pos hD_pos
      have hscaled : (D * D) * (A * C - B * B) = D * D - (lB * lB + 4 * (lA * lA)) := by
        have hdist : (D * D) * (A * C - B * B) = (D * D) * (A * C) - (D * D) * (B * B) := by
          generalize D * D = d2
          generalize A * C = ac
          generalize B * B = bb
          rat_ring
        have hac : (D * D) * (A * C) = (D * A) * (D * C) := by rat_ring
        have hbb : (D * D) * (B * B) = (D * B) * (D * B) := by rat_ring
        rw [hdist, hac, hbb, hDA, hDC, hDB]
        have hdiff_sq : (D + lB) * (D - lB) = D * D - lB * lB := by rat_ring
        have hsqB : (-(2 * lA)) * (-(2 * lA)) = 4 * (lA * lA) := by
          have c4 : (4 : Rat) = 2 * 2 := rfl
          rw [c4]; rat_ring
        rw [hdiff_sq, hsqB]
        generalize D * D = d2
        generalize lB * lB = b2
        generalize 4 * (lA * lA) = a2
        rat_ring
      have hdiff_id : D * D - (lB * lB + 4 * (lA * lA)) =
          4 + (8 * S + 3 * (S * S) + 4 * absQ lB * absQ lA) := by
        rw [← absQ_sq lB, ← absQ_sq lA]
        exact probe_diff_id (absQ lA) (absQ lB)
      have hpos_rhs : 0 < (D * D) * (A * C - B * B) := by
        rw [hscaled, hdiff_id]
        have p1 : 0 ≤ 8 * S := Q.mul_nonneg (by decide) hS_nn
        have p2 : 0 ≤ 3 * (S * S) := Q.mul_nonneg (by decide) (sq_nonneg_rat S)
        have p3 : 0 ≤ 4 * absQ lB * absQ lA :=
          Q.mul_nonneg (Q.mul_nonneg (by decide) (absQ_nonneg lB)) (absQ_nonneg lA)
        have prest : 0 ≤ 8 * S + 3 * (S * S) + 4 * absQ lB * absQ lA :=
          Q.add_nonneg (Q.add_nonneg p1 p2) p3
        have ptot := Q.add_nonneg (by decide : (0 : Rat) ≤ 4) prest
        exact Q.pos_of_nonneg_of_ne_zero ptot (fun hz =>
          four_ne_zero_rat (nonneg_sum_eq_zero (by decide) prest hz).1)
      exact pos_of_pos_mul_pos hD2_pos hpos_rhs
    have hlin_zero : lA * A + lB * B + lC * C = 0 := by
      rw [hlC]
      dsimp [A, B, C]
      rat_ring
    have hnot_iso : ¬ Isotropic A B C := by
      rintro ⟨hAC, hB0⟩
      apply hzero
      have hlB0 : lB = 0 := by
        have hsub : A - C = 0 := by rw [hAC, Q.sub_self]
        have hid : A - C = 2 * lB * tau := by dsimp [A, C]; rat_ring
        rw [hid] at hsub
        rcases Q.mul_eq_zero.mp hsub with h2lB | ht0
        · rcases Q.mul_eq_zero.mp h2lB with h20 | hb0
          · exfalso; exact two_ne_zero_rat h20
          · exact hb0
        · exfalso; exact htau_ne ht0
      have hlA0 : lA = 0 := by
        dsimp [B] at hB0
        have hneg : 2 * lA * tau = 0 := by
          have := congrArg Neg.neg hB0
          rw [Q.neg_neg, Q.neg_zero] at this
          exact this
        rcases Q.mul_eq_zero.mp hneg with h2lA | ht0
        · rcases Q.mul_eq_zero.mp h2lA with h20 | ha0
          · exfalso; exact two_ne_zero_rat h20
          · exact ha0
        · exfalso; exact htau_ne ht0
      exact ⟨hlA0, hlB0⟩
    exact ⟨A, B, C, hA_pos, hC_pos, hdet, hlin_zero, hnot_iso⟩

/-! ## 5. Arbitrary-Depth Nonsquare Hierarchy and Mod-3 Nonquadratic Counterexample -/

inductive PairTree : Nat → Type
  | leaf : G → PairTree 0
  | branch {k : Nat} : PairTree k → PairTree k → PairTree (k + 1)

def evalQStarTree : {k : Nat} → PairTree k → Rat
  | 0, .leaf z => qStar z
  | _ + 1, .branch l r => evalQStarTree l + evalQStarTree r

def mixInnerLeaves : {k : Nat} → PairTree k → PairTree k
  | 0, .leaf z => .leaf (M z)
  | _ + 1, .branch l r => .branch (mixInnerLeaves l) (mixInnerLeaves r)

def add_tree : {k : Nat} → PairTree k → PairTree k → PairTree k
  | 0, .leaf z1, .leaf z2 => .leaf (ga z1 z2)
  | _ + 1, .branch l1 r1, .branch l2 r2 => .branch (add_tree l1 l2) (add_tree r1 r2)

def sub_tree : {k : Nat} → PairTree k → PairTree k → PairTree k
  | 0, .leaf z1, .leaf z2 => .leaf (gs z1 z2)
  | _ + 1, .branch l1 r1, .branch l2 r2 => .branch (sub_tree l1 l2) (sub_tree r1 r2)

/-- Nonsquare `qStar` survives outer additivity, inner mixing, and top-level binary mixing at all depths `k`. -/
theorem depth_k_nonsquare_survives (k : Nat) (x y : PairTree k) :
    evalQStarTree (PairTree.branch x y) = evalQStarTree x + evalQStarTree y ∧
    evalQStarTree (mixInnerLeaves x) = 2 * evalQStarTree x ∧
    evalQStarTree (add_tree x y) + evalQStarTree (sub_tree x y) =
      2 * evalQStarTree x + 2 * evalQStarTree y := by
  refine ⟨rfl, ?_, ?_⟩
  · induction k with
    | zero =>
      cases x with
      | leaf z => exact qStar_nonsquare_certificate.1 z
    | succ k ih =>
      cases x with
      | branch l r =>
        change evalQStarTree (mixInnerLeaves l) + evalQStarTree (mixInnerLeaves r) =
          2 * (evalQStarTree l + evalQStarTree r)
        rw [ih l l, ih r r]
        rat_ring
  · induction k with
    | zero =>
      cases x with
      | leaf z1 =>
        cases y with
        | leaf z2 =>
          change qStar (ga z1 z2) + qStar (gs z1 z2) = 2 * qStar z1 + 2 * qStar z2
          dsimp [qStar]
          rw [qForm_eq_binQ, qForm_eq_binQ, qForm_eq_binQ, qForm_eq_binQ]
          exact binQ_par 3 1 1 z1 z2
    | succ k ih =>
      cases x with
      | branch l1 r1 =>
        cases y with
        | branch l2 r2 =>
          change (evalQStarTree (add_tree l1 l2) + evalQStarTree (add_tree r1 r2)) +
                 (evalQStarTree (sub_tree l1 l2) + evalQStarTree (sub_tree r1 r2)) =
                 2 * (evalQStarTree l1 + evalQStarTree r1) +
                 2 * (evalQStarTree l2 + evalQStarTree r2)
          have hl := ih l1 l2
          have hr := ih r1 r2
          calc (evalQStarTree (add_tree l1 l2) + evalQStarTree (add_tree r1 r2)) +
               (evalQStarTree (sub_tree l1 l2) + evalQStarTree (sub_tree r1 r2))
            _ = (evalQStarTree (add_tree l1 l2) + evalQStarTree (sub_tree l1 l2)) +
                (evalQStarTree (add_tree r1 r2) + evalQStarTree (sub_tree r1 r2)) := by rat_ring
            _ = (2 * evalQStarTree l1 + 2 * evalQStarTree l2) +
                (2 * evalQStarTree r1 + 2 * evalQStarTree r2) := by rw [hl, hr]
            _ = 2 * (evalQStarTree l1 + evalQStarTree r1) +
                2 * (evalQStarTree l2 + evalQStarTree r2) := by rat_ring

def bothMod3Zero (z : G) : Bool :=
  decide (z.1 % 3 = 0 ∧ z.2 % 3 = 0)

def qMod3 (z : G) : Rat :=
  if bothMod3Zero z then Q.ofInt (z.1 * z.1 + z.2 * z.2)
  else 2 * Q.ofInt (z.1 * z.1 + z.2 * z.2)

theorem bothMod3Zero_M (z : G) : bothMod3Zero (M z) = bothMod3Zero z := by
  rcases z with ⟨x, y⟩
  dsimp [bothMod3Zero, M]
  if h : x % 3 = 0 ∧ y % 3 = 0 then
    have hm : (x + y) % 3 = 0 ∧ (x - y) % 3 = 0 := ⟨by omega, by omega⟩
    rw [decide_eq_true h, decide_eq_true hm]
  else
    have hnm : ¬ ((x + y) % 3 = 0 ∧ (x - y) % 3 = 0) := by
      rintro ⟨h1, h2⟩
      apply h
      exact ⟨by omega, by omega⟩
    rw [decide_eq_false h, decide_eq_false hnm]

theorem bothMod3Zero_Mprime (z : G) : bothMod3Zero (Mprime z) = bothMod3Zero z := by
  rcases z with ⟨x, y⟩
  dsimp [bothMod3Zero, Mprime]
  if h : x % 3 = 0 ∧ y % 3 = 0 then
    have hm : (x - y) % 3 = 0 ∧ (x + y) % 3 = 0 := ⟨by omega, by omega⟩
    rw [decide_eq_true h, decide_eq_true hm]
  else
    have hnm : ¬ ((x - y) % 3 = 0 ∧ (x + y) % 3 = 0) := by
      rintro ⟨h1, h2⟩
      apply h
      exact ⟨by omega, by omega⟩
    rw [decide_eq_false h, decide_eq_false hnm]

theorem bothMod3Zero_J (z : G) : bothMod3Zero (J_op z) = bothMod3Zero z := by
  rcases z with ⟨x, y⟩
  dsimp [bothMod3Zero, J_op]
  if h : x % 3 = 0 ∧ y % 3 = 0 then
    have hm : (-y) % 3 = 0 ∧ x % 3 = 0 := ⟨by omega, h.1⟩
    rw [decide_eq_true h, decide_eq_true hm]
  else
    have hnm : ¬ ((-y) % 3 = 0 ∧ x % 3 = 0) := by
      rintro ⟨h1, h2⟩
      apply h
      exact ⟨h2, by omega⟩
    rw [decide_eq_false h, decide_eq_false hnm]

/-- Mod-3 nonquadratic counterexample: satisfies `M`-law, `M'`-law, `J`-invariance, and the
3-value certificate up to scale, while violating `(Par)` at `(1, 0), (2, 0)`. -/
theorem mod3_nonquadratic_counterexample :
    (∀ z : G, 0 ≤ qMod3 z) ∧
    CovariantTwo qMod3 M ∧
    CovariantTwo qMod3 Mprime ∧
    (∀ z : G, qMod3 (J_op z) = qMod3 z) ∧
    qMod3 (1, 1) = 2 * qMod3 (1, 0) ∧
    qMod3 (1, 1) = qMod3 (1, 0) + qMod3 (0, 1) ∧
    qMod3 (3, 0) = 9 ∧ 9 * qMod3 (1, 0) = 18 ∧
    qMod3 (ga (1, 0) (2, 0)) + qMod3 (gs (1, 0) (2, 0)) = 11 ∧
    2 * qMod3 (1, 0) + 2 * qMod3 (2, 0) = 20 := by
  have hnorm_nn : ∀ z : G, 0 ≤ Q.ofInt (z.1 * z.1 + z.2 * z.2) := by
    rintro ⟨x, y⟩
    rw [ConstructiveRationalHost.ofInt_add, ofInt_mul, ofInt_mul]
    exact Q.add_nonneg (sq_nonneg_rat _) (sq_nonneg_rat _)
  refine ⟨?_, ?_, ?_, ?_, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · intro z
    dsimp [qMod3]
    cases bothMod3Zero z with
    | true => exact hnorm_nn z
    | false => exact Q.mul_nonneg (by decide) (hnorm_nn z)
  · rintro ⟨x, y⟩
    dsimp [qMod3]
    rw [bothMod3Zero_M]
    have hp : (x + y) * (x + y) + (x - y) * (x - y) = 2 * (x * x + y * y) := int_parseval_pair x y
    have hq2 : Q.ofInt 2 = (2 : Rat) := rfl
    dsimp [M]
    rw [hp, ofInt_mul, hq2]
    cases bothMod3Zero (x, y) <;> rfl
  · rintro ⟨x, y⟩
    dsimp [qMod3]
    rw [bothMod3Zero_Mprime]
    have hp : (x - y) * (x - y) + (x + y) * (x + y) = 2 * (x * x + y * y) := by
      have h := int_parseval_pair x y; omega
    have hq2 : Q.ofInt 2 = (2 : Rat) := rfl
    dsimp [Mprime]
    rw [hp, ofInt_mul, hq2]
    cases bothMod3Zero (x, y) <;> rfl
  · rintro ⟨x, y⟩
    dsimp [qMod3]
    rw [bothMod3Zero_J]
    dsimp [J_op]
    have hsq : (-y) * (-y) + x * x = x * x + y * y := by
      have hn : (-y) * (-y) = y * y := by int_ring
      omega
    rw [hsq]

/-! ## 6. Lifted `G^2 = ℤ[i]^2` Isotropic Norm Selection (`R(i a, i b) = R(a, b)` and Inner Split) -/

def QuarterTurnG2 (R : Readout) : Prop :=
  ∀ a b : G, R (J_op a, J_op b) = R (a, b)

def InnerSplitAxisG2 (R : Readout) : Prop :=
  ∀ m0 n0 : Int, R ((m0, n0), zg) = R ((m0, 0), zg) + R ((0, n0), zg)

def IsotropicNormG2 (R : Readout) (c : Scale) : Prop :=
  vanishes R ∨ (c = some (2 : Rat) ∧ ∃ α : Rat, 0 < α ∧ R = axisSum α 0 α)

/-- Testing `R(i a, i b) = R(a, b)` on `G^2`: together with `Mix + Swap + Par`, diagonal
multiplication by `i` singles out `R = 0` or `c = 2` with `R(a, b) = α (|a|^2 + |b|^2)`. -/
theorem quarter_turn_selects_isotropic_on_G2 (R : Readout) (c : Scale) (hc : posScale c) :
    (OK R ∧ Mix R c ∧ Swap R ∧ Par R ∧ QuarterTurnG2 R) ↔
    IsotropicNormG2 R c := by
  constructor
  · rintro ⟨hok, hm, hsw, hP, hJ⟩
    rcases (mix_swap_par R c hc).mp ⟨hok, hm, hsw, hP⟩ with hv | ⟨rfl, d, e, f, hpsd, rfl⟩
    · exact Or.inl hv
    · have hJz : ∀ z : G, qForm d e f (J_op z) = qForm d e f z := by
        intro z
        have h0 := hJ z zg
        have hj0 : J_op zg = zg := rfl
        rw [hj0] at h0
        dsimp [axisSum] at h0
        have hb0 : binQ d e f zg = 0 := by dsimp [binQ, zg, zRat, nRat]; rat_ring
        rw [hb0, Q.add_zero, Q.add_zero, ← qForm_eq_binQ, ← qForm_eq_binQ] at h0
        exact h0
      rcases (quarter_turn_on_qForm d e f).mp hJz with ⟨rfl, rfl⟩
      if hd0 : d = 0 then
        subst hd0
        apply Or.inl
        intro s
        dsimp [axisSum, binQ]; rat_ring
      else
        exact Or.inr ⟨rfl, d, Q.pos_of_nonneg_of_ne_zero hpsd.1 hd0, rfl⟩
  · rintro (hv | ⟨rfl, α, hα, rfl⟩)
    · rcases vanishes_ok_mix_swap hv c with ⟨hok, hm, hsw⟩
      refine ⟨hok, hm, hsw, ?_, ?_⟩
      · intro s t; rw [hv _, hv _, hv _, hv _]; rat_ring
      · intro a b; rw [hv _, hv _]
    · have hpsd : psd2 α 0 α := by
        have h0 : 0 ≤ α := ((ConstructiveRationalHost.lawfulLT.lt_iff 0 α).mp hα).1
        exact ⟨h0, h0, by rw [Q.zero_mul]; exact sq_nonneg_rat α⟩
      rcases axisSum_laws hpsd with ⟨hok, hm, hsw, hP, _⟩
      refine ⟨hok, hm, hsw, hP, ?_⟩
      intro a b
      dsimp [axisSum]
      rw [← qForm_eq_binQ, ← qForm_eq_binQ, ← qForm_eq_binQ, ← qForm_eq_binQ,
          (quarter_turn_on_qForm α 0 α).mpr ⟨rfl, rfl⟩ a,
          (quarter_turn_on_qForm α 0 α).mpr ⟨rfl, rfl⟩ b]

def InnerMixAxisG2 (R : Readout) (c : Scale) : Prop :=
  ∀ z : G, scales c (R (z, zg)) (R (M z, zg))

/-- Without `Par`, `Swap`, or `i`-invariance, `Mix + AddAxes + InnerSplitAxisG2 + InnerMixAxisG2`
singles out `R = 0` or `c = 2` with `R(a, b) = α (|a|^2 + |b|^2)`. -/
theorem inner_split_and_inner_mix_selects_isotropic_on_G2
    (R : Readout) (c : Scale) (hc : posScale c) :
    (OK R ∧ Mix R c ∧ AddAxes R ∧ InnerSplitAxisG2 R ∧ InnerMixAxisG2 R c) ↔
    IsotropicNormG2 R c := by
  constructor
  · rintro ⟨hok, hm, ha, hsplit, hinmix⟩
    rcases (mix_add R c hc).mp ⟨hok, hm, ha⟩ with hv | ⟨rfl, d, e, f, hpsd, rfl⟩
    · exact Or.inl hv
    · let q : G → Rat := fun z => axisSum d e f (z, zg)
      have hq_eq : ∀ z : G, q z = qForm d e f z := by
        intro z
        dsimp [q, axisSum]
        rw [binQ_zg, Q.add_zero, qForm_eq_binQ]
      have hq_nn : ∀ z : G, 0 ≤ q z := fun z => hok.2 (z, zg)
      have hq_split : IntrinsicSplit q := fun m0 n0 => hsplit m0 n0
      have hq_M : ∀ z : G, q (M z) = 2 * q z := fun z => hinmix z
      rcases (intrinsic_split_eigen_classification q hq_nn hq_split 2 two_pos_rat).mp hq_M with
        hq0 | ⟨_, w, hw, hform⟩
      · apply Or.inl
        rintro ⟨a, b⟩
        dsimp [axisSum]
        have ha0 : binQ d e f a = 0 := by
          have h := hq0 a; rw [hq_eq, qForm_eq_binQ] at h; exact h
        have hb0' : binQ d e f b = 0 := by
          have h := hq0 b; rw [hq_eq, qForm_eq_binQ] at h; exact h
        rw [ha0, hb0', Q.add_zero]
      · refine Or.inr ⟨rfl, w, hw, ?_⟩
        funext ⟨a, b⟩
        have hbin : ∀ z : G, binQ d e f z = binQ w 0 w z := by
          rintro ⟨x, y⟩
          have hf := hform x y
          rw [hq_eq, qForm_eq_binQ] at hf
          rw [hf]
          dsimp [binQ]
          rw [zRat_eq_ofInt, zRat_eq_ofInt, ConstructiveRationalHost.ofInt_add, ofInt_mul, ofInt_mul]
          rat_ring
        dsimp [axisSum]
        rw [hbin a, hbin b]
  · rintro (hv | ⟨rfl, α, hα, rfl⟩)
    · rcases vanishes_ok_mix_swap hv c with ⟨hok, hm, _⟩
      refine ⟨hok, hm, ?_, ?_, ?_⟩
      · intro a b; rw [hv _, hv _, hv _, Q.add_zero]
      · intro m0 n0; rw [hv _, hv _, hv _, Q.add_zero]
      · intro z
        cases c with
        | none => exact ⟨hv _, hv _⟩
        | some r => dsimp [scales]; rw [hv _, hv _, Q.mul_zero]
    · have h0 : 0 ≤ α := ((ConstructiveRationalHost.lawfulLT.lt_iff 0 α).mp hα).1
      have hpsd : psd2 α 0 α := ⟨h0, h0, by rw [Q.zero_mul]; exact sq_nonneg_rat α⟩
      rcases axisSum_laws hpsd with ⟨hok, hm, _, _, ha⟩
      refine ⟨hok, hm, ha, ?_, ?_⟩
      · intro m0 n0
        dsimp [axisSum, binQ, zg, zRat, nRat]
        rat_ring
      · intro z
        dsimp [scales, axisSum]
        rw [binQ_zg, Q.add_zero, Q.add_zero, ← qForm_eq_binQ, ← qForm_eq_binQ]
        exact (single_M_classification α 0 α).mpr (by rat_ring) z

/-- Outer `Mix + Swap + Par + AddAxes` together with `InnerSplitAxisG2` alone (without inner
mixing or `i`-invariance) leaves unequal real/imaginary weights `m^2 + 2 n^2`. -/
theorem outer_mix_and_inner_split_allows_anisotropy :
    let R := axisSum 1 0 2
    OK R ∧ Mix R (some 2) ∧ Swap R ∧ Par R ∧ AddAxes R ∧ InnerSplitAxisG2 R ∧
    R ((1, 0), zg) = 1 ∧ R ((0, 1), zg) = 2 ∧ ¬ IsotropicNormG2 R (some 2) := by
  dsimp only
  have hpsd : psd2 1 0 2 := ⟨by decide, by decide, by decide⟩
  rcases axisSum_laws hpsd with ⟨hok, hm, hsw, hP, ha⟩
  have hsplit : InnerSplitAxisG2 (axisSum 1 0 2) := by
    intro m0 n0
    dsimp [axisSum, binQ, zg, zRat, nRat]
    rat_ring
  have hv1 : axisSum 1 0 2 ((1, 0), zg) = 1 := by decide
  have hv2 : axisSum 1 0 2 ((0, 1), zg) = 2 := by decide
  refine ⟨hok, hm, hsw, hP, ha, hsplit, hv1, hv2, ?_⟩
  rintro (hv | ⟨_, α, _, heq⟩)
  · have h0 := hv ((1, 0), zg)
    rw [hv1] at h0
    exact ConstructiveRationalHost.zero_ne_one h0.symm
  · have e1 : axisSum 1 0 2 ((1, 0), zg) = axisSum α 0 α ((1, 0), zg) := congrFun heq ((1, 0), zg)
    have e2 : axisSum 1 0 2 ((0, 1), zg) = axisSum α 0 α ((0, 1), zg) := congrFun heq ((0, 1), zg)
    rw [hv1] at e1
    rw [hv2] at e2
    have ha1 : axisSum α 0 α ((1, 0), zg) = α := by
      dsimp [axisSum, binQ, zg, zRat, nRat]; rat_ring
    have ha2 : axisSum α 0 α ((0, 1), zg) = α := by
      dsimp [axisSum, binQ, zg, zRat, nRat]; rat_ring
    rw [ha1] at e1
    rw [ha2] at e2
    have h12 : (1 : Rat) = 2 := e1.trans e2.symm
    have hne : (1 : Rat) ≠ 2 := by decide
    exact hne h12

end WitnessedDifference.InnerBookkeeping
