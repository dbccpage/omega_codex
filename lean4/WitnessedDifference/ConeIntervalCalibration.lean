import WitnessedDifference.ConeDilation

/-!
# ConeIntervalCalibration: Rational 1+1 cone-keeping linear maps and interval calibration price (DER-14700)

Layer: formal algebraic classification and countermodels over the constructive rationals `Q`.
Nothing here claims physical spacetime geometry, continuum Lorentz manifolds, or operational clock
synchronization.

Context (`B-PHYS`, Stage 7 Problem 1, retiring `OWE-10600` `lorentzian_interval_terms` as
`NEEDED DER-14700`):
1. **Linear null-cone classification:**
   - For `lin2 a b c d (t, x) = (a * t + b * x, c * t + d * x)` over `Q`, sending both null
     generators `(1, 1)` and `(1, -1)` into `NullCone` splits into four linear branches
     (`null_image_four_branch_iff`): two non-collapsing Lorentz-dilation branches
     `(d = a ∧ c = b) ∨ (d = -a ∧ c = -b)` and two rank-1 null-collapse branches
     `(c = a ∧ d = b) ∨ (c = -a ∧ d = -b)`.
   - Preserving the null-ray pair (`null_ray_pair_linear_iff`) selects `(d = a ∧ c = b) ∨ (d = -a ∧ c = -b)`,
     and iff-wise `NullCone` preservation (`null_keeping_linear_iff`) holds iff
     `a * a ≠ b * b ∧ ((d = a ∧ c = b) ∨ (d = -a ∧ c = -b))`.
   - Every map in `(d = a ∧ c = b) ∨ (d = -a ∧ c = -b)` scales `squaredInterval` uniformly by
     `a * a - b * b` (`interval_lin2_null_keeping`) and keeps `FutureCausal` iff-wise whenever
     `0 < a` and `b * b < a * a` (`future_cone_keeping_of_lorentz_dilate`).
2. **Conditional quadratic interval calibration:**
   - Any binary quadratic form `quad11 A B C (t, x) = A * t^2 + 2 * B * t * x + C * x^2` over `Q`
     vanishing on `(1, 1)` and `(1, -1)` satisfies `B = 0 ∧ C = -A` (`quad11_null_iff`), and
     unit-clock calibration `quad11 A B C 1 0 = 1` selects `squaredInterval` (`quad11_unique_calibrated`,
     `quad11_calibrated_eq_squaredInterval`).
3. **Two independent cone-only countermodels (`OWE-10600` necessity):**
   - Conformal dilation `dilate 2` keeps `FutureCausal` iff-wise while multiplying
     `squaredInterval 1 0 = 1` to `4` (`dilate_two_cone_countermodel`).
   - Quartic readout `quarticConeReadout (t, x) = t^4 - x^4` shares the exact null locus and
     future-cone sign trichotomy with `squaredInterval` (`quarticConeReadout_null_iff`,
     `quarticConeReadout_same_future_cone`), yet fails rational boost invariance under the
     normalized boost `(5/3, 4/3)` at `(1, 0)` (`369/81 ≠ 1`, `quarticConeReadout_not_boost_invariant`).

Terms used: `S0_lean_core_host`, `lorentzian_interval_terms` (`OWE-10600`).
-/

set_option autoImplicit false

namespace WitnessedDifference.ConeIntervalCalibration

open WitnessedDifference.FiniteHermitianization
open WitnessedDifference.RationalLorentzBoost
open WitnessedDifference.RationalBoostGroup
open WitnessedDifference.ConeDilation

/-! ## 1. Constructive rational order and ring helpers -/

private theorem sq_eq_sq_iff (u v : Q) : u * u - v * v = 0 ↔ v = u ∨ v = -u := by
  constructor
  · intro h
    have hfac : (u - v) * (u + v) = 0 := by
      have hid : (u - v) * (u + v) = u * u - v * v := by rat_ring
      rw [hid, h]
    rcases Q.mul_eq_zero.mp hfac with hsub | hadd
    · left
      exact (Q.eq_of_sub_eq_zero hsub).symm
    · right
      apply Q.eq_of_sub_eq_zero
      have hid : v - -u = u + v := by rat_ring
      rw [hid, hadd]
  · rintro (rfl | rfl) <;> rat_ring

private theorem eq_of_two_mul_eq {x y : Q} (h : 2 * x = 2 * y) : x = y := by
  have hsub : 2 * (x - y) = 0 := by
    have hid : 2 * (x - y) = 2 * x - 2 * y := by rat_ring
    rw [hid, h, Q.sub_self]
  rcases Q.mul_eq_zero.mp hsub with h2 | hxy
  · exact absurd h2 two_ne_zero
  · exact Q.eq_of_sub_eq_zero hxy

private theorem lt_iff_sub_pos (a b : Q) : a < b ↔ 0 < b - a := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      change (a.num * b.den < b.num * a.den) ↔ (0 * (b.den * a.den) < (b.num * a.den - a.num * b.den) * 1)
      have h0 : 0 * (b.den * a.den) = 0 := Int.zero_mul _
      constructor <;> intro h <;> omega

private theorem neg_pos_of_not_nonneg {u : Q} (h : ¬ 0 ≤ u) : 0 < -u := by
  induction u using Quotient.ind with
  | _ u =>
    change ¬ (0 * u.den ≤ u.num * 1) at h
    change 0 * u.den < (-u.num) * 1
    have h0 : 0 * u.den = 0 := Int.zero_mul _
    omega

private theorem le_trans_q {a b c : Q} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  rw [Q.le_iff_sub_nonneg] at h1 h2 ⊢
  have hid : c - a = (b - a) + (c - b) := by rat_ring
  rw [hid]
  exact Q.add_nonneg h1 h2

private theorem lt_of_lt_of_le_q {a b c : Q} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [lt_iff_sub_pos] at h1 ⊢
  rw [Q.le_iff_sub_nonneg] at h2
  have hid : c - a = (b - a) + (c - b) := by rat_ring
  rw [hid]
  have hsum : 0 ≤ (b - a) + (c - b) := Q.add_nonneg (nonneg_of_pos h1) h2
  apply Q.pos_of_nonneg_of_ne_zero hsum
  intro hz
  have hba_pos := h1
  induction hba : (b - a) using Quotient.ind with
  | _ x =>
    induction hcb : (c - b) using Quotient.ind with
    | _ y =>
      rw [hba] at hba_pos hz
      rw [hcb] at h2 hz
      change 0 * x.den < x.num * 1 at hba_pos
      change 0 * y.den ≤ y.num * 1 at h2
      rw [Q.mk_add, Q.mk_eq_zero_iff] at hz
      dsimp [RawRat.add] at hz
      have hxpos := x.den_pos
      have hypos := y.den_pos
      have h0x : 0 * x.den = 0 := Int.zero_mul _
      have h0y : 0 * y.den = 0 := Int.zero_mul _
      have h1p : 0 < x.num * y.den := Int.mul_pos (by omega) hypos
      have h2p : 0 ≤ y.num * x.den := Int.mul_nonneg (by omega) (Int.le_of_lt hxpos)
      omega

private theorem nonneg_of_sum_nonneg_mul_nonneg {u v : Q}
    (hs : 0 ≤ u + v) (hm : 0 ≤ u * v) : 0 ≤ u := by
  if hu : 0 ≤ u then
    exact hu
  else
    have hnu : 0 < -u := neg_pos_of_not_nonneg hu
    have hle : -u ≤ v := by
      rw [Q.le_iff_sub_nonneg]
      have hid : v - -u = u + v := by rat_ring
      rw [hid]
      exact hs
    have hv : 0 < v := lt_of_lt_of_le_q hnu hle
    have hprod_pos : 0 < (-u) * v := Q.mul_pos hnu hv
    have hid : (-u) * v = -(u * v) := by rat_ring
    rw [hid] at hprod_pos
    have hsum0 : 0 < -(u * v) + u * v :=
      lt_of_lt_of_le_q hprod_pos (by
        rw [Q.le_iff_sub_nonneg]
        have hsub : (-(u * v) + u * v) - -(u * v) = u * v := by rat_ring
        rw [hsub]
        exact hm)
    have hcan : -(u * v) + u * v = 0 := by rat_ring
    rw [hcan] at hsum0
    exact absurd rfl (Q.ne_of_gt hsum0)

/-! ## 2. Classification of 1+1 rational linear maps keeping the null cone -/

/-- General 2x2 rational linear map `(t, x) ↦ (a * t + b * x, c * t + d * x)`. -/
def lin2 (a b c d t x : Q) : Q × Q :=
  (a * t + b * x, c * t + d * x)

/-- Null cone locus `t^2 - x^2 = 0`. -/
def NullCone (t x : Q) : Prop :=
  squaredInterval t x = 0

theorem nullCone_one_one : NullCone 1 1 := by
  unfold NullCone squaredInterval
  rat_ring

theorem nullCone_one_neg_one : NullCone 1 (-1) := by
  unfold NullCone squaredInterval
  rat_ring

theorem not_nullCone_one_zero : ¬ NullCone 1 0 := by
  unfold NullCone
  decide +kernel

/-- Sending `(1, 1)` and `(1, -1)` into `NullCone` splits into two Lorentz-dilation branches
`(d = a ∧ c = b) ∨ (d = -a ∧ c = -b)` and two rank-1 null-collapse branches
`(c = a ∧ d = b) ∨ (c = -a ∧ d = -b)`. -/
theorem null_image_four_branch_iff (a b c d : Q) :
    (NullCone (lin2 a b c d 1 1).1 (lin2 a b c d 1 1).2 ∧
     NullCone (lin2 a b c d 1 (-1)).1 (lin2 a b c d 1 (-1)).2) ↔
      ((d = a ∧ c = b) ∨ (d = -a ∧ c = -b) ∨ (c = a ∧ d = b) ∨ (c = -a ∧ d = -b)) := by
  constructor
  · rintro ⟨h1, h2⟩
    unfold NullCone squaredInterval lin2 at h1 h2
    dsimp only at h1 h2
    have h1' : (a + b) * (a + b) - (c + d) * (c + d) = 0 := by
      have hid : (a * 1 + b * 1) * (a * 1 + b * 1) - (c * 1 + d * 1) * (c * 1 + d * 1) =
          (a + b) * (a + b) - (c + d) * (c + d) := by rat_ring
      rw [← hid]
      exact h1
    have h2' : (a - b) * (a - b) - (c - d) * (c - d) = 0 := by
      have hid : (a * 1 + b * -1) * (a * 1 + b * -1) - (c * 1 + d * -1) * (c * 1 + d * -1) =
          (a - b) * (a - b) - (c - d) * (c - d) := by rat_ring
      rw [← hid]
      exact h2
    rcases (sq_eq_sq_iff (a + b) (c + d)).mp h1' with hp | hm
    · rcases (sq_eq_sq_iff (a - b) (c - d)).mp h2' with qp | qm
      · right; right; left
        have hc : 2 * c = 2 * a := by
          calc 2 * c = (c + d) + (c - d) := by rat_ring
            _ = (a + b) + (a - b) := by rw [hp, qp]
            _ = 2 * a := by rat_ring
        have hd : 2 * d = 2 * b := by
          calc 2 * d = (c + d) - (c - d) := by rat_ring
            _ = (a + b) - (a - b) := by rw [hp, qp]
            _ = 2 * b := by rat_ring
        exact ⟨eq_of_two_mul_eq hc, eq_of_two_mul_eq hd⟩
      · left
        have hd : 2 * d = 2 * a := by
          calc 2 * d = (c + d) - (c - d) := by rat_ring
            _ = (a + b) - -(a - b) := by rw [hp, qm]
            _ = 2 * a := by rat_ring
        have hc : 2 * c = 2 * b := by
          calc 2 * c = (c + d) + (c - d) := by rat_ring
            _ = (a + b) + -(a - b) := by rw [hp, qm]
            _ = 2 * b := by rat_ring
        exact ⟨eq_of_two_mul_eq hd, eq_of_two_mul_eq hc⟩
    · rcases (sq_eq_sq_iff (a - b) (c - d)).mp h2' with qp | qm
      · right; left
        have hd : 2 * d = 2 * (-a) := by
          calc 2 * d = (c + d) - (c - d) := by rat_ring
            _ = -(a + b) - (a - b) := by rw [hm, qp]
            _ = 2 * (-a) := by rat_ring
        have hc : 2 * c = 2 * (-b) := by
          calc 2 * c = (c + d) + (c - d) := by rat_ring
            _ = -(a + b) + (a - b) := by rw [hm, qp]
            _ = 2 * (-b) := by rat_ring
        exact ⟨eq_of_two_mul_eq hd, eq_of_two_mul_eq hc⟩
      · right; right; right
        have hc : 2 * c = 2 * (-a) := by
          calc 2 * c = (c + d) + (c - d) := by rat_ring
            _ = -(a + b) + -(a - b) := by rw [hm, qm]
            _ = 2 * (-a) := by rat_ring
        have hd : 2 * d = 2 * (-b) := by
          calc 2 * d = (c + d) - (c - d) := by rat_ring
            _ = -(a + b) - -(a - b) := by rw [hm, qm]
            _ = 2 * (-b) := by rat_ring
        exact ⟨eq_of_two_mul_eq hc, eq_of_two_mul_eq hd⟩
  · intro hbranch
    unfold NullCone squaredInterval lin2
    dsimp only
    rcases hbranch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (constructor <;> rat_ring)

/-- Carrying the pair of null rays `x = t` and `x = -t` onto the two null rays (either preserving
or swapping spatial sign) holds iff `(d = a ∧ c = b) ∨ (d = -a ∧ c = -b)`. -/
theorem null_ray_pair_linear_iff (a b c d : Q) :
    (((lin2 a b c d 1 1).2 = (lin2 a b c d 1 1).1 ∧
      (lin2 a b c d 1 (-1)).2 = -(lin2 a b c d 1 (-1)).1) ∨
     ((lin2 a b c d 1 1).2 = -(lin2 a b c d 1 1).1 ∧
      (lin2 a b c d 1 (-1)).2 = (lin2 a b c d 1 (-1)).1)) ↔
      ((d = a ∧ c = b) ∨ (d = -a ∧ c = -b)) := by
  unfold lin2
  dsimp only
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left
      have hd : 2 * d = 2 * a := by
        calc 2 * d = (c * 1 + d * 1) - (c * 1 + d * -1) := by rat_ring
          _ = (a * 1 + b * 1) - -(a * 1 + b * -1) := by rw [h1, h2]
          _ = 2 * a := by rat_ring
      have hc : 2 * c = 2 * b := by
        calc 2 * c = (c * 1 + d * 1) + (c * 1 + d * -1) := by rat_ring
          _ = (a * 1 + b * 1) + -(a * 1 + b * -1) := by rw [h1, h2]
          _ = 2 * b := by rat_ring
      exact ⟨eq_of_two_mul_eq hd, eq_of_two_mul_eq hc⟩
    · right
      have hd : 2 * d = 2 * (-a) := by
        calc 2 * d = (c * 1 + d * 1) - (c * 1 + d * -1) := by rat_ring
          _ = -(a * 1 + b * 1) - (a * 1 + b * -1) := by rw [h1, h2]
          _ = 2 * (-a) := by rat_ring
      have hc : 2 * c = 2 * (-b) := by
        calc 2 * c = (c * 1 + d * 1) + (c * 1 + d * -1) := by rat_ring
          _ = -(a * 1 + b * 1) + (a * 1 + b * -1) := by rw [h1, h2]
          _ = 2 * (-b) := by rat_ring
      exact ⟨eq_of_two_mul_eq hd, eq_of_two_mul_eq hc⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · left; constructor <;> rat_ring
    · right; constructor <;> rat_ring

/-- Every map in `(d = a ∧ c = b) ∨ (d = -a ∧ c = -b)` scales `squaredInterval` by `a^2 - b^2`. -/
theorem interval_lin2_null_keeping {a b c d : Q}
    (h : (d = a ∧ c = b) ∨ (d = -a ∧ c = -b)) (t x : Q) :
    squaredInterval (lin2 a b c d t x).1 (lin2 a b c d t x).2 =
      (a * a - b * b) * squaredInterval t x := by
  unfold squaredInterval lin2
  dsimp only
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rat_ring

/-- Iff-wise null-cone preservation classifies nondegenerate conformal Lorentz-flip maps:
`∀ t x, NullCone (lin2 a b c d t x) ↔ NullCone t x` iff `a^2 ≠ b^2` and
`(d = a ∧ c = b) ∨ (d = -a ∧ c = -b)`. -/
theorem null_keeping_linear_iff (a b c d : Q) :
    (∀ t x : Q, NullCone (lin2 a b c d t x).1 (lin2 a b c d t x).2 ↔ NullCone t x) ↔
      (a * a ≠ b * b ∧ ((d = a ∧ c = b) ∨ (d = -a ∧ c = -b))) := by
  constructor
  · intro hall
    have h11 : NullCone (lin2 a b c d 1 1).1 (lin2 a b c d 1 1).2 :=
      (hall 1 1).mpr nullCone_one_one
    have h1m : NullCone (lin2 a b c d 1 (-1)).1 (lin2 a b c d 1 (-1)).2 :=
      (hall 1 (-1)).mpr nullCone_one_neg_one
    have h10 : ¬ NullCone (lin2 a b c d 1 0).1 (lin2 a b c d 1 0).2 :=
      fun h0 => not_nullCone_one_zero ((hall 1 0).mp h0)
    have hca : a * a - c * c ≠ 0 := by
      intro hzero
      apply h10
      unfold NullCone squaredInterval lin2
      dsimp only
      have hid : (a * 1 + b * 0) * (a * 1 + b * 0) - (c * 1 + d * 0) * (c * 1 + d * 0) =
          a * a - c * c := by rat_ring
      rw [hid, hzero]
    rcases (null_image_four_branch_iff a b c d).mp ⟨h11, h1m⟩ with hpos | hneg | hcol1 | hcol2
    · refine ⟨?_, Or.inl hpos⟩
      rcases hpos with ⟨_, rfl⟩
      intro heq
      apply hca
      rw [heq, Q.sub_self]
    · refine ⟨?_, Or.inr hneg⟩
      rcases hneg with ⟨_, rfl⟩
      intro heq
      apply hca
      have hid : a * a - -b * -b = a * a - b * b := by rat_ring
      rw [hid, heq, Q.sub_self]
    · rcases hcol1 with ⟨hc_eq, _⟩
      rw [hc_eq] at hca
      exact absurd (Q.sub_self (a * a)) hca
    · rcases hcol2 with ⟨hc_eq, _⟩
      rw [hc_eq] at hca
      have hid : a * a - -a * -a = 0 := by rat_ring
      exact absurd hid hca
  · rintro ⟨hne, hbranch⟩ t x
    have hscale : a * a - b * b ≠ 0 := fun hz => hne (Q.eq_of_sub_eq_zero hz)
    unfold NullCone
    rw [interval_lin2_null_keeping hbranch t x]
    constructor
    · intro hmul
      rcases Q.mul_eq_zero.mp hmul with hs | hi
      · exact absurd hs hscale
      · exact hi
    · intro hi
      rw [hi, Q.mul_zero]

/-- Orthochronous subluminal boost-dilations (`0 < a`, `b^2 < a^2`, and either orientation)
keep `FutureCausal` iff-wise on every displacement `(t, x)`. -/
theorem future_cone_keeping_of_lorentz_dilate {a b c d : Q}
    (ha : 0 < a) (hab : b * b < a * a)
    (h : (d = a ∧ c = b) ∨ (d = -a ∧ c = -b)) (t x : Q) :
    FutureCausal (lin2 a b c d t x).1 (lin2 a b c d t x).2 ↔ FutureCausal t x := by
  have hscale_pos : 0 < a * a - b * b := (lt_iff_sub_pos (b * b) (a * a)).mp hab
  have hscale_nonneg : 0 ≤ a * a - b * b := nonneg_of_pos hscale_pos
  have hint := interval_lin2_null_keeping h t x
  unfold FutureCausal
  constructor
  · rintro ⟨ht', hx'⟩
    have hint_ge : 0 ≤ squaredInterval (lin2 a b c d t x).1 (lin2 a b c d t x).2 := by
      unfold squaredInterval
      exact (Q.le_iff_sub_nonneg _ _).mp hx'
    rw [hint] at hint_ge
    have htx_ge : 0 ≤ squaredInterval t x := by
      apply Q.le_of_mul_le_mul_left _ hscale_pos
      rw [Q.mul_zero]
      exact hint_ge
    have hx_le_t : x * x ≤ t * t := (Q.le_iff_sub_nonneg (x * x) (t * t)).mpr htx_ge
    refine ⟨?_, hx_le_t⟩
    if ht : 0 ≤ t then
      exact ht
    else
      have hnt : 0 < -t := neg_pos_of_not_nonneg ht
      have hnt_nonneg : 0 ≤ -t := nonneg_of_pos hnt
      have hsum : 0 ≤ (a * (-t) + b * (-x)) + (a * (-t) - b * (-x)) := by
        have hid : (a * (-t) + b * (-x)) + (a * (-t) - b * (-x)) = (2 * a) * (-t) := by rat_ring
        rw [hid]
        have h2a : 0 ≤ 2 * a := by
          rw [Q.two_mul]
          exact Q.add_nonneg (nonneg_of_pos ha) (nonneg_of_pos ha)
        exact Q.mul_nonneg h2a hnt_nonneg
      have hprod_pos : 0 < (a * (-t) + b * (-x)) * (a * (-t) - b * (-x)) := by
        have hid : (a * (-t) + b * (-x)) * (a * (-t) - b * (-x)) =
            (a * a - b * b) * ((-t) * (-t)) + (b * b) * (squaredInterval t x) := by
          unfold squaredInterval
          rat_ring
        rw [hid]
        have hp1 : 0 < (a * a - b * b) * ((-t) * (-t)) :=
          Q.mul_pos hscale_pos (Q.mul_pos hnt hnt)
        have hp2 : 0 ≤ (b * b) * (squaredInterval t x) :=
          Q.mul_nonneg (rat_square_nonnegative b) htx_ge
        exact lt_of_lt_of_le_q hp1 (by
          rw [Q.le_iff_sub_nonneg]
          have hsub : ((a * a - b * b) * ((-t) * (-t)) + (b * b) * squaredInterval t x) -
              (a * a - b * b) * ((-t) * (-t)) = (b * b) * squaredInterval t x := by rat_ring
          rw [hsub]
          exact hp2)
      have hu_ge : 0 ≤ a * (-t) + b * (-x) :=
        nonneg_of_sum_nonneg_mul_nonneg hsum (nonneg_of_pos hprod_pos)
      have hu_ne : a * (-t) + b * (-x) ≠ 0 := by
        intro hz
        rw [hz, Q.zero_mul] at hprod_pos
        exact absurd rfl (Q.ne_of_gt hprod_pos)
      have hu_pos : 0 < a * (-t) + b * (-x) := Q.pos_of_nonneg_of_ne_zero hu_ge hu_ne
      unfold lin2 at ht'
      dsimp only at ht'
      have hzero_pos : (0 : Q) < 0 := by
        have hle0 : a * (-t) + b * (-x) ≤ (a * (-t) + b * (-x)) + (a * t + b * x) := by
          rw [Q.le_iff_sub_nonneg]
          have hsub : ((a * (-t) + b * (-x)) + (a * t + b * x)) - (a * (-t) + b * (-x)) =
              a * t + b * x := by rat_ring
          rw [hsub]
          exact ht'
        have hcan : (a * (-t) + b * (-x)) + (a * t + b * x) = 0 := by rat_ring
        rw [hcan] at hle0
        exact lt_of_lt_of_le_q hu_pos hle0
      exact absurd rfl (Q.ne_of_gt hzero_pos)
  · rintro ⟨ht, hx⟩
    have htx_ge : 0 ≤ squaredInterval t x := (Q.le_iff_sub_nonneg (x * x) (t * t)).mp hx
    have hint_ge : 0 ≤ squaredInterval (lin2 a b c d t x).1 (lin2 a b c d t x).2 := by
      rw [hint]
      exact Q.mul_nonneg hscale_nonneg htx_ge
    refine ⟨?_, (Q.le_iff_sub_nonneg _ _).mpr hint_ge⟩
    unfold lin2
    dsimp only
    have hsum : 0 ≤ (a * t + b * x) + (a * t - b * x) := by
      have hid : (a * t + b * x) + (a * t - b * x) = (2 * a) * t := by rat_ring
      rw [hid]
      have h2a : 0 ≤ 2 * a := by
        rw [Q.two_mul]
        exact Q.add_nonneg (nonneg_of_pos ha) (nonneg_of_pos ha)
      exact Q.mul_nonneg h2a ht
    have hprod : 0 ≤ (a * t + b * x) * (a * t - b * x) := by
      have hid : (a * t + b * x) * (a * t - b * x) =
          (a * a - b * b) * (t * t) + (b * b) * (squaredInterval t x) := by
        unfold squaredInterval
        rat_ring
      rw [hid]
      exact Q.add_nonneg
        (Q.mul_nonneg hscale_nonneg (rat_square_nonnegative t))
        (Q.mul_nonneg (rat_square_nonnegative b) htx_ge)
    exact nonneg_of_sum_nonneg_mul_nonneg hsum hprod

/-! ## 3. Conditional quadratic interval calibration -/

/-- General binary quadratic form `A t^2 + 2 B t x + C x^2` over `Q`. -/
def quad11 (A B C t x : Q) : Q :=
  A * t * t + 2 * B * t * x + C * x * x

/-- Vanishing of `quad11 A B C` on both null generators `(1, 1)` and `(1, -1)` holds iff
`B = 0` and `C = -A`. -/
theorem quad11_null_iff (A B C : Q) :
    (quad11 A B C 1 1 = 0 ∧ quad11 A B C 1 (-1) = 0) ↔ (B = 0 ∧ C = -A) := by
  unfold quad11
  constructor
  · rintro ⟨h1, h2⟩
    have hb2 : 2 * (2 * B) = 2 * 0 := by
      calc 2 * (2 * B) = (A * 1 * 1 + 2 * B * 1 * 1 + C * 1 * 1) -
            (A * 1 * 1 + 2 * B * 1 * -1 + C * -1 * -1) := by rat_ring
        _ = 0 - 0 := by rw [h1, h2]
        _ = 2 * 0 := by rat_ring
    have hb : B = 0 := eq_of_two_mul_eq (by
      have hinner := eq_of_two_mul_eq hb2
      rw [hinner, Q.mul_zero])
    have hc : 2 * C = 2 * (-A) := by
      have hsum : 2 * (A + C) = 2 * 0 := by
        calc 2 * (A + C) = (A * 1 * 1 + 2 * B * 1 * 1 + C * 1 * 1) +
              (A * 1 * 1 + 2 * B * 1 * -1 + C * -1 * -1) := by rat_ring
          _ = 0 + 0 := by rw [h1, h2]
          _ = 2 * 0 := by rat_ring
      have hac : A + C = 0 := eq_of_two_mul_eq hsum
      calc 2 * C = 2 * ((A + C) - A) := by rat_ring
        _ = 2 * (0 - A) := by rw [hac]
        _ = 2 * (-A) := by rat_ring
    exact ⟨hb, eq_of_two_mul_eq hc⟩
  · rintro ⟨rfl, rfl⟩
    constructor <;> rat_ring

/-- Null-cone vanishing together with unit-clock normalization `quad11 A B C 1 0 = 1` uniquely
selects `(A, B, C) = (1, 0, -1)`. -/
theorem quad11_unique_calibrated (A B C : Q) :
    (quad11 A B C 1 1 = 0 ∧ quad11 A B C 1 (-1) = 0 ∧ quad11 A B C 1 0 = 1) ↔
      (A = 1 ∧ B = 0 ∧ C = -1) := by
  constructor
  · rintro ⟨h1, h2, hclock⟩
    obtain ⟨hb, hc⟩ := (quad11_null_iff A B C).mp ⟨h1, h2⟩
    have ha : A = 1 := by
      unfold quad11 at hclock
      have hid : A * 1 * 1 + 2 * B * 1 * 0 + C * 0 * 0 = A := by rat_ring
      rw [hid] at hclock
      exact hclock
    subst ha
    exact ⟨rfl, hb, hc⟩
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨?_, ?_, ?_⟩ <;> (unfold quad11; rat_ring)

/-- Any quadratic form calibrated on `(1, 1)`, `(1, -1)`, and `(1, 0)` agrees with
`squaredInterval` on all `(t, x) : Q × Q`. -/
theorem quad11_calibrated_eq_squaredInterval {A B C : Q}
    (h1 : quad11 A B C 1 1 = 0) (h2 : quad11 A B C 1 (-1) = 0)
    (hclock : quad11 A B C 1 0 = 1) (t x : Q) :
    quad11 A B C t x = squaredInterval t x := by
  obtain ⟨rfl, rfl, rfl⟩ := (quad11_unique_calibrated A B C).mp ⟨h1, h2, hclock⟩
  unfold quad11 squaredInterval
  rat_ring

/-! ## 4. Two independent cone-only countermodels (`OWE-10600` -> `NEEDED DER-14700`) -/

/-- Countermodel 1 (`dilate 2`): conformal dilation by `2` preserves `FutureCausal` iff-wise while
multiplying `squaredInterval 1 0 = 1` to `4`. -/
theorem dilate_two_cone_countermodel :
    (∀ t x : Q, FutureCausal (dilate 2 t x).1 (dilate 2 t x).2 ↔ FutureCausal t x) ∧
    squaredInterval (dilate 2 1 0).1 (dilate 2 1 0).2 = 4 ∧
    squaredInterval 1 0 = 1 := by
  refine ⟨dilate_cone_iff (by decide +kernel), ?_, ?_⟩ <;> decide +kernel

/-- Quartic cone readout `t^4 - x^4` over `Q`. -/
def quarticConeReadout (t x : Q) : Q :=
  t * t * t * t - x * x * x * x

/-- Factorization `t^4 - x^4 = (t^2 - x^2) * (t^2 + x^2)`. -/
theorem quarticConeReadout_factor (t x : Q) :
    quarticConeReadout t x = squaredInterval t x * (t * t + x * x) := by
  unfold quarticConeReadout squaredInterval
  rat_ring

/-- `quarticConeReadout` has the exact same null locus as `squaredInterval` over `Q`. -/
theorem quarticConeReadout_null_iff (t x : Q) :
    quarticConeReadout t x = 0 ↔ squaredInterval t x = 0 := by
  rw [quarticConeReadout_factor]
  constructor
  · intro h
    rcases Q.mul_eq_zero.mp h with hs | hsum
    · exact hs
    · obtain ⟨rfl, rfl⟩ := rat_two_squares_zero t x hsum
      unfold squaredInterval
      rat_ring
  · intro hs
    rw [hs, Q.zero_mul]

/-- `quarticConeReadout` induces the exact same future causal cone as `squaredInterval`. -/
theorem quarticConeReadout_same_future_cone (t x : Q) :
    (0 ≤ t ∧ 0 ≤ quarticConeReadout t x) ↔ FutureCausal t x := by
  unfold FutureCausal
  rw [quarticConeReadout_factor]
  constructor
  · rintro ⟨ht, hq⟩
    refine ⟨ht, ?_⟩
    rw [Q.le_iff_sub_nonneg]
    if hs : 0 ≤ t * t - x * x then
      exact hs
    else
      have hneg_pos : 0 < -(t * t - x * x) := neg_pos_of_not_nonneg hs
      have hxx_pos : 0 < x * x := by
        have hle : -(t * t - x * x) ≤ x * x := by
          rw [Q.le_iff_sub_nonneg]
          have hid : x * x - -(t * t - x * x) = t * t := by rat_ring
          rw [hid]
          exact rat_square_nonnegative t
        exact lt_of_lt_of_le_q hneg_pos hle
      have hsum_pos : 0 < t * t + x * x := by
        have hle : x * x ≤ t * t + x * x := by
          rw [Q.le_iff_sub_nonneg]
          have hid : (t * t + x * x) - x * x = t * t := by rat_ring
          rw [hid]
          exact rat_square_nonnegative t
        exact lt_of_lt_of_le_q hxx_pos hle
      have hprod_pos : 0 < (-(t * t - x * x)) * (t * t + x * x) :=
        Q.mul_pos hneg_pos hsum_pos
      have hzero_pos : (0 : Q) < 0 := by
        have hle0 : (-(t * t - x * x)) * (t * t + x * x) ≤
            ((-(t * t - x * x)) * (t * t + x * x)) + squaredInterval t x * (t * t + x * x) := by
          rw [Q.le_iff_sub_nonneg]
          have hsub : (((-(t * t - x * x)) * (t * t + x * x)) +
              squaredInterval t x * (t * t + x * x)) -
              ((-(t * t - x * x)) * (t * t + x * x)) =
              squaredInterval t x * (t * t + x * x) := by rat_ring
          rw [hsub]
          exact hq
        have hcan : ((-(t * t - x * x)) * (t * t + x * x)) +
            squaredInterval t x * (t * t + x * x) = 0 := by
          unfold squaredInterval
          rat_ring
        rw [hcan] at hle0
        exact lt_of_lt_of_le_q hprod_pos hle0
      exact absurd rfl (Q.ne_of_gt hzero_pos)
  · rintro ⟨ht, hx⟩
    refine ⟨ht, ?_⟩
    have hs : 0 ≤ squaredInterval t x := (Q.le_iff_sub_nonneg (x * x) (t * t)).mp hx
    have hsum : 0 ≤ t * t + x * x :=
      Q.add_nonneg (rat_square_nonnegative t) (rat_square_nonnegative x)
    exact Q.mul_nonneg hs hsum

/-- Countermodel 2 (`quarticConeReadout` at Pythagorean boost `(5/3, 4/3)`): `(5/3, 4/3)` is a
normalized boost keeping `squaredInterval`, and `quarticConeReadout` shares both `NullCone` and
`FutureCausal`, yet `quarticConeReadout` changes from `1` to `369 / 81` (`41 / 9 ≠ 1`) at `(1, 0)`. -/
theorem quarticConeReadout_not_boost_invariant :
    Normalized (5 / 3) (4 / 3) ∧
    quarticConeReadout 1 0 = 1 ∧
    quarticConeReadout (boost (5 / 3) (4 / 3) 1 0).1 (boost (5 / 3) (4 / 3) 1 0).2 = 369 / 81 ∧
    quarticConeReadout (boost (5 / 3) (4 / 3) 1 0).1 (boost (5 / 3) (4 / 3) 1 0).2 ≠
      quarticConeReadout 1 0 := by
  unfold Normalized
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Combined `OWE-10600` necessity summary: quadratic null-cone + unit-clock calibration recovers
`squaredInterval`, while both `dilate 2` and `quarticConeReadout` show cone order alone does not
fix `squaredInterval` or boost invariance. -/
theorem owe10600_interval_calibration_summary :
    (∀ A B C t x : Q,
      quad11 A B C 1 1 = 0 → quad11 A B C 1 (-1) = 0 → quad11 A B C 1 0 = 1 →
      quad11 A B C t x = squaredInterval t x) ∧
    ((∀ t x : Q, FutureCausal (dilate 2 t x).1 (dilate 2 t x).2 ↔ FutureCausal t x) ∧
      squaredInterval (dilate 2 1 0).1 (dilate 2 1 0).2 ≠ squaredInterval 1 0) ∧
    ((∀ t x : Q, (0 ≤ t ∧ 0 ≤ quarticConeReadout t x) ↔ FutureCausal t x) ∧
      Normalized (5 / 3) (4 / 3) ∧
      quarticConeReadout (boost (5 / 3) (4 / 3) 1 0).1 (boost (5 / 3) (4 / 3) 1 0).2 ≠
        quarticConeReadout 1 0) := by
  refine ⟨fun A B C t x h1 h2 hc => quad11_calibrated_eq_squaredInterval h1 h2 hc t x, ?_, ?_⟩
  · exact ⟨dilate_cone_iff (by decide +kernel), by decide +kernel⟩
  · exact ⟨quarticConeReadout_same_future_cone, quarticConeReadout_not_boost_invariant.1,
      quarticConeReadout_not_boost_invariant.2.2.2⟩

#print axioms nullCone_one_one
#print axioms nullCone_one_neg_one
#print axioms not_nullCone_one_zero
#print axioms null_image_four_branch_iff
#print axioms null_ray_pair_linear_iff
#print axioms interval_lin2_null_keeping
#print axioms null_keeping_linear_iff
#print axioms future_cone_keeping_of_lorentz_dilate
#print axioms quad11_null_iff
#print axioms quad11_unique_calibrated
#print axioms quad11_calibrated_eq_squaredInterval
#print axioms dilate_two_cone_countermodel
#print axioms quarticConeReadout_factor
#print axioms quarticConeReadout_null_iff
#print axioms quarticConeReadout_same_future_cone
#print axioms quarticConeReadout_not_boost_invariant
#print axioms owe10600_interval_calibration_summary

end WitnessedDifference.ConeIntervalCalibration
