import Mathlib

open Real Filter

namespace FontaineMazurTheory.Boxes.Mean

theorem eventually_rpow_le (C : ℝ) {a b θ : ℝ} (lt : a < b) (pos : 0 < θ) :
    ∀ᶠ t : ℕ in atTop, C * (t : ℝ) ^ a ≤ θ * (t : ℝ) ^ b := by
  filter_upwards [((tendsto_rpow_atTop (sub_pos.2 lt)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (C / θ), eventually_gt_atTop 0] with t h ht
  have ht : (0 : ℝ) < t := by exact_mod_cast ht
  rwa [Function.comp, rpow_sub ht, div_le_div_iff₀ pos (by positivity), mul_comm _ θ] at h

theorem eventually_le_mul (C : ℝ) {θ : ℝ} (pos : 0 < θ) : ∀ᶠ t : ℕ in atTop, C ≤ θ * t := by
  simpa using eventually_rpow_le C zero_lt_one pos

theorem eventually_pow_le_exp (D : ℝ) (C : ℕ) :
    ∀ᶠ t : ℕ in atTop, (D * t) ^ C ≤ exp ((t : ℝ) ^ (1 / 32 : ℝ)) := by
  filter_upwards [((tendsto_exp_div_pow_atTop (32 * C)).comp ((tendsto_rpow_atTop
    (by norm_num : (0 : ℝ) < 1 / 32)).comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop (D ^ C),
    eventually_gt_atTop 0] with t h ht
  have ht : (0 : ℝ) < t := by exact_mod_cast ht
  have : ((t : ℝ) ^ (1 / 32 : ℝ)) ^ 32 = t := by rw [← rpow_mul_natCast ht.le]; norm_num
  simp only [Function.comp, pow_mul, this] at h
  rwa [le_div_iff₀ (by positivity), ← mul_pow] at h

def Null (f : ℕ → ℝ) : Prop := ∀ θ > 0, ∀ᶠ t in atTop, f t ≤ θ * √t

namespace Null

variable {f g : ℕ → ℝ} {C : ℝ}

theorem mono (h : Null g) (le : ∀ᶠ t in atTop, f t ≤ g t) : Null f := fun θ pos =>
  (le.and (h θ pos)).mono fun _ h => h.1.trans h.2

theorem rpow (C : ℝ) {a : ℝ} (lt : a < 1 / 2) : Null fun t => C * (t : ℝ) ^ a := fun θ pos => by
  simpa only [sqrt_eq_rpow] using eventually_rpow_le C lt pos

theorem const (C : ℝ) : Null fun _ => C := by simpa using rpow C (a := 0) (by norm_num)

theorem add (hf : Null f) (hg : Null g) : Null fun t => f t + g t := fun θ pos => by
  filter_upwards [hf _ (half_pos pos), hg _ (half_pos pos)] with t _ _
  linarith

theorem const_mul (h : Null f) (hC : 0 ≤ C) : Null fun t => C * f t := fun θ pos => by
  obtain ⟨ε, hε, lt⟩ := exists_pos_mul_lt pos C
  filter_upwards [h ε hε] with t le
  grw [le, ← mul_assoc, lt]

theorem sum {ι : Type} (s : Finset ι) {f : ι → ℕ → ℝ} (h : ∀ i, Null (f i)) :
    Null fun t => ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact const 0
  | insert i s new ih => simpa only [Finset.sum_insert new] using (h i).add ih

theorem eventually_mul_le (h : Null f) {θ : ℝ} (pos : 0 < θ) : ∀ᶠ t : ℕ in atTop, √t * f t ≤ θ * t := by
  filter_upwards [h θ pos] with t le
  grw [le, mul_left_comm, mul_self_sqrt t.cast_nonneg]

theorem sqrt (h : Null f) : Null fun t => √(√t * f t) := fun θ pos => by
  filter_upwards [h.eventually_mul_le (pow_pos pos 2)] with t le
  rwa [sqrt_le_left (by positivity), mul_pow, sq_sqrt t.cast_nonneg]

theorem of_sq_le (h : Null g) (le : ∀ᶠ t : ℕ in atTop, f t ^ 2 ≤ √t * g t) : Null f :=
  h.sqrt.mono (le.mono fun _ => le_sqrt_of_sq_le)

theorem sqrt_rpow (C : ℝ) {a : ℝ} (lt : a < 1) : Null fun t => √(C * (t : ℝ) ^ a) := fun θ pos => by
  filter_upwards [eventually_rpow_le C lt (pow_pos pos 2)] with t le
  rw [rpow_one] at le
  rwa [sqrt_le_left (by positivity), mul_pow, sq_sqrt t.cast_nonneg]

theorem flat (C : ℝ) : Null fun t => 60 * (t : ℝ) ^ (1 / 32 : ℝ) * √(C * (t : ℝ) ^ (7 / 8 : ℝ)) :=
  (rpow (60 * √C) (a := 1 / 32 + 7 / 8 * (1 / 2)) (by norm_num)).mono (.of_forall fun t => by
    rw [sqrt_mul' _ (by positivity), rpow_add' t.cast_nonneg (by norm_num), rpow_mul t.cast_nonneg,
      ← sqrt_eq_rpow]
    linarith)

end Null

end FontaineMazurTheory.Boxes.Mean
