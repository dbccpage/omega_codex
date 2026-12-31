import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.MixingChain.LovaszExtension.WidthLowerBound
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.MixingChain.LovaszExtension.MixingWindows
namespace SteinbergRankThree.Isogeny.GaussianMixingBounds
open MeasureTheory Finset Filter Questions
open Maass.HardSubspace₂.Permutations (gauss)
open scoped BigOperators symmDiff

theorem exists_questions {γ : ℝ} (p : 0 < γ) (K : ℝ) : ∃ κ > (0 : ℝ), ∃ L > (0 : ℝ), ∃ C > 0, ∀ᶠ b : ℕ in atTop,
    ∀ (A : Type) [Fintype A] [Nonempty A] (ω : A → Matrix (Fin b) (Fin b) ℤ), IsCode ω →
      ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (Q : I → Set A), Fintype.card I ≤ 2 ^ (C * b) ∧ ∀ w d m : Set A → ℝ,
        IsWidth w → (∃ S, γ ≤ w S) → (∀ S, w S ≤ share S) → (∀ S, 0 ≤ d S ∧ d Sᶜ = d S) → (∀ S, w S ^ 2 ≤ d S * share S) →
        𝔼 i, d (Q i) ≤ K * C / b → m ∅ = 0 → m .univ = 0 → (∀ S, 0 ≤ m S) → (∀ S T, m S ≤ m T + share (S ∆ T)) →
        (∀ S, w S * √b / L - d S * b / L ^ 2 ≤ m S) → κ ≤ ∫ s, lovasz m (charge ω s) ∂gauss (Fin b ⊕ Fin b) := by
  obtain ⟨c, c0, lag⟩ := exists_width_le_integral_lovasz
  have := kurtosisBound_nonneg
  obtain ⟨e, e0, e1, small⟩ : ∃ e > (0 : ℝ), e ≤ 1 ∧ e * (2 + kurtosisBound + 115 * |K|) ≤ c * γ / 2 :=
    ⟨min 1 (c * γ / 2 / (2 + kurtosisBound + 115 * |K|)), by positivity, min_le_left .., (le_div_iff₀ (by positivity)).1 (min_le_right ..)⟩
  obtain ⟨j, levels, j1, fine⟩ := (((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually exists_levels).and ((eventually_ge_atTop 1).and
    (((tendsto_pow_const_div_const_pow_of_one_lt 5 one_lt_two).mul_const (17 / e ^ 5 * (2 + 2 * kurtosisBound))).eventually_le_const
      (u := c * γ / 4) (by rw [zero_mul]; positivity)))).exists
  have le : e / j ≤ e := div_le_self e0.le (by simpa)
  have n : (1 : ℝ) ≤ (2 ^ j : ℕ) := mod_cast Nat.one_le_two_pow
  refine ⟨c * γ / 4 / (17 / (e / j) ^ 5), by positivity, 17 / (e / j) ^ 5, by positivity, 23 * j, by omega, ?_⟩
  filter_upwards [eventually_gt_atTop 0, ((tendsto_self_mul_const_pow_of_lt_one (r := 1 / 4) (by simp) (by norm_num)).div_const (e / j)).eventually_le_const
    (u := e) (by simpa)] with b o rare A _ _ ω code
  obtain ⟨F, few, levels⟩ := levels code o
  obtain ⟨I, _, _, Q, size, h⟩ := exists_estimate code o n (by positivity) (le.trans e1) levels
  refine ⟨I, ‹_›, ‹_›, Q, ?_, fun w d m width ⟨S, wide⟩ short even cauchy near empty whole pos lip mix => ?_⟩
  · exact (size.trans few).trans_eq (by ring)
  have h := h w d m ⟨width, short, even, cauchy, empty, whole, pos, mix⟩
  grw [← le_rounded width n, ← lag o code width S, ← wide, rounded_le code o n empty whole lip, near, le_abs_self K] at h
  have u : e / j * b * (5 * (|K| * (23 * j : ℕ) / b)) = 115 * e * |K| := by push_cast; field
  have v : 17 / (e / j) ^ 5 * ((2 + 2 * kurtosisBound) / (2 ^ j : ℕ)) ≤ c * γ / 4 := fine.trans_eq' (by push_cast; field)
  rw [div_le_iff₀' (by positivity)]; rw [u, mul_add, div_mul_eq_mul_div (b : ℝ)] at h
  linarith [mul_le_mul_of_nonneg_right le this]
