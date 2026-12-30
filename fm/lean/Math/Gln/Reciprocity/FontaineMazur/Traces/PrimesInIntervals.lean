import Gln.Reciprocity.FontaineMazur.Traces.Model
import Gln.Reciprocity.FontaineMazur.Primes.Main

open Finset Filter Real

namespace FontaineMazurTheory.Traces.Window

variable {s t : Finset ℕ} {w X : ℝ}

theorem subset_between : window w X ⊆ Primes.between X (exp w * X) := fun _ h =>
  have h := mem_window.1 h
  Primes.mem_between.2 ⟨h.1, h.2.1, h.2.2.le⟩

theorem weight_nonneg (s : Finset ℕ) : 0 ≤ weight s := sum_nonneg fun _ _ => by positivity

theorem weight_mono (h : s ⊆ t) : weight s ≤ weight t :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity

theorem weight_le_four (hw : w ≤ 1) (hX : 0 < X) : weight (window w X) ≤ 4 :=
  Primes.sum_weight_le_four hX (subset_between.trans (by gcongr))

theorem abs_weight_sub_le : ∃ C : ℕ, ∀ {Λ w X : ℝ}, 2 ≤ Λ → Λ ^ C ≤ X → 0 ≤ w →
    |weight (window w X) - w| ≤ Λ⁻¹ := by
  obtain ⟨A, hA, upper⟩ := Primes.hasDensity_one.sum_le
  obtain ⟨B, hB, lower⟩ := Primes.hasDensity_one.le_sum
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (A + B) one_lt_two
  refine ⟨(n + 1) * 20, fun {Λ w X} hΛ large hw => ?_⟩
  have hX : 0 < X := lt_of_lt_of_le (by positivity) large
  have le : X ≤ exp w * X := le_mul_of_one_le_left hX.le (one_le_exp hw)
  have a := upper _ _ _ hX le subset_between
  have b := lower (window w X) _ _ hX le fun p hp h h' => mem_window.2 ⟨hp, h.le, h'⟩
  simp only [mul_one, one_mul, mul_div_cancel_right₀ _ hX.ne', log_exp] at a b
  have root : Λ ^ (n + 1) ≤ X ^ (1 / 20 : ℝ) := by
    rw [one_div, le_rpow_inv_iff_of_pos (by positivity) hX.le (by norm_num)]
    rw [pow_mul] at large
    exact_mod_cast large
  have small : (A + B) * X ^ (-(1 / 20) : ℝ) ≤ Λ⁻¹ :=
    calc _ ≤ Λ ^ n * (Λ ^ (n + 1))⁻¹ := by
          rw [rpow_neg hX.le]
          gcongr
          exact hn.le.trans (by gcongr)
      _ = _ := by field_simp; ring
  have := rpow_pos_of_pos hX (-(1 / 20))
  rw [weight, abs_le]
  constructor <;> nlinarith

end FontaineMazurTheory.Traces.Window
