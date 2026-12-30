import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

namespace RankTwoForms.Lift.Near

theorem exists_large_ratio {α : Type*} {f g h k : α → ℝ} {Ratio : ℝ → α → Prop} {e τ : ℝ} (top : α) (e0 : 0 < e) (e1 : e ≤ 1) (t0 : 0 ≤ τ) (t1 : τ ≤ 1)
    (f0 : ∀ X, 0 ≤ f X) (k0 : k top = 0) (f1 : f top ≤ 1 + e) (g1 : g top ≤ 1 + e) (low : ∀ X, 1 - e - k X ≤ h X)
    (base : ∀ X, ∀ l > 0, Ratio l X → h X ≤ l * g X)
    (step : ∀ X, ∀ l > 0, ∃ Y, Ratio l Y ∧ k X ≤ k Y ∧ g Y ≤ g X ∧ f Y + l * (k Y - k X) ≤ f X ∧ ∀ l' > 0, Ratio l' X → h X - h Y ≤ l' * (g X - g Y)) :
    ∃ X, (∃ l ≤ 1 + τ, Ratio l X) ∧ τ ^ 2 * k X ≤ 32 * e := by
  have key (n : ℕ) : ∀ l X, l = 1 / 2 + n * e → l ≤ 4 → Ratio l X → ∃ Y, (∃ l ≤ 1 + τ, Ratio l Y) ∧ (l ≤ 1 + τ → Y = X) ∧ k X ≤ k Y ∧
      2 * (1 - e - k X) + (h X - (1 - e - k X)) / l + τ ^ 2 / 4 * (k Y - k X) ≤ (1 + 2 * e) * f X + g X := by
    induction n with
    | zero =>
      rintro l X eq - r
      obtain rfl : l = 1 / 2 := by simpa using eq
      exact ⟨X, ⟨_, by linarith, r⟩, fun _ => rfl, le_rfl, by linarith [base X _ one_half_pos r, f0 X, mul_nonneg e0.le (f0 X)]⟩
    | succ n ih =>
      intro l' X eq four r
      have half : 1 / 2 ≤ 1 / 2 + n * e := le_add_of_nonneg_right (by positivity)
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc] at eq
      generalize 1 / 2 + n * e = l at *
      have l0 : 0 < l := by linarith
      have l0' : 0 < l' := by linarith
      obtain ⟨Y, r', le, -, a, b⟩ := step X l l0
      obtain ⟨Z, z, -, le', c⟩ := ih l Y rfl (by linarith) r'
      have b := (div_le_iff₀' l0').2 (b l' l0' r)
      have d := div_le_div_of_nonneg_left (sub_nonneg.2 (low Y)) l0 (show l ≤ l' by linarith)
      have main {γ} (s : γ * l' ≤ (l' - 1) ^ 2) :
          2 * (1 - e - k X) + (h X - (1 - e - k X)) / l' + τ ^ 2 / 4 * (k Z - k Y) + γ * (k Y - k X) ≤ (1 + 2 * e) * f X + g X := by
        have s : γ + 2 - l' ≤ 1 / l' := (le_div_iff₀ l0').2 (by linarith)
        have s : γ + 2 ≤ (1 + 2 * e) * l + 1 / l' := by nlinarith only [s, eq, half, e0]
        linear_combination c + b + d + (1 + 2 * e) * a + mul_le_mul_of_nonneg_right s (sub_nonneg.2 le)
      by_cases s : l' ≤ 1 + τ
      · exact ⟨X, ⟨_, s, r⟩, fun _ => rfl, le_rfl, by
          linarith [main (γ := 0) (by simpa using sq_nonneg _), mul_nonneg (sq_nonneg τ) (sub_nonneg.2 le')]⟩
      · exact ⟨Z, z, fun x => (s x).elim, le.trans le', by
          linarith [main (γ := τ ^ 2 / 4) (by nlinarith only [not_le.1 s, four, t0, sq_nonneg τ])]⟩
  obtain ⟨n, lo, hi⟩ : ∃ n : ℕ, 3 ≤ 1 / 2 + n * e ∧ 1 / 2 + n * e ≤ 4 := by
    have a := (div_le_iff₀ e0).1 (Nat.le_ceil (5 / 2 / e))
    have b := (lt_div_iff₀ e0).1 (sub_lt_iff_lt_add.2 (Nat.ceil_lt_add_one (show 0 ≤ 5 / 2 / e by positivity)))
    exact ⟨⌈5 / 2 / e⌉₊, by linarith, by linarith⟩
  obtain ⟨X, r, le, a, b, -⟩ := step top (1 / 2 + n * e) (by positivity)
  obtain ⟨Y, y, -, -, c⟩ := key n _ X rfl hi r
  rw [k0] at le b
  have d := div_nonneg (sub_nonneg.2 (low X)) (show 0 ≤ 1 / 2 + n * e by positivity)
  have b : f X + 3 * k X ≤ 1 + e := by nlinarith only [b, lo, le, f1]
  exact ⟨Y, y, by linarith [mul_le_of_le_one_left le (pow_le_one₀ (n := 2) t0 t1), mul_le_mul_of_nonneg_left (show f X ≤ 2 by linarith) e0.le]⟩

end RankTwoForms.Lift.Near
