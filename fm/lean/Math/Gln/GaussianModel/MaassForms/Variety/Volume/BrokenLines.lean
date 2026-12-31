import Mathlib

namespace Maass.Varieties.Volume

variable {α : Type} {s : Finset α} {c L : α → ℝ} {k : ℕ} {a b u : ℝ}

theorem tangent (k : ℕ) (p : 0 ≤ a) (q : 0 ≤ b) : a ^ (k + 1) + (k + 1) * a ^ k * (b - a) ≤ b ^ (k + 1) := by
  simpa using pow_add_mul_le_add_pow (b := b - a) p (by linarith) (k + 1)

theorem exists_root (k : ℕ) (p : 0 < u) : ∃ r, 0 < r ∧ r ^ (k + 1) = u := ⟨_, Real.rpow_pos_of_pos p _, Real.rpow_inv_natCast_pow p.le k.add_one_ne_zero⟩

structure Under (k : ℕ) (s : Finset α) (c L : α → ℝ) : Prop where
  nonneg : ∀ j ∈ s, 0 ≤ c j ∧ 0 ≤ L j
  le : ∀ r, 0 ≤ r → ∑ j ∈ s, c j * min (r ^ k) (L j) ≤ r

theorem Under.sum_nonneg (h : Under k s c L) (p : 0 ≤ u) : 0 ≤ ∑ j ∈ s, c j * min u (L j) :=
  Finset.sum_nonneg fun j m => mul_nonneg (h.1 j m).1 (le_min p (h.1 j m).2)

theorem Under.pow_le (h : Under (k + 1) s c L) (p : 0 ≤ u) : (∑ j ∈ s, c j * min u (L j)) ^ (k + 1) ≤ u := by
  have e := Real.rpow_inv_natCast_pow p k.add_one_ne_zero
  have := h.2 _ (Real.rpow_nonneg p ((k + 1 : ℕ) : ℝ)⁻¹)
  rw [e] at this
  exact (pow_le_pow_left₀ (h.sum_nonneg p) this _).trans_eq e

theorem exists_chord (k : ℕ) (p : 0 ≤ a) (l : a < b) : ∃ c d, 0 ≤ c ∧ 0 < d ∧ Under (k + 1) .univ ![c, d] ![a ^ (k + 1), b ^ (k + 1)] ∧
    (c + d) * a ^ (k + 1) = a ∧ c * a ^ (k + 1) + d * b ^ (k + 1) = b ∧ d * ((k + 1) * a ^ k) ≤ 1 ∧ 1 ≤ d * ((k + 1) * b ^ k) := by
  have q := p.trans l.le
  have lt := sub_pos.2 (pow_lt_pow_left₀ l p k.add_one_ne_zero)
  obtain ⟨d, d0, e⟩ : ∃ d, 0 < d ∧ d * (b ^ (k + 1) - a ^ (k + 1)) = b - a := ⟨_, div_pos (sub_pos.2 l) lt, div_mul_cancel₀ _ lt.ne'⟩
  have low : d * ((k + 1) * a ^ k) ≤ 1 := le_of_mul_le_mul_right (by linarith [mul_le_mul_of_nonneg_left (tangent k p q) d0.le]) (sub_pos.2 l)
  have high : 1 ≤ d * ((k + 1) * b ^ k) := le_of_mul_le_mul_right (by linarith [mul_le_mul_of_nonneg_left (tangent k q p) d0.le]) (sub_pos.2 l)
  obtain ⟨c, c0, f⟩ : ∃ c, 0 ≤ c ∧ (c + d) * a ^ (k + 1) = a := by
    obtain rfl | p := p.eq_or_lt
    · exact ⟨0, by simp⟩
    have : 0 ≤ d * k * a ^ k := by positivity
    exact ⟨(1 - d * a ^ k) / a ^ k, div_nonneg (by linarith) (by positivity), by field_simp; ring⟩
  refine ⟨c, d, c0, d0, ⟨by simp [c0, d0.le, p, q], fun r r0 => ?_⟩, f, by linarith, low, high⟩
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  obtain o | o := lt_or_ge r a
  · rw [min_eq_left (by gcongr), min_eq_left (by gcongr; linarith)]
    refine le_of_mul_le_mul_right ?_ (r0.trans_lt o)
    have : (c + d) * a * r * r ^ k ≤ (c + d) * a * r * a ^ k := by gcongr
    linear_combination this + r * f
  rw [min_eq_right (by gcongr)]
  obtain o' | o' := le_total b r
  · rw [min_eq_right (by gcongr)]; linarith
  rw [min_eq_left (by gcongr)]
  refine le_of_mul_le_mul_right ?_ (sub_pos.2 l)
  have u := mul_le_mul_of_nonneg_left (tangent k r0 p) (mul_nonneg d0.le (sub_nonneg.2 o'))
  have v := mul_le_mul_of_nonneg_left (tangent k r0 q) (mul_nonneg d0.le (sub_nonneg.2 o))
  linear_combination u + v + (r - a) * e + (b - a) * f

theorem under_single (k : ℕ) (p : 0 < b) : Under (k + 1) {()} (fun _ => (b ^ k)⁻¹) fun _ => b ^ (k + 1) := by
  refine ⟨fun _ _ => ⟨by positivity, by positivity⟩, fun r r0 => ?_⟩
  rw [Finset.sum_singleton, inv_mul_le_iff₀ (by positivity), pow_succ, pow_succ]
  obtain o | o := le_total r b
  exacts [min_le_of_left_le (by gcongr), min_le_of_right_le (by gcongr)]

end Maass.Varieties.Volume
