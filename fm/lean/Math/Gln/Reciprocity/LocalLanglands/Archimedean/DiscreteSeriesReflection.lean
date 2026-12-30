import Gln.Reciprocity.LocalLanglands.Archimedean.GammaDivisor

open Filter Complex
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace LocalLanglandsTheory.Gamma

theorem reflect (a : ℕ) (ha : a < 2) (w : ℂ) (hw : ∀ n : ℕ, w ≠ -n) :
    (Gammaℝ (1 - w + a))⁻¹ = Gammaℂ w * cos (Real.pi * (w - a) / 2) * (Gammaℝ (w + a))⁻¹ := by
  interval_cases a
  · simpa using inv_Gammaℝ_one_sub hw
  · have e : 1 - w + ((1 : ℕ) : ℂ) = 2 - w := by push_cast; ring
    have e' : Real.pi * (w - ((1 : ℕ) : ℂ)) / 2 = Real.pi * w / 2 - Real.pi / 2 := by push_cast; ring
    rw [e, e', cos_sub_pi_div_two, Nat.cast_one]
    exact inv_Gammaℝ_two_sub hw

theorem cos_sub_nat (x : ℂ) (m : ℕ) : cos (x - m * Real.pi) = (-1) ^ m * cos x := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : x - ((m + 1 : ℕ) : ℂ) * Real.pi = x - m * Real.pi - Real.pi := by push_cast; ring
    rw [e, cos_sub_pi, ih]
    ring

theorem ne_R {w : ℂ} (hw : ∀ n : ℤ, w ≠ n) : Gammaℝ w ≠ 0 := fun h => by
  obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.1 h
  exact hw (-(2 * n)) (by push_cast; exact hn)

theorem pair (a b m : ℕ) (ha : a < 2) (hb : b < 2) (w v : ℂ) (hv : v = a + b + 2 * m - w) (hw : ∀ n : ℤ, w ≠ n) :
    (I ^ a * (Gammaℝ (w + a))⁻¹ / (Gammaℝ (1 - w + a))⁻¹) * (I ^ b * (Gammaℝ (1 - v + b))⁻¹ / (Gammaℝ (v + b))⁻¹) =
      I ^ (a + b + 2 * m) * (Gammaℂ w)⁻¹ / (Gammaℂ v)⁻¹ := by
  have h1 : Gammaℝ (w + a) ≠ 0 := ne_R fun n h => hw (n - a) (by push_cast; linear_combination h)
  have h2 : Gammaℝ (1 - w + a) ≠ 0 := ne_R fun n h => hw (1 + a - n) (by push_cast; linear_combination -h)
  have h3 : Gammaℝ (v + b) ≠ 0 := ne_R fun n h => hw (a + b + 2 * m + b - n) (by push_cast; linear_combination hv - h)
  have r1 := reflect a ha w fun n h => hw (-n) (by push_cast; exact h)
  have r2 := reflect b hb v fun n h => hw (a + b + 2 * m + n) (by push_cast; linear_combination hv - h)
  have e : Real.pi * (v - b) / 2 = -(Real.pi * (w - a) / 2 - m * Real.pi) := by rw [hv]; ring
  rw [e, cos_neg, cos_sub_nat] at r2
  have h4 := inv_ne_zero h2
  rw [r1] at h4
  have h5 := left_ne_zero_of_mul h4
  have h6 := left_ne_zero_of_mul h5
  have h7 := right_ne_zero_of_mul h5
  rw [r1, r2, pow_add, pow_add, pow_mul, I_sq, div_inv_eq_mul (_ * (Gammaℂ w)⁻¹)]
  generalize cos (Real.pi * (w - a) / 2) = c at h7 ⊢
  generalize Gammaℝ (w + a) = x at h1 ⊢
  generalize Gammaℝ (v + b) = y at h3 ⊢
  field_simp

theorem off_int (c : ℂ) : ∀ᶠ s in codiscrete ℂ, ∀ n : ℤ, s + c ≠ n := by
  have hd : Differentiable ℂ fun s : ℂ => sin (Real.pi * (s + c)) := by fun_prop
  have ha : AnalyticOnNhd ℂ (fun s : ℂ => sin (Real.pi * (s + c))) Set.univ := fun s _ => hd.analyticAt s
  have h := ha.preimage_zero_mem_codiscrete (x := 1 / 2 - c) (by
    have e : Real.pi * (1 / 2 - c + c) = (Real.pi : ℂ) / 2 := by ring
    simp only [e, sin_pi_div_two]
    exact one_ne_zero)
  filter_upwards [h] with s hs n hn
  refine hs ?_
  show sin (Real.pi * (s + c)) = 0
  rw [hn, mul_comm, sin_int_mul_pi]

end LocalLanglandsTheory.Gamma

namespace LocalLanglandsTheory
theorem s_gamma : St_gamma := by
  refine ⟨Gamma.strip, Gamma.unique, fun s => by rw [← mul_inv, Gammaℝ_mul_Gammaℝ_add_one], fun h e u => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, h + 1 = (h + 1 + e) % 2 + e % 2 + 2 * m := ⟨(h + 1 - (h + 1 + e) % 2 - e % 2) / 2, by omega⟩
  have ha : (h + 1 + e) % 2 < 2 := by omega
  have hb : e % 2 < 2 := by omega
  generalize (h + 1 + e) % 2 = a at *
  generalize e % 2 = b at *
  have hc : (h : ℂ) + 1 = a + b + 2 * m := by exact_mod_cast hm
  filter_upwards [Gamma.off_int (u + h / 2)] with s hs
  have p := Gamma.pair a b m ha hb (s + (u + h / 2)) (1 - s - (u - h / 2)) (by linear_combination hc) hs
  have e1 : 1 - (s + (u + h / 2)) = 1 - s - (u + h / 2) := by ring
  have e2 : 1 - (1 - s - (u - h / 2)) = s + (u - h / 2) := by ring
  have e3 : s + u + h / 2 = s + (u + h / 2) := by ring
  have e4 : 1 - s - u + h / 2 = 1 - s - (u - h / 2) := by ring
  rw [e1, e2, ← hm] at p
  rw [e3, e4]
  exact p
end LocalLanglandsTheory
