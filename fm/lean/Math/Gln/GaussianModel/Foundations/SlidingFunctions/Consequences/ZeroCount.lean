import Gln.GaussianModel.Foundations.Zeros.EulerProduct.Laplace
import Gln.GaussianModel.Foundations.Zeros.EulerProduct.OrderOne

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Consequences
open Complex Filter Topology Set Zeros Zeros.LFun
variable {a : ℝ → ℂ} {d : ℝ} {r : ℂ} {n : ℝ → ℕ}

theorem dist_arch_le (m : Measurable a) (b : ∀ ξ, ‖a ξ‖ ≤ d) (k : ℕ) {x : ℝ} {u v : ℂ} (one : 1 ≤ x) (hu : 1 / 2 + x ≤ u.re) (hv : 1 / 2 + x ≤ v.re)
    (l : dist u v ≤ 2 ^ k * x) : dist (arch k1 a u) (arch k1 a v) ≤ (4 * k + 2) * d := by
  have := (norm_nonneg _).trans (b 0)
  have step {x : ℝ} {u v : ℂ} (one : 1 ≤ x) (hu : 1 / 2 + x ≤ u.re) (hv : 1 / 2 + x ≤ v.re) (l : dist u v ≤ x) :
      dist (arch k1 a u) (arch k1 a v) ≤ 2 * d := by
    rw [dist_eq_norm] at *
    grw [(convex_halfSpace_re_ge (1 / 2 + x)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := d / (x / 2)) (f := arch k1 a)
      (fun (s : ℂ) (h : _ ≤ s.re) => (hasDerivAt_archimedean_k1 m b (by linarith)).hasDerivWithinAt)
      (fun (s : ℂ) (h : _ ≤ s.re) => (norm_archimedean_k2_le b (by linarith)).trans (by gcongr; linarith)) hv hu, l]
    exact le_of_eq (by field_simp)
  induction k generalizing x u v with
  | zero => simpa using step one hu hv (by simpa using l)
  | succ k ih =>
    have side {u : ℂ} (h : 1 / 2 + x ≤ u.re) := step (v := u + x) one h (by simp; linarith) (by simp [abs_of_pos (one_pos.trans_le one)])
    grw [dist_triangle4 _ (arch k1 a (u + x)) (arch k1 a (v + x)), side hu, dist_comm _ (arch k1 a v), side hv,
      ih (x := 2 * x) (by linarith) (by simp; linarith) (by simp; linarith) (by simpa [pow_succ, mul_assoc] using l)]
    push_cast; linarith

theorem hasSum_poles (h : Sparse fun t => n t) (x t : ℝ) :
    HasSum (fun γ => n γ * (x / (x ^ 2 + (γ - t) ^ 2))) (poles (fun γ => n γ) (up ((1 / 2 + x : ℝ) + t * I)) * -I).re :=
  (hasSum_re ((h.summable_mul small_pole _).hasSum.mul_right (-I))).congr_fun fun γ => by simp [pole, up, normSq_apply]; left; ring

theorem exists_count (h : Zeta.Obeys a d r n) : ∃ C, ∀ (t : ℝ) (s : Finset ℝ), ∑ γ ∈ s, n γ / (1 + (γ - t) ^ 2) ≤ C * Real.log (2 + |t|) := by
  obtain ⟨B, e⟩ := h.formula.first
  have := (norm_nonneg _).trans (h.bound 0)
  obtain ⟨L, sum⟩ := (LSeriesSummable_of_abscissaOfAbsConv_lt_re (f := LSeries.logMul (logCoeff a)) (s := (1 / 2 + 1 : ℝ))
    (by rw [LSeries.abscissaOfAbsConv_logMul]; exact abscissa_lt h.bound (by norm_num))).norm
  have := sum.nonneg fun _ => norm_nonneg _
  have two := Real.log_pos one_lt_two
  set C := ‖r‖ * (2 + 2) + L + ‖arch k1 a (1 / 2 + 1 : ℝ)‖ + ‖B‖ + 6 * d with hC
  refine ⟨(C + 4 * d) / Real.log 2, fun t s => ?_⟩
  obtain ⟨k, lo, hi⟩ := exists_nat_pow_near (x := 2 + |t|) (by linarith [abs_nonneg t]) one_lt_two
  have inv {y : ℂ} (l : 2⁻¹ ≤ y.re) : ‖y⁻¹‖ ≤ 2 := by rw [norm_inv]; exact inv_le_of_inv_le₀ two_pos (l.trans (re_le_norm y))
  have near := dist_arch_le h.measurable h.bound (k + 1) (u := (1 / 2 + 1 : ℝ) + t * I) (v := (1 / 2 + 1 : ℝ)) le_rfl (by simp) (by simp) (by simp; linarith)
  have le := (sum_le_hasSum s (fun _ _ => by positivity) (hasSum_poles h.sparse 1 t)).trans (re_le_norm _)
  rw [e _ (by simp)] at le
  replace le := le.trans (norm_add_le_of_le (norm_add_le_of_le (norm_sub_le_of_le (norm_mul_le_of_le le_rfl (norm_add_le_of_le (inv (by simp)) (inv (by simp))))
    (tsum_of_norm_bounded sum (LSeries.norm_term_le_of_re_le_re _ (by simp)))) (norm_le_norm_add_const_of_dist_le near)) le_rfl)
  have l₁ : 1 ≤ Real.log (2 + |t|) / Real.log 2 := (one_le_div two).2 (by gcongr; simp)
  have l₂ : k ≤ Real.log (2 + |t|) / Real.log 2 := by rw [le_div_iff₀ two, ← Real.log_pow]; gcongr
  simp only [one_pow, mul_one_div, Nat.cast_succ] at le
  rw [div_mul_comm]
  nlinarith [show 0 ≤ C by positivity]

theorem count_le (h : Zeta.Obeys a d r n) : ∃ C, ∀ (t : ℝ) (s : Finset ℝ), (∀ γ ∈ s, |γ - t| ≤ 1) → ∑ γ ∈ s, (n γ : ℝ) ≤ C * Real.log (2 + |t|) := by
  obtain ⟨C, le⟩ := exists_count h
  refine ⟨2 * C, fun t s near => ?_⟩
  grw [mul_assoc, ← le t s, Finset.mul_sum]
  gcongr with γ m
  grw [(sq_le_one_iff_abs_le_one _).2 (near γ m)]; linarith

theorem exists_log_sq (h : Zeta.Obeys a d r n) : ∃ C, ∀ (K : ℕ) (s : Finset ℝ), ∑ γ ∈ s, n γ / ((1 + |γ|) * (1 + |γ| / 2 ^ K)) ≤ C * (K + 1) ^ 2 := by
  obtain ⟨C, le⟩ := h.formula.norm_poles_le
  have := (norm_nonneg _).trans (h.bound 0)
  refine ⟨5 * (|C| + 2 * d), fun K s => ?_⟩
  have term (γ : ℝ) : ((1 + |γ|) * (1 + |γ| / 2 ^ K))⁻¹ ≤ ∑ k ∈ .Iic K, 5 * (2 ^ k / ((2 ^ k) ^ 2 + γ ^ 2)) := by
    obtain ⟨k, m, l⟩ : ∃ k ≤ K, (2 ^ k) ^ 2 + |γ| ^ 2 ≤ 5 * 2 ^ k * ((1 + |γ|) * (1 + |γ| / 2 ^ K)) := by
      have p := abs_nonneg γ
      have q : 0 ≤ |γ| / 2 ^ K := by positivity
      obtain l | l := le_total |γ| 1
      · exact ⟨0, K.zero_le, by grw [← q]; norm_num [-sq_abs]; nlinarith⟩
      obtain ⟨k, lo, hi⟩ := exists_nat_pow_near l one_lt_two
      obtain m | m := le_total k K
      · exact ⟨k, m, by grw [← q]; rw [pow_succ] at hi; nlinarith [pow_pos (two_pos (α := ℝ)) k]⟩
      · grw [← m] at lo
        · exact ⟨K, le_rfl, by field_simp; nlinarith [pow_pos (two_pos (α := ℝ)) K]⟩
        · norm_num
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_Iic.2 m))
    rw [← mul_div_assoc, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]; simpa using l
  calc (_ : ℝ) ≤ ∑ γ ∈ s, (n γ : ℝ) * ∑ k ∈ .Iic K, 5 * (2 ^ k / ((2 ^ k) ^ 2 + γ ^ 2)) := by gcongr with γ; grw [← term]; rfl
    _ = ∑ k ∈ .Iic K, 5 * ∑ γ ∈ s, n γ * (2 ^ k / ((2 ^ k) ^ 2 + (γ - 0) ^ 2)) := by
      simp only [Finset.mul_sum, sub_zero, mul_left_comm (5 : ℝ)]; exact Finset.sum_comm
    _ ≤ ∑ k ∈ .Iic K, 5 * ((|C| + 2 * d) * (K + 1)) := by
      gcongr with k m
      grw [sum_le_hasSum s (fun _ _ => by positivity) (hasSum_poles h.sparse (2 ^ k) 0), re_le_norm, ofReal_zero, zero_mul, add_zero, le, Finset.mem_Iic.1 m]
      nlinarith [le_abs_self C, show 0 ≤ |C| * K by positivity]
    _ = _ := by simp; ring

end GaussianFoundations.SlidingFunctions.Consequences
