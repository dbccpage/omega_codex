import Gln.GaussianModel.RankTwo.Automorphic.Covers.Defs
import Gln.GaussianModel.RankTwo.Automorphic.Covers.Conductor.LogarithmicDerivative
import Gln.GaussianModel.RankTwo.Automorphic.Twists.StripGrowth
import Gln.GaussianModel.RankTwo.Automorphic.Twists.RiemannImpliesLindelof

noncomputable section
namespace Automorphic.Twists
open Complex Set Filter GaussianFoundations.Zeros.LFun GaussianFoundations.Motives.Conductors ComplexConjugate
open scoped Real
variable {a : ℝ → ℂ} {d : ℕ} {r : ℝ} {s : ℂ} {Λ : ℂ → ℂ}

theorem norm_logSeries (b : ∀ ξ, ‖a ξ‖ ≤ d) (k : ℕ) (l : (k + 2 : ℕ) ≤ s.re) : ‖LSeries (logCoeff a) s‖ ≤ d * 3 / 2 ^ k := by
  refine (tsum_of_norm_bounded ((hasSum_zeta_two.mul_left (d : ℝ)).div_const (2 ^ k)) fun n => ?_).trans (by grw [Real.pi_le_four]; gcongr; norm_num)
  obtain rfl | rfl | i : n = 0 ∨ n = 1 ∨ 2 ≤ n := by omega
  · simp
  · simp [logCoeff]; positivity
  have j : (2 : ℝ) ≤ n := mod_cast i
  have : ‖logCoeff a n‖ ≤ 1 * d := norm_mul_le_of_le ((Complex.norm_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))).trans_le
    (div_le_one_of_le₀ ArithmeticFunction.vonMangoldt_le_log (by positivity))) (b _)
  simp only [show n ≠ 0 by omega, LSeries.norm_term_eq, reduceIte]
  calc _ ≤ 1 * d / (n : ℝ) ^ ((k + 2 : ℕ) : ℝ) := by gcongr; linarith
    _ = d * (1 / n ^ 2 : ℝ) / n ^ k := by rw [Real.rpow_natCast]; ring
    _ ≤ _ := by gcongr

section
variable (m : Measurable a) (b : ∀ ξ, ‖a ξ‖ ≤ d)
include m b

theorem norm_arch_one_sub_le {z : ℂ} (l : 1 / 4 ≤ s.re) (l' : 1 / 4 ≤ z.re) : ‖arch k1 a s - arch k1 a z‖ ≤ 64 * d * ‖s - z‖ := by
  refine (convex_halfSpace_re_ge (1 / 4)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s (h : _ ≤ re s) => (hasDerivAt_archimedean_k1 m b (by linarith)).hasDerivWithinAt) (fun s h => ?_) l' l
  refine (Conductor.norm_integral_decay (σ := 1 / 8) (M := d * 8) (by simp) ((MeasureTheory.ae_restrict_mem measurableSet_Ioi).mono fun ξ p => ?_)).trans_eq (by ring)
  grw [norm_mul, b, norm_k2_le p h, show 1 + ξ ≤ 8 * rexp (ξ / 8) by linarith [Real.add_one_le_exp (ξ / 8)], mul_assoc 8, ← Real.exp_add]
  ring_nf; rfl

theorem norm_arch_one_le_log (l : s.re ∈ Icc (1 / 4) 5) : ‖arch k1 a s‖ ≤ 100 * d * Real.log (7 * (1 + |s.im|)) := by
  have := abs_nonneg s.im
  have one : 1 ≤ Real.log (7 * (1 + |s.im|)) := (Real.le_log_iff_exp_le (by positivity)).2 (by linarith [Real.exp_one_lt_d9])
  grw [norm_le_norm_add_norm_sub' _ (arch k1 a (s + 1)), norm_arch_one_sub_le m b l.1 (by simp; linarith [l.1]),
    Conductor.norm_arch_le_mul_log m b (R := 7 * (1 + |s.im|)) (by simp; linarith [l.1]) (by linarith)]
  · simp; nlinarith [d.cast_nonneg (α := ℝ)]
  grw [norm_add_le, norm_one, norm_le_abs_re_add_abs_im, abs_of_nonneg (by linarith [l.1])]; linarith [l.2]

theorem norm_arch_zero_le_sq (l : 1 / 4 ≤ s.re) : ‖arch k0 a s‖ ≤ 64 * d * ‖s - 1‖ ^ 2 := by
  have z : arch k0 a 1 = 0 ∧ arch k1 a 1 = 0 := by simp [arch, k0, k1]
  have := ((convex_halfSpace_re_ge (1 / 4)).inter (convex_closedBall 1 (dist s 1))).norm_image_sub_le_of_norm_hasDerivWithin_le (x := 1) (y := s)
    (C := 64 * d * dist s 1) (fun s h => (hasDerivAt_archimedean_k0 m b (by linarith [h.1.out])).hasDerivWithinAt)
    (fun w h => by grw [← Metric.mem_closedBall.1 h.2, dist_eq_norm, ← norm_arch_one_sub_le m b h.1 (by norm_num), z.2, sub_zero]) (by norm_num) ⟨l, by simp⟩
  rwa [z.1, sub_zero, dist_eq_norm, mul_assoc, ← sq] at this

theorem exp_norm_arch_zero_sub_le (l : s.re ∈ Icc (1 / 4) 2) {h : ℝ} (i : h ∈ Icc 0 3) : rexp ‖arch k0 a (s + h) - arch k0 a s‖ ≤ (7 * (1 + |s.im|)) ^ (300 * d) := by
  have := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun x : ℝ => arch k0 a (s + x)) (C := 100 * d * Real.log (7 * (1 + |s.im|)))
    (fun x i => ((hasDerivAt_archimedean_k0 m b (by simp; linarith [l.1, i.1])).comp_const_add s x).comp_ofReal.hasDerivWithinAt)
    (fun x i => by simpa using norm_arch_one_le_log m b (s := s + x) (by simp; constructor <;> linarith [l.1, l.2, i.1, i.2])) h i
  have p : 0 ≤ Real.log (7 * (1 + |s.im|)) := Real.log_nonneg (by linarith [abs_nonneg s.im])
  rw [ofReal_zero, add_zero] at this
  grw [← Real.le_log_iff_exp_le (by positivity), this, i.2]; simp; linarith

end

def finite (a : ℝ → ℂ) (r : ℝ) (Λ : ℂ → ℂ) (s : ℂ) : ℂ := Λ s / exp (arch k0 a s + r * s)

theorem finite_eq (h : Completed a r 0 Λ) (l : 1 < s.re) : finite a r Λ s = exp (LSeries (logCoeff a) s) := by simp [finite, h.eq s l, logLocalFactorProduct, ← exp_sub]

theorem differentiable_finite (h : Completed a r 0 Λ) (b : ∀ ξ, ‖a ξ‖ ≤ d) (p : 0 < s.re) : DifferentiableAt ℂ (finite a r Λ) s :=
  (h.entire s).div ((hasDerivAt_archimedean_k0 h.measurable b p).add (hasDerivAt_const_mul _)).differentiableAt.cexp (exp_ne_zero _)

theorem tame_quotient (h : Completed a r 0 Λ) (b : ∀ ξ, ‖a ξ‖ ≤ d) : Tame (fun s => Λ s * (Λ (s + 3))⁻¹) (-1) 2 := by
  obtain ⟨C, g⟩ := h.growth 1 one_pos
  have := h.entire
  refine .mul (.of_le this.differentiableOn |C| 1 fun s _ => by grw [g, ← le_abs_self C]; norm_num; gcongr; exacts [by simpa using (norm_nonneg _).trans (g 0), by simp])
    (.of_le (.inv (by fun_prop) fun s m z => by have := h.riemann _ z; simp at this; linarith [m.1]) 1 (259 * d + 3 * |r|) fun s m => ?_)
  rw [h.eq _ (by simp; linarith [m.1]), Multiset.map_zero, Multiset.prod_zero, one_mul, one_mul, ← exp_neg]
  grw [norm_exp_le_exp_norm, norm_neg, logLocalFactorProduct, norm_add₃_le, norm_logSeries b 0 (by simp; linarith [m.1]), norm_arch_zero_le_sq h.measurable b (by simp; linarith [m.1]),
    norm_mul, add_sub_assoc, norm_add_le, norm_add_le]
  norm_num
  linarith [show 0 ≤ ‖s‖ * (262 * d + 5 * |r| + ‖s‖ * (195 * d + 3 * |r|)) by positivity]

variable (d) in
theorem convexity : ∃ C ≥ 1, ∀ {a r Λ}, Completed a r 0 Λ → (∀ ξ, ‖a ξ‖ ≤ d) → ∀ s : ℂ, 1 / 4 ≤ s.re →
    ‖finite a r Λ s‖ ≤ C * rexp (6 * |r|) * (1 + |s.im|) ^ (600 * d) := by
  refine ⟨rexp (9 * d) * 392 ^ (300 * d), one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ (by simp)), fun {a r Λ} h b s l => ?_⟩
  have log {s : ℂ} (l : 2 ≤ s.re) := abs_le.1 ((abs_re_le_norm _).trans (norm_logSeries (s := s) b 0 (by simpa)))
  have eq {s : ℂ} (l : 2 ≤ s.re) : Λ s = exp (LSeries (logCoeff a) s + arch k0 a s + r * s) := by simp [h.eq s (by linarith), logLocalFactorProduct]
  have d₀ := d.cast_nonneg (α := ℝ)
  obtain u | u := le_total 2 s.re
  · grw [finite_eq h (by linarith), norm_exp, ← abs_nonneg r, ← abs_nonneg s.im, ← one_le_pow₀ (a := (392 : ℝ)) (by simp)]; simp; linarith [log u]
  have := (tame_quotient h b).phragmen (M := rexp (6 * d + 3 * |r|) * 7 ^ (300 * d)) (k := 300 * d) (by norm_num) (by positivity) (fun s e => ?_) s ⟨by linarith, u⟩
  · have l' : 2 ≤ (s + 3).re := by simp; linarith
    have le : ‖Λ (s + 3) / exp (arch k0 a s + r * s)‖ ≤ rexp (3 * d + 3 * |r|) * (7 * (1 + |s.im|)) ^ (300 * d) := by
      grw [eq l', ← exp_sub, ← exp_norm_arch_zero_sub_le h.measurable b ⟨l, u⟩ (h := 3) (by simp), ← Real.exp_add, norm_exp, ← re_le_norm]
      simp; linarith [log l', le_abs_self r]
    convert norm_mul_le_of_le this le using 1
    · rw [finite, eq l']; field_simp
    rw [show (392 : ℝ) = 7 * (2 * (1 + (2 - -1))) * 7 by norm_num, mul_right_comm (rexp _), ← Real.exp_add,
      show 9 * d + 6 * |r| = 6 * d + 3 * |r| + (3 * d + 3 * |r|) by ring, Real.exp_add, show 600 * d = 300 * d + 300 * d by ring, pow_add]
    generalize 300 * d = n
    simp only [mul_pow]; ring
  rw [mul_assoc, ← mul_pow]
  obtain e | e := e
  · obtain ⟨ε, n, symm⟩ := h.symm
    rw [symm s, show 1 - conj s = s + 3 by apply Complex.ext <;> norm_num [e], norm_mul, norm_mul, n, one_mul, norm_conj, norm_inv]
    exact mul_inv_le_one.trans (one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) (one_le_pow₀ (by linarith [abs_nonneg s.im])))
  have l' : 2 ≤ (s + 3).re := by simp [e]
  grw [eq l', eq e.ge, ← exp_neg, ← exp_add, ← exp_norm_arch_zero_sub_le h.measurable b (by norm_num [e]) (h := 3) (by simp), ← Real.exp_add, norm_exp, norm_sub_rev, ← re_le_norm]
  simp; linarith [log l', log e.ge, neg_le_abs r]

variable (d) in
theorem finite_le : ∃ C, ∀ {a r Λ}, Completed a r 0 Λ → (∀ ξ, ‖a ξ‖ ≤ d) → ∀ s : ℂ, s.re ∈ Icc (2 / 3) 2 →
    ‖finite a r Λ s‖ ≤ rexp (|r| / 128) * C * √(1 + |s.im|) := by
  obtain ⟨C, one, conv⟩ := convexity d
  obtain ⟨k, big⟩ := pow_unbounded_of_one_lt (12 * d : ℝ) one_lt_two
  have two : (2 : ℝ) ≤ (k + 2 : ℕ) := by simp
  obtain ⟨A, _, lin⟩ := lindelof (σ := 1 / 2) (σ' := 2 / 3) (R := (k + 2 : ℕ)) (η := 1 / 768) (by norm_num) (by linarith) (by simp) (600 * d + 1)
  refine ⟨A * C ^ (1 / 768 : ℝ), fun {a r Λ} h b s m => ?_⟩
  have q : 1 ≤ C * rexp (6 * |r|) := one_le_mul_of_one_le_of_one_le one (by simp)
  refine (lin (finite a r Λ) _ q (fun s l => (differentiable_finite h b (by linarith [l.out])).differentiableWithinAt)
    (fun s l => ⟨div_ne_zero (fun z => l.ne' (h.riemann s z)) (exp_ne_zero _), ?_⟩) (fun s l => ?_) s ⟨m.1, m.2.trans two⟩).trans ?_
  · grw [conv h b s (by linarith), mul_pow _ (1 + _), ← le_self_pow₀ q (by simp)]; gcongr <;> simp
  · have : ‖LSeries (logCoeff a) s‖ ≤ 1 / 4 := (norm_logSeries b k l).trans ((div_le_iff₀ (by positivity)).2 (by linarith))
    grw [finite_eq h (by linarith), norm_exp_sub_one_le] <;> linarith
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity), ← Real.exp_mul, ← mul_assoc, Real.sqrt_eq_rpow]
  gcongr ?_ * _ ^ ?_
  exacts [le_of_eq (by ring_nf), by simp, by norm_num]

end Automorphic.Twists
