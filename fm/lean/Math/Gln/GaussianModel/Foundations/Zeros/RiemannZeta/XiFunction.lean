import Gln.GaussianModel.Foundations.Zeros.RiemannZeta.Hadamard
import Gln.GaussianModel.Foundations.Zeros.RiemannZeta.NoPositiveZero
import Gln.GaussianModel.Foundations.Zeros.EulerProduct.IntegratedFormula
import Gln.GaussianModel.Foundations.Zeros.EulerProduct.ClassicalFactors
import Gln.GaussianModel.Foundations.Zeros.AnalyticHypotheses

noncomputable section
namespace GaussianFoundations.Zeros.Zeta
open Complex Filter Topology Set MeasureTheory LFun
variable {s : ℂ}

def xi (s : ℂ) : ℂ := s * (s - 1) * completedRiemannZeta₀ s + 1

@[fun_prop] theorem differentiable_xi : Differentiable ℂ xi := (Differentiable.fun_mul (by fun_prop) differentiable_completedZeta₀).add_const 1

theorem xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by rw [xi, xi, completedRiemannZeta₀_one_sub]; ring

theorem xi_eq (p : 0 < s.re) (n : s ≠ 1) : xi s = s * (s - 1) * Gammaℝ s * riemannZeta s := by
  have z := ne_zero_of_re_pos p
  have := Gammaℝ_ne_zero_of_re_pos p
  have := sub_ne_zero.2 n.symm
  rw [riemannZeta_def_of_ne_zero z, completedRiemannZeta_eq, xi]; field_simp; ring

theorem xi_zero (rh : RiemannHypothesis) (z : xi s = 0) : s.re = 1 / 2 := by
  wlog p : 0 < s.re
  · linarith [this rh ((xi_one_sub s).trans z) (by simp; linarith), sub_re 1 s, one_re]
  have n : s ≠ 1 := by rintro rfl; simp [xi] at z
  refine rh s (by simpa [xi_eq p n, ne_zero_of_re_pos p, sub_eq_zero, n, Gammaℝ_ne_zero_of_re_pos p] using z) ?_ n
  rintro ⟨k, rfl⟩; simp at p; linarith [k.cast_nonneg (α := ℝ)]

theorem strip_bound : ∃ C, ∀ s : ℂ, s.re ∈ Icc 0 4 → ‖completedRiemannZeta₀ s‖ ≤ C := by
  let P := HurwitzZeta.hurwitzEvenFEPair 0
  have i (s) := Integrable.norm (P.isStrongFEPair_toStrongFEPair.hasMellin s).1
  refine ⟨_, fun s m => (norm_div _ _).trans_le (div_le_div_of_nonneg_right (norm_integral_le_of_norm_le ((i 0).add (i 2))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t p => ?_)) (norm_nonneg _))⟩
  simp only [Pi.add_apply, norm_smul, ← add_mul, norm_cpow_eq_rpow_re_of_pos p]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  obtain l | l := le_total t 1
  · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_ge p l (by simp; linarith [m.1])) (Real.rpow_nonneg p.out.le _)
  · exact le_add_of_nonneg_of_le (Real.rpow_nonneg p.out.le _) (Real.rpow_le_rpow_of_exponent_le l (by simp; linarith [m.2]))

theorem xi_bound : ∃ C > (0 : ℝ), ∀ (n : ℕ) (s : ℂ), 0 ≤ s.re → ‖s‖ + 1 ≤ n → ‖xi s‖ ≤ n * n * n ^ n * C := by
  obtain ⟨A, a⟩ := strip_bound
  obtain ⟨B, b⟩ := (LSeriesSummable_one_iff.2 (show 1 < re 4 by simp)).norm
  refine ⟨max (|A| + 1) B, by positivity, fun n s p l => ?_⟩
  have one : (1 : ℝ) ≤ n := by linarith [norm_nonneg s]
  have k : ‖s * (s - 1)‖ ≤ n * n := norm_mul_le_of_le (by linarith) ((norm_sub_le _ _).trans (by simpa))
  obtain u | u := le_total s.re 4
  · grw [← le_max_left, ← one_le_pow₀ one, xi, norm_add_le, norm_mul, k, a s ⟨p, u⟩, norm_one, ← le_abs_self A]
    nlinarith
  rw [xi_eq (by linarith) (by rintro rfl; simp at u), ← LSeries_one_eq_riemannZeta (by linarith), ← one_mul (_ ^ n)]
  refine norm_mul_le_of_le (norm_mul_le_of_le k (norm_mul_le_of_le ?_ ((HeckeCharacters₂.norm_gamma_le (by simp; linarith)).trans ?_)))
    (le_max_of_le_right (tsum_of_norm_bounded b (LSeries.norm_term_le_of_re_le_re _ (by simpa))))
  · rw [norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) (by simp; linarith)
  · have := re_le_norm s
    refine (Real.Gamma_strictMonoOn_Ici.monotoneOn (b := n + 1) (by simp; linarith) (by simp; linarith) (by simp; linarith)).trans ?_
    rw [Real.Gamma_nat_eq_factorial]; exact mod_cast n.factorial_le_pow

theorem slow_xi (rh : RiemannHypothesis) : Slow fun u => xi (1 / 2 + u * I) := by
  have ne : xi (1 / 2 + 0 * I) ≠ 0 := by
    rw [xi_eq (by simp) (by simp)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Gammaℝ_ne_zero_of_re_pos (by simp))) (by simpa using zeta_ne_zero one_half_pos)
  refine ⟨by fun_prop, ne, fun u z => ⟨u.re, Complex.ext rfl (Eq.symm (by simpa using xi_zero rh z))⟩, fun ε p => ?_⟩
  obtain ⟨C, c, b⟩ := xi_bound
  rw [← norm_pos_iff] at ne
  generalize ‖xi (1 / 2 + 0 * I)‖ = D at ne
  have T := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [T.eventually_ge_atTop 2, T.eventually_ge_atTop (C / D),
    (T.const_mul_atTop three_pos).eventually (Real.isLittleO_log_id_atTop.def (c := ε / 15) (by positivity))] with R two l small u e
  have (u : ℂ) (e : ‖u‖ = 2 * R) (h) := b (3 * R) (1 / 2 + u * I) h (by grw [norm_add_le]; simp [e]; linarith)
  refine le_trans (b := (3 * R : ℕ) * (3 * R : ℕ) * (3 * R : ℕ) ^ (3 * R) * C) ?_ ?_
  · obtain h | h := le_total u.im 0
    · exact this u e (by simp; linarith)
    · rw [← xi_one_sub]; convert this (-u) (by simpa) (by simp; linarith) using 3; ring
  push_cast
  calc _ ≤ 3 * R * (3 * R) * (3 * R) ^ (3 * R) * (3 * R * D) := by gcongr; rw [← div_le_iff₀ ne]; linarith
    _ = (3 * R) ^ (3 * R + 3) * D := by ring
    _ ≤ _ := by
      gcongr
      rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
      grw [Real.le_norm_self (Real.log _), small, id, Real.norm_of_nonneg (by positivity), show ((3 * R + 3 : ℕ) : ℝ) ≤ 5 * R by push_cast; linarith]
      linarith

theorem order_xi (t : ℝ) : analyticOrderNatAt (fun u => xi (1 / 2 + u * I)) t = zetaOrder t := by
  have p : 0 < (1 / 2 + t * I : ℂ).re := by simp
  have n : (1 / 2 + t * I : ℂ) ≠ 1 := ne_of_apply_ne re (by simp)
  refine congrArg ENat.toNat ((analyticOrderAt_comp_of_deriv_ne_zero (f := xi) (g := fun u => 1 / 2 + u * I) (by fun_prop) (by simp)).trans ?_)
  generalize (1 / 2 + t * I : ℂ) = s at p n
  have z := mul_ne_zero (ne_zero_of_re_pos p) (sub_ne_zero.2 n)
  have a : AnalyticAt ℂ (fun s => (Gammaℝ s)⁻¹ / (s * (s - 1))) s := (differentiable_Gammaℝ_inv.analyticAt s).div (by fun_prop) z
  rw [← zero_add (analyticOrderAt xi s), ← a.analyticOrderAt_eq_zero.2 (div_ne_zero (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos p)) z),
    ← analyticOrderAt_mul a (differentiable_xi.analyticAt s)]
  apply analyticOrderAt_congr
  filter_upwards [eventually_ne_nhds n, (isOpen_re 0).mem_nhds p] with s n p
  have := ne_zero_of_re_pos p
  have := Gammaℝ_ne_zero_of_re_pos p
  have := sub_ne_zero.2 n
  rw [Pi.mul_apply, xi_eq p n]; field_simp

theorem xi_eq_exp : ∃ B A, ∀ s : ℂ, 1 < s.re → xi s = exp (log s + log (s - 1) + LSeries (logCoeff 1) s + arch k0 1 s + B * s + A) := by
  obtain ⟨B, h⟩ := factorAtInfinity_exp (κ := 0) le_rfl
  refine ⟨-B - log Real.pi / 2, B + log (Gamma (1 / 2)), fun s l => ?_⟩
  have p := one_pos.trans l
  have n := Gamma_ne_zero_of_re_pos (s := 1 / 2) (by simp)
  have e : exp (arch k0 1 s) = exp ((s - 1) * B) * Gamma (s / 2) / Gamma (1 / 2) := by simpa [factorAtInfinity_eq, Pi.one_def] using h s p
  have z : exp (LSeries (logCoeff 1) s) = riemannZeta s := by unfold logCoeff; simpa using riemannZeta_eq_exp_LSeries l
  rw [xi_eq p (by rintro rfl; simp at l), Gammaℝ_def, cpow_def_of_ne_zero (by simp),
    show log Real.pi * (-s / 2) = (s - 1) * B + (-B - log Real.pi / 2) * s + B by ring]
  simp only [exp_add, e, z, exp_log n, exp_log (slitPlane_ne_zero (slit l).1), exp_log (slitPlane_ne_zero (slit l).2)]
  field_simp

theorem formula (rh : RiemannHypothesis) : LFun.Formula 1 1 1 fun t => zetaOrder t := by
  refine ⟨by simpa only [order_xi] using (slow_xi rh).sparse, measurable_const, by simp, fun s l => ?_⟩
  obtain ⟨B, A, e⟩ := xi_eq_exp
  have b (ξ : ℝ) : ‖(1 : ℝ → ℂ) ξ‖ ≤ 1 := by simp
  have D (u : ℂ) := (hasDerivAt_mul_const (x := u) I).const_add (1 / 2)
  have d₁ {s : ℂ} (l : 1 < s.re) := ((((((hasDerivAt_id' s).clog (slit l).1).fun_add (((hasDerivAt_id' s).sub_const 1).clog (slit l).2)).fun_add
    (LSeries_hasDerivAt (abscissa_lt b l))).fun_add (hasDerivAt_archimedean_k0 measurable_one b (one_pos.trans l))).fun_add
    (hasDerivAt_const_mul B)).add_const A
  have d₂ := (((((hasDerivAt_const s 1).fun_div (hasDerivAt_id' s) (slitPlane_ne_zero (slit l).1)).fun_add
    ((hasDerivAt_const s 1).fun_div ((hasDerivAt_id' s).sub_const 1) (slitPlane_ne_zero (slit l).2))).fun_add
    (LSeries_hasDerivAt (f := LSeries.logMul (logCoeff 1)) (by simpa using abscissa_lt b l)).fun_neg).fun_add
    (hasDerivAt_archimedean_k1 measurable_one b (one_pos.trans l))).add_const B
  obtain ⟨u, rfl⟩ : ∃ u, 1 / 2 + u * I = s := ⟨(s - 1 / 2) / I, by rw [div_mul_cancel₀ _ I_ne_zero]; ring⟩
  have o := (isOpen_re 1).preimage (f := fun u : ℂ => 1 / 2 + u * I) (by fun_prop)
  have := (slow_xi rh).tsum_eq (u := u) (by simp only [e _ l]; simp)
  rw [(((d₂.comp u (D u)).mul_const I).congr_of_eventuallyEq ((o.eventually_mem l).mono fun u l => ?_)).deriv] at this
  · simp only [order_xi, logMul_logMul, mul_assoc _ I, I_mul_I] at this
    simp only [add_sub_cancel_left, ← sub_mul, mul_pow, I_sq, mul_neg_one, div_neg, tsum_neg, this]
    ring
  · rw [logDeriv_apply, (((d₁ l).comp u (D u)).cexp.congr_of_eventuallyEq ((o.eventually_mem l).mono fun u l => e _ l)).deriv, e _ l]
    exact mul_div_cancel_left₀ _ (exp_ne_zero _)

end GaussianFoundations.Zeros.Zeta
