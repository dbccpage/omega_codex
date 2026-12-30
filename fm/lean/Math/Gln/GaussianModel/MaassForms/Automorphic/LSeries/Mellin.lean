import Mathlib

namespace Maass.Automorphic.Series
open Filter Topology MeasureTheory Set Asymptotics
open scoped ContDiff
variable {J W : ℝ → ℂ} {a : ℕ → ℂ} {s : ℂ}

structure Rapid (W : ℝ → ℂ) : Prop where
  continuous : ContinuousOn W (Ioi 0)
  top (n : ℕ) : W =O[atTop] fun y => (y ^ n)⁻¹
  bot (n : ℕ) : W =O[𝓝[>] 0] fun y => y ^ n

theorem Rapid.transform (h : Rapid W) (s : ℂ) : MellinConvergent W s ∧ DifferentiableAt ℂ (mellin W) s := by
  obtain ⟨n, k⟩ := exists_nat_gt |s.re|
  obtain ⟨p, q⟩ := abs_lt.1 k
  have c := h.continuous.locallyIntegrableOn (μ := volume) measurableSet_Ioi
  have u : W =O[atTop] (· ^ (-n : ℝ)) := by simpa using h.top n
  have v : W =O[𝓝[>] 0] (· ^ (- -n : ℝ)) := by simpa using h.bot n
  exact ⟨mellinConvergent_of_isBigO_rpow c u q v p, mellin_differentiableAt_of_isBigO_rpow c u q v p⟩

theorem exists_cutoff (c : ContinuousOn W (Ioi 0)) {Y : ℝ} (p : 0 < Y) (z : W Y ≠ 0) (s : ℂ) :
    ∃ η : SchwartzMap ℝ ℂ, (∀ y ≤ 0, η y = 0) ∧ Rapid (fun y => η y * W y) ∧ mellin (fun y => η y * W y) s ≠ 0 := by
  have d : ContinuousOn (fun y : ℝ => (y : ℂ) ^ (s - 1) * W y) (Ioi 0) :=
    .mul (fun y i => (Complex.continuousAt_ofReal_cpow_const _ _ (.inr (ne_of_gt i))).continuousWithinAt) c
  have k := mt (isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero (d.locallyIntegrableOn (μ := volume) measurableSet_Ioi)) fun e => by
    simpa [p.ne', z] using Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' measurableSet_Ioi).2 e) isOpen_Ioi d continuousOn_const p
  push Not at k
  obtain ⟨η, u, v, w, k⟩ := k
  have o (y : ℝ) (i : y ≤ 0) : η =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.1 fun j => i.not_gt (w j)
  have O {l : Filter ℝ} (e : η =ᶠ[l] 0) (g : ℝ → ℝ) : (fun y => η y * W y) =O[l] g := .of_bound 0 (e.mono fun y e => by simp [e])
  refine ⟨(v.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp u), fun y i => Complex.ofReal_eq_zero.2 (o y i).eq_of_nhds,
    ⟨.mul (by fun_prop) c, fun n => O ?_ _, fun n => O (nhdsWithin_le_nhds (o 0 le_rfl)) _⟩, ?_⟩
  · exact mem_of_superset (atTop_le_cocompact v.isCompact.compl_mem_cocompact) fun y => image_eq_zero_of_notMem_tsupport
  · show mellin (fun y => η y * W y) s ≠ 0
    rw [mellin, setIntegral_eq_integral_of_forall_compl_eq_zero fun y i => by simp [(o y (not_lt.1 i)).eq_of_nhds]]
    simpa [mul_left_comm] using k

theorem mellin_series (c : MellinConvergent W (s - 1 / 2)) (S : LSeriesSummable a s)
    (e : ∀ y > 0, HasSum (fun n : ℕ => a n / √n * W (n * y)) (J y)) : mellin J (s - 1 / 2) = LSeries a s * mellin W (s - 1 / 2) := by
  let V (y : ℝ) := (y : ℂ) ^ (s - 1 / 2 - 1) • W y
  let T (n : ℕ) (y : ℝ) := LSeries.term a s n * n * V (n * y)
  have k n : IntegrableOn (T n) (Ioi 0) ∧ ∫ y in Ioi 0, T n y = LSeries.term a s n * ∫ y in Ioi 0, V y ∧
      ∫ y in Ioi 0, ‖T n y‖ = ‖LSeries.term a s n‖ * ∫ y in Ioi 0, ‖V y‖ := by
    obtain rfl | o := eq_or_ne n 0
    · simp [T]
    have p : (0 : ℝ) < n := by positivity
    refine ⟨Integrable.const_mul ((integrableOn_Ioi_comp_mul_left_iff V 0 p).2 (by rwa [mul_zero])) _, ?_⟩
    simp only [T, norm_mul, integral_const_mul, integral_comp_mul_left_Ioi V 0 p, integral_comp_mul_left_Ioi (‖V ·‖) 0 p]
    simp [mul_assoc, o]
  have m := integral_tsum_of_summable_integral_norm (fun n => (k n).1) ((S.norm.mul_right _).congr fun n => (k n).2.2.symm)
  rw [tsum_congr fun n => (k n).2.1, tsum_mul_right] at m
  refine (setIntegral_congr_fun measurableSet_Ioi fun y p => ?_).trans m.symm
  refine ((e y p).mul_left _).tsum_eq.symm.trans (tsum_congr fun n => ?_)
  obtain rfl | o := eq_or_ne n 0
  · simp [T]
  have z : (n : ℂ) ≠ 0 := by simpa
  have : (n : ℂ) ^ s ≠ 0 := by simp [o]
  simp only [T, V, LSeries.term_of_ne_zero o, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg n.cast_nonneg (le_of_lt p), Real.sqrt_eq_rpow,
    Complex.ofReal_cpow n.cast_nonneg]
  push_cast [Complex.cpow_sub _ _ z, Complex.cpow_one, smul_eq_mul]
  field_simp

theorem eqOn_of_far {A B : ℂ → ℂ} {U : Set ℂ} (o : IsOpen U) (c : Convex ℝ U) (i : ∀ x > (0 : ℝ), (x : ℂ) ∈ U) (a : DifferentiableOn ℂ A U)
    (b : DifferentiableOn ℂ B U) (σ : ℝ) (e : ∀ s : ℂ, σ < s.re → A s = B s) : EqOn A B U := by
  obtain ⟨x, p, q⟩ := ((eventually_gt_atTop 0).and (eventually_gt_atTop σ)).exists
  exact (a.analyticOnNhd o).eqOn_of_preconnected_of_eventuallyEq (b.analyticOnNhd o) c.isPreconnected (i x p)
    (((Complex.continuous_re.tendsto x).eventually_const_lt q).mono e)

theorem exists_entire {L : ℂ → ℂ} (h : ∀ t, ∃ A B : ℂ → ℂ, Differentiable ℂ A ∧ Differentiable ℂ B ∧ B t ≠ 0 ∧ ∀ s : ℂ, 1 < s.re → A s = L s * B s) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ s : ℂ, 1 < s.re → F s = L s := by
  choose A B a b z e using h
  refine ⟨fun s => A s s / B s s, fun t => ((a t t).div (b t t) (z t)).congr_of_eventuallyEq ?_, fun s p => (div_eq_iff (z s)).2 (e s s p)⟩
  filter_upwards [(b t t).continuousAt.eventually_ne (z t)] with s w
  exact (div_eq_div_iff (z s) w).2 (eqOn_of_far isOpen_univ convex_univ (by simp) ((a s).mul (b t)).differentiableOn ((a t).mul (b s)).differentiableOn 1
    (fun u p => by simp [e _ u p, mul_right_comm]) (mem_univ s))

end Maass.Automorphic.Series
