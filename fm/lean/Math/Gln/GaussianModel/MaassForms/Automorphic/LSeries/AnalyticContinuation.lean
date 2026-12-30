import Gln.GaussianModel.MaassForms.Automorphic.LSeries.Eigenvalues
import Gln.GaussianModel.MaassForms.Automorphic.LSeries.Mellin

noncomputable section
namespace Maass.Automorphic.Series
open Statement Filter Topology MeasureTheory Set
open UpperHalfPlane hiding I
open scoped SchwartzMap FourierTransform
variable {N : ℕ} {f : ℍ → ℂ} {a : ℕ → ℂ} {y : ℝ}

theorem rapid_average (h : IsCuspForm N f) (z : N ≠ 0) (φ : 𝓢(ℝ, ℂ)) (ε : ℝ) : Rapid fun y => ∫ x, f (pt (ε * x * y) y) * φ x := by
  refine ⟨?_, fun n => ?_, fun n => ?_⟩
  · obtain ⟨C, b⟩ := h.bounded z
    have := h.isPeriodic.continuous
    refine continuousOn_of_dominated (fun _ _ => Continuous.aestronglyMeasurable (by fun_prop))
      (fun _ _ => .of_forall fun _ => norm_mul_le_of_le (b _) le_rfl) (φ.integrable.norm.const_mul C) (.of_forall fun x => .mul ?_ continuousOn_const)
    exact (h.smooth.continuousOn.comp (f := fun y : ℝ => (ε * x * y : ℝ) + y * Complex.I) (by fun_prop) fun y p => by simpa using p).congr
      fun y p => (comp_ofComplex_eq f p _).symm
  · obtain ⟨C, -, b⟩ := h.rapid z 1 n
    simp only [one_smul] at b
    refine .of_bound (C * ∫ x, ‖φ x‖) ((eventually_gt_atTop 0).mono fun y p => ?_)
    refine (norm_integral_le_of_norm_le (φ.integrable.norm.const_mul (C / y ^ n))
      (.of_forall fun x => norm_mul_le_of_le ((b _).trans (by rw [im_pt p])) le_rfl)).trans_eq ?_
    rw [integral_const_mul, Real.norm_of_nonneg (by positivity)]; ring
  · obtain ⟨C, -, b⟩ := h.rapid z ModularGroup.S⁻¹ n
    let ψ := SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (1 + (ε * x) ^ 2) ^ n) φ
    refine .of_bound (C * ∫ x, ‖ψ x‖) (eventually_nhdsWithin_of_forall fun y (p : 0 < y) => ?_)
    refine (norm_integral_le_of_norm_le (ψ.integrable.norm.const_mul (C * y ^ n)) (.of_forall fun x => ?_)).trans_eq ?_
    · have e := b (ModularGroup.S • pt (ε * x * y) y)
      rw [inv_smul_smul, ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_S, im_pt p, coe_pt p, Complex.normSq_add_mul_I,
        show y / ((ε * x * y) ^ 2 + y ^ 2) = (y * (1 + (ε * x) ^ 2))⁻¹ by field_simp; ring, inv_pow, div_inv_eq_mul, mul_pow] at e
      rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop), norm_smul, Real.norm_of_nonneg (by positivity)]
      exact (norm_mul_le_of_le e le_rfl).trans_eq (by ring)
    · rw [integral_const_mul, Real.norm_of_nonneg (by positivity)]; ring

theorem hasSum_average (h : IsPeriodic f) (s : Summable (coeff f · y)) (η : 𝓢(ℝ, ℂ)) (ε : ℝ) :
    HasSum (fun n : ℤ => coeff f n y * η (n * ε * y)) (∫ x, f (pt (ε * x * y) y) * 𝓕 η x) := by
  have e := hasSum_integral_of_summable_integral_norm (μ := volume) (F := fun (n : ℤ) (x : ℝ) => coeff f n y * (ex (n * (ε * x * y)) * 𝓕 η x))
    (fun n => ((𝓕 η).integrable.bdd_mul (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun _ => (norm_ex _).le)).const_mul _)
    (by simpa [integral_const_mul] using s.norm.mul_right _)
  simp only [integral_const_mul] at e
  convert e using 3 with n x
  · conv_lhs => rw [← FourierTransform.fourierInv_fourier_eq (F := 𝓢(ℝ, ℂ)) η, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    refine integral_congr_ae (.of_forall fun x => congrArg (Complex.exp · * _) ?_)
    simp; ring
  · simp only [← (h.hasSum s _).tsum_eq, ← tsum_mul_right, mul_assoc]

theorem exists_continuation (h : IsEigenform N f a) (z : N ≠ 0) (S : ∀ s : ℂ, 1 < s.re → LSeriesSummable a s) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ ∀ s : ℂ, 1 < s.re → L s = LSeries a s := by
  refine exists_entire fun t => ?_
  obtain ⟨ε, Y, p, w⟩ := h.exists_unit z
  obtain ⟨η, o, r, n⟩ := exists_cutoff (continuousOn_coeff h.isPeriodic.continuous ε) p w (t - 1 / 2)
  have d {W} (r : Rapid W) : Differentiable ℂ fun s => mellin W (s - 1 / 2) := fun s => (r.transform _).2.comp s (by fun_prop)
  refine ⟨_, _, d (rapid_average h.toIsCuspForm z (𝓕 η) (ε : ℤ)), d r, n, fun s i => mellin_series (r.transform _).1 (S s i) fun y p => ?_⟩
  have e := hasSum_average h.isPeriodic (h.summable_coeff z p) η (ε : ℤ)
  simp only [← Int.cast_mul, mul_comm _ (ε : ℤ)] at e
  rw [← Function.Injective.hasSum_iff (g := fun n : ℕ => (ε * n : ℤ)) (fun _ _ => by simp)] at e
  · refine e.congr_fun fun n => ?_
    simp only [Function.comp_apply, h.coeff_unit z ε n p, ← mul_assoc, Int.units_coe_mul_self, one_mul, Int.cast_natCast]; ring
  · refine fun m k => mul_eq_zero_of_right _ (o _ (mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.2 (not_lt.1 fun l => k ⟨(ε * m : ℤ).toNat, ?_⟩)) p.le))
    simp only [Int.toNat_of_nonneg l.le, ← mul_assoc, Int.units_coe_mul_self, one_mul]

end Maass.Automorphic.Series
