import Gln.Results.AllFields.ArchimedeanComponents.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.HarmonicAnalysis.KunzeStein.HolderConverse

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section
namespace MainClauses.ArithmeticGeometry.Infinity
namespace Back
variable {Γ : Type} [MeasurableSpace Γ] {m : Measure Γ}

theorem unit {φ : Lp ℂ 2 m} (h0 : φ ≠ 0) : ∫⁻ x, (‖φ‖ₑ⁻¹ * ‖φ x‖ₑ) ^ 2 ∂m ≤ 1 := by
  have e : ∫⁻ x, ‖φ x‖ₑ ^ 2 ∂m = ‖φ‖ₑ ^ 2 := by
    have := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero (Lp.aestronglyMeasurable φ)
    rw [Lp.enorm_def]
    simpa using this.symm
  simp only [mul_pow]
  rw [lintegral_const_mul _ ((Lp.stronglyMeasurable φ).measurable.enorm.pow_const 2), e, ← mul_pow,
    ENNReal.inv_mul_cancel (enorm_ne_zero.2 h0) enorm_ne_top, one_pow]

theorem regular_le [Group Γ] [MeasurableMul₂ Γ] [MeasurableInv Γ] [SFinite m] [m.IsMulLeftInvariant] [m.IsInvInvariant]
    {r q : ℝ} (hcj : r.HolderConjugate q) {C : ℝ≥0∞} (hC : C < ∞)
    (hK : ∀ h h' : Γ → ℝ≥0∞, Measurable h → Measurable h' → ∫⁻ x, h x ^ 2 ∂m ≤ 1 → ∫⁻ x, h' x ^ 2 ∂m ≤ 1 →
      ∫⁻ s, (∫⁻ x, h (s * x) * h' x ∂m) ^ q ∂m ≤ C)
    {F : Γ → ℂ} (hF : Measurable F) (h1 : ∫⁻ s, ‖F s‖ₑ ^ r ∂m ≤ 1) (φ ψ : Lp ℂ 2 m) :
    ‖∫ s, F s * ∫ x, φ (s⁻¹ * x) * star (ψ x) ∂m ∂m‖ ≤ (C ^ (1 / q)).toReal * ‖φ‖ * ‖ψ‖ := by
  rcases eq_or_ne φ 0 with rfl | hφ
  · have : ∀ s : Γ, ∫ x, (0 : Lp ℂ 2 m) (s⁻¹ * x) * star (ψ x) ∂m = 0 := fun s => integral_eq_zero_of_ae (by
      filter_upwards [(measurePreserving_mul_left m s⁻¹).quasiMeasurePreserving.ae (Lp.coeFn_zero ℂ 2 m)] with x hx
      rw [hx]; simp)
    simp only [this, mul_zero, integral_zero, norm_zero, zero_mul, le_refl]
  rcases eq_or_ne ψ 0 with rfl | hψ
  · have : ∀ s : Γ, ∫ x, φ (s⁻¹ * x) * star ((0 : Lp ℂ 2 m) x) ∂m = 0 := fun s => integral_eq_zero_of_ae (by
      filter_upwards [Lp.coeFn_zero ℂ 2 m] with x hx
      rw [hx]; simp)
    simp only [this, mul_zero, integral_zero, norm_zero, le_refl]
  have mh : Measurable fun x => ‖φ‖ₑ⁻¹ * ‖φ x‖ₑ := (Lp.stronglyMeasurable φ).measurable.enorm.const_mul _
  have mh' : Measurable fun x => ‖ψ‖ₑ⁻¹ * ‖ψ x‖ₑ := (Lp.stronglyMeasurable ψ).measurable.enorm.const_mul _
  have hk := hK _ _ mh mh' (unit hφ) (unit hψ)
  have eφ : ∀ x, ‖φ x‖ₑ = ‖φ‖ₑ * (‖φ‖ₑ⁻¹ * ‖φ x‖ₑ) := fun x => by
    rw [← mul_assoc, ENNReal.mul_inv_cancel (enorm_ne_zero.2 hφ) enorm_ne_top, one_mul]
  have eψ : ∀ x, ‖ψ x‖ₑ = ‖ψ‖ₑ * (‖ψ‖ₑ⁻¹ * ‖ψ x‖ₑ) := fun x => by
    rw [← mul_assoc, ENNReal.mul_inv_cancel (enorm_ne_zero.2 hψ) enorm_ne_top, one_mul]
  obtain ⟨h, h', mh, mh', hk, eφ, eψ⟩ : ∃ h h' : Γ → ℝ≥0∞, Measurable h ∧ Measurable h' ∧
      ∫⁻ s, (∫⁻ x, h (s * x) * h' x ∂m) ^ q ∂m ≤ C ∧ (∀ x, ‖φ x‖ₑ = ‖φ‖ₑ * h x) ∧ ∀ x, ‖ψ x‖ₑ = ‖ψ‖ₑ * h' x :=
    ⟨_, _, mh, mh', hk, eφ, eψ⟩
  have hab : ‖φ‖ₑ * ‖ψ‖ₑ ≠ ∞ := ENNReal.mul_ne_top enorm_ne_top enorm_ne_top
  have mΦ : Measurable fun s : Γ => ∫⁻ x, h (s⁻¹ * x) * h' x ∂m :=
    Measurable.lintegral_prod_right' (f := fun p : Γ × Γ => h (p.1⁻¹ * p.2) * h' p.2) (by fun_prop)
  rw [← lintegral_inv_eq_self] at hk
  have pt : ∀ s : Γ, ‖∫ x, φ (s⁻¹ * x) * star (ψ x) ∂m‖ₑ ≤ ‖φ‖ₑ * ‖ψ‖ₑ * ∫⁻ x, h (s⁻¹ * x) * h' x ∂m := fun s => by
    refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
    rw [← lintegral_const_mul' _ _ hab]
    refine lintegral_congr fun x => ?_
    have : ‖star (ψ x)‖ₑ = ‖ψ x‖ₑ := by rw [← ofReal_norm, norm_star, ofReal_norm]
    rw [enorm_mul, this, eφ, eψ]
    ring
  have hC' : C ^ (1 / q) ≠ ∞ := (ENNReal.rpow_lt_top_of_nonneg hcj.symm.one_div_nonneg hC.ne).ne
  have tot : ‖∫ s, F s * ∫ x, φ (s⁻¹ * x) * star (ψ x) ∂m ∂m‖ₑ ≤ ‖φ‖ₑ * ‖ψ‖ₑ * C ^ (1 / q) :=
    calc _ ≤ ∫⁻ s, ‖φ‖ₑ * ‖ψ‖ₑ * (‖F s‖ₑ * ∫⁻ x, h (s⁻¹ * x) * h' x ∂m) ∂m :=
          (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun s => by
            rw [enorm_mul, mul_left_comm]
            exact mul_le_mul' le_rfl (pt s))
      _ ≤ _ := by
          rw [lintegral_const_mul' _ _ hab]
          refine mul_le_mul' le_rfl ((ENNReal.lintegral_mul_le_Lp_mul_Lq m hcj hF.enorm.aemeasurable mΦ.aemeasurable).trans ?_)
          exact (mul_le_mul' (ENNReal.rpow_le_one h1 hcj.one_div_nonneg) (ENNReal.rpow_le_rpow hk hcj.symm.one_div_nonneg)).trans_eq (one_mul _)
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top hab hC') tot
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_enorm, toReal_enorm, toReal_enorm] at this
  exact this.trans_eq (by ring)
end Back

open GeneralLinearForms.KunzeStein.Dual in
theorem s_back : St_back := by
  intro Γ _ _ _ _ _ _ _ _ m _ _ hk H _ _ _ U hU hc ξ η p hp
  have hcj := (Real.HolderConjugate.conjExponent (p := p) (by linarith)).symm
  have hp0 := hcj.symm.pos
  obtain ⟨C, hC, hK⟩ := hk p hp
  have hu : Continuous fun s => ⟪η, U s ξ⟫_ℂ := continuous_const.inner (hU ξ)
  have hub : ∀ s, ‖⟪η, U s ξ⟫_ℂ‖ ≤ ‖η‖ * ‖ξ‖ := fun s => (norm_inner_le_norm _ _).trans_eq (by simp)
  generalize hue : (fun s => ⟪η, U s ξ⟫_ℂ) = u at hu
  have hue' : ∀ s, ⟪η, U s ξ⟫_ℂ = u s := congrFun hue
  simp only [hue'] at hub
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top hu.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_top_of_le_ne_top (ENNReal.rpow_lt_top_of_nonneg hp0.le ENNReal.ofReal_ne_top).ne
    (strong (C := .ofReal ((C ^ (1 / p)).toReal * ‖ξ‖ * ‖η‖)) hcj hu.measurable.enorm ?_))
  rintro G hG ⟨B, hB, hGB⟩ ⟨S, hSm, hS', hz⟩ h1
  have hGt : ∀ s, G s ≠ ∞ := fun s => ((hGB s).trans_lt hB).ne
  let F : Γ → ℂ := fun s => (G s).toReal * ((‖u s‖ : ℂ) / u s)
  have hum := hu.measurable
  have hF : Measurable F := by unfold F; fun_prop
  have hFG : ∀ s, ‖F s‖ₑ ≤ G s := fun s => by
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_of_le_toReal ?_
    simp only [F, norm_mul, norm_div, Complex.norm_real, norm_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (div_self_le_one _)
  have h2 : ∫⁻ s, ‖F s‖ₑ ^ (1 : ℝ) ∂m < ∞ :=
    fin one_pos hB (fun s => (hFG s).trans (hGB s)) hSm hS' fun s hs => le_zero_iff.1 ((hFG s).trans_eq (hz s hs))
  have hFi : Integrable F m := ⟨hF.aestronglyMeasurable, by simpa [HasFiniteIntegral] using h2⟩
  have hb := hc F hFi _ (Back.regular_le hcj hC hK hF ((lintegral_mono fun s => ENNReal.rpow_le_rpow (hFG s) hcj.nonneg).trans h1)) ξ η
  have e : ∀ s, F s * u s = (((G s).toReal * ‖u s‖ : ℝ) : ℂ) := fun s => by
    rcases eq_or_ne (u s) 0 with h0 | h0
    · simp [h0]
    · simp only [F]; push_cast; field_simp
  have hi : Integrable (fun s => (G s).toReal * ‖u s‖) m := by
    have := (hFi.mul_bdd hu.aestronglyMeasurable (.of_forall hub)).norm
    refine this.congr (.of_forall fun s => ?_)
    simp only [e, Complex.norm_real]
    exact Real.norm_of_nonneg (by positivity)
  calc _ = ∫⁻ s, ENNReal.ofReal ((G s).toReal * ‖u s‖) ∂m := lintegral_congr fun s => by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hGt s), ofReal_norm]
    _ = .ofReal (∫ s, (G s).toReal * ‖u s‖ ∂m) := (ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun s => by positivity)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        simp only [hue', e] at hb
        rw [integral_complex_ofReal, Complex.norm_real] at hb
        exact (le_abs_self _).trans hb)

end MainClauses.ArithmeticGeometry.Infinity
