import Gln.GaussianModel.MaassForms.Adelic.Arithmetic

noncomputable section
namespace Maass.Adelic.AdelicHaarMeasure
open MeasureTheory Matrix
open scoped MatrixGroups NNReal
attribute [-simp] Padic.eq_padicNorm
variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem character_GL (χ : GL (Fin 2) (𝔸 ℓ) →* ℝ≥0) (c : ∀ h ∈ Subgroup.center _, χ h = 1) (h) : χ h = 1 := by
  obtain ⟨s, e⟩ := exists_sq_eq h
  have a : χ s.toGL = 1 := character_eq_one (χ.comp SpecialLinearGroup.toGL) s
  have := c (s.toGL⁻¹ * h ^ 2) (GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.2
    ⟨h.1.det, by rw [Units.val_mul, Units.val_pow_eq_pow_val]; exact ((Units.inv_mul_eq_iff_eq_mul s.toGL).2 (e.trans (smul_eq_mul_diagonal ..))).symm⟩)
  rwa [map_mul, map_inv, a, inv_one, one_mul, map_pow, pow_eq_one_iff_of_nonneg zero_le two_ne_zero] at this

theorem continuous_conj' (h) : Continuous (conj (ℓ := ℓ) h) := Continuous.uncurry_left (f := fun h (g : G ℓ) => conj h g) h continuous_conj

variable (μ : Measure (G ℓ)) [μ.IsHaarMeasure]

theorem preserving_conj (h) : MeasurePreserving (conj h) μ μ := by
  let f h : G ℓ ≃ₜ* G ℓ := ⟨conj h, continuous_conj' h, by simpa using continuous_conj' h⁻¹⟩
  have one h (e : ∀ g, conj h g = g) : mulEquivHaarChar (f h) = 1 := (congrArg _ (ContinuousMulEquiv.ext e)).trans mulEquivHaarChar_refl
  let χ : GL (Fin 2) (𝔸 ℓ) →* ℝ≥0 := ⟨⟨fun h => mulEquivHaarChar (f h), one 1 (by simp)⟩, fun a b => by
    dsimp only; rw [mul_comm (mulEquivHaarChar _), ← mulEquivHaarChar_trans]
    exact congrArg _ (ContinuousMulEquiv.ext fun g => congr($(conj.map_mul a b) g))⟩
  have : mulEquivHaarChar (f h) = 1 := character_GL χ (fun z m => one z <| cls_surjective.forall.2 fun g =>
    congrArg cls (Subtype.ext (mul_inv_eq_of_eq_mul (Subgroup.mem_center_iff.1 m g.1).symm))) h
  have e := mulEquivHaarChar_smul_map μ (f h)
  rw [this, one_smul] at e
  exact ⟨(continuous_conj' h).measurable, e⟩

theorem exists_conj_Γv (n : ℤ) : ∃ h, ∀ g, conj h g ∈ Γv ℓ 0 ↔ g ∈ Γv ℓ n := by
  have z : (ℓ : ℚ) ≠ 0 := NeZero.ne _
  have z' : (ℓ : ℚ_[ℓ]) ≠ 0 := NeZero.ne _
  let d (n : ℤ) : GL (Fin 2) ℚ := ⟨!![ℓ ^ n, 0; 0, 1], !![(ℓ ^ n)⁻¹, 0; 0, 1], by simp [one_fin_two, zpow_ne_zero _ z], by simp [one_fin_two, zpow_ne_zero _ z]⟩
  have k n m g (h : g ∈ Γv ℓ (m + n)) : conj (rationalAdelicGL (d n)) g ∈ Γv ℓ m := by
    obtain ⟨γ, h, rfl⟩ := h
    refine ⟨⟨d n * γ * (d n)⁻¹, mem_rationalGLUnitDet.2 (by rw [Units.val_mul, Units.val_mul, det_units_conj]; exact γ.2)⟩, ?_, congrArg cls (Subtype.ext (by simp))⟩
    have e : (d n * γ * (d n)⁻¹).1 = !![γ.1 0 0, ℓ ^ n * γ.1 0 1; γ.1 1 0 / ℓ ^ n, γ.1 1 1] := by
      change !![(ℓ : ℚ) ^ n, 0; 0, 1] * γ.1.1 * !![((ℓ : ℚ) ^ n)⁻¹, 0; 0, 1] = _
      conv_lhs => rw [eta_fin_two γ.1.1]
      simp only [mul_fin_two]; congr <;> field
    change _ ∧ _ at h ⊢
    dsimp only; rw [e]
    simpa only [of_apply, cons_val_zero, cons_val_one, Rat.cast_mul, Rat.cast_div, Rat.cast_zpow, Rat.cast_natCast, zpow_add₀ z', mul_assoc, div_mul_eq_div_div_swap] using h
  refine ⟨rationalAdelicGL (d n), fun g => ⟨fun h => ?_, fun h => k n 0 g (by simpa)⟩⟩
  have e : d (-n) = (d n)⁻¹ := Units.ext (by simp only [d, Units.inv_mk, _root_.zpow_neg])
  have := k (-n) n _ (by rwa [add_neg_cancel])
  rw [e, map_inv, map_inv] at this
  exact (conj (rationalAdelicGL (d n))).symm_apply_apply g ▸ this

end Maass.Adelic.AdelicHaarMeasure
