import Gln.GaussianModel.RankTwo.Square.Boxes

noncomputable section
namespace RankTwoForms.FewZeros
open MeasureTheory UnitAddTorus ComplexConjugate

abbrev CharacterIndex₂ : Type := (Fin datum.d → ℤ) × AddChar RayClass ℂ

def turnChar (k : CharacterIndex₂) : AddChar PositionAngleClass ℂ := ⟨fun x => mFourier k.1 x.1 * k.2 x.2, by simp [mFourier],
  fun _ _ => by simp [mFourier, AddCircle.toCircle_add, Finset.prod_mul_distrib, AddChar.map_add_eq_mul, mul_mul_mul_comm]⟩

theorem turnChar_apply (k x) : turnChar k x = mFourier k.1 x.1 * k.2 x.2 := rfl
@[fun_prop] theorem continuous_turnChar (k) : Continuous (turnChar k) := (mFourier k.1).continuous.fst'.mul (continuous_of_discreteTopology (f := k.2)).snd'
@[simp] theorem norm_turnChar (k x) : ‖turnChar k x‖ = 1 := by simp [turnChar_apply, mFourier]
theorem turnChar_neg (k x) : turnChar k (-x) = conj (turnChar k x) := by rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj (by simp)]

theorem integral_rayClass {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : RayClass → E) : ∫ c, f c = (rayNum : ℝ)⁻¹ • ∑ c, f c := by
  simp [RayClass.volume_eq]

theorem sum_sq_rayClass (f : RayClass → ℂ) : ∑ χ : AddChar RayClass ℂ, ‖∫ c, conj (χ c) * f c‖ ^ 2 = ∫ c, ‖f c‖ ^ 2 := by
  have k (a b) : ∑ χ : AddChar RayClass ℂ, conj (χ a) * f a * conj (conj (χ b) * f b) = (if b - a = 0 then (rayNum : ℂ) else 0) * (f a * conj (f b)) := by
    rw [← AddChar.sum_apply_eq_ite, Finset.sum_mul]
    exact Finset.sum_congr rfl fun χ _ => by simp only [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj, map_mul, Complex.conj_conj]; ring
  have : ∑ χ : AddChar RayClass ℂ, ‖∑ c, conj (χ c) * f c‖ ^ 2 = rayNum * ∑ c, ‖f c‖ ^ 2 := Complex.ofReal_injective <| by
    push_cast; simp only [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [Finset.sum_comm]; simp only [k]; simp [sub_eq_zero]
  simp only [integral_rayClass, norm_smul, mul_pow, ← Finset.mul_sum, this, norm_inv, Real.norm_natCast, smul_eq_mul]; field

theorem hasSum_sq_turn {f : PositionAngleClass → ℂ} (c : Continuous f) : HasSum (fun k => ‖∫ x, conj (turnChar k x) * f x‖ ^ 2) (∫ x, ‖f x‖ ^ 2) := by
  have v : (volume : Measure (Fin datum.d → UnitAddCircle)) = .pi fun _ => AddCircle.haarAddCircle := by simp [volume_pi, AddCircle.volume_eq_smul_haarAddCircle]
  let g (χ : AddChar RayClass ℂ) : C(Fin datum.d → UnitAddCircle, ℂ) := ⟨fun x => ∫ c, conj (χ c) * f (x, c), by simp only [integral_rayClass]; fun_prop⟩
  have each χ : HasSum (fun k => ‖∫ x, conj (turnChar (k, χ) x) * f x‖ ^ 2) (∫ x, ‖g χ x‖ ^ 2) := by
    convert hasSum_sq_mFourierCoeff (ContinuousMap.toLp 2 (.pi fun _ => AddCircle.haarAddCircle) ℂ (g χ)) using 1
    · ext k; congr 2
      refine (integral_prod _ (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))).trans (.trans ?_ (mFourierCoeff_toLp ..).symm)
      simp only [turnChar_apply, map_mul, mul_assoc, integral_const_mul, v, ← mFourier_neg]; rfl
    · rw [v]; exact integral_congr_ae ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) _ (g χ)).symm.fun_comp (‖·‖ ^ 2))
  have e : ∫ x, ‖f x‖ ^ 2 = ∑ χ, ∫ x, ‖g χ x‖ ^ 2 := by
    rw [← integral_finsetSum _ fun _ _ => Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)]
    simp only [g, ContinuousMap.coe_mk, sum_sq_rayClass]
    exact integral_prod _ (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))
  rw [e, ← ((Equiv.sigmaEquivProd ..).trans (.prodComm ..)).hasSum_iff]
  exact (hasSum_fintype _).sigma_of_hasSum each ((summable_sigma_of_nonneg fun _ => sq_nonneg _).2 ⟨fun χ => (each χ).summable, .of_finite⟩)

end RankTwoForms.FewZeros
