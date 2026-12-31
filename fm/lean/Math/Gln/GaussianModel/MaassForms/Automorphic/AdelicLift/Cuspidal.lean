import Gln.GaussianModel.MaassForms.Automorphic.LSeries.CuspDecay

noncomputable section
namespace Maass.Automorphic.Lift
open Statement Series UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups
variable {N : ℕ} {f : ℍ → ℂ} {μ : ℂ}

theorem primitive_bounded {φ : ℝ → ℂ} {W : ℝ} (c : Continuous φ) (p : Function.Periodic φ W) (z : W ≠ 0) :
    (∃ C, ∀ T, ‖∫ x in 0..T, φ x‖ ≤ C) ↔ ∫ x in 0..W, φ x = 0 := by
  refine ⟨fun ⟨C, h⟩ => by_contra fun n => ?_, fun h => ?_⟩
  · obtain ⟨m, l⟩ := exists_lt_nsmul (norm_pos_iff.2 n) C
    have := h (0 + (m : ℤ) • W)
    rw [p.intervalIntegral_add_zsmul_eq _ _ c.intervalIntegrable] at this
    exact l.not_ge (by simpa using this)
  · have q : Function.Periodic (fun T => ∫ x in 0..T, φ x) W := fun T => by simp [p.intervalIntegral_add_eq_add _ _ c.intervalIntegrable, h]
    simpa using (q.isBounded_of_continuous z (intervalIntegral.continuous_primitive c.intervalIntegrable 0)).exists_norm_le

theorem periodic_cusp {E : Type} {f : ℍ → E} (i : ∀ γ ∈ Gamma0 N, ∀ z : ℍ, f (γ • z) = f z) (γ : SL(2, ℤ)) (z : ℍ) :
    Function.Periodic (fun x : ℝ => f (γ • (x +ᵥ z))) N := fun x => by
  have m := (Gamma_normal N).conj_mem _ (ModularGroup_T_pow_mem_Gamma N N dvd_rfl) γ
  refine .trans ?_ (i _ (Gamma0_mem.2 (Gamma_mem.1 m).2.2.1) _)
  simp only [mul_smul, inv_smul_smul, modular_T_zpow_smul, vadd_vadd, add_comm, Int.cast_natCast]

abbrev ofRat : GL (Fin 2) ℚ →* GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ)

theorem ofRat_int (γ : SL(2, ℤ)) (z : ℍ) : ofRat (γ.mapGL ℚ) • z = γ • z := by rw [Matrix.SpecialLinearGroup.map_mapGL]; rfl

def Cuspidal (f : ℍ → ℂ) : Prop := ∀ γ (z : ℍ), ∃ C, ∀ T : ℝ, ‖∫ x in 0..T, f (ofRat γ • (x +ᵥ z))‖ ≤ C

theorem cuspidal (h : IsCuspForm N f) (n : N ≠ 0) : Cuspidal f := fun γ z => by
  obtain ⟨δ, e⟩ := (γ • OnePoint.infty : OnePoint ℚ).exists_mem_SL2 ℤ
  obtain ⟨β, rfl⟩ := mul_left_surjective (δ.mapGL ℚ) γ
  rw [mul_smul, smul_left_cancel_iff, eq_comm, OnePoint.smul_infty_eq_self_iff] at e
  have d : β 0 0 ≠ 0 ∧ β 1 1 ≠ 0 := by simpa [Matrix.det_fin_two, e] using β.det_ne_zero
  have s (x : ℝ) : ofRat β • (x +ᵥ z) = (β 0 0 / β 1 1 * x) +ᵥ ofRat β • z := by
    ext; simp [coe_smul, num, denom, e]; ring
  have c := h.isPeriodic.1.comp (continuous_const_smul (δ : GL (Fin 2) ℝ))
  obtain ⟨C, l⟩ := (primitive_bounded (c.comp (f := (· +ᵥ ofRat β • z)) (by fun_prop)) (periodic_cusp h.invariant δ _) (mod_cast n)).2 (h.cuspidal δ _)
  refine ⟨‖(β 0 0 / β 1 1 : ℝ)⁻¹‖ * C, fun T => ?_⟩
  simp only [map_mul, mul_smul, s, ofRat_int]
  rw [intervalIntegral.integral_comp_mul_left (fun x => f (δ • (x +ᵥ ofRat β • z))) (by simpa using d), norm_smul, mul_zero]
  exact mul_le_mul_of_nonneg_left (l _) (norm_nonneg _)

theorem isCuspForm_combination (h : IsCuspForm N f) (n : N ≠ 0) {M} (m : M ≠ 0) {ι : Type} [Fintype ι] {σ : ι → ℍ → ℍ} (q : ∀ i, ∃ γ, ∀ z, σ i z = ofRat γ • z)
    (r : ∀ i, ∃ r : SL(2, ℝ), ∀ z, σ i z = r • z) {g} {w : ι → ℂ} (e : ∀ z, g z = ∑ i, w i * f (σ i z)) (i : ∀ γ ∈ Gamma0 M, ∀ z : ℍ, g (γ • z) = g z) :
    IsCuspForm M g ∧ ∀ μ, HasEigenvalue μ f → HasEigenvalue μ g := by
  obtain ⟨μ, k⟩ := h.hasEigenvalue
  obtain ⟨C, b⟩ := h.bounded n
  choose γ q using q
  choose ρ r using r
  have t μ (k : HasEigenvalue μ f) : HasEigenvalue μ g := by convert HasEigenvalue.sum (s := .univ) fun i _ => (k.comp (ρ i)).smul (w i); ext; simp [e, r]
  have s := t μ k
  refine ⟨⟨s.1, ⟨μ, s.2⟩, i, fun δ => ⟨0, .of_bound (∑ i, ‖w i‖ * C) (.of_forall fun z => ?_)⟩, fun δ z => ?_⟩, t⟩
  · simpa [e] using norm_sum_le_of_le .univ fun i _ => norm_mul_le_of_le (le_refl ‖w i‖) (b (σ i (δ • z)))
  · choose D l using fun i => cuspidal h n (γ i * δ.mapGL ℚ) z
    have c := s.continuous.comp (continuous_const_smul (δ : GL (Fin 2) ℝ))
    refine (primitive_bounded (c.comp (f := (· +ᵥ z)) (by fun_prop)) (periodic_cusp i δ z) (mod_cast m)).1
      ⟨∑ i, ‖w i‖ * D i, fun T => .trans (le_of_eq ?_) (norm_sum_le_of_le _ fun i _ => norm_mul_le_of_le le_rfl (l i T))⟩
    have := k.continuous
    simp only [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_finsetSum fun i _ => Continuous.intervalIntegrable (by fun_prop) _ _]
    simp only [Function.comp_apply, e, q, map_mul, mul_smul, ofRat_int]
    rfl

theorem isCuspForm_sum (h : IsCuspForm N f) (n : N ≠ 0) {M} (m : M ≠ 0) {ι : Type} [Fintype ι] {σ : ι → ℍ → ℍ} (q : ∀ i, ∃ γ, ∀ z, σ i z = ofRat γ • z)
    (r : ∀ i, ∃ r : SL(2, ℝ), ∀ z, σ i z = r • z) {g} (e : ∀ z, g z = ∑ i, f (σ i z)) (i : ∀ γ ∈ Gamma0 M, ∀ z : ℍ, g (γ • z) = g z) : IsCuspForm M g :=
  (isCuspForm_combination h n m q r (w := 1) (by simpa using e) i).1

end Maass.Automorphic.Lift
