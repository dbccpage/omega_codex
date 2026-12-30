import Mathlib

open Complex Module MeasureTheory

noncomputable section
namespace LocalLanglandsTheory.CircleWeights

theorem zpow_inj : Function.Injective fun m : ℤ => ((Circle.exp 1 : Circle) : ℂ) ^ m := by
  intro m m' h
  simp only [Circle.coe_exp, ← Complex.exp_int_mul] at h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h1 : ((m - m' : ℤ) : ℝ) = (2 * k : ℤ) * Real.pi := by
    have := congrArg Complex.im hk
    simp at this
    push_cast
    linarith
  by_cases hk0 : k = 0
  · subst hk0
    have : ((m - m' : ℤ) : ℝ) = 0 := by simpa using h1
    have : m - m' = 0 := by exact_mod_cast this
    omega
  · exact absurd ⟨((m - m' : ℤ) : ℚ), by rw [← h1]; simp⟩ (irrational_pi.intCast_mul (m := 2 * k) (by omega))

def chr (m : ℤ) : Circle →* ℂ where
  toFun t := (t : ℂ) ^ m
  map_one' := by simp
  map_mul' a b := by simp [mul_zpow]

theorem indep (s : Finset ℤ) (a : ℤ → ℂ) (h : ∀ t : ℂ, ‖t‖ = 1 → ∑ m ∈ s, a m * t ^ m = 0) : ∀ m ∈ s, a m = 0 := by
  have hi : Function.Injective chr := fun m m' e => zpow_inj (DFunLike.congr_fun e (Circle.exp 1))
  have := (linearIndependent_monoidHom Circle ℂ).comp chr hi
  refine linearIndependent_iff'.1 this s a ?_
  funext t
  have := h t (Circle.norm_coe t)
  simpa [chr, Finset.sum_apply] using this

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

def W (T : Circle →* End ℂ E) (m : ℤ) : Submodule ℂ E := ⨅ t : Circle, (T t).eigenspace ((t : ℂ) ^ m)

theorem mem_W (T : Circle →* End ℂ E) (m : ℤ) (v : E) : v ∈ W T m ↔ ∀ t : Circle, T t v = (t : ℂ) ^ m • v := by
  simp [W, Submodule.mem_iInf]

theorem W_indep (T : Circle →* End ℂ E) : iSupIndep (W T) :=
  ((End.eigenspaces_iSupIndep (T (Circle.exp 1))).comp zpow_inj).mono fun _ => iInf_le _ _

theorem fourier_eq (m : ℤ) (x : AddCircle (1 : ℝ)) : fourier m x = ((AddCircle.toCircle x : Circle) : ℂ) ^ m := by
  rw [fourier_apply, AddCircle.toCircle_zsmul]
  simp

theorem W_top (T : Circle →* End ℂ E) (hT : ∀ v, Continuous fun t => T t v) : ⨆ m, W T m = ⊤ := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro v hv
  let F : C(AddCircle (1 : ℝ), E) := ⟨fun x => T (AddCircle.toCircle x) v, (hT v).comp AddCircle.continuous_toCircle⟩
  have hint : ∀ m, Integrable (fun x => fourier (-m) x • F x) (AddCircle.haarAddCircle (T := 1)) := fun m =>
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  have hW : ∀ m, fourierCoeff F m ∈ W T m := by
    intro m
    rw [mem_W]
    intro t
    obtain ⟨y, rfl⟩ : ∃ y : AddCircle (1 : ℝ), AddCircle.toCircle y = t := by
      obtain ⟨y, hy⟩ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).surjective t
      exact ⟨y, by rw [← hy, AddCircle.homeomorphCircle_apply]⟩
    unfold fourierCoeff
    have h1 := (LinearMap.toContinuousLinearMap (T (AddCircle.toCircle y))).integral_comp_comm (hint m)
    simp only [LinearMap.coe_toContinuousLinearMap'] at h1
    rw [← h1, ← integral_smul, ← integral_add_left_eq_self
      (fun x => ((AddCircle.toCircle y : Circle) : ℂ) ^ m • fourier (-m) x • F x) y]
    congr 1
    funext x
    have hy : ((AddCircle.toCircle y : Circle) : ℂ) ^ m ≠ 0 := zpow_ne_zero _ (Circle.coe_ne_zero _)
    simp only [fourier_eq, F, ContinuousMap.coe_mk, AddCircle.toCircle_add, map_mul, map_smul, End.mul_apply, smul_smul,
      Circle.coe_mul, mul_zpow, zpow_neg]
    congr 1
    field_simp
  let f : C(AddCircle (1 : ℝ), ℂ) := ⟨fun x => innerSL ℂ v (F x), by fun_prop⟩
  have hf : ∀ m, fourierCoeff f m = 0 := by
    intro m
    have h1 := (innerSL ℂ v).integral_comp_comm (hint m)
    have h2 : innerSL ℂ v (fourierCoeff F m) = 0 :=
      Submodule.inner_left_of_mem_orthogonal (Submodule.mem_iSup_of_mem m (hW m)) hv
    rw [← h2]
    unfold fourierCoeff
    rw [← h1]
    simp only [map_smul, f, ContinuousMap.coe_mk]
  have hs := has_pointwise_sum_fourier_series_of_summable (f := f) (by rw [funext hf]; exact summable_zero) 0
  simp only [hf, zero_smul] at hs
  have h0 := hs.unique hasSum_zero
  simpa [f, F] using h0

theorem weights (Γ : Type) [Group Γ] (π : Γ →* End ℂ E) (T : Circle →* End ℂ E) (hT : ∀ v, Continuous fun t => T t v)
    (hπ : ∀ g, star (π g) * π g = 1) (hc : ∀ g t, π g * T t = T t * π g) :
    ∃ (s : Finset ℤ) (d : ℤ → ℕ) (r : ∀ m, Γ →* Matrix (Fin (d m)) (Fin (d m)) ℂ), (∀ m g, star (r m g) * r m g = 1) ∧
      (∀ m g, π g = 1 → r m g = 1) ∧ ∀ g t, LinearMap.trace ℂ E (π g * T t) = ∑ m ∈ s, (r m g).trace * (t : ℂ) ^ m := by
  classical
  have hN := Submodule.finite_ne_bot_of_iSupIndep (W_indep T)
  have hI : DirectSum.IsInternal (W T) := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (W_indep T) (W_top T hT)
  have hm : ∀ g m, ∀ v ∈ W T m, π g v ∈ W T m := by
    intro g m v hv
    rw [mem_W] at hv ⊢
    intro t
    rw [← End.mul_apply, ← hc, End.mul_apply, hv, map_smul]
  let R : ∀ m, Γ →* End ℂ (W T m) := fun m =>
    { toFun := fun g => (π g).restrict (hm g m)
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp }
  have hR : ∀ m g (v : W T m), (R m g v : E) = π g v := fun _ _ _ => rfl
  let e := fun m => LinearMap.toMatrixOrthonormal (stdOrthonormalBasis ℂ (W T m))
  refine ⟨hN.toFinset, fun m => finrank ℂ (W T m), fun m => (e m : End ℂ (W T m) →* _).comp (R m), ?_, ?_, ?_⟩
  · intro m g
    show star (e m (R m g)) * e m (R m g) = 1
    rw [← map_star, ← map_mul, ← map_one (e m)]
    congr 1
    refine LinearMap.ext fun v => ext_inner_left ℂ fun w => ?_
    rw [End.mul_apply, LinearMap.star_eq_adjoint, LinearMap.adjoint_inner_right, Submodule.coe_inner, hR, hR,
      ← LinearMap.adjoint_inner_right, ← LinearMap.star_eq_adjoint, ← End.mul_apply, hπ]
    rfl
  · intro m g h
    show e m (R m g) = 1
    rw [← map_one (e m)]
    congr 1
    ext v
    rw [hR, h]
    rfl
  · intro g t
    have hf : ∀ m, Set.MapsTo (π g * T t) (W T m) (W T m) := by
      intro m v hv
      rw [End.mul_apply, (mem_W T m v).1 hv t, map_smul]
      exact Submodule.smul_mem _ _ (hm g m v hv)
    rw [LinearMap.trace_eq_sum_trace_restrict' hI hN hf]
    refine Finset.sum_congr rfl fun m _ => ?_
    have : (π g * T t).restrict (hf m) = ((t : ℂ) ^ m) • R m g := by
      ext v
      show π g (T t v) = ((t : ℂ) ^ m) • π g v
      rw [(mem_W T m v).1 v.2 t, map_smul]
    rw [this, map_smul, smul_eq_mul, mul_comm, LinearMap.trace_eq_matrix_trace ℂ (stdOrthonormalBasis ℂ (W T m)).toBasis]
    rfl

end LocalLanglandsTheory.CircleWeights
