import Mathlib

noncomputable section
namespace AutomorphicGLn.Family.Spectral.Phase
open MeasureTheory ComplexConjugate
open scoped Pointwise

theorem exists_factor {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] (w : M →ₗ[ℂ] N)
    (l : M →ₗ[ℂ] ℂ) (h : ∀ x, w x = 0 → l x = 0) : ∃ Λ : N →ₗ[ℂ] ℂ, ∀ x, l x = Λ (w x) := by
  have : l ∈ LinearMap.range w.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact h
  obtain ⟨Λ, rfl⟩ := this
  exact ⟨Λ, fun _ => rfl⟩

theorem exists_expansion {X ι : Type} [MeasurableSpace X] [Finite ι] (μ : Measure X) (E : Submodule ℂ (X → ℂ))
    (mem : ∀ W ∈ E, MemLp W 2 μ) (definite : ∀ W ∈ E, ∫ x, W x * conj (W x) ∂μ = 0 → W = 0)
    (W : ι → X → ℂ) (hW : ∀ i, W i ∈ E) :
    ∃ (m : ℕ) (e : Fin m → X → ℂ), (∀ j, e j ∈ E) ∧ ∀ i, W i = ∑ j, (∫ x, W i x * conj (e j x) ∂μ) • e j := by
  let S := Submodule.span ℂ (Set.range W)
  have le : S ≤ E := Submodule.span_le.2 (Set.range_subset_iff.2 hW)
  have : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range W)
  let L : S →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun x := (mem x (le x.2)).toLp x, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have inn (x y : S) : inner ℂ (L y) (L x) = ∫ a, x.1 a * conj (y.1 a) ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(mem x (le x.2)).coeFn_toLp, (mem y (le y.2)).coeFn_toLp] with a hx hy
    rw [← hx, ← hy]
    rfl
  have inj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun x hx =>
    Subtype.ext (definite x (le x.2) (by rw [← inn, hx, inner_zero_left]))
  let b := stdOrthonormalBasis ℂ (LinearMap.range L)
  choose e he using fun j => LinearMap.mem_range.1 (b j).2
  refine ⟨_, fun j => e j, fun j => le (e j).2, fun i => ?_⟩
  let x : S := ⟨W i, Submodule.subset_span ⟨i, rfl⟩⟩
  have : x = ∑ j, inner ℂ (L (e j)) (L x) • e j := inj <| by
    have := congrArg Subtype.val (b.sum_repr' ⟨L x, x, rfl⟩)
    simpa only [map_sum, map_smul, he, Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner] using this.symm
  simpa only [inn, Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val this

theorem prod_mem_of_fibres {α A : Type} [CommRing A] [Algebra ℂ A] (T : Finset α) (u : α → ℕ) (S : α → Set A)
    (R : Submodule ℂ A) (h : ∀ a : α → A, (∀ v ∈ T, a v ∈ S v) → ∏ v ∈ T, a v ∈ R) (x : ℕ → A)
    (hx : ∀ p ∈ T.image u, x p ∈ ∏ v ∈ T with u v = p, Submodule.span ℂ (S v)) : ∏ p ∈ T.image u, x p ∈ R := by
  have key (P : Finset ℕ) (M : ℕ → Submodule ℂ A) (h : ∀ p ∈ P, x p ∈ M p) : ∏ p ∈ P, x p ∈ ∏ p ∈ P, M p := by
    induction P using Finset.induction_on with
    | empty => simpa using Submodule.one_le.1 (le_refl (1 : Submodule ℂ A))
    | insert p P hp ih =>
      rw [Finset.prod_insert hp, Finset.prod_insert hp]
      exact Submodule.mul_mem_mul (h p (by simp)) (ih fun q hq => h q (by simp [hq]))
  have := key _ _ hx
  rw [Finset.prod_fiberwise_of_maps_to fun v hv => Finset.mem_image_of_mem u hv, Submodule.prod_span] at this
  refine Submodule.span_le.2 (fun y hy => ?_) this
  obtain ⟨a, ha, rfl⟩ := (Set.mem_finsetProd _ _ _).1 hy
  exact h a fun v hv => ha hv

end AutomorphicGLn.Family.Spectral.Phase
