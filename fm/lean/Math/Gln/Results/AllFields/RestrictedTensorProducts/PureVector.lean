import Gln.Results.AllFields.RestrictedTensorProducts.Steps
import Mathlib.LinearAlgebra.Dual.Lemmas

set_option autoImplicit false

open Module Filter

noncomputable section
namespace MainClauses.ArithmeticGeometry.FlathDecomposition

namespace Pure
variable {O X Y J : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

theorem eqv_lift {b : O → End ℂ Y} {a : O → End ℂ X} {f : Y →ₗ[ℂ] X} (hf : IsEquivariant₂ b a f) (α : FreeAlgebra ℂ O) (y : Y) :
    f (FreeAlgebra.lift ℂ b α y) = FreeAlgebra.lift ℂ a α (f y) := by
  induction α using FreeAlgebra.induction generalizing y with
  | grade0 r => rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul]
  | grade1 o => rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]; exact hf o y
  | mul α β h1 h2 => rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, h1, h2]
  | add α β h1 h2 => rw [map_add, map_add (FreeAlgebra.lift ℂ a), LinearMap.add_apply, LinearMap.add_apply, map_add, h1, h2]

variable {b : O → End ℂ Y} {a : O → End ℂ X} (E : X ≃ₗ[ℂ] (J →₀ Y)) (hE : ∀ o x j, E (a o x) j = b o (E x j))
include hE

theorem pure_of (x : X) (y : Y) (h : ∀ j, ∃ c : ℂ, E x j = c • y) : ∃ f, IsEquivariant₂ b a f ∧ f y = x := by
  classical
  choose c hc using h
  have s : ∀ j o z, E.symm (Finsupp.single j (b o z)) = a o (E.symm (Finsupp.single j z)) := fun j o z => E.injective (by
    ext k
    rw [hE, E.apply_symm_apply, E.apply_symm_apply, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs
    · rfl
    · exact (map_zero _).symm)
  refine ⟨∑ j ∈ (E x).support, c j • (E.symm.toLinearMap ∘ₗ Finsupp.lsingle j), fun o z => ?_, E.injective ?_⟩
  · simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_coe, s,
      map_sum, map_smul]
  · simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_coe,
      map_sum, map_smul, LinearEquiv.apply_symm_apply, Finsupp.smul_single, ← hc]
    exact Finsupp.sum_single (E x)

theorem step (hD : Density) (hb : Simple b) (hs : Schur b) (x : X) (hx : x ≠ 0) :
    ∃ α, FreeAlgebra.lift ℂ a α x ≠ 0 ∧ ∃ y f, IsEquivariant₂ b a f ∧ f y = FreeAlgebra.lift ℂ a α x := by
  classical
  obtain ⟨j₀, h₀⟩ : ∃ j, E x j ≠ 0 := by
    by_contra h
    exact hx (E.map_eq_zero_iff.1 (Finsupp.ext fun j => by_contra fun k => h ⟨j, k⟩))
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℂ h₀
  obtain ⟨α, hα⟩ := hD O Y b hb hs ((E x).support.image (E x)) (LinearMap.smulRight l (E x j₀))
  have key : ∀ j, E (FreeAlgebra.lift ℂ a α x) j = l (E x j) • E x j₀ := fun j => by
    have h1 : E (FreeAlgebra.lift ℂ a α x) j = FreeAlgebra.lift ℂ b α (E x j) :=
      eqv_lift (f := Finsupp.lapply j ∘ₗ E.toLinearMap) (fun o z => hE o z j) α x
    rw [h1]
    by_cases h : E x j = 0
    · rw [h, map_zero, map_zero, zero_smul]
    · exact hα _ (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.2 h))
  refine ⟨α, fun h => h₀ ?_, E x j₀, pure_of E hE _ _ fun j => ⟨_, key j⟩⟩
  have := key j₀
  rw [h, hl, one_smul, map_zero] at this
  exact this.symm
end Pure
open Pure

theorem asPure : AsPure := by
  classical
  intro hD hI ι X O Y _ _ _ _ a b e hj hb ho K hK hX
  choose J E hE using fun i => hI ι X (Y i) O a i (b i) hj (hb i).1 (ho i)
  have := hj.2.1
  obtain ⟨x₀, h₀⟩ := exists_ne (0 : X)
  have ev : ∀ᶠ i in cofinite, ∃ f, IsEquivariant₂ (b i) (a i) f ∧ f (e i) = x₀ := by
    filter_upwards [hK, hX x₀] with i h1 h2
    exact pure_of (E i) (hE i) x₀ _ fun j => h1 _ fun k hk => by rw [← hE, h2 k hk]
  obtain ⟨S, hS⟩ : ∃ S : Finset ι, ∀ i ∉ S, ∃ f, IsEquivariant₂ (b i) (a i) f ∧ f (e i) = x₀ :=
    ⟨(eventually_cofinite.1 ev).toFinset, fun i hi => by_contra fun h => hi ((Set.Finite.mem_toFinset _).2 h)⟩
  have main : ∀ T : Finset ι, T ⊆ S → ∃ x : X, x ≠ 0 ∧ (∀ i ∉ S, ∃ f, IsEquivariant₂ (b i) (a i) f ∧ f (e i) = x) ∧
      ∀ i ∈ T, ∃ y f, IsEquivariant₂ (b i) (a i) f ∧ f y = x := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨x₀, h₀, hS, fun i hi => absurd hi (Finset.notMem_empty i)⟩
    | insert i T hi ih =>
      intro sub
      obtain ⟨x, hx, h1, h2⟩ := ih ((Finset.subset_insert i T).trans sub)
      obtain ⟨α, n0, hα⟩ := step (E i) (hE i) hD (hb i).1 (hb i).2 x hx
      have keep : ∀ j, j ≠ i → ∀ y, (∃ f, IsEquivariant₂ (b j) (a j) f ∧ f y = x) →
          ∃ f, IsEquivariant₂ (b j) (a j) f ∧ f y = FreeAlgebra.lift ℂ (a i) α x := by
        rintro j ji y ⟨f, hf, rfl⟩
        refine ⟨FreeAlgebra.lift ℂ (a i) α ∘ₗ f, fun o z => ?_, rfl⟩
        rw [LinearMap.comp_apply, LinearMap.comp_apply, hf o z]
        exact (eqv_lift (f := a j o) (fun o' w => LinearMap.congr_fun (hj.1 j i ji o o').eq w) α (f z)).symm
      refine ⟨_, n0, fun j hj' => keep j (fun h => hj' (sub (Finset.mem_insert.2 (Or.inl h)))) _ (h1 j hj'), fun j hj' => ?_⟩
      by_cases h : j = i
      · subst h; exact hα
      · obtain ⟨y, hy⟩ := h2 j ((Finset.mem_insert.1 hj').resolve_left h)
        exact ⟨y, keep j h y hy⟩
  obtain ⟨x, hx, h1, h2⟩ := main S subset_rfl
  have : ∀ i, ∃ y : Y i, (i ∉ S → y = e i) ∧ ∃ f, IsEquivariant₂ (b i) (a i) f ∧ f y = x := fun i => by
    by_cases h : i ∈ S
    · obtain ⟨y, hy⟩ := h2 i h
      exact ⟨y, fun n => absurd h n, hy⟩
    · exact ⟨e i, fun _ => rfl, h1 i h⟩
  choose e' h3 h4 using this
  exact ⟨x, e', hx, S.eventually_cofinite_notMem.mono h3, h4⟩

end MainClauses.ArithmeticGeometry.FlathDecomposition
