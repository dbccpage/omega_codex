import Mathlib.RingTheory.Noetherian.Basic

noncomputable section
namespace Classicality
namespace FiniteImageLift

theorem fg_lift {P A L M : Type} [CommRing P] [CommRing A] [IsNoetherianRing A] [AddCommGroup L] [Module P L]
    [AddCommGroup M] [Module P M] (α : A →+* P) (g : L →ₗ[P] M) {r : ℕ} (y : Fin r → M)
    (hy : ∀ x : M, ∃ a : Fin r → A, x = ∑ k, α (a k) • y k) :
    ∃ (s : ℕ) (z : Fin s → L), ∀ x : L, ∃ b : Fin s → A, g (x - ∑ l, α (b l) • z l) = 0 := by
  let N : Submodule A (Fin r → A) :=
    { carrier := {a | ∑ k, α (a k) • y k ∈ LinearMap.range g}
      add_mem' := fun {a b} ha hb => by
        have e : ∑ k, α ((a + b) k) • y k = ∑ k, α (a k) • y k + ∑ k, α (b k) • y k := by
          simp [map_add, add_smul, Finset.sum_add_distrib]
        show ∑ k, α ((a + b) k) • y k ∈ LinearMap.range g
        rw [e]
        exact add_mem ha hb
      zero_mem' := by
        show ∑ k, α ((0 : Fin r → A) k) • y k ∈ LinearMap.range g
        simp
      smul_mem' := fun c a ha => by
        have e : ∑ k, α ((c • a) k) • y k = α c • ∑ k, α (a k) • y k := by
          simp [smul_eq_mul, map_mul, mul_smul, Finset.smul_sum]
        show ∑ k, α ((c • a) k) • y k ∈ LinearMap.range g
        rw [e]
        exact Submodule.smul_mem _ _ ha }
  obtain ⟨s, gen, hgen⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian N)
  have hz : ∀ l, ∃ w, g w = ∑ k, α (gen l k) • y k := fun l => by
    have h1 : gen l ∈ N := hgen ▸ Submodule.subset_span ⟨l, rfl⟩
    exact LinearMap.mem_range.1 h1
  choose z hz using hz
  refine ⟨s, z, fun x => ?_⟩
  obtain ⟨a, ha⟩ := hy (g x)
  have haN : a ∈ N := show ∑ k, α (a k) • y k ∈ LinearMap.range g from ha ▸ LinearMap.mem_range_self g x
  rw [← hgen, Submodule.mem_span_range_iff_exists_fun] at haN
  obtain ⟨b, hb⟩ := haN
  refine ⟨b, ?_⟩
  rw [map_sub, sub_eq_zero, ha, map_sum]
  simp_rw [map_smul, hz, ← hb]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

end FiniteImageLift
end Classicality
