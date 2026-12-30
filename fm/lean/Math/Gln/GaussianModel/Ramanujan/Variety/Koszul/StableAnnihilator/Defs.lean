import Mathlib

noncomputable section

namespace RamanujanBound

variable (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]

def stable : Ideal R where
  carrier := {c | ∃ u : M →ₗ[R] M →₀ R, ∀ m, Finsupp.linearCombination R id (u m) = c • m}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨u, h⟩ ⟨v, h'⟩ => ⟨u + v, by simp [h, h', add_smul]⟩
  smul_mem' := fun a _ ⟨u, h⟩ => ⟨a • u, by simp [h, mul_smul]⟩

variable {R M} {N F : Type} [AddCommGroup N] [Module R N] [AddCommGroup F] [Module R F] {c : R}

theorem mem_stable [Module.Projective R F] (u : M →ₗ[R] F) (v : F →ₗ[R] M) (h : ∀ m, v (u m) = c • m) : c ∈ stable R M := by
  obtain ⟨w, hw⟩ := Module.projective_lifting_property _ v (Finsupp.linearCombination_id_surjective R M)
  exact ⟨w ∘ₗ u, fun m => (LinearMap.congr_fun hw _).trans (h m)⟩

theorem exists_section_of_stable (h : c ∈ stable R M) {p : N →ₗ[R] M} (hp : Function.Surjective p) : ∃ u : M →ₗ[R] N, ∀ m, p (u m) = c • m := by
  obtain ⟨u, h⟩ := h
  obtain ⟨w, hw⟩ := Module.projective_lifting_property p (Finsupp.linearCombination R id) hp
  exact ⟨w ∘ₗ u, fun m => (LinearMap.congr_fun hw _).trans (h m)⟩

end RamanujanBound
