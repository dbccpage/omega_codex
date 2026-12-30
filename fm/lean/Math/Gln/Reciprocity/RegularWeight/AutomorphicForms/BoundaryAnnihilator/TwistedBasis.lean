import Mathlib
section
open Matrix
noncomputable section
namespace AutomorphicCohomology
namespace TwistedBasisCondition
namespace TwistedBasisStatement
def TwistedBasisCondition₂ : Prop := ∀ (R I D N : Type) [CommRing R] [AddCommGroup N] [Module R N] [Fintype I] [Fintype D] [DecidableEq D]
  (σ : R →+* ℂ) (d : ℕ) (u₀ : I → N →ₛₗ[σ] ℂ) (P' : Matrix D (Fin d) ℂ) (P : Matrix (Fin d) D ℂ), P * P' = 1 → P' * P = 1 →
  Module.Free R N → Module.Finite R N →
  (∀ (m : ℕ) (b : Module.Basis (Fin m) R N), LinearIndependent ℂ (fun j i => u₀ i (b j)) ∧
    Submodule.span ℂ (Set.range fun j i => u₀ i (b j)) = ⊤) →
  ∀ (m : ℕ) (b : Module.Basis (Fin m) R (Fin d → N)), LinearIndependent ℂ (fun j i => P' *ᵥ fun c => u₀ i (b j c)) ∧
    Submodule.span ℂ (Set.range fun j i => P' *ᵥ fun c => u₀ i (b j c)) = ⊤
end TwistedBasisStatement
end TwistedBasisCondition
end AutomorphicCohomology
end
end
section
open Matrix
noncomputable section
namespace AutomorphicCohomology
namespace TwistedBasisCondition
theorem twistedBasisCondition_holds : TwistedBasisStatement.TwistedBasisCondition₂ := by
  intro R I D N _ _ _ _ _ _ σ d u₀ P' P h1 h2 hfr hfi hbc m b
  haveI : Nontrivial R := σ.domain_nontrivial
  let U : (Fin d → N) →ₛₗ[σ] (I → D → ℂ) :=
    { toFun := fun y i => P' *ᵥ fun c => u₀ i (y c)
      map_add' := fun y y' => by funext i; simp [← Matrix.mulVec_add]; rfl
      map_smul' := fun r y => by funext i; simp [← Matrix.mulVec_smul]; rfl }
  have hUb : (fun j i => P' *ᵥ fun c => u₀ i (b j c)) = fun j => U (b j) := rfl
  rw [hUb]
  let e := Module.finBasis R N
  obtain ⟨hli, hsp⟩ := hbc _ e
  have hS : ∀ y, U y ∈ Submodule.span ℂ (Set.range fun j => U (b j)) := by
    intro y
    rw [← b.sum_repr y, map_sum]
    exact Submodule.sum_mem _ fun j _ => by
      rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hφ : ∀ (c : Fin d) (f : I → ℂ), (fun i => P' *ᵥ Pi.single c (f i)) ∈ Submodule.span ℂ (Set.range fun j => U (b j)) := by
    intro c f
    have hf : f ∈ Submodule.span ℂ (Set.range fun j i => u₀ i (e j)) := by rw [hsp]; exact Submodule.mem_top
    let φ : (I → ℂ) →ₗ[ℂ] (I → D → ℂ) :=
      { toFun := fun f i => P' *ᵥ Pi.single c (f i)
        map_add' := fun f g => by funext i; simp [Pi.single_add, Matrix.mulVec_add]
        map_smul' := fun a f => by
          funext i
          show P' *ᵥ Pi.single c (a * f i) = a • (P' *ᵥ Pi.single c (f i))
          have : Pi.single c (a * f i) = a • (Pi.single c (f i) : Fin d → ℂ) := by
            ext c'; by_cases h : c' = c
            · subst h; simp
            · simp [h]
          rw [this, Matrix.mulVec_smul] }
    have hm : φ f ∈ (Submodule.span ℂ (Set.range fun j i => u₀ i (e j))).map φ := Submodule.mem_map_of_mem hf
    rw [Submodule.map_span] at hm
    refine Submodule.span_le.2 ?_ hm
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    have hk : φ (fun i => u₀ i (e k)) = U (Pi.single c (e k)) := by
      funext i
      show P' *ᵥ Pi.single c (u₀ i (e k)) = P' *ᵥ fun c' => u₀ i ((Pi.single c (e k) : Fin d → N) c')
      congr 1
      funext c'
      by_cases h : c' = c
      · subst h; simp
      · simp [h]
    rw [SetLike.mem_coe, hk]
    exact hS _
  have hspan : Submodule.span ℂ (Set.range fun j => U (b j)) = ⊤ := by
    rw [eq_top_iff]
    intro F _
    have hF : F = ∑ c, fun i => P' *ᵥ Pi.single c ((P *ᵥ F i) c) := by
      funext i
      rw [Finset.sum_apply, ← Matrix.mulVec_sum, Finset.univ_sum_single, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
    rw [hF]
    exact Submodule.sum_mem _ fun c _ => hφ c _
  refine ⟨linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge ?_, hspan⟩
  have hm : m = d * Module.finrank R N := by
    have h₁ := Module.finrank_eq_card_basis b
    have h₂ := Module.finrank_eq_card_basis (Pi.basis fun _ : Fin d => e)
    simp at h₁ h₂
    omega
  have hI : Fintype.card I = Module.finrank R N := by
    have := Module.finrank_eq_card_basis (Module.Basis.mk hli hsp.ge)
    simp at this
    omega
  have hD : Fintype.card D = d := by
    let L : (Fin d → ℂ) ≃ₗ[ℂ] (D → ℂ) := LinearEquiv.ofLinear (Matrix.toLin' P') (Matrix.toLin' P)
      (by rw [← Matrix.toLin'_mul, h2, Matrix.toLin'_one]) (by rw [← Matrix.toLin'_mul, h1, Matrix.toLin'_one])
    have := L.finrank_eq
    simp at this
    omega
  have hV : Module.finrank ℂ (I → D → ℂ) = Fintype.card I * Fintype.card D := by
    rw [← (LinearEquiv.curry ℂ ℂ I D).finrank_eq]; simp
  rw [Fintype.card_fin, hV, hI, hD, hm, mul_comm]
end TwistedBasisCondition
end AutomorphicCohomology
end
end
