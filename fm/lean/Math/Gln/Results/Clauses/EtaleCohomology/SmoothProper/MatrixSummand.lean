import Gln.Results.Clauses.EtaleCohomology.SmoothProper.DirectSummandSteps
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.FinitenessContinuity

set_option autoImplicit false

noncomputable section

open ReciprocityAllWeights.EtaleCohomologyOfVarieties MainClauses.ArithmeticGeometry.Mixed

namespace MainClauses.ArithmeticGeometry.Proper

theorem isSummand {G : Type} [Group G] {ℓ r r' : ℕ} [Fact ℓ.Prime] {A B : OperatorSpace G ℚ_[ℓ]} {s : A.V →ₗ[ℚ_[ℓ]] B.V} {t : B.V →ₗ[ℚ_[ℓ]] A.V}
    (hs : A.IsMap B s) (ht : B.IsMap A t) (h : t ∘ₗ s = .id) {ρ : G →* GL (Fin r) (PadicAlgCl ℓ)} {ρ' : G →* GL (Fin r') (PadicAlgCl ℓ)}
    (hρ : A.HasMatrix ρ) (hρ' : B.HasMatrix ρ') : IsSummand ρ ρ' := by
  obtain ⟨b, hb⟩ := hρ
  obtain ⟨b', hb'⟩ := hρ'
  refine ⟨(LinearMap.toMatrix b b' s).map (algebraMap ℚ_[ℓ] _), (LinearMap.toMatrix b' b t).map (algebraMap ℚ_[ℓ] _), ?_, fun g => ⟨?_, ?_⟩⟩
  · rw [← Matrix.map_mul, ← LinearMap.toMatrix_comp, h, LinearMap.toMatrix_id, Matrix.map_one _ (map_zero _) (map_one _)]
  · have e : B.act g ∘ₗ s = s ∘ₗ A.act g := LinearMap.ext fun x => (hs g x).symm
    rw [hb, hb', ← Matrix.map_mul, ← Matrix.map_mul, ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp, e]
  · have e : t ∘ₗ B.act g = A.act g ∘ₗ t := LinearMap.ext (ht g)
    rw [hb, hb', ← Matrix.map_mul, ← Matrix.map_mul, ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp, e]

theorem summand (R : St_Retract) : St_Summand := fun K _ _ _ f d hf hp => by
  obtain ⟨Y, g, hg, h⟩ := R K f d hf hp
  refine ⟨Y, g, hg, fun Ω _ _ _ ℓ _ i r' ρ' hρ' => ?_⟩
  obtain ⟨s, t, hs, ht, h⟩ := h Ω ℓ i
  refine ⟨?_, fun r ρ hρ => isSummand hs ht h hρ hρ'⟩
  obtain ⟨b', -⟩ := hρ'
  have : Module.Finite ℚ_[ℓ] (space Ω g ℓ i).V := Module.Finite.of_basis b'
  have : Module.Finite ℚ_[ℓ] (space Ω f ℓ i).V := Module.Finite.of_surjective t fun x => ⟨s x, LinearMap.congr_fun h x⟩
  obtain ⟨ρ, hρ⟩ := ReciprocityAllWeights.EtaleCohomologyOfVarieties.Finite.exists_of_basis (f := f) (i := i) (Module.finBasis ℚ_[ℓ] (space Ω f ℓ i).V)
  exact ⟨_, ρ, _, hρ⟩

end MainClauses.ArithmeticGeometry.Proper
