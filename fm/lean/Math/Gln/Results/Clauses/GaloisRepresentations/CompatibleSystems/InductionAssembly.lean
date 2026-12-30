import Gln.Results.Clauses.GaloisRepresentations.CompatibleSystems.InducedDeRham
import Gln.Results.Clauses.GaloisRepresentations.CompatibleSystems.InducedRepresentation
import Gln.Results.Clauses.GaloisRepresentations.CompatibleSystems.ArtinFormalism
import Gln.Reciprocity.AllWeights.AutomorphicForms.GaloisConjugates.Main

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.System

theorem inductions : Inductions := fun _ _ _ _ h => ⟨exists_restriction h, fun _ t _ _ _ _ _ g s => ⟨exists_induced t _, fun _ _ ind =>
  ⟨⟨continuous_induced t g ind, ramified_induced t g ind, isDeRham_induced t g.deRham ind⟩, isSemisimple_induced t s ind,
    fun _ m => matches_induced t g ind m⟩⟩⟩

theorem algebraicInduction_of (rec : IsobaricReciprocity) : AlgebraicInduction := by
  intro F K _ _ h B alg
  obtain ⟨σ, -⟩ := FontaineMazurTheory.Automorphy.Completion.exists_equiv_comp (ℓ := 2) (algebraMap ℚ _) (algebraMap ℚ ℂ)
  have : IsAlgClosure F CharactersWithLocalConditions.Qb := ⟨inferInstance, .tower_top (K := ℚ) F⟩
  have : IsAlgClosure K CharactersWithLocalConditions.Qb := ⟨inferInstance, .tower_top (K := ℚ) K⟩
  have f := rec.2 F (IsAlgClosure.equiv F CharactersWithLocalConditions.Qb (AlgebraicClosure F)) 2 σ
  obtain ⟨ρ, g, s, m⟩ := (rec.2 K (IsAlgClosure.equiv K CharactersWithLocalConditions.Qb (AlgebraicClosure K)) 2 σ).galois B alg
  obtain ⟨⟨res, t⟩, all⟩ := inductions F K h
  obtain ⟨⟨n, τ, ind⟩, each⟩ := all res t 2 σ _ ρ g s
  obtain ⟨g', s', iff⟩ := each n τ ind
  obtain ⟨A, -, k⟩ := f.automorphic n τ g' s'
  exact ⟨⟨A, (iff B m A).1 k, fun Z z => f.form_unique n τ Z A ((iff B m Z).2 z) k⟩, fun Z z => (f.compatible n τ Z g' s' ((iff B m Z).2 z)).1⟩

end MainClauses.ArithmeticGeometry.System
