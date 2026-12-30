import Gln.Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.Hypotheses

open NumberField IsDedekindDomain Matrix FontaineMazurTheory.Automorphy.CMFields

namespace ReciprocityAllWeights.GaloisAwayFromEll

def AwayFromEll : Prop :=
  AutomorphicRepresentationsGL.IsRecs AutomorphicRepresentationsGL.rec' ∧ ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (r : ℕ) (P : AutomorphicRepresentationsGL.Cusp F (Fin r)), 0 < r → IsLAlgebraic P →
    ∃ (m : ℤ) (w : ℕ) (ρ' : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)) (π₀ : AutomorphicRepresentationsGL.Cusp F (Fin r)) (h : 0 < r ∧ π₀.Unitary),
      let π : AutomorphicRepresentationsGL.UC F := ⟨⟨r, π₀⟩, h⟩
      Continuous ρ' ∧ (∀ W : Submodule (PadicAlgCl ℓ) (Fin r → PadicAlgCl ℓ), (∀ g, ∀ v ∈ W, (ρ' g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) ∧
      P.1 = π₀.1.map (AutomorphicRepresentationsGL.mulFn fun g => (AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet g) : ℂ) ^ ((m : ℂ) - w / 2)) ∧ TotallyRealAndCMFunctoriality.Tempered π ∧
      (∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∉ v.asIdeal → MatchesAway σ.toRingHom ρ' w ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v)) ∧
      IsAlgebraicAtInfinity σ.toRingHom ρ' w π

end ReciprocityAllWeights.GaloisAwayFromEll
