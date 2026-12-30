import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.PlacesOverEll.Statement
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.InfinitePlaces.Statement

open NumberField IsDedekindDomain Matrix FontaineMazurTheory.Automorphy.CMFields

namespace FontaineMazurTheory

def GeometricRepsOfCMFieldsAutomorphic : Prop :=
  AutomorphicRepresentationsGL.IsRecs AutomorphicRepresentationsGL.rec' ∧
  ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F], IsTotallyReal F ∨ IsCMField F →
  ∀ (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (r : ℕ)
    (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)),
    Continuous ρ →
    0 < r → (∀ W : Submodule (PadicAlgCl ℓ) (Fin r → PadicAlgCl ℓ), (∀ g, ∀ v ∈ W, (ρ g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) →
    {𝔭 : Ideal (𝓞 F) | ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧
      ∃ g ∈ 𝔓.inertia Gal(AlgebraicClosure F/F), ρ g ≠ 1}.Finite →
    IsDeRham ρ →
    ∃ (m w : ℕ) (ρ' : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)) (π : AutomorphicRepresentationsGL.UC F),
      (∀ g, (ρ' (i.autCongr.symm g)).val = (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) (cyclotomicCharacter _ ℓ g.toRingEquiv))⁻¹ ^ m • (ρ g).val) ∧
      π.1.1 = r ∧ (∀ v, π.1.2.IsLoc v (π.1.2.loc v)) ∧
      (∀ v, AutomorphicRepresentationsGL.HasRealParameter (AutomorphicRepresentationsGL.jR v) π.1.2.1 (π.1.2.parR v)) ∧ (∀ v, AutomorphicRepresentationsGL.HasComplexParameter (AutomorphicRepresentationsGL.jC v) π.1.2.1 (π.1.2.parC v)) ∧
      TotallyRealAndCMFunctoriality.Tempered π ∧
      (∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∉ v.asIdeal → MatchesAway σ.toRingHom ρ' w ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v)) ∧
      (∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal → MatchesAbove σ.toRingHom ρ' w ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v)) ∧
      IsAlgebraicAtInfinity σ.toRingHom ρ' w π ∧ MatchesWeights σ.toRingHom ρ' w π

end FontaineMazurTheory
