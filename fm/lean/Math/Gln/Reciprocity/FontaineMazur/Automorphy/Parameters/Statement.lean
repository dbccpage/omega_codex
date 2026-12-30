import Gln.Reciprocity.FontaineMazur.Automorphy.Parameters.Defs
import Gln.Reciprocity.FontaineMazur.Automorphy.LocalGlobalCompatibility.Statement

open NumberField Matrix FontaineMazurTheory.Local.Parameters FontaineMazurTheory.Automorphy.Parameters

namespace FontaineMazurTheory

def GeometricRepresentationsHaveTheirForms : Prop :=
  AutomorphicRepresentationsGL.IsRecs AutomorphicRepresentationsGL.rec' ∧
  ∀ (ℓ : ℕ) [prime : Fact ℓ.Prime] (σ : PadicAlgCl ℓ →+* ℂ) (r : ℕ) (ρ : Gal(AlgebraicClosure ℚ/ℚ) →* GL (Fin r) (PadicAlgCl ℓ)),
    Continuous ρ →
    0 < r → (∀ W : Submodule (PadicAlgCl ℓ) (Fin r → PadicAlgCl ℓ), (∀ g, ∀ v ∈ W, (ρ g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) →
    {𝔭 : Ideal (𝓞 ℚ) | ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure ℚ)), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧
      ∃ g ∈ 𝔓.inertia Gal(AlgebraicClosure ℚ/ℚ), ρ g ≠ 1}.Finite →
    IsDeRham (F := ℚ) ρ →
    ∃ (m w : ℕ) (ρ' : Gal(AlgebraicClosure ℚ/ℚ) →* GL (Fin r) (PadicAlgCl ℓ)) (π : AutomorphicRepresentationsGL.UC rationals),
      (∀ g, (ρ' g).val = (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) (cyclotomicCharacter _ ℓ g.toRingEquiv))⁻¹ ^ m • (ρ g).val) ∧
      (∀ v, π.1.2.IsLoc v (π.1.2.loc v)) ∧ AutomorphicRepresentationsGL.HasRealParameter (AutomorphicRepresentationsGL.jR realPlace) π.1.2.1 (π.1.2.parR realPlace) ∧
      (∃ P, Writes P (TotallyRealAndCMFunctoriality.cuspidalLocalParameters π)) ∧
      ∀ P, Writes P (TotallyRealAndCMFunctoriality.cuspidalLocalParameters π) → (∀ p : Nat.Primes, (p : ℕ) ≠ ℓ → P.MatchesAt σ ρ' w p) ∧ P.MatchesAtEll σ ρ' w ⟨ℓ, prime.out⟩ ∧
        P.IsAlgebraic σ ρ' w ∧ P.MatchesWeights ρ' w

end FontaineMazurTheory
