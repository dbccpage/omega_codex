import Gln.Reciprocity.FontaineMazur.Automorphy.LocalGlobalCompatibility.Defs
import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.Statement
import Gln.Reciprocity.FontaineMazur.Local.Parameters.StatementWeights

open NumberField Matrix FontaineMazurTheory.Local.Parameters

namespace FontaineMazurTheory

def GeometricRepresentationsMatchEverywhere : Prop :=
  haveI : @IsGalois ℚ _ (AlgebraicClosure ℚ) _ DivisionRing.toRatAlgebra :=
    (fun (F : Type) [Field F] [CharZero F] => (inferInstance : IsGalois F (AlgebraicClosure F))) ℚ
  ∀ (𝔔 : ∀ p, PrimeAbove (AlgebraicClosure ℚ) p) (𝒮 : Set (Parameter 𝔔)), IsLocalLanglands 𝒮 →
  ∀ (ℓ : ℕ) [prime : Fact ℓ.Prime] (σ : PadicAlgCl ℓ →+* ℂ) (r : ℕ) (ρ : Gal(AlgebraicClosure ℚ/ℚ) →* GL (Fin r) (PadicAlgCl ℓ)),
    Continuous ρ →
    0 < r → (∀ W : Submodule (PadicAlgCl ℓ) (Fin r → PadicAlgCl ℓ), (∀ g, ∀ v ∈ W, (ρ g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) →
    {𝔭 : Ideal (𝓞 ℚ) | ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure ℚ)), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧
      ∃ g ∈ 𝔓.inertia Gal(AlgebraicClosure ℚ/ℚ), ρ g ≠ 1}.Finite →
    IsDeRham (F := ℚ) ρ →
    ∃ (m w : ℕ) (ρ' : Gal(AlgebraicClosure ℚ/ℚ) →* GL (Fin r) (PadicAlgCl ℓ)) (f : RamanujanSelberg.Form ℚ),
      (∀ g, (ρ' g).val = (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) (cyclotomicCharacter _ ℓ g.toRingEquiv))⁻¹ ^ m • (ρ g).val) ∧
      (∃ P ∈ 𝒮, P.IsOf f) ∧
      ∀ P ∈ 𝒮, P.IsOf f → (∀ p : Nat.Primes, (p : ℕ) ≠ ℓ → P.MatchesAt σ ρ' w p) ∧ P.MatchesAtEll σ ρ' w ⟨ℓ, prime.out⟩ ∧
        P.IsAlgebraic σ ρ' w ∧ P.MatchesWeights ρ' w

end FontaineMazurTheory
