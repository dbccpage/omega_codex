import Gln.Results.Clauses.GaloisRepresentations.IsobaricSums.Defs
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.TateTwistDefs

set_option autoImplicit false

open NumberField IsDedekindDomain Matrix Filter

namespace MainClauses.ArithmeticGeometry

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r n : ℕ} [Fact ℓ.Prime]

def IsPure (σ : PadicAlgCl ℓ ≃+* ℂ) (R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)) (w : ℤ) : Prop :=
  ∃ᶠ 𝔭 : HeightOneSpectrum (𝓞 F) in cofinite, ∀ 𝔓 : Ideal (𝓞 CharactersWithLocalConditions.Qb), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal →
    ∀ g : Gal(CharactersWithLocalConditions.Qb/F), (∀ x : 𝓞 CharactersWithLocalConditions.Qb, g • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) →
      ∀ α, (R g⁻¹).val.charpoly.IsRoot α → ‖σ α‖ ^ 2 = (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ w

def IsSubquotient {G E : Type} [Group G] [Field E] (T : G →* GL (Fin n) E) (R : G →* GL (Fin r) E) : Prop :=
  ∃ (W : Submodule E (Fin r → E)) (p : (Fin r → E) →ₗ[E] Fin n → E), W.map p = ⊤ ∧
    ∀ g, ∀ v ∈ W, (R g).val *ᵥ v ∈ W ∧ p ((R g).val *ᵥ v) = (T g).val *ᵥ p v

end MainClauses.ArithmeticGeometry
