import Gln.Reciprocity.FontaineMazur.Local.Parameters.Statement
import Gln.Reciprocity.FontaineMazur.Local.HodgeTate.Weights

namespace FontaineMazurTheory.Local.Parameters

def Parameter.MatchesWeights {Ω : Type} [Field Ω] [CharZero Ω] {ℓ r : ℕ} [Fact ℓ.Prime] {𝔔 : ∀ p, PrimeAbove Ω p}
    (ρ : Gal(Ω/ℚ) →* GL (Fin r) (PadicAlgCl ℓ)) (w : ℕ) (P : Parameter 𝔔) : Prop :=
  ∀ e : Ω →+* PadicAlgCl ℓ, ∃ h, Hodge.HasHodgeTateWeights ρ e h ∧ P.angles = h.map fun a : ℕ => (2 * a - w : ℤ)

def MatchOfWeights : Prop :=
  ∀ (𝔔 : ∀ p, PrimeAbove (AlgebraicClosure ℚ) p) (𝒮 : Set (Parameter 𝔔)) (ℓ : ℕ) [Fact ℓ.Prime],
    IsSystem 𝒮 → (∀ σ : PadicAlgCl ℓ →+* ℂ, MatchesAll σ 𝒮) →
    ∀ (σ : PadicAlgCl ℓ →+* ℂ) (r w : ℕ) (ρ : Gal(AlgebraicClosure ℚ/ℚ) →* GL (Fin r) (PadicAlgCl ℓ)),
    IsIrreducibleArithmetic ρ w → IsDeRham (F := ℚ) ρ → ∀ P ∈ 𝒮, P.MatchesAlmostEverywhere σ ρ w → P.MatchesWeights ρ w

end FontaineMazurTheory.Local.Parameters
