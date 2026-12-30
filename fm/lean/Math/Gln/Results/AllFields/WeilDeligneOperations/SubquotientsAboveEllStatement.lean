import Gln.Results.AllFields.WeilDeligneOperations.SubquotientsStatement

set_option autoImplicit false

open NumberField

namespace MainClauses.ArithmeticGeometry.Rest.WeilDeligneOperations₂
open AutomorphicRepresentationsGL WeilDeligneTheory LocalLanglandsTheory
open CharactersWithLocalConditions (Fld)
open MainClauses.ArithmeticGeometry.FunctorialOperations (Rep)

def SubquotientsInductionsAboveEll : Prop := ∀ (F : Fld) [NumberField F] (i : Qb ≃ₐ[F] AlgebraicClosure F) (ℓ n : ℕ) [Fact ℓ.Prime] σ (ρ : Rep F ℓ n), IsGeometric ρ →
  (∀ v, (ℓ : 𝓞 F) ∈ v.asIdeal → SubquotientAt i σ ρ v) ∧ ∀ (k : Fld) [NumberField k] (h : k ≤ F) v, (ℓ : 𝓞 k) ∈ v.asIdeal → InducedAt i σ ρ h v

end MainClauses.ArithmeticGeometry.Rest.WeilDeligneOperations₂
