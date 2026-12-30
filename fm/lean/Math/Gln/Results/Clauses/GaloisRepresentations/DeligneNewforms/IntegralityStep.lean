import Gln.Results.Clauses.LFunctions.SerreFactors.Statement

set_option autoImplicit false

open NumberField

namespace MainClauses.ArithmeticGeometry.Deligne
open ReciprocityAllWeights.GaloisAwayFromEll ReciprocityAllWeights.LocalGlobalCompatibility
open CharactersWithLocalConditions (Fld Qb)

def St_roots : Prop := ∀ (F : Fld) [NumberField F] (i : Qb ≃ₐ[F] AlgebraicClosure F) (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ)
  (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), IsIrreducibleGeometric ρ →
  (∀ ι, ∃ h, HasWeights (ρ.comp i.autCongr.toMonoidHom) ι h ∧ ∀ a ∈ h, 0 ≤ a) → ∀ v : AutomorphicTensorProduct.Pl F, (ℓ : 𝓞 F) ∉ v.asIdeal →
  ∀ 𝔓 : Ideal (𝓞 Qb), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal → ∀ g : Gal(Qb/F), (∀ x : 𝓞 Qb, g • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔓) →
  ∀ Q, FontaineMazurTheory.HasCharpolyOn (ρ.comp i.autCongr.toMonoidHom g⁻¹).val (FontaineMazurTheory.fixedVectors (ρ.comp i.autCongr.toMonoidHom) (𝔓.inertia Gal(Qb/F))) Q →
  ∀ α, Q.IsRoot α → IsIntegral ℤ α

end MainClauses.ArithmeticGeometry.Deligne
