import Gln.Functoriality.SmallRank.Statements.Functoriality.MainTheorems
import Gln.Reciprocity.FontaineMazur.Automorphy.HasseWeil.SerreGammaFactor.HodgeTate.Defs

open NumberField

namespace FontaineMazurTheory.Automorphy.CMFields

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ →+* ℂ)
  (ρ : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)) (w : ℕ) (π : AutomorphicRepresentationsGL.UC F)

def traceOfJ : SymmetricPowerDeduction.RI × ℝ → ℂ
  | (.inl (odd, _), _) => if odd then -1 else 1
  | (.inr _, _) => 0

structure IsAlgebraicAtInfinity : Prop where
  exponents : ∀ e : F →+* ℂ, ∀ x ∈ π.1.2.parameterAtEmbedding e, ∃ a ≤ w, x = ((w - 2 * a : ℤ), 0)
  sign : ∀ (v : AutomorphicRepresentationsGL.RP F) (e : CharactersWithLocalConditions.Qb →+* ℂ) (c : Gal(CharactersWithLocalConditions.Qb/F)), InfinitePlace.mk (e.comp (algebraMap F CharactersWithLocalConditions.Qb)) = v.1 →
    ComplexEmbedding.IsConj e c → σ (ρ c).val.trace = Complex.I ^ w * ((π.1.2.parR v).map traceOfJ).sum

def MatchesWeights : Prop :=
  ∀ e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ, ∃ h, HasTateWeights ρ e h ∧
    π.1.2.parameterAtEmbedding (σ.comp (e.comp (algebraMap F CharactersWithLocalConditions.Qb))) = h.map fun a : ℕ => ((w - 2 * a : ℤ), 0)

end FontaineMazurTheory.Automorphy.CMFields
