import Gln.Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.Hypotheses
import Gln.Reciprocity.FontaineMazur.HodgeTateWeights.Statement

open NumberField IsDedekindDomain Filter

namespace ReciprocityAllWeights.GaloisConjugates

open ReciprocityAllWeights.GaloisAwayFromEll

section

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {r : ℕ} (γ : ℂ ≃+* ℂ) (P P' : AutomorphicRepresentationsGL.Cusp F (Fin r))

def IsConjugate : Prop :=
  ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∃ α α', AutomorphicRepresentationsGL.HeckeM (P.loc v) α ∧ AutomorphicRepresentationsGL.HeckeM (P'.loc v) α' ∧ AutomorphicRepresentationsGL.ms α' = (AutomorphicRepresentationsGL.ms α).map γ

structure IsConjugateEverywhere : Prop where
  algebraic : IsLAlgebraic P'
  unramified : ∀ v α, AutomorphicRepresentationsGL.HeckeM (P.loc v) α → ∃ α', AutomorphicRepresentationsGL.HeckeM (P'.loc v) α' ∧ AutomorphicRepresentationsGL.ms α' = (AutomorphicRepresentationsGL.ms α).map γ
  finite : ∃ m : ℕ, ∀ v, ∃ V : WeilDeligneTheory.WeilDeligneRep₂ F (WeilDeligneTheory.ptV F v).P ℂ r,
    SymmetricPowerDeduction.Loc.shift (l := WeilDeligneTheory.locOf (WeilDeligneTheory.ptV F v)) m V.par = AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV F v) P ∧
    SymmetricPowerDeduction.Loc.shift (l := WeilDeligneTheory.locOf (WeilDeligneTheory.ptV F v)) m (V.map γ.toRingHom).par = AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV F v) P'
  infinite : ∀ e : F →+* ℂ, P'.parameterAtEmbedding (γ.toRingHom.comp e) = P.parameterAtEmbedding e

noncomputable def heckeField : IntermediateField ℚ ℂ :=
  .adjoin ℚ {x | ∃ v α k, AutomorphicRepresentationsGL.HeckeM (P.loc v) α ∧ x = (AutomorphicRepresentationsGL.ms α).esymm k}

structure IsArithmeticForm : Prop where
  conjugate : ∀ γ, ∃ P', IsConjugate γ P P' ∧ IsConjugateEverywhere γ P P' ∧ ∀ P₁, IsConjugate γ P P₁ → P₁ = P'
  finite : FiniteDimensional ℚ (heckeField P)
  realOrCM : IsTotallyReal (heckeField P) ∨ IsCMField (heckeField P)
  stabiliser : ∀ γ, IsConjugate γ P P ↔ ∀ x ∈ heckeField P, γ x = x
  pure : ∃ w : ℤ, (∀ e : F →+* ℂ, ∀ x ∈ P.parameterAtEmbedding e, x.2 = -(w : ℂ) / 2) ∧
    ∀ v α, AutomorphicRepresentationsGL.HeckeM (P.loc v) α → ∀ z ∈ AutomorphicRepresentationsGL.ms α, ∀ γ : ℂ ≃+* ℂ, ‖γ z‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ ((w : ℝ) / 2)
  integral : ∃ m : ℕ, ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∃ α, AutomorphicRepresentationsGL.HeckeM (P.loc v) α ∧
    ∀ z ∈ AutomorphicRepresentationsGL.ms α, IsIntegral ℤ ((Ideal.absNorm v.asIdeal : ℂ) ^ m * z)
  descent : ∀ e e' : F →+* ℂ, (∀ x ∈ FontaineMazurTheory.realOrCMPart F, e' x = e x) → P.parameterAtEmbedding e' = P.parameterAtEmbedding e

end

def AlgebraicFormsAreArithmetic : Prop :=
  ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (r : ℕ) (P : AutomorphicRepresentationsGL.Cusp F (Fin r)), 0 < r → IsLAlgebraic P → IsArithmeticForm P

def FromReciprocity : Prop := ReciprocityAllWeights.ExactInductionAndTransfers → Reciprocity → FontaineMazurTheory.HodgeTateWeightsDescend → AlgebraicFormsAreArithmetic

end ReciprocityAllWeights.GaloisConjugates
