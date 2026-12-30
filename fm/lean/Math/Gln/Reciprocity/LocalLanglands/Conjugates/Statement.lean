import Gln.Reciprocity.AllWeights.AutomorphicForms.GaloisConjugates.Statement
import Gln.Reciprocity.AllWeights.GaloisRepresentations.WeightMonodromy.PurityDefs
import Gln.Functoriality.SmallRank.Statements.AutomorphicRepresentations.PotentialAutomorphy

set_option autoImplicit false

open NumberField IsDedekindDomain Filter

noncomputable section
namespace LocalLanglandsTheory.ConjugatesUnderAutComplex
open WeilDeligneTheory (Pt Par WeilDeligneRep₂ ptV)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp IsAutC rationalityField)
open ReciprocityAllWeights.GaloisAwayFromEll (IsLAlgebraic)
open ReciprocityAllWeights.GaloisConjugates (IsConjugate IsConjugateEverywhere heckeField)

def IsDefinedOver {H : Type} [Group H] (ρ : Rp H) (E : IntermediateField ℚ ℂ) : Prop :=
  ∃ (I : Type) (b : Module.Basis I ℂ ρ.Y), ∀ g i j, b.repr (ρ.π g (b i)) j ∈ E

section
variable (x : Pt) {n : ℕ} (ρ : Rp (GLv (Fin n) x.v))
def recTateNormalised : Par x := AutomorphicRepresentationsGL.rec' x (Fin n) (ρ.tw ((1 - (n : ℂ)) / 2))

structure IsEquivariantAt : Prop where
  shift : recTateNormalised x ρ = SymmetricPowerDeduction.Loc.shift (l := WeilDeligneTheory.locOf x) ((1 - (n : ℝ)) / 2) (AutomorphicRepresentationsGL.rec' x (Fin n) ρ)
  parameter : ∃ V : WeilDeligneRep₂ x.k x.P ℂ n, V.par = recTateNormalised x ρ
  conjugate γ : (∃ ρ', IsAutC γ ρ ρ') ∧ ∀ ρ', IsAutC γ ρ ρ' → ρ'.Good
  equivariant γ (V : WeilDeligneRep₂ x.k x.P ℂ n) ρ' : V.par = recTateNormalised x ρ → ρ'.Good → (IsAutC γ ρ ρ' ↔ (V.map γ.toRingHom).par = recTateNormalised x ρ')
  model : AutomorphicRepresentationsGL.Generic ρ (WeilDeligneTheory.psi x) → IsDefinedOver ρ (rationalityField ρ)
end

def Local : Prop := ∀ (x : Pt) (n : ℕ) (ρ : Rp (GLv (Fin n) x.v)), 0 < n → ρ.Good → IsEquivariantAt x ρ

section
variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {r : ℕ} (γ : ℂ ≃+* ℂ) (Q Q' : Cusp F (Fin r))
def IsCAlgebraic : Prop := ∀ e : F →+* ℂ, ∀ z ∈ Q.inf e, ∃ a : ℤ, z = a + ((r : ℂ) - 1) / 2
def lTwist : Cusp F (Fin r) := Q.twAbs ((1 - (r : ℂ)) / 2)
def signature (v : AutomorphicRepresentationsGL.RP F) : ℂ := ((Q.parR v).map FontaineMazurTheory.Automorphy.CMFields.traceOfJ).sum

structure IsConjugateForm : Prop where
  algebraic : IsCAlgebraic Q'
  components v : IsAutC γ (Q.loc v) (Q'.loc v)
  finitePart ρ ρ' : Q.IsFin ρ → Q'.IsFin ρ' → IsAutC γ ρ ρ'
  exponents (e : F →+* ℂ) : Q'.parameterAtEmbedding (γ.toRingHom.comp e) = Q.parameterAtEmbedding e ∧ Q'.inf (γ.toRingHom.comp e) = Q.inf e
  signs v : signature Q' v = signature Q v
  real (v : AutomorphicRepresentationsGL.RP F) φ : AutomorphicRepresentationsGL.restrictRealParameterToComplex φ = Q.parameterAtEmbedding (γ.symm.toRingHom.comp v.1.embedding) → (φ.map FontaineMazurTheory.Automorphy.CMFields.traceOfJ).sum = signature Q v → φ = Q'.parR v
  twist : IsConjugate γ (lTwist Q) (lTwist Q') ∧ IsConjugateEverywhere γ (lTwist Q) (lTwist Q')

structure IsRationalForm : Prop where
  conjugate γ : ∃ Q', IsConjugateForm γ Q Q' ∧ ∀ Q₁ : Cusp F (Fin r), (∀ᶠ v in cofinite, IsAutC γ (Q.loc v) (Q₁.loc v)) → Q₁ = Q'
  finite : FiniteDimensional ℚ (heckeField (lTwist Q))
  field ρ : Q.IsFin ρ → rationalityField ρ = heckeField (lTwist Q) ∧ (∀ γ, IsAutC γ ρ ρ ↔ ∀ a ∈ rationalityField ρ, γ a = a) ∧ IsDefinedOver ρ (rationalityField ρ)
  fields : (⨆ v, rationalityField (Q.loc v)) = heckeField (lTwist Q) ∧ ∀ v, IsDefinedOver (Q.loc v) (rationalityField (Q.loc v))
  pure : ∃ w : ℤ, (∀ e : F →+* ℂ, ∀ a ∈ (lTwist Q).parameterAtEmbedding e, a.2 = -(w : ℂ) / 2) ∧ ∀ v, (∀ a ∈ recTateNormalised (ptV F v) (Q.loc v), a.2 = -(w : ℝ) / 2) ∧
    ∀ V : WeilDeligneRep₂ F (ptV F v).P ℂ r, V.par = recTateNormalised (ptV F v) (Q.loc v) → ∀ Φ : (ptV F v).W, WeilDeligneTheory.deg F (ptV F v).P Φ = -1 → ReciprocityAllWeights.WeightMonodromy₂.IsPure (V.ρ Φ) V.N (Ideal.absNorm v.asIdeal) w

structure Choices : Prop where
  components v : Q.IsLoc v (Q.loc v)
  real v : AutomorphicRepresentationsGL.HasRealParameter (AutomorphicRepresentationsGL.jR v) Q.1 (Q.parR v)
  complex v : AutomorphicRepresentationsGL.HasComplexParameter (AutomorphicRepresentationsGL.jC v) Q.1 (Q.parC v)
  finitePart : ∃ ρ, Q.IsFin ρ
  twist : (lTwist Q).1 = Q.1.map (AutomorphicRepresentationsGL.mulFn fun g => (AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet g) : ℂ) ^ ((1 - (r : ℂ)) / 2))
  parameters v : Cusp.par (ptV F v) (lTwist Q) = recTateNormalised (ptV F v) (Q.loc v)
  algebraic : IsCAlgebraic Q ↔ IsLAlgebraic (lTwist Q)
  onto : ∃! Q₀, lTwist Q₀ = Q
end

def Global : Prop := ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (r : ℕ) (Q : Cusp F (Fin r)), 0 < r → Choices Q ∧ (IsCAlgebraic Q → IsRationalForm Q)

def Result : Prop := AutomorphicRepresentationsGL.IsRecs AutomorphicRepresentationsGL.rec' ∧ Local ∧ Global

end LocalLanglandsTheory.ConjugatesUnderAutComplex
