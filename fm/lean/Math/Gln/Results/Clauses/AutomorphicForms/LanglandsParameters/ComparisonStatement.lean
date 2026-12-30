import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.Defs
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.Statement
import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.LanglandsGroupLocalParameters.CompactSplitting

set_option autoImplicit false

open NumberField Matrix Complex
open scoped ComplexConjugate

noncomputable section
namespace MainClauses.ArithmeticGeometry.Param
open LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal)
open GeneralLinearForms.MainStatements₂ (Langlands Isobaric UnitaryRep WeilDeligne WeilReal LanglandsGroupComplements LanglandsGroupLawsOverField Every)

variable (L : Langlands)

def ParametersDualUnderIso {D : Datum} (θ : L.Z ≃ₜ* D.Z) : Prop := ∀ (k : Fld) [NumberField k], (∀ z, z ∈ L.sub (inc k) ↔ θ z ∈ (Gal k).comap D.gal) ∧
  ∀ (n m : ℕ) (P : Isobaric k) (A : AutomorphicTensorProduct.Isob k) (r : UnitaryRep (L.sub (inc k)) n) (ρ : Rep D k m), L.IsParameter (inc k) P r → IsParameter A ρ →
    (Dict.Same P A ↔ Iso (fun z : L.sub (inc k) => mat ρ (θ z)) fun z => (r z⁻¹).valᵀ)

def Meets : Prop := ∀ (k : Fld) [NumberField k] (P : Isobaric k) (A : AutomorphicTensorProduct.Isob k), Dict.Same P A → ∀ x : L.Z,
  (∀ (p : ℕ) [Fact p.Prime] (𝔓 : Ideal (𝓞 Qb)) (g : WeilDeligne p) (c : SU2), (∀ a, a ∈ 𝔓 ↔ ‖L.padic p (L.gal x a)‖ < 1) → c.val = quaternionMatrix g.2 →
    L.χ (inc k) P (x⁻¹ * L.fin p g * x) = conj (finiteParameterCharacter A 𝔓 (L.gal (x⁻¹ * L.fin p g * x)) c)) ∧
  ∀ (u : ℂˣ) (w : WeilReal), (w.1.val = (conj (u : ℂ) : ℂ) → L.χ (inc k) P (x⁻¹ * L.inf w * x) = conj (characterOnComplexUnits A (along L.complex (L.gal x) k) u)) ∧
    (w.1.val = (⟨0, 0, 1, 0⟩ : Quaternion ℝ) * (conj (u : ℂ) : ℂ) → L.χ (inc k) P (x⁻¹ * L.inf w * x) = conj (characterOnNontrivialCoset A (along L.complex (L.gal x) k) u))

def Comparison : Prop := (∃ D θ, Identifies L D θ) ∧ ((∀ (F : Type) [Field F] [NumberField F], L.Laws F) → Meets L ∧ ∀ D θ, Identifies L D θ →
  D.IsLanglands ∧ ParametersDualUnderIso L θ ∧ (Nonempty (GeneralLinearForms.MainStatements₂.Shape.Splitting L) → GeneralLinearForms.Langlands.Compact D))

def OneGroup : Prop := ∃ L D θ, Identifies L D θ ∧ LanglandsGroupComplements L ∧ (∃ F : GeneralLinearForms.MainStatements₂.Weil2.Candidate, F.IsWeil) ∧
  (∀ (F : Type) [Field F] [NumberField F], L.Laws F ∧ LanglandsGroupLawsOverField Every L F ∧ GeneralLinearForms.MainStatements₂.Group.GroupOnTransfers L F) ∧
  D.IsLanglands ∧ GeneralLinearForms.Langlands.Compact D ∧ ParametersDualUnderIso L θ ∧ Meets L ∧ ∀ (k : Fld) [NumberField k], OverField D k

end MainClauses.ArithmeticGeometry.Param

def MainClauses.ArithmeticGeometry.LanglandsGroupDefinitionsAgree : Prop := MainClauses.ArithmeticGeometry.Words ∧ MainClauses.ArithmeticGeometry.AutomorphicFormDictionary ∧ (∀ L, MainClauses.ArithmeticGeometry.Param.Comparison L) ∧ MainClauses.ArithmeticGeometry.Param.OneGroup
