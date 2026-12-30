import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.Statement
import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.AnalyticSteps

set_option autoImplicit false

noncomputable section

open NumberField MeasureTheory Filter Topology Complex
open FontaineMazurTheory.SatoTate (HasNaturalMean)
open GeneralLinearForms.MainStatements₂ (PrimeSum CuspidalRep)
open GeneralLinearForms.MainStatements₂.Sato2 (UnitaryGroupProduct₃ LawIn Moment Spread Apart)
open scoped ComplexConjugate

namespace MainClauses.ArithmeticGeometry.Joint
open CharactersWithLocalConditions (Fld)

def St_moments : Prop := ∀ (k : Fld) [NumberField k] (A : AutomorphicTensorProduct.Isob k), IsNormalised A → ∀ a b : ℕ, ∃ c : ℂ,
  PrimeSum (fun v => (AutomorphicTensorProduct.satI A v).sum ^ a * conj (AutomorphicTensorProduct.satI A v).sum ^ b) fun x => c * x
def St_twists : Prop := St_means → ∀ (k : Fld) [NumberField k], Twists k
def St_groups : Prop := St_full → ∀ D : LocalLanglandsTheory.Datum, D.IsLanglands → ∀ (k : Fld) [NumberField k], Sums D k → Groups D k
def St_algebraic : Prop := ∀ D : LocalLanglandsTheory.Datum, D.IsLanglands → ∀ (k : Fld) [NumberField k], Twists k → Sums D k → Algebraic D k ∧ Cohomology D k
def St_classical : Prop := Laws → ∀ D : LocalLanglandsTheory.Datum, D.IsLanglands → ∀ (k : Fld) [NumberField k], Twists k → Sums D k → EllipticCurves D k ∧ ModularForms D k
def St_sums : Prop := St_means → St_moments → ∀ D : LocalLanglandsTheory.Datum, D.IsLanglands → ∀ (k : Fld) [NumberField k], Sums D k

theorem glue (G : GlobalCorrespondence) (N : Newform.LocalGlobal) (means : St_means) (full : St_full) (mom : St_moments) (tw : St_twists) (laws : St_laws) (gr : St_groups)
    (alg : St_algebraic) (cl : St_classical) (sums : St_sums) : Result :=
  ⟨G, N, laws full, tw means, fun D h k _ => have s := sums means mom D h k; have t := tw means k
    ⟨s, gr full D h k s, (alg D h k t s).1, (alg D h k t s).2, (cl (laws full) D h k t s).1, (cl (laws full) D h k t s).2⟩⟩

end MainClauses.ArithmeticGeometry.Joint
