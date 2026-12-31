import Gln.Results.Clauses.LFunctions.GrandRiemannHypothesis.Steps
import Gln.Results.Clauses.LFunctions.SerreFactors.ConductorStatement
import Gln.Results.Clauses.LFunctions.RankinSelberg.Statement
import Gln.Results.Clauses.LFunctions.LanglandsLifts.Statement

set_option autoImplicit false

open NumberField Filter Complex
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob dualI)

section
variable {k : Fld} [NumberField k] (A : Isob k)
def epsilon (s : ℂ) : ℂ := epsInf A * ∏ᶠ v, localEpsilonFactor A v s
def polar (T : Multiset ℝ) (s : ℂ) : ℂ := (T.map fun τ : ℝ => (s - τ * I) * (s - 1 - τ * I)).prod
def IsEntireCompletedLFunction (x : ℝ) (T : Multiset ℝ) (Ξ : ℂ → ℂ) : Prop := Differentiable ℂ Ξ ∧ OrderLeOne Ξ ∧
  ∀ s : ℂ, 1 - x < s.re → inverseArchimedeanLFactor A s ≠ 0 ∧ HasProd (fun v => (localLFactorInv A v s)⁻¹) (Ξ s * inverseArchimedeanLFactor A s / polar T (s + x))
def IsConductor (C : ℝ) : Prop := ∃ a : AutomorphicTensorProduct.Pl k → ℕ, (Function.support a).Finite ∧
  (∀ v, (∃ V : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ (AutomorphicTensorProduct.rank A), V.IsFrobeniusSemisimple ∧ V.par = finiteParameter (ptV k v) A) ∧
    ∀ V : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ (AutomorphicTensorProduct.rank A), V.par = finiteParameter (ptV k v) A →
      IsArtinExponent V (a v) ∧ localLFactorInv A v = V.InverseLFactor₂ ∧ localEpsilonFactor A v = V.eps (ptV k v) (psi (ptV k v))) ∧
  C = ((discr k).natAbs ^ AutomorphicTensorProduct.rank A * ∏ᶠ v, Ideal.absNorm v.asIdeal ^ a v : ℕ)

structure Riemann (x : ℝ) (T : Multiset ℝ) : Prop where
  equation : ∃ Ξ Ξ', IsEntireCompletedLFunction A x T Ξ ∧ IsEntireCompletedLFunction (dualI A) (-x) (T.map Neg.neg) Ξ' ∧ (∀ s, Ξ s = epsilon A s * Ξ' (1 - s)) ∧ ∀ s, Ξ s = 0 → s.re = 1 / 2 - x
  unramified : ∀ᶠ v in cofinite, localEpsilonFactor A v = 1
  conductor : ∃ (C : ℝ) (η : ℂ), IsConductor A C ∧ ‖η‖ = 1 ∧ ∀ s, epsilon A s = η * (C : ℂ) ^ (1 / 2 - (s + x))
  dual : (∀ v, finiteParameter (ptV k v) (dualI A) = dualP (finiteParameter (ptV k v) A)) ∧ (∀ w, realParameter (dualI A) w = dualP (l := locR) (realParameter A w)) ∧
    ∀ w, complexParameter (dualI A) w = (complexParameter A w).map fun a => (-a.1, -a.2)
end

def GrandRiemannIsobaric : Prop := ∀ (k : Fld) [NumberField k] (A : Isob k), AutomorphicTensorProduct.Unit A →
  Riemann A 0 (poles A) ∧ AutomorphicTensorProduct.Unit (dualI A) ∧ poles (dualI A) = (poles A).map Neg.neg ∧ ∀ x : ℝ, Riemann (A.map (normTwist x)) x (poles A)

def GrandRiemannCuspidal : Prop := ∀ (k : Fld) [NumberField k] (π : CF k), ∃ (x : ℝ) (π₀ : CF k), π₀.f.Unitary ∧ π = normTwist x π₀ ∧ Riemann {π} x (poles {π₀})

def GrandRiemannPairs : Prop := ∀ (k : Fld) [NumberField k] (A B : Isob k), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit B → ∃ Y : Isob k, AutomorphicTensorProduct.Unit Y ∧ AutomorphicTensorProduct.rank Y = AutomorphicTensorProduct.rank A * AutomorphicTensorProduct.rank B ∧
  (∀ v, finiteParameter (ptV k v) Y = tensorParameterFinite A B v ∧ finiteParameter (ptV k v) (dualI Y) = tensorParameterFinite (dualI A) (dualI B) v) ∧
  (∀ w, realParameter Y w = tensorParameterReal A B w ∧ realParameter (dualI Y) w = tensorParameterReal (dualI A) (dualI B) w) ∧
  (∀ w, complexParameter Y w = tensorParameterComplex A B w ∧ complexParameter (dualI Y) w = tensorParameterComplex (dualI A) (dualI B) w) ∧
  (∀ t, (poles Y).count t = (A ×ˢ B).countP fun p => RankinSelbergTheory.Du p.1.f p.2.f t) ∧ Riemann Y 0 (poles Y)

def GrandRiemannLifts : Prop := ∀ (k : Fld) [NumberField k] (s : ℕ) (E : Fin s → Fld) [∀ i, NumberField (E i)] (f : ∀ i, Isob (E i)), (∀ i, k ≤ E i ∧ AutomorphicTensorProduct.Unit (f i)) →
  Lift.LocalParameters k f ∧ Nonempty (Lift.Parameters k f) ∧
  ∀ (m : ℕ) (r : Lift.L k f →* Lift.U m), (Continuous fun a : Dual k E (fun i => AutomorphicTensorProduct.rank (f i)) × Gal k => r ⟨a.1, a.2⟩) →
  ∃ (F : Lift.Constituents k) (Y : Isob k), (∀ (l : Lift.Parameters k f) (F' : Lift.Constituents k), F'.ListsConstituents r l ↔ F' = F) ∧
    AutomorphicTensorProduct.Unit Y ∧ AutomorphicTensorProduct.rank Y = m ∧ (∀ v, finiteParameter (ptV k v) Y = F.fin v) ∧ realParameter Y = F.real ∧ complexParameter Y = F.complex ∧ Riemann Y 0 (poles Y)

def Grand : Prop := IsRecs rec' ∧ NormPowers ∧ LocalConstantsAreDeligne ∧ GrandRiemannIsobaric ∧ GrandRiemannCuspidal ∧ GrandRiemannPairs ∧ GrandRiemannLifts

end MainClauses.ArithmeticGeometry
