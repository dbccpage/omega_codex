import Gln.Reciprocity.LocalLanglands.Archimedean.GammaFactors

set_option autoImplicit false

open NumberField Filter Complex
open scoped Classical ComplexConjugate

noncomputable section
namespace MainClauses.ArithmeticGeometry
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob)

def tensorComplexParameters (φ φ' : Multiset (ℤ × ℂ)) : Multiset (ℤ × ℂ) := φ.bind fun a => φ'.map fun b => (a.1 + b.1, a.2 + b.2)

section
variable {k : Fld} [NumberField k] (A B : Isob k)
def tensorParameterFinite (v : AutomorphicTensorProduct.Pl k) : Par (ptV k v) := tenP (finiteParameter (ptV k v) A) (finiteParameter (ptV k v) B)
def tensorParameterReal (w : RP k) : Multiset (SymmetricPowerDeduction.RI × ℝ) := tenP (l := locR) (realParameter A w) (realParameter B w)
def tensorParameterComplex (w : CP k) : Multiset (ℤ × ℂ) := tensorComplexParameters (complexParameter A w) (complexParameter B w)
def pairShifts : Multiset ℂ := ∑ w, (tensorParameterReal A B w).bind Arch.shR + ∑ w, (tensorParameterComplex A B w).bind Arch.shC
def pairArchimedeanLFactorInv (s : ℂ) : ℂ :=
  (∏ w, ParameterLFactorInv (l := locR) (tensorParameterReal A B w) s) * ∏ w, ((tensorParameterComplex A B w).map fun a => (Gammaℂ (s + a.2 + (a.1.natAbs : ℂ) / 2))⁻¹).prod
def pairEpsInf : ℂ := (∏ w, parameterEpsilon (l := locR) (tensorParameterReal A B w) 0) * ∏ w, ((tensorParameterComplex A B w).map fun a => I ^ a.1.natAbs).prod

structure PairRiemann (L ε : AutomorphicTensorProduct.Pl k → ℂ → ℂ) (n : ℝ → ℕ) : Prop where
  riemann : ∃ T C η Λ, Completes L (pairShifts A B) T C η Λ ∧ (∀ s, Λ s = 0 → s.re = 1 / 2) ∧ ∀ t, T.count t = n t
  gamma : ∀ s, ((pairShifts A B).map fun x => (Gammaℝ (s + x))⁻¹).prod = pairArchimedeanLFactorInv A B s
  unramified : ∀ᶠ v in cofinite, ε v = 1
  rootNumber : ∀ μ T C η Λ, Completes L μ T C η Λ → μ = pairShifts A B ∧ ∀ s, η * (C : ℂ) ^ (1 / 2 - s) = pairEpsInf A B * ∏ᶠ v, ε v s
end

def FunctorialProduct : Prop := ∀ (k : Fld) [NumberField k] (A B : Isob k), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit B → ∃ Y : Isob k, AutomorphicTensorProduct.Unit Y ∧ AutomorphicTensorProduct.rank Y = AutomorphicTensorProduct.rank A * AutomorphicTensorProduct.rank B ∧
  (∀ v, finiteParameter (ptV k v) Y = tensorParameterFinite A B v) ∧ (∀ w, realParameter Y w = tensorParameterReal A B w) ∧ (∀ w, complexParameter Y w = tensorParameterComplex A B w) ∧
  ∀ Y' : Isob k, AutomorphicTensorProduct.Unit Y' → (∀ᶠ v in cofinite, finiteParameter (ptV k v) Y' = tensorParameterFinite A B v) → Y' = Y

def RankinSelbergFactors : Prop := ∀ (k : Fld) [NumberField k] (π π' : CF k) (v : AutomorphicTensorProduct.Pl k), GoodPsi (ptV k v) (AutomorphicTensorProduct.ψv v) ∧ ∀ ψ, GoodPsi (ptV k v) ψ →
  (∃ P Pd ε, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (π.f.loc v) (π'.f.loc v) ψ P Pd ε) ∧ ∀ P Pd ε, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (π.f.loc v) (π'.f.loc v) ψ P Pd ε → ∀ s : ℂ,
    P.eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = ParameterLFactorInv (tensorParameterFinite {π} {π'} v) s ∧ Pd.eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = ParameterLFactorInv (dualP (tensorParameterFinite {π} {π'} v)) s ∧
    ε s = epsPsi (ptV k v) ψ (tensorParameterFinite {π} {π'} v) s

def RankinSelbergRiemann : Prop := ∀ (k : Fld) [NumberField k] (π π' : CF k), π.f.Unitary → π'.f.Unitary →
  (∃ (P Pd : AutomorphicTensorProduct.Pl k → Polynomial ℂ) (ε : AutomorphicTensorProduct.Pl k → ℂ → ℂ), ∀ v, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (π.f.loc v) (π'.f.loc v) (AutomorphicTensorProduct.ψv v) (P v) (Pd v) (ε v)) ∧
  ∀ (P Pd : AutomorphicTensorProduct.Pl k → Polynomial ℂ) (ε : AutomorphicTensorProduct.Pl k → ℂ → ℂ), (∀ v, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (π.f.loc v) (π'.f.loc v) (AutomorphicTensorProduct.ψv v) (P v) (Pd v) (ε v)) →
    (∀ v, Pd v = (P v).map (starRingEnd ℂ)) ∧
    PairRiemann {π} {π'} (fun v s => (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s))) ε fun t => if RankinSelbergTheory.Du π.f π'.f t then 1 else 0

def IsobaricRankinSelbergRiemann : Prop := ∀ (k : Fld) [NumberField k] (A B : Isob k), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit B →
  (∀ v, tensorParameterFinite A B v = (A ×ˢ B).bind fun p => tensorParameterFinite {p.1} {p.2} v) ∧ (∀ v s, ParameterLFactorInv (dualP (tensorParameterFinite A B v)) s = conj (ParameterLFactorInv (tensorParameterFinite A B v) (conj s))) ∧
  PairRiemann A B (fun v => ParameterLFactorInv (tensorParameterFinite A B v)) (fun v => epsPsi (ptV k v) (AutomorphicTensorProduct.ψv v) (tensorParameterFinite A B v)) fun t => (A ×ˢ B).countP fun p => RankinSelbergTheory.Du p.1.f p.2.f t

def ArchimedeanGamma : Prop := ∀ (k : Fld) [NumberField k] (π π' : CF k), π.f.Unitary → π'.f.Unitary → (∃ a b, RankinSelbergTheory.Gam π.f π'.f a b) ∧
  ∀ a b, RankinSelbergTheory.Gam π.f π'.f a b → (a / b) =ᶠ[codiscrete ℂ] fun s => pairEpsInf {π} {π'} * GammaRealQuotient (pairShifts {π} {π'}) s

def Pairs : Prop := FunctorialProduct ∧ RankinSelbergFactors ∧ RankinSelbergRiemann ∧ IsobaricRankinSelbergRiemann ∧ ArchimedeanGamma

end MainClauses.ArithmeticGeometry
