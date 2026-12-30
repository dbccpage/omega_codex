import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.MonodromyRanks
open scoped NumberField
open DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.LocalGlobal₂
def GnC (k : St.Kind) : Prop := ForAllPrimes fun p _ => ∀ (n : ℕ) (F : Fld) (ι : Ql p ≃+* ℂ) (μ : HTw p) (ρ : Rep p n) (x : WeilDeligneTheory.Pt), IsCMNumberField₂ F →
  (∀ z : Qb, z ^ (2 * p) = 1 → z ∈ F) → 2 ≤ n → St.RegGeom k F μ ρ → St.IrrInf F ρ → St.IsPureWeight ι μ → x.k = F → (p : Zb) ∉ x.P →
  PhiModuleTheory.N.HasNoCyclotomicTwistIntertwiner x fun g => (ρ g).val
def FullOf : Prop := ∀ k, St.GaloisRepExistsAlmostEverywhere → St.FontaineMazurIrreducible k → St.GaloisRepresentationGeometric k → LocalGlobalSemisimple₂ → GnC k → LocalGlobalFull₂
def FullCompatibilityRegularGeometric (k : St.Kind) : Prop := AllG fun l m _ ι π r P hP => (∃ μ, St.RegGeom k π.k μ (AutomorphyLiftingStatement.gen r)) →
  WeilDeligneTheory.wdPar (π.pt P hP) ι (fun g => (AutomorphyLiftingStatement.gen r g).val) = π.normalizedTwistParameter P hP
def FullOfK : Prop := ∀ k, St.GaloisRepExistsAlmostEverywhere → St.FontaineMazurIrreducible k → LocalGlobalSemisimple₂ → GnC k → FullCompatibilityRegularGeometric k
def FullUp : Prop := ∀ k, St.GaloisRepExistsAlmostEverywhere → St.GaloisRepresentationGeometric k → FullCompatibilityRegularGeometric k → LocalGlobalFull₂
def LevOfK : Prop := ∀ k, FullCompatibilityRegularGeometric k → St.FontaineMazurIrreducible k → St.FontaineMazurExactUnramified k
end RegularReciprocity.LocalGlobal₂
