import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.Defs
import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.LawsStatement
import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.WeylCriterionMean

set_option autoImplicit false

noncomputable section

open NumberField MeasureTheory Filter Topology Complex
open FontaineMazurTheory.SatoTate (HasNaturalMean)
open GeneralLinearForms.MainStatements₂ (PrimeSum CuspidalRep)
open GeneralLinearForms.MainStatements₂.Sato2 (UnitaryGroupProduct₃ LawIn Moment Spread Apart)
open scoped ComplexConjugate

namespace MainClauses.ArithmeticGeometry.Joint

def HasWeightedMean {K : Type} [Field K] [NumberField K] (a : RamanujanSelberg.Pl K → ℂ) (m : ℂ) : Prop :=
  Tendsto (fun x : ℝ => (∑ᶠ v ∈ {v : RamanujanSelberg.Pl K | RamanujanSelberg.q v ≤ x}, a v * Real.log (RamanujanSelberg.q v)) / x) atTop (𝓝 m)

structure Means (K : Type) [Field K] [NumberField K] : Prop where
  natural (a : RamanujanSelberg.Pl K → ℂ) (m : ℂ) : (∃ C, ∀ v, ‖a v‖ ≤ C) → (HasWeightedMean a m ↔ HasNaturalMean a m)
  logarithmic (a : RamanujanSelberg.Pl K → ℂ) (T) : PrimeSum a (primeNumberMainTerm T) → HasLogarithmicMean a (T.count 0)
  weighted (a : RamanujanSelberg.Pl K → ℂ) (m : ℂ) : PrimeSum a (fun x => m * x) → HasWeightedMean a m
  zero (a : RamanujanSelberg.Pl K → ℂ) (T m) : PrimeSum a (primeNumberMainTerm T) → HasWeightedMean a m → ∀ u ∈ T, u = 0
  isMean (Γ : Type) (g : RamanujanSelberg.Pl K → Γ) : (SatoTateMaximalCompact.WeylCriterionMean.IsMean fun f m => HasWeightedMean (fun v => f (g v)) m) ∧ SatoTateMaximalCompact.WeylCriterionMean.IsMean fun f m => HasLogarithmicMean (fun v => f (g v)) m
def St_means : Prop := ∀ (K : Type) [Field K] [NumberField K], PrimeSum (fun _ : RamanujanSelberg.Pl K => 1) (fun x => x) → Means K

def St_full : Prop := ∀ (K : Type) [Field K] [NumberField K] (J : Type) [Fintype J] (α β : J → RamanujanSelberg.Pl K → Multiset ℂ) (Γ Γ' : Subgroup (UnitaryGroupProduct₃ fun _ : J => 2)),
  LawIn _ α Γ → LawIn _ β Γ' → (∀ᶠ v in cofinite, ∀ i, ‖(α i v).sum‖ = ‖(β i v).sum‖) → (∀ s : UnitaryGroupProduct₃ fun _ : J => 2, (∀ i, (s i).val.det = 1) → s ∈ Γ') →
    ∀ s : UnitaryGroupProduct₃ fun _ : J => 2, (∀ i, (s i).val.det = 1) → s ∈ Γ

def St_laws : Prop := St_full → Laws

end MainClauses.ArithmeticGeometry.Joint
