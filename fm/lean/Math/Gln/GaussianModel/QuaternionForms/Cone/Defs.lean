import Gln.GaussianModel.Foundations.Zeros.EulerProduct.Main

noncomputable section
namespace QuaternionForms.Cone
open GaussianFoundations Zeros MeasureTheory Set
variable {Z : Flow}

abbrev Spot := Option Nat.Primes

def Spot.vol (v : Spot) : ℝ := v.elim 1 fun p => Real.log p

def Spot.periods (v : Spot) : AddSubgroup ℝ := v.elim ⊤ fun p => .zmultiples (Real.log p)

structure IsCrossing (κ : Measure Z) (S : Spectrum Z) : Prop where
  energy : ∃ 𝓔 : Energy Z, 𝓔.Crosses κ ∧ S.Gives 𝓔
  integral : S.Integral

def conjMean (μ : Measure Z) : Measure Z := ((haar Z).prod μ).map fun x => x.1 * x.2 * (x.1 : Z)⁻¹

structure Splits (κ : Measure Z) (D : Spot → Subgroup Z) (μ : Spot → Measure Z) : Prop where
  closed (v) : IsClosed (D v : Set Z)
  periods (v) : Z.pos '' D v = v.periods
  mem (v) : ∀ᵐ z ∂μ v, z ∈ D v ∧ z ≠ 1
  finite (v) {C} : IsCompact C → 1 ∉ C → μ v C < ⊤
  support {v z} : z ∈ D v → z ≠ 1 → z ∈ (μ v).support
  sum : κ = .sum fun v => conjMean (μ v)
  null (t : ℝ) : μ none (Z.pos ⁻¹' {t}) = 0

end QuaternionForms.Cone
