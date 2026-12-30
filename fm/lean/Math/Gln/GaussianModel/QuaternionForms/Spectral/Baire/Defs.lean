import Mathlib

noncomputable section
namespace QuaternionForms
open Set MeasureTheory
open scoped NNReal

variable {X Y : Type*} [TopologicalSpace X]

variable (X) in
@[instance_reducible] def baire : MeasurableSpace X := ⨆ f : C(X, ℝ), .comap f inferInstance

abbrev Baire [MeasurableSpace Y] (f : X → Y) : Prop := Measurable[baire X] f

variable [TopologicalSpace Y] [MeasurableSpace Y]

structure IsKernel (κ : X → Measure Y) : Prop where
  regular (x) : (κ x).Regular
  bounded : ∃ C : ℝ≥0, ∀ x, κ x univ ≤ C
  baire {f : Y → ℝ} : Continuous f → Baire fun x => ∫ y, f y ∂κ x

open Classical in
def mix [MeasurableSpace X] (μ : Measure X) (κ : X → Measure Y) : Measure Y :=
  if h : ∃ ν : Measure Y, ν.Regular ∧ ∀ f : Y → ℝ, Continuous f → ∫ y, f y ∂ν = ∫ x, ∫ y, f y ∂κ x ∂μ then h.choose else 0

end QuaternionForms
