import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique

set_option autoImplicit false

open NumberField MeasureTheory
open NumberField.mixedEmbedding (mixedSpace)
open scoped Classical

namespace MainClauses.ArithmeticGeometry.Congruence.Half

scoped instance fast0 : IsTopologicalRing ℂ := inferInstance
scoped instance fast1 : IsTopologicalAddGroup ℂ := inferInstance
scoped instance fast2 : ContinuousAdd ℂ := inferInstance
scoped instance fast3 : ContinuousMul ℂ := inferInstance
scoped instance fast4 : ContinuousNeg ℂ := inferInstance
scoped instance fast5 : ContinuousSub ℂ := inferInstance
scoped instance fast6 : SeparatelyContinuousAdd ℂ := inferInstance
scoped instance fast7 : SeparatelyContinuousMul ℂ := inferInstance
scoped instance fast8 : ContinuousSMul ℝ ℂ := inferInstance
scoped instance fast9 : ContinuousConstSMul ℝ ℂ := inferInstance
scoped instance fast10 : T2Space ℂ := inferInstance
scoped instance fast11 : ContinuousInv₀ ℂ := inferInstance
scoped instance fast12 : IsTopologicalRing ℝ := inferInstance
scoped instance fast13 : IsTopologicalAddGroup ℝ := inferInstance
scoped instance fast14 : ContinuousAdd ℝ := inferInstance
scoped instance fast15 : ContinuousMul ℝ := inferInstance
scoped instance fast16 : ContinuousNeg ℝ := inferInstance
scoped instance fast17 : ContinuousSub ℝ := inferInstance
scoped instance fast18 : SeparatelyContinuousAdd ℝ := inferInstance
scoped instance fast19 : SeparatelyContinuousMul ℝ := inferInstance
scoped instance fast20 : ContinuousSMul ℝ ℝ := inferInstance
scoped instance fast21 : ContinuousConstSMul ℝ ℝ := inferInstance
scoped instance fast22 : T2Space ℝ := inferInstance
scoped instance fast23 : ContinuousInv₀ ℝ := inferInstance
scoped instance fast24 : ContinuousSMul ℂ ℂ := inferInstance
scoped instance fast25 : ContinuousConstSMul ℂ ℂ := inferInstance
scoped instance fast26 : IsTopologicalAddGroup (mixedSpace ℚ × (InfinitePlace ℚ → ℝ)) := inferInstance
scoped instance fast27 : ContinuousAdd (mixedSpace ℚ × (InfinitePlace ℚ → ℝ)) := inferInstance
scoped instance fast28 : ContinuousSMul ℝ (mixedSpace ℚ × (InfinitePlace ℚ → ℝ)) := inferInstance
scoped instance fast29 : ContinuousConstSMul ℝ (mixedSpace ℚ × (InfinitePlace ℚ → ℝ)) := inferInstance
scoped instance fast30 : T2Space (mixedSpace ℚ × (InfinitePlace ℚ → ℝ)) := inferInstance
scoped instance fast31 : FiniteDimensional ℝ (mixedSpace ℚ × (InfinitePlace ℚ → ℝ)) := inferInstance
scoped instance fast32 : IsTopologicalAddGroup (Unit → mixedSpace ℚ) := inferInstance
scoped instance fast33 : ContinuousAdd (Unit → mixedSpace ℚ) := inferInstance
scoped instance fast34 : ContinuousSMul ℝ (Unit → mixedSpace ℚ) := inferInstance
scoped instance fast35 : ContinuousConstSMul ℝ (Unit → mixedSpace ℚ) := inferInstance
scoped instance fast36 : T2Space (Unit → mixedSpace ℚ) := inferInstance
scoped instance fast37 : FiniteDimensional ℝ (Unit → mixedSpace ℚ) := inferInstance
scoped instance fast38 : IsTopologicalAddGroup (ℂ →L[ℝ] ℂ) := inferInstance
scoped instance fast39 : ContinuousAdd (ℂ →L[ℝ] ℂ) := inferInstance
scoped instance fast40 : ContinuousSMul ℝ (ℂ →L[ℝ] ℂ) := inferInstance
scoped instance fast41 : ContinuousConstSMul ℝ (ℂ →L[ℝ] ℂ) := inferInstance
scoped instance fast42 : T2Space (ℂ →L[ℝ] ℂ) := inferInstance
scoped instance fast43 : FiniteDimensional ℝ (ℂ →L[ℝ] ℂ) := inferInstance
scoped instance fast44 : BorelSpace (Unit → mixedSpace ℚ) := inferInstance
scoped instance fast45 : (volume : Measure (Unit → mixedSpace ℚ)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure fun _ => volume

end MainClauses.ArithmeticGeometry.Congruence.Half
