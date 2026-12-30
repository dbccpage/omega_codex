import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

set_option autoImplicit false

noncomputable section

open MeasureTheory Real

namespace MainClauses.ArithmeticGeometry.Law

def semicircle : Measure ℝ := (volume.restrict (Set.Icc (-1) 1)).withDensity fun t => ENNReal.ofReal (2 / π * √(1 - t ^ 2))
def arcsineMeasure : Measure ℝ := (volume.restrict (Set.Icc (-1) 1)).withDensity fun t => ENNReal.ofReal (1 / (π * √(1 - t ^ 2)))
def mixed : Measure ℝ := (2⁻¹ : ENNReal) • (Measure.dirac 0 + arcsineMeasure)

def SU2 : Set (GL (Fin 2) ℂ) := {g | g.val ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ}
def U1 : Set (GL (Fin 2) ℂ) := {g ∈ SU2 | g.val.IsDiag}
def NormaliserU1 : Set (GL (Fin 2) ℂ) := {g ∈ SU2 | g.val.IsDiag ∨ g.val.diag = 0}

end MainClauses.ArithmeticGeometry.Law
