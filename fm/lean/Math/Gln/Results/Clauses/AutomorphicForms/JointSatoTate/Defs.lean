import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Representations.Statement

set_option autoImplicit false

noncomputable section

open Filter Topology Complex
open GeneralLinearForms.MainStatements₂ (expImaginaryMul₂)

namespace MainClauses.ArithmeticGeometry.Joint

instance (priority := high) unitaryIsGroup (n : ℕ) : IsTopologicalGroup (Matrix.unitaryGroup (Fin n) ℂ) := inferInstance

def HasLogarithmicMean {K : Type} [Field K] [NumberField K] (a : RamanujanSelberg.Pl K → ℂ) (m : ℂ) : Prop :=
  Tendsto (fun x : ℝ => (∑ᶠ v ∈ {v : RamanujanSelberg.Pl K | RamanujanSelberg.q v ≤ x}, a v * Real.log (RamanujanSelberg.q v) / RamanujanSelberg.q v) / Real.log x) atTop (𝓝 m)
def primeNumberMainTerm (T : Multiset ℝ) (x : ℝ) : ℂ := (T.map fun u : ℝ => x * expImaginaryMul₂ u (Real.log x) / (1 + u * I)).sum

end MainClauses.ArithmeticGeometry.Joint
