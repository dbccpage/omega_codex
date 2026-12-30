import Gln.GaussianModel.Foundations.Integers.Theorems
import Gln.GaussianModel.Foundations.Integers.ThetaCodeExistence
import Gln.GaussianModel.Foundations.Integers.AbsoluteGalois.Main
import Gln.GaussianModel.Foundations.Integers.AbsoluteGalois.FrobeniusSubgroup
import Gln.GaussianModel.Foundations.Integers.BoxFunction.Main
import Gln.GaussianModel.Foundations.Integers.FinitenessCriterion.Main
import Gln.GaussianModel.Foundations.Integers.Interpolation.Curves
import Gln.GaussianModel.Foundations.Integers.Minimality.Main
import Gln.GaussianModel.Foundations.Integers.Rigidity.Main
import Gln.GaussianModel.Foundations.Integers.GaloisExtensions.Main
import Gln.GaussianModel.Foundations.Integers.GaloisExtensions.ExactCovers
import Gln.GaussianModel.Foundations.Integers.ConstantCocycles
import Gln.GaussianModel.Foundations.LargeExtensions.Roots.Main
import Gln.GaussianModel.Foundations.Galois.Main
import Gln.GaussianModel.Foundations.MovingDivisors.Main
import Gln.GaussianModel.Foundations.MovingDivisors.RegularDivisors.Main
import Gln.GaussianModel.Foundations.Fibres.Main
import Gln.GaussianModel.Foundations.Graphs.Main
import Gln.GaussianModel.Foundations.Graphs.Boxes.Main
import Gln.GaussianModel.Foundations.Graphs.Heights.Main
import Gln.GaussianModel.Foundations.CurveSquare.Main
import Gln.GaussianModel.Foundations.CodesAndCurves.Symmetry.Main
import Gln.GaussianModel.Foundations.CodesAndCurves.Rigidity.Main
import Gln.GaussianModel.Foundations.CodesAndCurves.CurveInExtension
import Gln.GaussianModel.Foundations.Assembly.RiemannHypothesis
import Gln.GaussianModel.Foundations.Zeros.Main

namespace GaussianFoundations.Integers

instance : CurveDivisors := ⟨fun _ => ⟨inferInstance, inferInstance, inferInstance⟩⟩

instance : CurveTheory :=
  ⟨fun c => ⟨inferInstance, inferInstance, inferInstance, inferInstance, c.hasZeros (Join.weilBound ℚ).zeta, inferInstance, inferInstance⟩⟩

theorem largeExtensions : Statement.LargeExtensions where
  exists_large _ _ _ _ π s := let ⟨L', _, φ, k, h⟩ := GaussianFoundations.Large.exists_large π s; ⟨L', _, φ, k.slopes, h⟩
  solves L _ _ := (Galois.isClosure_self (rich le_rfl)).1 (isClosure_constants L)
  closed L _ _ := isClosure_constants L

theorem fieldOfIntegers : Statement.FieldOfIntegers :=
  let ⟨L, _, h, Θ, _⟩ := exists_level one_ne_zero
  ⟨⟨L, _, inferInstance, inferInstance, h, ⟨Θ⟩⟩, fun _ _ _ _ _ Θ => ⟨theorem2 Θ, theorem3 Θ, theorem4 Θ, theorem6 Θ⟩⟩

end GaussianFoundations.Integers
