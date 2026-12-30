import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.ResidueDegrees
import Gln.Reciprocity.RegularWeight.Families.WeightChange.PointEntries
import Gln.Reciprocity.RegularWeight.Families.WeightChange.DiscDensity
import Gln.Reciprocity.RegularWeight.Families.WeightChange.WeightCombinatorics

namespace PeriodModule
variable (p : ℕ) [Fact p.Prime]

theorem initial_uValues_integral : InitialUValuesIntegral p := initialUValuesIntegral_of p (inAEx p) (newtonAboveHodge_holds p)
theorem stepRingM (h : StepRingP p) : StepRing p := stepRing_of p h (inAEx p) (inBEx p)
theorem stepRingU_of_stepRingP (h : StepRingP p) : StepRingU p := stepRingU_of p (stepRingM p h)
end PeriodModule
