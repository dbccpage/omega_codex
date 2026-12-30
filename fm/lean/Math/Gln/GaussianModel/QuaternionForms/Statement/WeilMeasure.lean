import Gln.GaussianModel.QuaternionForms.Statement.WeilGroup
import Gln.GaussianModel.QuaternionForms.Position.UnitQuaternions.Defs
import Gln.GaussianModel.QuaternionForms.Tree.InvariantProbabilities

noncomputable section
namespace QuaternionForms.WeilGroup
open MeasureTheory Quaternion
variable {p : ℕ} [Fact p.Prime]

instance measurableSpace : MeasurableSpace (WeilGroup p) := borel _
instance borelSpace : BorelSpace (WeilGroup p) := ⟨rfl⟩

def weilToQuaternion (g : WeilGroup p × S3) : ℍ := (p : ℝ) ^ (deg g.1 / 2 : ℝ) • g.2.1

variable (p)

def volume : Measure (WeilGroup p × S3) := Classical.epsilon fun μ => μ.IsHaarMeasure ∧ μ {g | deg g.1 = 0} = 1

def measure : Measure (WeilGroup p × S3) := ENNReal.ofReal (Real.log p) •
  ((volume p).withDensity (fun g => ‖weilToQuaternion g‖ₑ ^ 2 / ‖1 - weilToQuaternion g‖ₑ ^ 2) + Ram.spread (fun s => (ramificationGroup p s).prod ⊥) (Set.Ioi 1))

end QuaternionForms.WeilGroup
