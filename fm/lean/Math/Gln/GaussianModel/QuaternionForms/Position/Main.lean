import Gln.GaussianModel.QuaternionForms.Position.Charts
import Gln.GaussianModel.QuaternionForms.Position.PositionTheorem

theorem QuaternionForms.theoremB : QuaternionForms.TheoremB := Position.theoremB_of fun _ _ _ _ _ _ _ _ _ Δ => Δ.exists_obeys.imp fun _ => And.left
