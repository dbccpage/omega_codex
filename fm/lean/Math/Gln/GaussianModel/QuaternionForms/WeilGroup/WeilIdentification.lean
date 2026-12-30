import Gln.GaussianModel.QuaternionForms.WeilGroup.Defs
import Gln.GaussianModel.QuaternionForms.WeilGroup.NumberFields.Defs
import Gln.GaussianModel.QuaternionForms.Statement.WeilMeasure
import Gln.GaussianModel.QuaternionForms.Tree.Defs

namespace QuaternionForms.Weil
variable {F G : Type} [VField F] [VComplete F] [Group G] [TopologicalSpace G] [MeasurableSpace G] [Scaled G] {S : Scaling F G} {p : ℕ} [Fact p.Prime]

structure Usual (Δ : Disc S) (w : G ≃ₜ* WeilGroup p) : Prop where
  pos (σ) : pos σ = WeilGroup.deg (w σ) * Real.log p
  ram (s) : (Δ.ram s).map (w : G →* WeilGroup p) = WeilGroup.ramificationGroup p s

end QuaternionForms.Weil
