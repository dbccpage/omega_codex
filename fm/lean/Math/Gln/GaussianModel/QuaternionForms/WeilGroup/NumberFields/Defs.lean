import Gln.GaussianModel.QuaternionForms.Cone.Defs
import Gln.GaussianModel.QuaternionForms.Ramification.Defs
import Gln.GaussianModel.QuaternionForms.Statement.WeilGroup
import Gln.GaussianModel.Foundations.Motives.Conductors.CrossingMeasures

noncomputable section
namespace QuaternionForms.Weil
open GaussianFoundations GaussianFoundations.Motives Zeros MeasureTheory Set Cone WeilGroup
variable {Z : Flow} (γ : Z →ₜ* GalQ)

structure IsTower (D : Spot → Subgroup Z) (μ : Spot → Measure Z) : Prop where
  bij : BijOn γ {z | Z.pos z = 0} univ
  splits : ∃ 𝓔 κ S, Conductors.Setting 𝓔 κ S γ ∧ Splits κ D μ

structure IsWeil {p : ℕ} [Fact p.Prime] (ι : Qbar →ₐ[ℚ] PadicAlgCl p) {H : Subgroup Z} (e : WeilGroup p ≃ₜ* H) : Prop where
  pos (w) : Z.pos (e w) = deg w * Real.log p
  gal (w) : γ (e w) = PadicAbsoluteGaloisGroup.restrict ι (gal w)

end QuaternionForms.Weil
