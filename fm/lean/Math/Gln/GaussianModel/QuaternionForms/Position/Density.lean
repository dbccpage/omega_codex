import Gln.GaussianModel.QuaternionForms.Position.UnitQuaternions.Defs
import Gln.GaussianModel.QuaternionForms.Disc.Group.Defs

noncomputable section
namespace QuaternionForms.Shape
open MeasureTheory Quaternion
open scoped ENNReal
variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] (S : Shape D)

def u (σ : D) : ℍ := Real.exp (pos σ / 2) • (S.rot σ).1

def density (a b : ℍ) (σ : D) : ℝ≥0∞ := newton S.H a (b * (S.u σ)⁻¹)

def measure (a b : ℍ) : Measure D := (haar D).withDensity (S.density a b)

@[simp] theorem norm_u (σ : D) : ‖S.u σ‖ = Real.exp (pos σ / 2) := by simp [u, norm_smul]
theorem norm_u_sq (σ : D) : ‖S.u σ‖ ^ 2 = expo σ := by simp [expo, sq, ← Real.exp_add]
@[simp] theorem u_ne_zero (σ : D) : S.u σ ≠ 0 := norm_ne_zero_iff.1 (by simp)
theorem u_inv (σ : D) : (S.u σ)⁻¹ = Real.exp (-pos σ / 2) • (S.rot σ).1⁻¹ := by rw [u, smul_inv₀, neg_div, Real.exp_neg]

theorem density_eq (a b : ℍ) (σ : D) : S.density a b σ = newton S.H a (Real.exp (-pos σ / 2) • b * (S.rot σ).1⁻¹) := by
  rw [density, u_inv, mul_smul_comm, smul_mul_assoc]

end QuaternionForms.Shape
