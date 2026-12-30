import Gln.GaussianModel.RankTwo.Lattices.RandomPoints
import Gln.GaussianModel.RankTwo.Lattices.Hecke

noncomputable section
namespace RankTwoForms.Lattices
open Matrix MeasureTheory ProbabilityTheory Set Metric
variable {φ : Lat → ℝ} {A ε R : ℝ} {y z : Plane}

def horoMean (φ : Lat → ℝ) (y : Plane) : ℝ := ∫ θ in Adele.cell 1, φ (horo y θ)
theorem horo_lift (y) (θ : Adele) : (horo y (Angle.lift θ) : Lat) = horo y θ := Angle.lift_coe θ ▸ (periodic_horo y _).sub_eq θ
theorem horoMean_eq (φ y) : horoMean φ y = ∫ z, φ (horo y (Angle.lift z)) := by simp only [← Angle.integral_cell, horo_lift, horoMean]
theorem horoMean_mark_mul (φ) (g : G) (u : FldIntˣ) : horoMean φ (mark g) = ∫ θ in Adele.cell 1, φ (g * slide (toAdele u * θ) : G) := by
  rw [horoMean_eq, ← integral_add_left_eq_self _ (angle g : Angle), ← (Angle.preserving_smul u.ne_zero).integral_comp (measurableEmbedding_const_smul u), ← Angle.integral_cell]
  simp only [← Angle.coe_mul, ← Angle.coe_add, horo_lift, horo_add, horo_mark]
theorem horoMean_mark (φ) (g : G) : horoMean φ (mark g) = ∫ θ in Adele.cell 1, φ (g * slide θ : G) := by simpa using horoMean_mark_mul φ g 1
theorem integral_boxLaw (m : Measurable φ) (b : ∀ x, |φ x| ≤ A) (c R) {n : ℕ} (p : 0 < n) :
    ∫ g, φ g ∂boxLaw c R n = ∫ y, horoMean φ y ∂volume[|markBall c R] := by
  rw [boxLaw_eq, integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop)),
    integral_prod _ (.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) A (.of_forall fun _ => b _))]
  congr with y
  have := integral_map (μ := volume.restrict (Adele.cell n)) (f := fun z => φ (horo y (Angle.lift z))) Angle.measurable_coe.aemeasurable
    (Measurable.aestronglyMeasurable (by fun_prop))
  simp only [horo_lift, Angle.map_cell n] at this
  simp [ProbabilityTheory.cond, ← this, p.ne', horoMean_eq, Adele.volume_cell]

theorem Lipschitz.horoMean_sub (h : Lipschitz A φ) (n : Unimodular y) (k : G) : |horoMean φ (k.1 *ᵥ y) - horoMean φ y| ≤ A * move k := by
  have := h.continuous
  rw [← mark_horo n 0, ← mark_mul, horoMean_mark, horoMean_mark, ← integral_sub]
  · exact abs_mean_le _ (.of_forall fun θ => by simpa [mul_assoc] using h.sub_le k (horo y 0 * slide θ : G))
  all_goals exact .of_bound (Continuous.aestronglyMeasurable (by fun_prop)) A (.of_forall fun _ => h.abs_le _)

end RankTwoForms.Lattices
