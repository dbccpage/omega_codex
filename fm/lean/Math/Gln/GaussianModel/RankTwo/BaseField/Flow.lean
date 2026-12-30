import Gln.GaussianModel.RankTwo.Lattices.RayClasses
import Gln.GaussianModel.Foundations.Flow.HaarVolume

noncomputable section
namespace RankTwoForms
open GaussianFoundations Filter Topology MeasureTheory

def posFlow : Flow where
  carrier := Multiplicative Posn
  proper := inferInstanceAs (ProperSpace Posn)
  pos z := z.toAdd.1
  pos_mul _ _ := rfl
  abs_pos_sub_le _ _ := le_max_left ..
  isCompact_ker := by
    have := (isCompact_singleton (x := (0 : ℝ))).prod (isCompact_univ (X := PositionAngleClass))
    rwa [Set.prod_univ] at this
  real t := .ofAdd (t, 0)
  real_add _ _ := Prod.ext rfl (add_zero _).symm
  pos_real _ := rfl
  real_comm _ _ := mul_comm ..
  dist_real s t := dist_prod_same_right (x₁ := s) (x₂ := t) (y := (0 : PositionAngleClass))

namespace posFlow
variable (s t : Posn) (z u : posFlow)

def out : Posn := Multiplicative.toAdd z
def of : posFlow := Multiplicative.ofAdd t

instance : IsMulCommutative posFlow := ⟨⟨mul_comm (G := Multiplicative Posn)⟩⟩
@[ext] theorem ext {z u : posFlow} (h : out z = out u) : z = u := h
@[simp] theorem out_of : out (of t) = t := rfl
@[simp] theorem of_out : of (out z) = z := rfl
@[simp] theorem of_inj {s t} : of s = of t ↔ s = t := .rfl
@[simp] theorem out_one : out 1 = 0 := rfl
@[simp] theorem out_mul : out (z * u) = out z + out u := rfl
@[simp] theorem out_inv : out z⁻¹ = -out z := rfl
@[simp] theorem out_div : out (z / u) = out z - out u := rfl
@[simp] theorem out_pow (n : ℕ) : out (z ^ n) = n • out z := rfl
@[simp] theorem out_zpow (n : ℤ) : out (z ^ n) = n • out z := rfl
@[simp] theorem out_real (r) : out (posFlow.real r) = (r, 0) := rfl
@[simp] theorem of_zero : of 0 = 1 := rfl
theorem of_add : of (s + t) = of s * of t := rfl
theorem of_neg : of (-t) = (of t)⁻¹ := rfl
theorem of_sub : of (s - t) = of s / of t := rfl
theorem of_nsmul (n : ℕ) : of (n • t) = of t ^ n := rfl
theorem of_zsmul (n : ℤ) : of (n • t) = of t ^ n := rfl
@[simp] theorem pos_eq : posFlow.pos z = (out z).1 := rfl
theorem exp_eq : posFlow.exp z = Real.exp (out z).1 := rfl
@[simp] theorem exp_of : posFlow.exp (of t) = Real.exp t.1 := rfl
theorem dist_eq : dist z u = dist (out z) (out u) := rfl
theorem isometry_of : Isometry of := fun _ _ => rfl
theorem isometry_out : Isometry out := fun _ _ => rfl
@[fun_prop] theorem continuous_of : Continuous of := isometry_of.continuous
@[fun_prop] theorem continuous_out : Continuous out := isometry_out.continuous
@[fun_prop] theorem measurable_of : Measurable of := continuous_of.measurable
@[fun_prop] theorem measurable_out : Measurable out := continuous_out.measurable

@[simps] def homeomorph : posFlow ≃ₜ Posn := ⟨⟨out, of, of_out, out_of⟩, continuous_out, continuous_of⟩

theorem measurePreserving_of : MeasurePreserving of := by
  have : (volume : Measure Posn).IsAddLeftInvariant := Measure.prod.instIsAddLeftInvariant
  have : (volume.map of).IsMulLeftInvariant := ⟨fun g => by
    rw [Measure.map_map (by fun_prop) measurable_of]
    conv_rhs => rw [← map_add_left_eq_self volume (out g), Measure.map_map measurable_of (by fun_prop)]
    rfl⟩
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨by simp⟩
  exact ⟨measurable_of, posFlow.eq_volume _ ⟨posFlow.measurable_pos, (Measure.map_map posFlow.measurable_pos measurable_of).trans
    (measurePreserving_fst (μ := (volume : Measure ℝ)) (ν := (volume : Measure PositionAngleClass))).map_eq⟩⟩

theorem measurePreserving_out : MeasurePreserving out := measurePreserving_of.symm homeomorph.symm.toMeasurableEquiv

theorem integral_out {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Posn → E) : ∫ z, f (out z) = ∫ t, f t :=
  measurePreserving_out.integral_comp homeomorph.measurableEmbedding f

theorem lie : posFlow.Lie := by
  refine ⟨Metric.ball 1 4⁻¹, Metric.ball_mem_nhds _ (by norm_num), fun S h => S.eq_bot_iff_forall.2 fun z m => ?_⟩
  have small (n : ℕ) : ‖n • out z‖ < 4⁻¹ := by simpa only [Metric.mem_ball, dist_eq, out_pow, out_one, dist_zero_right] using h (S.pow_mem m n)
  have zero {r : ℝ} (h : ∀ n : ℕ, 2 ^ n * r < 4⁻¹) : r ≤ 0 := not_lt.1 fun p => by
    obtain ⟨n, l⟩ := pow_unbounded_of_one_lt (4⁻¹ / r) one_lt_two
    exact (h n).not_gt ((div_lt_iff₀ p).1 l)
  have cls : (out z).2.2 = 0 := by_contra fun n => by
    have := ((norm_snd_le _).trans (norm_snd_le _)).trans_lt (small 1)
    rw [one_smul, RayClass.norm_eq, ite_eq_right n] at this; linarith
  refine ext (Prod.ext (abs_nonpos_iff.1 (zero fun n => ?_)) (Prod.ext (funext fun i => norm_le_zero_iff.1 (zero fun n => ?_)) cls))
  · simpa using (norm_fst_le _).trans_lt (small (2 ^ n))
  have l (n : ℕ) : ‖n • (out z).2.1 i‖ < 4⁻¹ := ((norm_le_pi_norm (n • out z).2.1 i).trans ((norm_fst_le _).trans (norm_snd_le _))).trans_lt (small n)
  have double (x : UnitAddCircle) (l : ‖x‖ < 4⁻¹) : ‖2 • x‖ = 2 * ‖x‖ := by
    induction x using QuotientAddGroup.induction_on with | H r
    have e : (r : UnitAddCircle) = (r - round r : ℝ) := by rw [AddCircle.coe_sub, (AddCircle.coe_eq_zero_iff _ (x := (round r : ℝ))).2 ⟨round r, by simp⟩, sub_zero]
    rw [UnitAddCircle.norm_eq] at l ⊢
    rw [e, ← AddCircle.coe_nsmul, (AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).2] <;> simp; linarith
  suffices ‖2 ^ n • (out z).2.1 i‖ = 2 ^ n * ‖(out z).2.1 i‖ from this ▸ l _
  induction n with
  | zero => simp
  | succ n k => rw [pow_succ', mul_smul, double _ (l _), k]; ring

end posFlow
end RankTwoForms
