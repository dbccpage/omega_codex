import Gln.GaussianModel.RankTwo.Lattices.RandomPoints
import Gln.GaussianModel.RankTwo.Square.Boxes

noncomputable section
namespace RankTwoForms.Points
open Lattices MeasureTheory Set Real

variable {ℓ R W : ℝ} {ξ : MainLog} {r : Leg} {g : G} {c : Plane}

instance : (volume : Measure MainLog).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure ..

def mainLeg (ξ : MainLog) : Leg := .exp (LogLeg.ofMain ξ)

@[simp] theorem cls_mainLeg (ξ) : (mainLeg ξ).log.2.2 = 0 := rfl
theorem mainLeg_neg (ξ) : mainLeg (-ξ) = (mainLeg ξ)⁻¹ := congrArg Leg.exp (map_neg ..)
@[simp] theorem norm_mainLeg (ξ) : ‖mainLeg ξ‖ = ‖ξ‖ := by simp [mainLeg, Leg.norm_eq, Prod.norm_def]
@[fun_prop] theorem continuous_mainLeg : Continuous mainLeg := Leg.continuous_exp.comp LogLeg.continuous_ofMain

def legCube (ℓ : ℝ) : Set MainLog := Icc 0 (ℓ, fun _ => ℓ)

theorem legCube_mono : Monotone legCube := fun _ _ l => Icc_subset_Icc_right ⟨l, fun _ => l⟩
theorem measurableSet_legCube : MeasurableSet (legCube ℓ) := measurableSet_Icc

theorem volume_legCube (z : 0 ≤ ℓ) : volume (legCube ℓ) = .ofReal (ℓ ^ (datum.d + 1)) := by
  rw [legCube, Icc_prod_eq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc_pi, ENNReal.ofReal_pow z]; simp [pow_succ']

theorem norm_le_of_mem_legCube (m : ξ ∈ legCube ℓ) : ‖ξ‖ ≤ ℓ := max_le ((abs_of_nonneg m.1.1).trans_le m.2.1) <|
  (pi_norm_le_iff_of_nonneg (m.1.1.trans m.2.1)).2 fun i => (abs_of_nonneg (m.1.2 i)).trans_le (m.2.2 i)

theorem norm_exp_neg_le (m : ξ ∈ legCube ℓ) : ‖mainLeg (-ξ)‖ ≤ ℓ := by simpa using norm_le_of_mem_legCube m

theorem volume_preimage_position_le {B : Set Posn} {ε : ℝ} (l : volume B ≤ .ofReal (ε / Fintype.card RayClass)) :
    volume ((fun ξ => posn (mainLeg ξ).log) ⁻¹' B ∩ legCube 1) ≤ .ofReal ε := by
  let A : Set (ℝ × (Fin datum.d → UnitAddCircle)) := {x | (x.1, x.2, rayClass 0) ∈ B}
  replace l : volume A ≤ .ofReal ε := by
    have := ((measurePreserving_prodAssoc volume volume volume).measure_preimage_le B).trans l
    replace this := (measure_mono (s := A ×ˢ {rayClass 0}) (by rintro ⟨x, _⟩ ⟨h, rfl⟩; exact h)).trans this
    rw [Measure.prod_prod, ENNReal.ofReal_div_of_pos (by positivity), div_eq_mul_inv] at this
    simpa [RayClass.volume_eq, ENNReal.mul_le_mul_iff_left] using! this
  have a := UnitAddCircle.measurePreserving_mk 0
  rw [zero_add, Measure.restrict_congr_set Ioc_ae_eq_Icc] at a
  have b := (MeasurePreserving.id (volume : Measure ℝ)).prod (measurePreserving_pi _ _ fun _ : Fin datum.d => a)
  rw [← Measure.restrict_pi_pi, pi_univ_Icc] at b
  refine le_trans ?_ ((b.measure_preimage_le A).trans l)
  nth_rw 1 [← Measure.restrict_univ (μ := (volume : Measure ℝ))]
  rw [Measure.prod_restrict]
  exact le_trans (measure_mono fun x h => by exact ⟨h.1, trivial, h.2.1.2, h.2.2.2⟩) (Measure.le_restrict_apply ..)

theorem exists_dilConst : ∃ K ≥ 1, ∀ r : Leg, ‖r‖ ≤ 1 → ‖r.val‖ ≤ K ∧ size (dil r) ≤ K ∧ move (dil r) ≤ K * ‖r‖ := by
  obtain ⟨⟨C, c, h⟩, D, d, k⟩ := And.intro dil_le_exp Leg.norm_val_le_exp
  have := exp_pos C; have := one_le_exp d.le
  refine ⟨2 * exp C + exp D, by linarith, fun r l => ⟨?_, ?_, ?_⟩⟩
  · grw [(k r).1, l, mul_one]; linarith
  · grw [(h r).1, l, mul_one]; linarith
  have := convexOn_exp.2 (mem_univ C) (mem_univ 0) (norm_nonneg' r) (sub_nonneg.2 l) (by simp)
  simp [mul_comm _ C] at this
  grw [(h r).2, this]; nlinarith [norm_nonneg' r]

def dilConst : ℝ := exists_dilConst.choose

theorem one_le_dilConst : 1 ≤ dilConst := exists_dilConst.choose_spec.1
theorem dilConst_pos : 0 < dilConst := one_pos.trans_le one_le_dilConst
theorem val_le_dilConst (l : ‖r‖ ≤ 1) : ‖r.val‖ ≤ dilConst := (exists_dilConst.choose_spec.2 r l).1
theorem size_le_dilConst (l : ‖r‖ ≤ 1) : size (dil r) ≤ dilConst := (exists_dilConst.choose_spec.2 r l).2.1
theorem move_le_dilConst (l : ‖r‖ ≤ 1) : move (dil r) ≤ dilConst * ‖r‖ := (exists_dilConst.choose_spec.2 r l).2.2

def markRegion (R W : ℝ) : Set G := {g | ‖mark g‖ ≤ R ∧ ‖angle g‖ ≤ W}

theorem measurableSet_markRegion : MeasurableSet (markRegion R W) :=
  ((isClosed_le continuous_mark.norm continuous_const).inter (isClosed_le continuous_angle.norm continuous_const)).measurableSet

theorem box_subset_markRegion (r : 1 ≤ R) (w : 1 ≤ W) (l : ‖c‖ ≤ 2 * R) : box c R W ⊆ markRegion (3 * Adele.cellSize * R) (3 * Adele.cellSize * W) := fun g m => by
  have := Adele.one_le_cellSize
  have a : ‖mark g - c‖ ≤ R := mem_closedBall_iff_norm.1 ((mem_markBall r).1 m.1).2
  exact ⟨by nlinarith [norm_sub_norm_le (mark g) c], (Adele.norm_le_of_mem_cell w m.2).trans (by nlinarith)⟩

theorem mul_dil_mem {A} (m : g ∈ markRegion (A * R) (A * W)) (l : ‖r‖ ≤ 1) : g * dil r ∈ markRegion (dilConst * A * R) (dilConst * A * W) := by
  have := dilConst_pos
  have k : ‖r⁻¹.root‖ ≤ dilConst := (abs_le_size (dil r) 1 1).trans (size_le_dilConst l)
  exact ⟨by grw [mark_mul_dil, norm_smul_le, k, m.1, mul_assoc], by grw [angle_mul_dil, norm_mul_le, val_le_dilConst l, m.2, mul_assoc]⟩

theorem exists_markRegion_le {A : ℝ} (a : 1 ≤ A) : ∃ C : ℕ, ∀ c, ∀ R ≥ 1, ∀ W ≥ 1, (volume (box c R W))⁻¹ * volume (markRegion (A * R) (A * W)) ≤ C := by
  obtain ⟨_, -, C, p, h⟩ := Adele.volume_closedBall
  have v {R : ℝ} (l : 1 ≤ R) : volume (Metric.closedBall (0 : Adele) (A * R)) = .ofReal (C * (A * R) ^ fldDeg) := by
    rw [← ofReal_measureReal measure_closedBall_lt_top.ne, h _ _ (by positivity), ite_eq_right (by nlinarith)]
  have := ballVol_pos
  refine ⟨⌈(C * A ^ fldDeg) ^ 3 / ballVol⌉₊, fun c R r W w => ?_⟩
  have : markRegion (A * R) (A * W) = (fun g => (mark g, angle g)) ⁻¹' Metric.closedBall 0 (A * R) ×ˢ Metric.closedBall 0 (A * W) := by ext; simp [markRegion]
  grw [this, preserving_mark.measure_preimage_le, Measure.prod_prod, Measure.restrict_apply_le, MeasureTheory.volume_pi_closedBall _ (by positivity), volume_box (by positivity)]
  simp only [Pi.zero_apply, v r, v w, Fin.prod_univ_two]
  rw [← ENNReal.ofReal_inv_of_pos, ← ENNReal.ofReal_mul, ← ENNReal.ofReal_mul, ← ENNReal.ofReal_mul, ENNReal.ofReal_le_natCast]
  · exact (Nat.le_ceil _).trans' (le_of_eq (by field))
  all_goals positivity

end RankTwoForms.Points
