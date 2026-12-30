import Gln.GaussianModel.RankTwo.Heights.LegCubes
import Gln.GaussianModel.RankTwo.Lattices.Adele

noncomputable section
namespace RankTwoForms.Lift
open MeasureTheory Set

def legCube (v : MainLog) (w : ℝ) : Set MainLog := (· - v) ⁻¹' legBox (-w) 0

def third (w : ℝ) : ℝ := (w / 3) ^ (datum.d + 1)

variable {u v : MainLog} {w x c : ℝ}

theorem mem_legCube : u ∈ legCube v w ↔ u.1 ∈ Icc (v.1 - w) v.1 ∧ ∀ i, u.2 i ∈ Icc (v.2 i - w) (v.2 i) := by simp [legCube, mem_legBox]

theorem self_mem_legCube (p : 0 ≤ w) : v ∈ legCube v w := by simp [mem_legCube, p]

theorem legCube_subset (m : v ∈ legBox w x) : legCube v w ⊆ legBox 0 x := fun u h => by
  simp only [mem_legCube, mem_legBox] at *; grind

@[simp] theorem volume_legCube_ne : volume (legCube v w) ≠ ⊤ := by simp [legCube, sub_eq_add_neg]

theorem third_pos (p : 0 < w) : 0 < third w := by unfold third; positivity

theorem third_le_legCube (p : 0 ≤ w) : third w ≤ volume.real (legCube v w) := by
  rw [measureReal_def, legCube]; simp only [sub_eq_add_neg, measure_preimage_add_right]
  rw [← measureReal_def, real_legBox (by linarith), third]; gcongr; linarith

theorem exists_shift_le {R B : Set MainLog} (μ : Measure MainLog) [IsFiniteMeasure μ] (b : volume B ≠ ⊤) (r : 0 < volume.real R)
    (h : volume.real B ≤ c * volume.real R) : ∃ v ∈ R, μ.real ((v + ·) ⁻¹' B) ≤ c * μ.real univ := by
  obtain ⟨r0, r1⟩ := ENNReal.toReal_pos_iff.1 r
  obtain ⟨A, s, a, e⟩ := exists_measurable_superset volume B
  have m : MeasurableSet {z : MainLog × MainLog | z.1 + z.2 ∈ A} := measurable_add a
  obtain ⟨v, i, l⟩ := exists_le_setLAverage r0.ne' r1.ne (measurable_measure_prodMk_left (ν := μ) m).aemeasurable
  replace e (u : MainLog) : volume {v | v + u ∈ A} = volume B := (measure_preimage_add_right volume u A).trans e
  grw [setLAverage_eq, setLIntegral_le_lintegral, ← Measure.prod_apply m, Measure.prod_apply_symm m] at l
  simp only [preimage_ofPred_eq, e, lintegral_const] at l
  refine ⟨v, i, (ENNReal.toReal_mono (by finiteness) ((measure_mono (preimage_mono s)).trans l)).trans ?_⟩
  simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ← measureReal_def]
  grw [h]; exact le_of_eq (by field_simp)

theorem exists_legCube {B} (b : volume B ≠ ⊤) (p : 0 < w) (l : 2 * w ≤ x) (o : 0 ≤ c) (h : volume.real B ≤ c * third (x / 2)) :
    ∃ v ∈ legBox w x, volume.real (legCube v w ∩ B) ≤ c * third w := by
  have e {a b} (l : a ≤ b) : c / 3 ^ (datum.d + 1) * volume.real (legBox a b) = c * third (b - a) := by rw [real_legBox l, third, div_pow]; ring
  refine (exists_shift_le (c := c / 3 ^ (datum.d + 1)) (volume.restrict (legBox (-w) 0)) b ?_ ?_).imp fun v => And.imp_right fun h => ?_
  · rw [real_legBox (by linarith)]; exact pow_pos (by linarith) _
  · rw [e (by linarith)]; grw [h]; unfold third; gcongr <;> linarith
  rw [measureReal_restrict_apply_univ, e (by linarith), measureReal_restrict_apply' (by simp), zero_sub, neg_neg] at h
  rw [measureReal_def, ← measure_preimage_add volume v]
  exact h.trans_eq' (congrArg volume.real (by ext; simp [legCube, and_comm]))

structure Tight (r : ℝ) (μ : Measure MainLog) : Prop where
  prob : IsProbabilityMeasure μ
  ae : ∀ᵐ u ∂μ, ‖u‖ ≤ r

variable {r ℓ : ℝ} {μ : Measure MainLog} {f : MainLog → ℝ} {p : MainLog → Prop}

namespace Tight
variable (t : Tight r μ)
include t

theorem integrable (c : Continuous f) : Integrable f μ := by
  have := t.prob
  rw [← Measure.restrict_eq_self_of_ae_mem (t.ae.mono fun _ => mem_closedBall_zero_iff.2)]
  exact c.continuousOn.integrableOn_compact (isCompact_closedBall ..)

theorem exists_centre (h : volume.real {u ∈ legCube v w | ¬p u} ≤ c * third w) (o : 0 < w) (l : r ≤ w / 3) :
    ∃ ξ ∈ legCube v w, ∀ {q : MainLog → Prop}, (∀ u, ‖u‖ ≤ r → p (ξ + u) → q u) → μ.real {u | ¬q u} ≤ c := by
  have := t.prob
  have e : volume.real ((· + -v) ⁻¹' legBox (-(2 * w / 3)) (-(w / 3))) = third w := by
    rw [measureReal_def, measure_preimage_add_right, ← measureReal_def, real_legBox (by linarith), third]; ring
  obtain ⟨ξ, m, h⟩ := exists_shift_le μ (measure_ne_top_of_subset (sep_subset ..) (by simp)) (e ▸ third_pos o) (e ▸ h)
  have k {u} (n : ‖u‖ ≤ w / 3) : ξ + u ∈ legCube v w := by
    simp only [mem_preimage, mem_legBox, mem_legCube, MainLog.norm_le_iff] at m n ⊢
    exact ⟨by have := m.1; dsimp at this ⊢; grind, fun i => by have := m.2 i; have := n.2 i; dsimp at *; grind⟩
  refine ⟨ξ, by simpa using @k 0 (by simp; positivity), fun i => le_trans (ENNReal.toReal_mono (by finiteness) (measure_mono_ae ?_)) (h.trans (by simp))⟩
  exact t.ae.mono fun u n b => ⟨k (n.trans l), mt (i u n) b⟩

theorem integral_le {m M : ℝ} (h : μ.real {u | ¬p u} ≤ c) (k : Continuous f) (o : 0 ≤ M) (good : ∀ u, p u → f u ≤ m) (all : ∀ u, f u ≤ m + M) :
    ∫ u, f u ∂μ ≤ m + c * M := by
  have := t.prob
  have s : MeasurableSet {u | m < f u} := (isOpen_lt continuous_const k).measurableSet
  have i (x : ℝ) : Integrable (fun _ => x) μ := integrable_const _
  refine (integral_mono (t.integrable k) ((i m).add ((i M).indicator s)) fun u => ?_).trans ?_
  · by_cases l : m < f u <;> simp [l, all, not_lt.1]
  have : μ.real {u | m < f u} ≤ c := h.trans' (measureReal_mono fun u l g => (good u g).not_gt l)
  rw [integral_add' (i m) ((i M).indicator s), integral_indicator_const _ s]
  simp; nlinarith

end Tight

private theorem lift_le (σ : Posn) : ‖LogLeg.main σ.lift‖ ≤ ‖σ‖ := MainLog.norm_le_iff.2 ⟨norm_fst_le σ, fun i => by
  have m := (AddCircle.equivIco 1 (-2⁻¹ : ℝ) (σ.2.1 i)).2
  refine ((norm_le_pi_norm σ.2.1 i).trans ((norm_fst_le _).trans (norm_snd_le σ))).trans_eq' ?_
  conv_lhs => rw [← position_lift σ]
  exact (AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).2 (by simp only [Posn.lift]; grind)⟩

private theorem principalPosition_lift {σ : Posn} (h : ‖σ.2‖ < 4⁻¹) : principalPosition (LogLeg.main σ.lift) = σ := by
  have z : σ.2.2 = 0 := by_contra fun n => by simpa [RayClass.norm_eq, n] using (norm_snd_le _).trans_lt h
  exact Prod.ext rfl (Prod.ext congr($(position_lift σ).2.1) ((map_zero _).trans z.symm))

theorem exists_tight (o : 0 < ℓ) (l : sideOf ℓ ≤ r) (k : r ≤ 2⁻¹) : ∃ μ, Tight r μ ∧ ∀ {f : MainLog → ℝ} {g : Posn → ℝ}, Continuous f → (∀ u, g (principalPosition u) = f u) →
    (∫ σ in boxAt 0 ℓ, g σ) / ℓ = ∫ u, f u ∂μ := by
  have : NeZero (volume (boxAt 0 ℓ)) := ⟨by simpa⟩
  have m := LogLeg.continuous_main.measurable.comp Posn.measurable_lift
  refine ⟨((volume.restrict (boxAt 0 ℓ) univ)⁻¹ • volume.restrict (boxAt 0 ℓ)).map (LogLeg.main ∘ Posn.lift), ⟨inferInstance, ?_⟩, fun c e => ?_⟩
  · refine (ae_map_iff m.aemeasurable (measurableSet_le (by fun_prop) (by fun_prop))).2 (Measure.ae_smul_measure ?_ _)
    exact ae_restrict_of_forall_mem (by simp) fun σ i => (lift_le σ).trans (by simpa using (norm_lt_of_mem_boxAt i).le.trans l)
  rw [integral_map m.aemeasurable c.aestronglyMeasurable, ← average_eq', setAverage_eq]
  rw [real_boxAt o.le, smul_eq_mul, inv_mul_eq_div]
  exact congrArg (· / ℓ) (setIntegral_congr_fun (by simp) fun σ i => by
    have := (mem_boxAt.1 i).2.2
    rw [← e, Function.comp_apply, principalPosition_lift (by simp only [Prod.snd_zero, dist_zero_right] at this; linarith)])

end RankTwoForms.Lift
