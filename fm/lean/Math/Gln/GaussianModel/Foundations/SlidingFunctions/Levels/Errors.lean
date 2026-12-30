import Gln.GaussianModel.Foundations.SlidingFunctions.Levels.Defs
import Gln.GaussianModel.Foundations.Motives.Boxes.MeanErrors
import Gln.GaussianModel.Foundations.Motives.Boxes.LevelErrors

noncomputable section
namespace GaussianFoundations.SlidingFunctions.BlindLevelPairingComparison
open GaussianFoundations.Motives Filter Topology MeasureTheory Set Real

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ε ε' a b : ℝ} {Q Q' Q'' : Ω → ℝ → Prop} {f : Ω → ℝ}

def InMean (μ : Measure Ω) (ε : ℝ) (Q : Ω → ℝ → Prop) : Prop := ∃ η : Ω → ℝ, Integrable η μ ∧ ∫ v, η v ∂μ ≤ ε ∧ ∀ᵐ v ∂μ, Q v (η v)

namespace InMean

theorem zero (p : 0 ≤ ε) (h : ∀ v, Q v 0) : InMean μ ε Q := ⟨0, integrable_zero .., by simpa, .of_forall h⟩

theorem mono (h : InMean μ ε Q) (l : ε ≤ ε') (k : ∀ᵐ v ∂μ, ∀ η, Q v η → Q' v η) : InMean μ ε' Q' :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, by filter_upwards [h.2.2, k] with v e k using k _ e⟩

theorem affine [IsFiniteMeasure μ] (h : InMean μ ε Q) (a b : ℝ) (p : 0 ≤ a) (l : a * ε + μ.real univ * b ≤ ε')
    (k : ∀ᵐ v ∂μ, ∀ η, Q v η → Q' v (a * η + b)) : InMean μ ε' Q' := by
  obtain ⟨η, i, m, e⟩ := h
  refine ⟨fun v => a * η v + b, (i.const_mul a).add (integrable_const b), ?_, by filter_upwards [e, k] with v e k using k _ e⟩
  grw [integral_add (i.const_mul a) (integrable_const b), integral_const_mul, m]; simpa

theorem add (h : InMean μ a Q) (h' : InMean μ b Q') (l : a + b ≤ ε) (k : ∀ v x y, Q v x → Q' v y → Q'' v (x + y)) : InMean μ ε Q'' := by
  obtain ⟨η, i, m, e⟩ := h; obtain ⟨η', i', m', e'⟩ := h'
  exact ⟨fun v => η v + η' v, i.add i', by rw [integral_add i i']; linarith, by filter_upwards [e, e'] with v using k _ _ _⟩

theorem sum (d : ℕ) {Q : ℕ → Ω → ℝ → Prop} (h : ∀ k, InMean μ ε (Q k)) :
    InMean μ (d * ε) fun v η => ∃ e : ℕ → ℝ, η = ∑ k ∈ .range d, e k ∧ ∀ k, Q k v (e k) := by
  choose η i m e using h
  refine ⟨fun v => ∑ k ∈ .range d, η k v, integrable_finsetSum _ fun k _ => i k, ?_, (ae_all_iff.2 e).mono fun v h => ⟨_, rfl, h⟩⟩
  grw [integral_finsetSum _ fun k _ => i k, Finset.sum_le_sum fun k _ => m k]; simp

theorem integral_le (h : InMean μ ε Q) (p : ∀ v, 0 ≤ f v) (k : ∀ v η, Q v η → f v ≤ η) : ∫ v, f v ∂μ ≤ ε :=
  let ⟨_, i, m, e⟩ := h; (integral_mono_of_nonneg (.of_forall p) i (e.mono fun _ => k _ _)).trans m

end InMean
end

variable {Z : Flow}

structure Slow (K : Subgroup Z) (A : ℝ) (f : Z → ℝ) : Prop where
  colour (z) : ∀ u ∈ K, Z.pos u = 0 → f (u * z) = f z
  position (z) : ∀ δ ∈ Icc (0 : ℝ) 1, |f (Z.real δ * z) - f z| ≤ A * δ

namespace Slow
variable {K : Subgroup Z} {A : ℝ} {f : Z → ℝ} (h : Slow K A f)
include h

theorem nonneg : 0 ≤ A := by simpa using (abs_nonneg _).trans (h.position 1 1 (by simp))

theorem sub (a : ℝ) : Slow K A fun z => f z - a := ⟨by simpa using h.1, by simpa using h.2⟩

theorem abs_sub_le {z z' : Z} (m : Z.phase (z' * z⁻¹) ∈ K) (l : |Z.pos z' - Z.pos z| ≤ 1) : |f z' - f z| ≤ A * |Z.pos z' - Z.pos z| := by
  have e : z' = Z.real (Z.pos z' - Z.pos z) * (Z.phase (z' * z⁻¹) * z) := by
    rw [← mul_assoc, ← Z.pos_div, div_eq_mul_inv, Z.real_mul_phase, inv_mul_cancel_right]
  rw [← h.colour z _ m (Z.pos_phase _)]
  generalize Z.phase (z' * z⁻¹) * z = x, Z.pos z' - Z.pos z = δ at *
  subst e
  obtain p | p := le_total 0 δ
  · rw [abs_of_nonneg p] at l ⊢; exact h.position x δ ⟨p, l⟩
  · rw [abs_of_nonpos p] at l ⊢
    simpa [Z.real_neg, abs_sub_comm] using h.position (Z.real δ * x) (-δ) ⟨neg_nonneg.2 p, l⟩

theorem continuous (o : IsOpen (K : Set Z)) : Continuous f := continuous_iff_continuousAt.2 fun z => by
  have t : Tendsto (fun z' => |Z.pos z' - Z.pos z|) (𝓝 z) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' ?_ (mul_zero A ▸ t.const_mul A))
  filter_upwards [t.eventually_le_const one_pos, (o.preimage (f := fun z' => Z.phase (z' * z⁻¹)) (by fun_prop)).mem_nhds (x := z) (by simp)]
    with z' l m using h.abs_sub_le m l

end Slow

theorem exists_point {K : Subgroup Z} (o : IsOpen (K : Set Z)) : ∃ C : ℕ, ∀ A f, Slow K A f → ∀ z, ∀ δ ∈ Ioc (0 : ℝ) 1,
    |f z| ≤ A * δ + C / δ * ∫ x in unitBand Z (Z.pos z), |f x| := by
  obtain ⟨s, cover⟩ := Z.isCompact_ker.elim_finite_subcover (fun g : Z.ker => (g.1 * ·) ⁻¹' K) (fun _ => o.preimage (by fun_prop))
    fun z m => mem_iUnion.2 ⟨⟨z⁻¹, by simpa⟩, by simp⟩
  refine ⟨s.card, fun A f h z δ ⟨p, l⟩ => ?_⟩
  let E := {x | Z.pos x ∈ Ico (Z.pos z) (Z.pos z + δ) ∧ Z.phase (x * z⁻¹) ∈ K}
  have sub : E ⊆ unitBand Z (Z.pos z) := fun x m => ⟨m.1.1, by linarith [m.1.2]⟩
  have slab : unitBand Z (Z.pos z) ⊆ {x | Z.pos z ≤ Z.pos x ∧ Z.pos x ≤ Z.pos z + 1} := fun _ m => ⟨m.1, m.2.le⟩
  have fin : volume E ≠ ⊤ := ((measure_mono (sub.trans slab)).trans_lt (Z.isCompact_setOf_pos_mem_Icc ..).measure_lt_top).ne
  have i : IntegrableOn (|f ·|) (unitBand Z (Z.pos z)) := ((h.continuous o).abs.continuousOn.integrableOn_compact (Z.isCompact_setOf_pos_mem_Icc ..)).mono_set slab
  have big : δ ≤ s.card * volume.real E := by
    have : {x | Z.pos z ≤ Z.pos x ∧ Z.pos x < Z.pos z + δ} ⊆ ⋃ g ∈ s, (g.1 * ·) ⁻¹' E := fun x m => by
      obtain ⟨g, a, b⟩ := mem_iUnion₂.1 (cover (Z.pos_phase (x * z⁻¹)))
      have e : Z.pos g = 0 := g.2
      refine mem_biUnion a ⟨by simpa [Z.pos_mul, e], ?_⟩
      dsimp only; rwa [mul_assoc, map_mul, Z.phase_apply g, e, neg_zero, Z.real_zero, one_mul]
    replace := (measure_mono (μ := volume) this).trans (measure_biUnion_finset_le ..)
    simp only [measure_preimage_mul, Z.volume_setOf_pos_mem_Ico, add_sub_cancel_left, Finset.sum_const, nsmul_eq_mul] at this
    simpa [Measure.real] using (ENNReal.ofReal_le_iff_le_toReal (by finiteness)).1 this
  have low := (setIntegral_ge_of_const_le (c := |f z| - A * δ) (s := E)
    ((Z.measurable_pos measurableSet_Ico).inter (o.preimage (f := fun x => Z.phase (x * z⁻¹)) (by fun_prop)).measurableSet) fin (fun x m => by
      have d : |Z.pos x - Z.pos z| ≤ δ := abs_le.2 ⟨by linarith [m.1.1], by linarith [m.1.2]⟩
      have := (h.abs_sub_le m.2 (d.trans l)).trans (mul_le_mul_of_nonneg_left d h.nonneg)
      linarith [abs_sub_abs_le_abs_sub (f z) (f x), abs_sub_comm (f z) (f x)]) (i.mono_set sub)).trans
    (setIntegral_mono_set i (.of_forall fun _ => abs_nonneg _) sub.eventuallyLE)
  rw [← sub_le_iff_le_add']
  obtain q | q := le_total (|f z| - A * δ) 0
  · exact q.trans (by positivity)
  · grw [← low, div_mul_eq_mul_div, le_div_iff₀' p, smul_eq_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right big q

theorem exists_tiny_point {K : Subgroup Z} (o : IsOpen (K : Set Z)) {A ε : ℕ → ℝ} (hA : Moderate A) (hε : Tiny ε) :
    ∃ η, Tiny η ∧ ∀ᶠ j in atTop, ∀ f, Slow K (A j) f → ∀ z, ∫ x in unitBand Z (Z.pos z), |f x| ≤ ε j → |f z| ≤ η j := by
  obtain ⟨C, h⟩ := exists_point o
  obtain ⟨s, hs, sq⟩ := Boxes.exists_tiny_sq hε
  refine ⟨fun j => (A j + C) * s j, by tiny, ?_⟩
  filter_upwards [sq, hs.eventually_le one_pos] with j ⟨p, sq⟩ l f k z e
  grw [h _ f k z _ ⟨p, l⟩, e, sq]; apply le_of_eq; field_simp

structure Serves (J n : ℕ) : Prop where
  large : 16 ≤ log J
  lower : log J ^ 8 ≤ n
  upper : n ≤ log J ^ 9

theorem eventually_log_pow_le (C : ℝ) (k : ℕ) : ∀ᶠ J : ℕ in atTop, C * log J ^ k ≤ J := by
  filter_upwards [(((isLittleO_pow_log_id_atTop (n := k)).const_mul_left C).comp_tendsto tendsto_natCast_atTop_atTop).bound one_pos] with J h
  exact (le_abs_self _).trans (by simpa using h)

theorem tiny_exp_sq : Tiny fun J => exp (-log J ^ 2) := fun k => by
  filter_upwards [eventually_log_ge k, eventually_gt_atTop 0] with J l p
  rw [abs_exp, exp_neg, ← exp_log (x := J ^ k) (by positivity), log_pow, sq]; gcongr

theorem eventually_serves {P : ℕ → Prop} (h : ∀ᶠ J in atTop, P J) : ∀ᶠ n in atTop, ∃ J ≥ n, Serves J n ∧ P J := by
  obtain ⟨J₀, h⟩ := eventually_atTop.1 (h.and <| (eventually_log_ge 256).and <| (eventually_log_pow_le 1 9).and (eventually_ge_atTop 2))
  filter_upwards [eventually_cast_ge (log J₀ ^ 8)] with n l
  obtain ⟨J, a, b, c⟩ : ∃ J ≥ J₀, log J ^ 8 ≤ n ∧ n < log (J + 1 : ℕ) ^ 8 := by
    by_contra! k
    obtain ⟨J, a, b⟩ := ((eventually_ge_atTop J₀).and (eventually_log_ge (n + 1))).exists
    have : log J ^ 8 ≤ n := Nat.le_induction (P := fun J _ => log J ^ 8 ≤ n) l k J a
    linarith [le_self_pow₀ (a := log J) (n := 8) (le_trans (by simp) b) (by simp)]
  obtain ⟨p, q, r, two⟩ := h J a
  have d : log (J + 1 : ℕ) ≤ 2 * log J := by
    refine le_trans ?_ (log_pow J 2).le; gcongr; norm_cast; nlinarith
  have e : n ≤ log J ^ 9 := by grw [c, d, mul_pow, pow_succ' _ 8]; gcongr; linarith
  exact ⟨J, Nat.cast_le.1 (e.trans (by linarith)), ⟨by linarith, b, e⟩, p⟩

theorem at_level {ε : ℕ → ℝ} (hε : Tiny ε) {P : ℕ → Prop} (h : ∀ᶠ J in atTop, P J) :
    ∃ η, Tiny η ∧ ∀ᶠ n in atTop, 0 < η n ∧ ∃ J, Serves J n ∧ ε J ≤ η n ∧ P J :=
  exists_tiny (P := fun n η => ∃ J, Serves J n ∧ ε J ≤ η ∧ P J) fun k => by
    filter_upwards [eventually_serves (h.and (hε k)), eventually_gt_atTop 0] with n ⟨J, l, s, p, e⟩ _
    exact ⟨J, s, (le_of_abs_le e).trans (by gcongr), p⟩

theorem exists_tiny_above {ε : ℕ → ℝ} (hε : Tiny ε) : ∃ η, Tiny η ∧ ∀ᶠ j in atTop, 0 < η j ∧ ∀ n ≥ j, ε n ≤ η j :=
  exists_tiny (P := fun j η => ∀ n ≥ j, ε n ≤ η) fun k => by
    filter_upwards [eventually_forall_ge_atTop.2 (hε k), eventually_gt_atTop 0] with j h _ n l using (le_of_abs_le (h n l)).trans (by gcongr)

namespace Serves
variable {J n : ℕ} (h : Serves J n) {ξ : ℝ}
include h

theorem far (k : High n ξ) : log J ^ 2 ≤ ξ := le_trans (by
  grw [← h.lower, ← rpow_natCast _ 8, ← rpow_mul (by positivity)]; norm_num) k

theorem gap : log J ^ 3 + 1 ≤ √n := by
  have := h.large
  grw [← h.lower, show log J ^ 8 = (log J ^ 4) ^ 2 by ring, sqrt_sq (by positivity)]
  nlinarith [one_le_pow₀ (a := log J) (n := 3) (by linarith)]

theorem near : (n : ℝ) ^ (1 / 20 : ℝ) + 3 ≤ log J := by
  have := h.large
  grw [h.upper, ← rpow_natCast _ 9, ← rpow_mul (by positivity), rpow_le_rpow_of_exponent_le (z := 1 / 2) (by linarith) (by norm_num),
    ← sqrt_eq_rpow, ← le_sub_iff_add_le, sqrt_le_left (by linarith)]
  nlinarith

end Serves

theorem high_of_le {j n : ℕ} {ξ : ℝ} (h : High n ξ) (l : j ≤ n) : High j ξ := le_trans (by gcongr) h

end GaussianFoundations.SlidingFunctions.BlindLevelPairingComparison
