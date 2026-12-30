import Gln.GaussianModel.Foundations.SlidingFunctions.Box.Means
import Gln.GaussianModel.Foundations.SlidingFunctions.Values.Defs

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Box
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real Metric
open Integers (PrimePlace placesOver window)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) {m y : Z → L.SubspaceFlag}
  {B a b h t ξ ξ₀ ε : ℝ} {x : L.SubspaceFlag}

def energy (m : Z → L.SubspaceFlag) : ℝ := limUnder atTop fun ξ => ∫ z in unitBand Z ξ, ‖T.avg m 0 z‖ ^ 2

abbrev reply (m : Z → L.SubspaceFlag) (h t : ℝ) (x : L.SubspaceFlag) (z : Z) (ω : PrimePlace L) : ℝ :=
  response ω.2 (D.thick h (Z.pos z - t) ω) x (T.avg m t (z * T.θ ω))

def Contains (m y : Z → L.SubspaceFlag) (h t ξ ε : ℝ) : Prop :=
  ∀ᶠ P in atTop, ∫ z in unitBand Z ξ, ∫ ω, max (1 - reply T m h t (y z⁻¹) z ω) 0 ∂window D 1 P ≤ ε

theorem abs_response_sub_rescale_le (v : L.Place) (p : 0 < a) (q : 0 < b) (x Y Y' : L.SubspaceFlag) :
    |response v a x Y - response v (b * a) x Y'| ≤ ‖x‖ * (d2 Y Y' + 2 * |b - 1| * ‖Y‖) := by
  have h := (abs_rampPairing_sub_left v a (b • x) ((1 : ℝ) • x) Y).trans (mul_le_mul_of_nonneg_right (rampDist_le_l2Dist ..) (Flag.norm_nonneg _))
  rw [d2_smul_smul _ q.le zero_le_one, rampPairing_smul_left _ _ _ p q.le, Flag.one_smul] at h
  have k := mul_le_mul_of_nonneg_left (abs_rampPairing_le v (b * a) x Y) (abs_nonneg (b - 1))
  have l := abs_rampPairing_sub_right v (b * a) x Y Y'
  rw [← abs_mul] at k; rw [abs_le] at h k l ⊢; constructor <;> linarith

variable [Averaging L] [Values T] {T}

theorem tendsto_energy' (k : IsMarking B ξ₀ m) (t) : Tendsto (fun ξ => ∫ z in unitBand Z ξ, ‖T.avg m t z‖ ^ 2) atTop (𝓝 (energy T m)) := by
  have := k.marked
  obtain ⟨a, l⟩ := Values.limit (T := T) k
  have this (t) : Tendsto (fun ξ => ∫ z in unitBand Z ξ, ‖T.avg m t z‖ ^ 2) atTop (𝓝 a) := nhds_basis_closedBall.tendsto_right_iff.2 fun ε e =>
    (l ε e).mono fun ξ l => by simpa using! (abs_mean_sub (by fun_prop) a).trans (l t)
  rw [energy, (this 0).limUnder_eq]; exact this t

variable (T) in
theorem far_energy : ∀ᶠ j : ℕ in atTop, ∀ H m, T.Fine j H m → ∀ t, ∀ ξ ≥ log j ^ 2, ∫ z in unitBand Z ξ, |‖T.avg m t z‖ ^ 2 - energy T m| ≤ (j : ℝ)⁻¹ := by
  obtain ⟨ε, e, h⟩ := Values.norm (T := T)
  filter_upwards [h, e.add e 1] with j h e H m f t ξ l
  have := f.1.marked
  obtain ⟨a, h⟩ := h H m f
  have k : |energy T m - a| ≤ ε j := le_of_tendsto ((tendsto_energy' f.1 0).sub_const a).abs <| (eventually_ge_atTop _).mono fun ξ l => by
    simpa using (abs_mean_sub (by fun_prop) a).trans (h 0 ξ l)
  refine (mean_mono (.of_forall fun z => abs_sub_le _ a _)).trans ?_
  linear; grind [h t ξ l]

theorem exists_value_zero (k : IsMarking B ξ₀ m) (c : ∀ᵐ ζ, ContinuousAt (fun ζ => Sq.mk (m ζ)) ζ) (n : x.In (Neutral ·)) (p : 0 < h) (z) :
    ∃ V, Tendsto (fun P => ∫ ω, |reply T m h 0 x z ω - V| ∂window D 1 P) atTop (𝓝 0) := by
  have M := k.marked
  obtain ⟨r, l⟩ := Values.responses (T := T) k c n p
  obtain ⟨K, hK⟩ := (T.bddFlags_avg M (measurable_const (a := 0)) measurable_id').2
  refine ⟨r z⁻¹, nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => ?_⟩
  obtain ⟨η, η0, hη⟩ := exists_pos_mul_lt (show 0 < ε / 8 by positivity) (‖x‖ * (1 + 2 * K) + 1)
  obtain ⟨δ₀, d0, u⟩ := T.continuous_avg M c η η0
  obtain ⟨δ, d, near⟩ := eventually_nhds_iff_ball.1 <| show ∀ᶠ w in 𝓝 z, dist z w < δ₀ ∧ |r w⁻¹ - r z⁻¹| < η ∧ |exp (Z.pos w - Z.pos z) - 1| < η by
    refine .and ?_ (.and ?_ ?_) <;> exact ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa)
  have v : 0 < volume.real (ball z δ) := ENNReal.toReal_pos (measure_ball_pos _ _ d).ne' measure_ball_lt_top.ne
  let C := |Z.pos z| + δ + 1
  let r' := (Z.pos ⁻¹' Icc (-C) C).indicator r
  have hr : BddReal r' := ⟨r.2.measurable.indicator (Z.measurable_pos measurableSet_Icc),
    ((Z.isCompact_preimage_pos isCompact_Icc).exists_bound_of_continuousOn r.2.continuousOn).elim fun A h =>
      ⟨|A|, fun ζ => by by_cases m : ζ ∈ Z.pos ⁻¹' Icc (-C) C; exacts [by simpa [r', m] using (h ζ m).trans (le_abs_self A), by simp [r', m]]⟩⟩
  let φ (w ω) := |response ω.2 (D.thick h (Z.pos w - log ω.1) ω) x (T.avg m 0 w) - r' (T.θ ω * w⁻¹)|
  have hφ : BddReal fun a : Z × _ => φ a.1 a.2 := by clear_value r'; fun_prop
  obtain ⟨A, hA⟩ := eventually_atTop.1 (eventually_comap.1 (u.and ((l C).eventually_le_const (show 0 < volume.real (ball z δ) * (ε / 2) / (2 * δ + 1) by positivity))))
  filter_upwards [eventually_ge_atTop (A + δ - Z.pos z)] with P hP
  let S := Z.pos ⁻¹' Icc (P + Z.pos z - δ) (P + Z.pos z + δ + 1)
  have vS : volume S = .ofReal (2 * δ + 1) := by rw [Z.volume_preimage_pos measurableSet_Icc, volume_Icc]; ring_nf
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 (by simp [vS])
  have : IsFiniteMeasure (volume.restrict (ball z δ)) := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have mem {w} {ω : PrimePlace L} (a : w ∈ S) (b : log ω.1 ∈ Ico P (P + 1)) : |log ω.1 - Z.pos w| ≤ C := by
    simp only [S, C, mem_preimage] at a ⊢; clear * - a b; grind
  have eq {w} {ω : PrimePlace L} (a : |log ω.1 - Z.pos w| ≤ C) : r' (T.θ ω * w⁻¹) = r (T.θ ω * w⁻¹) :=
    indicator_of_mem (by rw [mem_preimage, T.pos_θ_mul_inv]; exact abs_le.1 a) _
  have upper : ∫ w in S, ∫ ω, φ w ω ∂window D 1 P ≤ ∫ w in S, volume.real (ball z δ) * (ε / 2) / (2 * δ + 1) := by
    refine mean_mono (ae_restrict_of_forall_mem (Z.measurable_pos measurableSet_Icc) fun w a => le_trans ?_ (hA _ (by linarith [a.1]) w rfl).2) hφ.integral
    rw [window_eq_restrict]
    exact (setIntegral_mono_set (t := {ω : PrimePlace L | |log ω.1 - Z.pos w| ≤ C}) (hφ.comp measurable_prodMk_left).integrable
      (.of_forall fun _ => abs_nonneg _) (.of_forall fun _ => mem a)).trans_eq
      (setIntegral_congr_fun (measurableSet_prime fun p => |log p - Z.pos w| ≤ C) fun ω a => by simp only [φ, eq a])
  have lower : ∫ ω, volume.real (ball z δ) * (|reply T m h 0 x z ω - r z⁻¹| - ε / 8) ∂window D 1 P ≤ ∫ ω, (∫ w in S, φ w ω) ∂window D 1 P := by
    refine mean_mono ?_ (by fun_prop) (hφ.comp measurable_swap).integral
    filter_upwards [ae_window D 1 P, window_ae (Q := fun ω => 0 < D.ord ω.1 ω.2) (ae_ord_pos D)] with ω a o
    have sub (w) (b : w ∈ ball z δ) : w * T.θ ω ∈ S := by
      have := abs_le.1 ((Z.abs_pos_sub_le w z).trans (mem_ball.1 b).le)
      rw [mem_preimage, Z.pos_mul, T.pos_θ]; constructor <;> linarith [a.1, a.2]
    have i := measurePreserving_mul_right volume (T.θ ω)
    rw [← i.setIntegral_preimage_emb (measurableEmbedding_mulRight _), ← smul_eq_mul, ← setIntegral_const]
    refine le_trans ?_ (setIntegral_mono_set ((i.integrableOn_comp_preimage (measurableEmbedding_mulRight _)).2
      (hφ.comp measurable_prodMk_right).integrable) (.of_forall fun _ => abs_nonneg _) (.of_forall sub))
    refine mean_mono (μ := volume.restrict (ball z δ)) (ae_restrict_of_forall_mem measurableSet_ball fun w b => ?_) (.const _)
      (hφ.comp (g := fun w => (w * T.θ ω, ω)) (by fun_prop))
    obtain ⟨n1, n2, n3⟩ := near w b
    have := abs_response_sub_rescale_le ω.2 (thick_pos o p (Z.pos z)) (exp_pos (Z.pos w - Z.pos z)) x (T.avg m 0 (z * T.θ ω)) (T.avg m 0 (w * T.θ ω))
    have x0 := Flag.norm_nonneg x; have Y0 := Flag.norm_nonneg (T.avg m 0 (z * T.θ ω))
    grw [n3.le, hK, (hA _ (by rw [Z.pos_mul, T.pos_θ]; linarith [a.1]) (z * T.θ ω) rfl).1 0 (w * T.θ ω) (by simpa using n1.le),
      show exp (Z.pos w - Z.pos z) * D.thick h (Z.pos z) ω = D.thick h (Z.pos w) ω by simp only [PrimeDivisors.thick, exp_sub]; field_simp] at this
    simp only [Function.comp, φ, eq (mem (sub w b) a), reply]
    simp only [Z.pos_mul, T.pos_θ, add_sub_cancel_right, sub_zero, mul_inv_rev, mul_inv_cancel_left]
    rw [sub_le_iff_le_add]; grw [abs_sub_le _ (response ω.2 (D.thick h (Z.pos w) ω) x (T.avg m 0 (w * T.θ ω))), this, abs_sub_le _ (r w⁻¹)]
    linarith
  rw [mean_swap hφ, setIntegral_const, measureReal_def _ S, vS, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_div_cancel₀ _ (by positivity)] at upper
  have := le_of_mul_le_mul_left (integral_const_mul _ (_ : _ → ℝ) ▸ lower.trans upper) v
  rw [mean_sub (by fun_prop) (.const _), integral_const, smul_eq_mul] at this
  rw [mem_closedBall_zero_iff, norm_of_nonneg (by positivity)]; nlinarith [mass_le D P]

theorem exists_value (k : IsMarking B ξ₀ m) (c : ∀ᵐ ζ, ContinuousAt (fun ζ => Sq.mk (m ζ)) ζ) (n : x.In (Neutral ·)) (p : 0 < h) (t z) :
    ∃ V, Tendsto (fun P => ∫ ω, |reply T m h t x z ω - V| ∂window D 1 P) atTop (𝓝 0) := by
  have : IsMarking B (ξ₀ + |t|) fun ζ => m (ζ * Z.real (-t)) := ⟨k.1.comp_measurable (measurable_mul_const _), fun _ => k.2 _, fun _ => k.3 _, fun _ => k.4 _,
    fun h => by have := k.5 h; rw [Z.pos_mul, Z.pos_real] at this; clear * - this; grind⟩
  simpa [reply, T.avg_translate, mul_assoc, Z.pos_mul, neg_add_eq_sub] using exists_value_zero (T := T) this
    (((measurePreserving_mul_right volume (Z.real (-t))).quasiMeasurePreserving.ae c).mono fun ζ h => h.comp (f := (· * _)) (by fun_prop)) n p (Z.real (-t) * z)

end GaussianFoundations.SlidingFunctions.Box
