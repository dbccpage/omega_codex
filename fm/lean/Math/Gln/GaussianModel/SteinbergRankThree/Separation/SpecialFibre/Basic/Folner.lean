import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Basic.Mean

noncomputable section
namespace SteinbergRankThree.Separation
open Filter Topology MeasureTheory Metric

variable [Datum] {R r r' B ε : ℝ} {f : Addr → ℝ}

def ballVolume (R : ℝ) : ℝ := R ^ Module.finrank ℝ RealAddress * volume.real (closedBall (0 : RealAddress) 1)

theorem ballVolume_pos (p : 0 < R) : 0 < ballVolume R :=
  mul_pos (pow_pos p _) (ENNReal.toReal_pos (measure_closedBall_pos _ _ one_pos).ne' measure_closedBall_lt_top.ne)

theorem volume_closedBall_re (p : 0 ≤ R) (v : RealAddress) : volume.real (closedBall v R) = ballVolume R := Measure.addHaar_real_closedBall' _ _ p

theorem integrableOn_re (a : Continuous f) (v R) : IntegrableOn (fun x => f (re x)) (closedBall v R) :=
  (a.comp continuous_re).continuousOn.integrableOn_compact (isCompact_closedBall ..)

theorem mean_eq_div_zero (p : 0 < R) (f) : mean R f = (∫ x in closedBall 0 R, f (re x)) / ballVolume R := by
  rw [mean, setAverage_eq, Measure.setIntegral_comp_smul_of_pos volume (fun x => f (re x)) _ p, smul_unitClosedBall_of_nonneg p.le, ballVolume]
  simp only [smul_eq_mul]; ring

theorem mean_eq_div (p : 0 < R) (f : Addr → ℝ) (v) : mean R (fun t => f (re v + t)) = (∫ x in closedBall v R, f (re x)) / ballVolume R := by
  rw [mean_eq_div_zero p, ← (measurePreserving_add_left volume v).setIntegral_preimage_emb (measurableEmbedding_addLeft v) _ (closedBall v R)]
  simp

theorem mean_shift_le (p : 0 < R) (b : ∀ u, |f u| ≤ B) (v : RealAddress) (a : Continuous f := by fun_prop) :
    |mean R (fun t => f (t + re v)) - mean R f| ≤ 2 * Module.finrank ℝ RealAddress * B * ‖v‖ / R := by
  have z : 0 ≤ B := (abs_nonneg _).trans (b 0)
  obtain l | l := le_total R ‖v‖
  · have d : (1 : ℝ) ≤ Module.finrank ℝ RealAddress := mod_cast Module.finrank_pos
    grw [abs_sub, abs_mean_le (f := f) fun _ _ => b _, abs_mean_le (f := fun t => f (t + re v)) fun _ _ => b _, ← l, ← d]
    field_simp; linarith
  have k {w : RealAddress} (h : ‖w‖ ≤ ‖v‖) : |(∫ x in closedBall w R, f (re x)) - ∫ x in closedBall 0 (R - ‖v‖), f (re x)| ≤
      B * (Module.finrank ℝ RealAddress * (‖v‖ / R) * ballVolume R) := by
    have s : closedBall 0 (R - ‖v‖) ⊆ closedBall w R := closedBall_subset_closedBall' (by rw [dist_zero_left]; linarith)
    rw [← setIntegral_sdiff measurableSet_closedBall (integrableOn_re a ..) s]
    refine (norm_setIntegral_le_of_norm_le_const (f := fun x => f (re x)) (measure_lt_top_of_subset Set.sdiff_subset measure_closedBall_lt_top.ne) fun _ _ => b _).trans ?_
    rw [measureReal_sdiff s measurableSet_closedBall measure_closedBall_lt_top.ne, volume_closedBall_re p.le, volume_closedBall_re (sub_nonneg.2 l)]
    have e : ballVolume (R - ‖v‖) = (1 + -(‖v‖ / R)) ^ Module.finrank ℝ RealAddress * ballVolume R := by
      rw [ballVolume, ballVolume, ← mul_assoc, ← mul_pow]; congr 2; field_simp; ring
    have q := ballVolume_pos p
    grw [e, ← one_add_mul_le_pow (by linarith [div_le_one_of_le₀ l p.le])]
    exact le_of_eq (by ring)
  have q := ballVolume_pos p
  simp only [add_comm _ (re v)]
  rw [mean_eq_div p f, mean_eq_div_zero p, ← sub_div, abs_div, abs_of_pos q]
  grw [abs_sub_le _ (∫ x in closedBall 0 (R - ‖v‖), f (re x)), k le_rfl, abs_sub_comm, k (by simp)]
  field_simp; linarith

theorem eventually_mean_shift (B r : ℝ) (e : 0 < ε) : ∀ᶠ R in atTop, ∀ f : Addr → ℝ, Continuous f → (∀ u, |f u| ≤ B) →
    ∀ v, ‖v‖ ≤ r → |mean R (fun t => f (t + re v)) - mean R f| ≤ ε := by
  filter_upwards [eventually_gt_atTop 0, (tendsto_id.const_div_atTop (2 * Module.finrank ℝ RealAddress * B * r)).eventually_le_const e] with R p l f a b v h
  have z : 0 ≤ B := (abs_nonneg _).trans (b 0)
  grw [mean_shift_le p b v, h]; exact l

theorem eventually_mean_mean_map (B r' : ℝ) (e : 0 < ε) : ∀ᶠ R in atTop, ∀ f : Addr → ℝ, Continuous f → (∀ u, |f u| ≤ B) →
    ∀ (φ : Addr →+ Addr) (ψ : Addr → Addr) r, Continuous φ → Continuous ψ → (∀ v, ‖v‖ ≤ |r| → ∃ v', ‖v'‖ ≤ r' ∧ φ (re v') = ψ (re v)) →
      |mean R (fun t => mean r fun s => f (φ t + ψ s)) - mean R fun t => f (φ t)| ≤ ε := by
  filter_upwards [eventually_mean_shift B r' e] with R k f a b φ ψ r c d h
  rw [mean_comm R r fun t s => f (φ t + ψ s)]
  refine abs_mean_sub_const_le fun v l => ?_
  obtain ⟨w, m, e⟩ := h v l
  simpa [e] using k (fun t => f (φ t)) (by fun_prop) (fun _ => b _) w m

theorem eventually_mean_mean (B r : ℝ) (e : 0 < ε) : ∀ᶠ R in atTop, ∀ f : Addr → ℝ, Continuous f → (∀ u, |f u| ≤ B) →
    |mean R (fun t => mean r fun s => f (t + s)) - mean R f| ≤ ε :=
  (eventually_mean_mean_map B |r| e).mono fun _ k f a b => k f a b (.id _) id r continuous_id continuous_id fun v h => ⟨v, h, rfl⟩

theorem eventually_mean_mean_units (g h : Addrˣ) (B r : ℝ) (e : 0 < ε) : ∀ᶠ R in atTop, ∀ f : Addr → ℝ, Continuous f → (∀ u, |f u| ≤ B) →
    |mean R (fun t => mean r fun s => f (g * t * h + s)) - mean R fun t => f (g * t * h)| ≤ ε :=
  let A := reLeft g⁻¹.1 ∘L reRight h⁻¹.1
  (eventually_mean_mean_map B (‖A‖ * |r|) e).mono fun _ k f a b => k f a b ((AddMonoidHom.mulRight h.1).comp (.mulLeft g.1)) id r
    ((continuous_const_mul _).mul continuous_const) continuous_id fun v l => ⟨A v, A.le_opNorm_of_le l, by simp [A]⟩

theorem eventually_mean_mean_near (B r : ℝ) (e : 0 < ε) : ∀ᶠ R in atTop, ∀ f : Addr → ℝ, Continuous f → (∀ u, |f u| ≤ B) →
    ∀ μ, size (μ - 1) ≤ 1 / 6 → |mean R (fun t => mean r fun s => f (t * μ + s)) - mean R fun t => f (t * μ)| ≤ ε :=
  (eventually_mean_mean_map B (2 * |r|) e).mono fun _ k f a b μ h => k f a b (.mulRight μ) id r (continuous_mul_const μ) continuous_id
    fun v l => (exists_re_mul_eq h v).imp fun _ m => ⟨by linarith [m.1], m.2⟩

theorem eventually_mean_le (B r : ℝ) (e : 0 < ε) : ∀ᶠ R in atTop, ∀ f : Addr → ℝ, Continuous f → (∀ u, |f u| ≤ B) →
    ∀ c, (∀ v, mean r (fun t => f (re v + t)) ≤ c) → mean R f ≤ c + ε :=
  (eventually_mean_mean B r e).mono fun R k f a b c h => by
    linarith [(abs_le.1 (k f a b)).1, mean_le (R := R) (f := fun t => mean r fun s => f (t + s)) fun v _ => h v]

theorem eventually_le_mean (B r : ℝ) (e : 0 < ε) : ∀ᶠ R in atTop, ∀ f : Addr → ℝ, Continuous f → (∀ u, |f u| ≤ B) →
    ∀ c, (∀ v, c ≤ mean r fun t => f (re v + t)) → c - ε ≤ mean R f :=
  (eventually_mean_mean B r e).mono fun R k f a b c h => by
    linarith [(abs_le.1 (k f a b)).2, le_mean (R := R) (f := fun t => mean r fun s => f (t + s)) fun v _ => h v]

theorem eventually_mean_units (g h : Addrˣ) (B r : ℝ) (e : 0 < ε) : ∀ᶠ R in atTop, ∀ f : Addr → ℝ, Continuous f → (∀ u, |f u| ≤ B) →
    ∀ c δ, (∀ v, |mean r (fun t => f (re v + t)) - c| ≤ δ) → |mean R (fun t => f (g * t * h)) - c| ≤ δ + ε :=
  (eventually_mean_mean_units g h B r e).mono fun R k f a b c δ l => by
    grw [abs_sub_le _ (mean R fun t => mean r fun s => f (g * t * h + s)), abs_sub_comm, k f a b, add_comm, add_le_add_iff_right]
    exact abs_mean_sub_const_le fun v _ => by simpa using l (reRight h (reLeft g v))

theorem eventually_mean_near (B r : ℝ) (e : 0 < ε) : ∀ᶠ R in atTop, ∀ f : Addr → ℝ, Continuous f → (∀ u, |f u| ≤ B) →
    ∀ c δ, (∀ v, |mean r (fun t => f (re v + t)) - c| ≤ δ) → ∀ μ, size (μ - 1) ≤ 1 / 6 → |mean R (fun t => f (t * μ)) - c| ≤ δ + ε :=
  (eventually_mean_mean_near B r e).mono fun R k f a b c δ l μ h => by
    grw [abs_sub_le _ (mean R fun t => mean r fun s => f (t * μ + s)), abs_sub_comm, k f a b μ h, add_comm, add_le_add_iff_right]
    exact abs_mean_sub_const_le fun v _ => by simpa using l (reRight μ v)

theorem mean_le_mul_mean (p : 0 < r) {v : RealAddress} (l : ‖v‖ + r ≤ R) (h : ∀ t, 0 ≤ f t) (a : Continuous f := by fun_prop) :
    mean r (fun t => f (re v + t)) ≤ (R / r) ^ Module.finrank ℝ RealAddress * mean R f := by
  have q : 0 < R := by linarith [norm_nonneg v]
  have e : ballVolume R = (R / r) ^ Module.finrank ℝ RealAddress * ballVolume r := by rw [ballVolume, ballVolume, ← mul_assoc, ← mul_pow, div_mul_cancel₀ _ p.ne']
  rw [mean_eq_div p f, mean_eq_div_zero q, e, ← mul_div_assoc, mul_div_mul_left _ _ (by positivity)]
  exact div_le_div_of_nonneg_right (setIntegral_mono_set (integrableOn_re a ..) (.of_forall fun _ => h _)
    (closedBall_subset_closedBall' (by simpa [add_comm] using l)).eventuallyLE) (ballVolume_pos p).le

end SteinbergRankThree.Separation
