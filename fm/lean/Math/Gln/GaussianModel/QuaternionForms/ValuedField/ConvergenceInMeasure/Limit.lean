import Gln.GaussianModel.QuaternionForms.ValuedField.ConvergenceInMeasure.Metric

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal

variable {E E' K : Type} [VField E] [VField E'] [OpField K] {α ι β : Type*} [MulAction 𝔖 β] {z : β} {l : Filter α} {f g : α → E} {a b : E} {s ε : ℝ}

open Valued.Measure

namespace Valued.Measure

theorem ennreal_tendsto_zero_of_bounds {u : α → ℝ≥0∞} (h : ∀ ε > 0, ∃ w : α → ℝ≥0∞, Tendsto w l (𝓝 0) ∧ ∀ᶠ i in l, u i ≤ ε + w i) : Tendsto u l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε q => ?_
  obtain ⟨w, t, k⟩ := h _ (ENNReal.half_pos q.ne')
  filter_upwards [k, t.eventually_le_const (ENNReal.half_pos q.ne')] with i x y using by grw [x, y, ENNReal.add_halves]

theorem fatou (h : TendstoM f l a) {F : ℝ → ℝ≥0∞} (c : Continuous F) (μ : MeasureTheory.Measure ℝ) :
    ∫⁻ s, F (rks s a) ∂μ ≤ liminf (fun i => ∫⁻ s, F (rks s (f i)) ∂μ) l :=
  calc _ = ∫⁻ s, liminf (fun b => F (rks s (toMeas.symm b))) (𝓝 (toMeas a)) ∂μ :=
        lintegral_congr fun s => ((c.tendsto _).comp ((tendstoM_symm (toMeas a)).rks s)).liminf_eq.symm
    _ ≤ liminf (fun b => ∫⁻ s, F (rks s (toMeas.symm b)) ∂μ) (𝓝 (toMeas a)) := lintegral_liminf_le fun _ => c.measurable.comp (measurable_rks _)
    _ ≤ liminf (fun b => ∫⁻ s, F (rks s (toMeas.symm b)) ∂μ) (l.map fun i => toMeas (f i)) := liminf_le_liminf_of_le (tendstoM_iff.1 h)

theorem poleAt_sub_comm (s : ℝ) (a b : E) : poleAt s (a - b) = poleAt s (b - a) := by rw [← neg_sub, poleAt_neg]

end Valued.Measure

namespace TendstoM

theorem lenTo (h : TendstoM f l a) (s : ℝ) : Tendsto (fun i => lenTo s (f i)) l (𝓝 (lenTo s a)) := by
  rcases le_total s 0 with p | p
  · simpa only [lenTo_of_nonpos p] using tendsto_const_nhds
  · exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun _ => abs_lenTo_sub_le p ..) (by simpa using (h s).const_mul s))

theorem le_v [l.NeBot] (h : TendstoM f l a) {t : EReal} (k : ∀ᶠ i in l, t ≤ v (f i)) : t ≤ v a :=
  EReal.ge_of_forall_gt_iff_ge.1 fun s p => le_v_of_rks <|
    tendsto_nhds_unique (h.rks s) (tendsto_nhds_of_eventually_eq (k.mono fun _ q => rks_eq_zero (p.trans_le q)))

theorem within [l.NeBot] (h : TendstoM f l a) {s' : ℝ} (k : ∀ᶠ i in l, Within s s' (f i)) : Within s s' a :=
  within_iff_rks.2 ⟨h.le_v (k.mono fun _ w => w.le), tendsto_nhds_unique (h.rks s') (tendsto_nhds_of_eventually_eq (k.mono fun _ w => w.rks_eq_one le_rfl))⟩

theorem rank_le [l.NeBot] (h : TendstoM f l a) (k : ∀ᶠ i in l, ‖f i‖ ≤ ε) : ‖a‖ ≤ ε :=
  le_of_tendsto' (tendsto_rks_atTop a) fun s => le_of_tendsto (h.rks s) (k.mono fun _ => (rks_le_rank ..).trans)

theorem len_le (h : TendstoM f l a) : len a ≤ liminf (fun i => len (f i)) l :=
  fatou h (ENNReal.continuous_ofReal.comp (continuous_sub_left 1)) _

theorem poleAt_le (h : TendstoM f l a) (s : ℝ) : poleAt s a ≤ liminf (fun i => poleAt s (f i)) l := fatou h ENNReal.continuous_ofReal _

theorem _root_.QuaternionForms.Valued.Measure.fixed [l.NeBot] (h : TendstoM f l a) (g : 𝔖) (e : g • f = f) : g • a = a :=
  ((h.smul g).congr (.of_forall (congrFun e))).unique h

theorem lies [l.NeBot] (h : TendstoM f l a) {S : Set Site} (k : ∀ᶠ i in l, Lies S (f i)) : Lies S a := by
  obtain ⟨u, m, t⟩ := mem_closure_iff_seq_limit.1 (mem_closure_of_tendsto (s := {b : Meas E | Lies S (toMeas.symm b)}) (tendstoM_iff.1 h) k)
  exact (lies_pi.2 m).of (fixed (f := fun n => toMeas.symm (u n)) (tendstoM_iff.2 t))

theorem apart [l.NeBot] (h : TendstoM f l a) (k : f ⫫ z) : a ⫫ z := k.of (fixed h)

theorem tendstoMean (h : TendstoM f l a) (k : ∀ ε > 0, ∃ s, ∀ᶠ i in l, poleAt s (f i) ≤ ε) : TendstoMean f l a := by
  rcases l.eq_or_neBot with rfl | _
  · exact fun _ => tendsto_bot
  refine fun s => ennreal_tendsto_zero_of_bounds fun ε p => ?_
  obtain ⟨r, k⟩ := k _ (ENNReal.half_pos p.ne')
  have q := (h.poleAt_le r).trans (liminf_le_of_frequently_le' k.frequently)
  refine ⟨fun i => .ofReal ((s - r) * QuaternionForms.rks s (f i - a)), by simpa using ENNReal.tendsto_ofReal ((h s).const_mul (s - r)), k.mono fun i m => ?_⟩
  grw [poleAt_le_add r s, poleAt_sub_le, m, q, ENNReal.add_halves]

theorem tendstoMean_of_le_v (h : TendstoM f l a) (k : ∀ᶠ i in l, s ≤ v (f i)) : TendstoMean f l a :=
  h.tendstoMean fun _ _ => ⟨s, k.mono fun _ p => by simp [poleAt_eq_zero.2 p]⟩

end TendstoM

namespace TendstoMean

theorem tendstoM (h : TendstoMean f l a) : TendstoM f l a := fun s => by
  have t : Tendsto (fun i => ENNReal.ofReal (rks s (f i - a))) l (𝓝 0) :=
    tendsto_nhds_bot_mono' (h (s + 1)) fun i => by simpa using le_add_self.trans (add_le_poleAt (lt_add_one s).le (f i - a))
  simpa [comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp t

theorem add (h : TendstoMean f l a) (k : TendstoMean g l b) : TendstoMean (fun i => f i + g i) l (a + b) := fun s => by
  simp only [add_sub_add_comm]
  exact tendsto_nhds_bot_mono' (by simpa using (h s).add (k s)) fun _ => poleAt_add_le ..

theorem sub (h : TendstoMean f l a) (k : TendstoMean g l b) : TendstoMean (fun i => f i - g i) l (a - b) := fun s => by
  simp only [sub_sub_sub_comm _ (g _) a]
  exact tendsto_nhds_bot_mono' (by simpa using (h s).add (k s)) fun _ => poleAt_sub_le ..

theorem mul (h : TendstoMean f l a) (k : TendstoMean g l b) (p : pole a ≠ ∞) (q : pole b ≠ ∞) : TendstoMean (fun i => f i * g i) l (a * b) := by
  refine fun s => ennreal_tendsto_zero_of_bounds fun ε e => ?_
  obtain ⟨r, m⟩ := (((tendsto_poleAt_atBot p).add (tendsto_poleAt_atBot q)).eventually_le_const (u := ε) (by simpa)).exists
  have t := ((h (s - r)).add (k (s - r))).add ((h s).add (k 0))
  simp only [add_zero] at t
  refine ⟨_, t, .of_forall fun i => ?_⟩
  have x := poleAt_mul_le r (s - r) a (g i - b)
  have y := poleAt_mul_le (s - r) r (f i - a) b
  have z := poleAt_mul_le s 0 (f i - a) (g i - b)
  simp only [add_sub_cancel, sub_add_cancel, add_zero] at x y z
  grw [show f i * g i - a * b = a * (g i - b) + (f i - a) * b + (f i - a) * (g i - b) by noncomm_ring, poleAt_add_le, poleAt_add_le, x, y, z, ← m]
  exact le_of_eq (by ring)

theorem poleAt (h : TendstoMean f l a) (s : ℝ) : Tendsto (fun i => poleAt s (f i)) l (𝓝 (poleAt s a)) := by
  have x := ENNReal.Tendsto.sub (tendsto_const_nhds (x := QuaternionForms.poleAt s a)) (h s) (by simp)
  have y := (h s).const_add (QuaternionForms.poleAt s a)
  simp only [tsub_zero, add_zero] at x y
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le x y (fun i => ?_) fun i => ?_
  · simpa using poleAt_sub_le s (f i) (f i - a)
  · simpa using poleAt_add_le s a (f i - a)

end TendstoMean
end QuaternionForms
