import Gln.GaussianModel.Foundations.SlidingFunctions.FunctionSpace.RemoteFilter
import Gln.GaussianModel.Foundations.SlidingFunctions.FunctionSpace.Dense
import Gln.GaussianModel.Foundations.SlidingFunctions.FunctionSpace.Linear
import Gln.GaussianModel.Foundations.SlidingFunctions.Digits.Styles
import Gln.GaussianModel.Foundations.SlidingFunctions.Values.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.Levels.Defs

noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
variable {L : Lin} [World L] {ℓ : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  (T : Tower D Z) (c : Lead R) {M : Coefs ℓ} {N n : ℕ} (A : Style M Z)

namespace Tower

def atLevel (N n : ℕ) : ℝ := limUnder atTop fun ξ => ∫ z in unitBand Z ξ, ‖T.narrow c N n A 0 z‖ ^ 2

theorem coh_eq_limUnder : T.coh c N A = limUnder atTop (T.atLevel c A N) := rfl

theorem marked_marks (p : 0 < N) (l : N + M.slack ≤ n) : Marked (A.marks c N n T.galois) :=
  let ⟨_, _, h⟩ := A.exists_isMarking c p l (map_continuous T.galois); h.marked

variable [Averaging L] [Values T]

section
variable (p : 0 < N) (l : N + M.slack ≤ n)
include p l

theorem atLevel_spec : Tendsto (fun ξ => ∫ z in unitBand Z ξ, ‖T.narrow c N n A 0 z‖ ^ 2) atTop (𝓝 (T.atLevel c A N n)) ∧
    ∀ ε > 0, ∀ᶠ ξ in atTop, ∀ t, ∫ z in unitBand Z ξ, |‖T.narrow c N n A t z‖ ^ 2 - T.atLevel c A N n| ≤ ε := by
  obtain ⟨_, _, m⟩ := A.exists_isMarking c p l (map_continuous T.galois)
  obtain ⟨a, h⟩ := Values.limit (T := T) m
  have := m.marked
  have t : Tendsto (fun ξ => ∫ z in unitBand Z ξ, ‖T.narrow c N n A 0 z‖ ^ 2) atTop (𝓝 a) :=
    Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => (h ε p).mono fun ξ h => by
      have := abs_integral_le_integral_abs.trans (h 0)
      rw [integral_sub (BddReal.integrable (by fun_prop)) (integrable_const _)] at this
      simpa [dist_eq] using this
  rw [show T.atLevel c A N n = a from t.limUnder_eq]
  exact ⟨t, h⟩

theorem tendsto_integral_band_narrow (t) : Tendsto (fun ξ => ∫ z in unitBand Z ξ, |‖T.narrow c N n A t z‖ ^ 2 - T.atLevel c A N n|) atTop (𝓝 0) :=
  Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => ((T.atLevel_spec c A p l).2 ε e).mono fun ξ h => by
    rw [mem_closedBall_zero_iff, norm_of_nonneg (by positivity)]; exact h t

theorem sq_narrow_remote (t) : Tendsto (‖T.narrow c N n A t ·‖ ^ 2) (remote Z) (𝓝 (T.atLevel c A N n)) :=
  have := T.marked_marks c A p l; tendsto_remote (by fun_prop) (T.tendsto_integral_band_narrow c A p l t)

theorem narrow_remote (t) : Tendsto (‖T.narrow c N n A t ·‖) (remote Z) (𝓝 √(T.atLevel c A N n)) := by
  simpa using (T.sq_narrow_remote c A p l t).sqrt

theorem tendsto_sq_narrow (h : A.AEContinuous) (t) : Tendsto (‖T.narrow c N n A t ·‖ ^ 2) (comap Z.pos atTop) (𝓝 (T.atLevel c A N n)) := by
  have m := T.marked_marks c A p l
  obtain ⟨B, b⟩ := (T.bddFlags_avg m (measurable_const (a := t)) measurable_id).bounded
  refine tendsto_iff_dist_tendsto_zero.2 (tendsto_zero_of_band_mean (f := fun z => |‖T.narrow c N n A t z‖ ^ 2 - T.atLevel c A N n|) (by simp)
    (fun _ => BddReal.integrable (by fun_prop)) (T.tendsto_integral_band_narrow c A p l t) fun ε e => ?_)
  obtain ⟨η, e, u⟩ := Metric.uniformContinuousOn_iff_le.1 ((isCompact_Icc (a := 0) (b := B)).uniformContinuousOn_of_continuous
    (f := (|· ^ 2 - T.atLevel c A N n|)) (by fun_prop)) ε e
  refine (T.continuous_avg m (h.mono fun ζ h => A.continuousAt_marks c p l (map_continuous T.galois) h.1
    (by simpa [ContinuousAt] using h.2.1) (continuousAt_pi.1 h.2.2)) η e).imp fun δ h => ⟨h.1, h.2.mono fun z h z' d => ?_⟩
  exact sub_le_iff_le_add'.1 (le_of_abs_le (u _ ⟨by simp, b z⟩ _ ⟨by simp, b z'⟩ ((Flag.abs_norm_sub_le ..).trans (h t z' d))))

theorem atLevel_translate (u) : T.atLevel c (A.translate u) N n = T.atLevel c A N n := by
  refine tendsto_nhds_unique (T.sq_narrow_remote c _ p l 0) (((T.sq_narrow_remote c A p l (0 - Z.pos u)).comp (tendsto_mul_remote u⁻¹)).congr fun z => ?_)
  have : (A.translate u).marks c N n T.galois = fun ζ => R.gate (M.gate 0 n (T.galois u)) • A.marks c N n T.galois (ζ * u) := by
    funext ζ; simp [Style.marks, aut_smul, c.galois_mark]
  simp only [Function.comp, narrow, this, T.avg_aut ((T.marked_marks c A p l).translate u), T.avg_translate, norm_aut]

theorem abs_sqrt_atLevel_sub (A' : Style M Z) :
    |√(T.atLevel c A N n) - √(T.atLevel c A' N n)| ≤ ∫ ζ, d2 (A.marks c N n T.galois ζ) (A'.marks c N n T.galois ζ) :=
  have m := T.marked_marks c A p l; have m' := T.marked_marks c A' p l
  le_of_tendsto_of_tendsto' ((T.narrow_remote c A p l 0).sub (T.narrow_remote c A' p l 0)).abs (T.total_remote (m.d2 m'))
    fun z => (Flag.abs_norm_sub_le ..).trans (T.d2_avg_le m m' 0 z)

end

variable [Ladder T c M]

variable (M) in
theorem abs_atLevel_sub (B : ℝ) : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ N > 0, 10 * N ≤ j → ∀ A : Style M Z, A.Fits B j → ∀ n ≥ j,
    |T.atLevel c A N n - T.atLevel c A N j| ≤ ε j := by
  refine (Ladder.norm (T := T) (c := c) (M := M) B).imp fun ε h => ⟨h.1, ?_⟩
  filter_upwards [h.2, M.eventually_slack] with j h s N p l A f n k
  exact le_of_tendsto ((T.sq_narrow_remote c A p ((s N l).trans k) 0).sub (T.sq_narrow_remote c A p (s N l) 0)).abs
    ((tendsto_pos_remote.eventually_ge_atTop _).mono (h N p l n k A f 0))

theorem tendsto_atLevel (p : 0 < N) : Tendsto (T.atLevel c A N) atTop (𝓝 (T.coh c N A)) := by
  refine (Metric.cauchySeq_iff'.2 fun η e => ?_).tendsto_limUnder
  obtain ⟨B, f⟩ := A.exists_fits
  obtain ⟨ε, t, h⟩ := T.abs_atLevel_sub c M B
  exact (h.and (f.and ((eventually_ge_atTop (10 * N)).and (t.tendsto.eventually_lt_const e)))).exists.imp
    fun j ⟨h, f, l, e⟩ n k => (h N p l A f n k).trans_lt e

theorem coh_nonneg (p : 0 < N) : 0 ≤ T.coh c N A := ge_of_tendsto (T.tendsto_atLevel c A p) <|
  (eventually_ge_atTop _).mono fun _ l => ge_of_tendsto' (T.sq_narrow_remote c A p l 0) fun _ => sq_nonneg _

variable (M) in
theorem abs_atLevel_sub_coh (B : ℝ) : ∃ ε, Tiny ε ∧ ∀ᶠ n in atTop, ∀ N > 0, 10 * N ≤ n → ∀ A : Style M Z, A.Fits B n →
    |T.atLevel c A N n - T.coh c N A| ≤ ε n :=
  (T.abs_atLevel_sub c M B).imp fun _ h => ⟨h.1, h.2.mono fun n h N p l A f => (abs_sub_comm ..).trans_le <|
    le_of_tendsto ((T.tendsto_atLevel c A p).sub_const _).abs (eventually_atTop.2 ⟨n, h N p l A f⟩)⟩

theorem coh_translate (p : 0 < N) (u) : T.coh c N (A.translate u) = T.coh c N A :=
  tendsto_nhds_unique_of_eventuallyEq (T.tendsto_atLevel c _ p) (T.tendsto_atLevel c A p)
    ((eventually_ge_atTop _).mono fun _ l => T.atLevel_translate c A p l u)

variable {A}

theorem tendsto_coh {A' : ℕ → Style M Z} (p : 0 < N) (h : Style.Converges A' A) : Tendsto (fun i => T.coh c N (A' i)) atTop (𝓝 (T.coh c N A)) := by
  choose n l k e using fun i : ℕ => ((eventually_ge_atTop (N + M.slack)).and ((eventually_ge_atTop i).and
    (Metric.tendsto_nhds.1 (T.tendsto_atLevel c (A' i) p).sqrt _ (Nat.one_div_pos_of_nat (n := i))))).exists
  obtain ⟨B, b⟩ := h.1
  have d : Tendsto (fun i => ∫ ζ, d2 (A.marks c N (n i) T.galois ζ) ((A' i).marks c N (n i) T.galois ζ)) atTop (𝓝 (∫ _ : Z, 0)) := by
    have K := Z.isCompact_setOf_pos_mem_Icc (-B) B
    refine tendsto_integral_of_dominated_convergence _
      (fun i => ((T.marked_marks c _ p (l i)).d2 (T.marked_marks c _ p (l i))).measurable.aestronglyMeasurable)
      (A.narrow.confined.integrable_volume.add ((integrableOn_const (C := B) K.measure_ne_top).integrable_indicator K.measurableSet))
      (fun i => .of_forall fun ζ => ?_) (h.2.mono fun ζ ⟨s, u, t⟩ => ?_)
    · grw [norm_of_nonneg (d2_nonneg ..), d2_triangle _ 0, d2_comm 0, d2_zero, d2_zero, Style.norm_marks_le, Style.norm_marks_le]
      have := b i ζ
      simp only [Pi.add_apply, indicator_apply]; grind
    · refine Metric.tendsto_nhds.2 fun ε e => ?_
      obtain ⟨η, q, m⟩ := c.exists_d2_mark_le N (show 0 < ε / 2 / (A.strength ζ + 1) by have := A.nonneg ζ; positivity)
      filter_upwards [Metric.tendsto_nhds.1 s _ (half_pos e), Metric.tendstoUniformly_iff.1 u η q, t] with i s u t
      have z := A.nonneg ζ
      grw [dist_zero_right, norm_of_nonneg (d2_nonneg ..), Style.marks, Style.marks, t,
        d2_triangle _ (A.strength ζ • c.mark N (n i) (M.form (A.type ζ) (T.galois ζ)) ((A' i).shift ζ)), d2_smul _ _ z,
        m (M.ample p (l i) ..) (A.finitary_shift _) ((A' i).finitary_shift _) (u · |>.le), d2_smul_smul _ z ((A' i).nonneg ζ), c.norm_mark_le]
      rw [dist_comm, dist_eq] at s
      linarith [show A.strength ζ * (ε / 2 / (A.strength ζ + 1)) ≤ ε / 2 by field_simp; simp]
  have := (((T.tendsto_atLevel c A p).comp (tendsto_atTop_mono k tendsto_id)).sqrt.congr_dist
    (squeeze_zero (fun _ => dist_nonneg) (fun i => T.abs_sqrt_atLevel_sub c A p (l i) (A' i)) (by simpa using d))).congr_dist
      (squeeze_zero (fun _ => dist_nonneg) (e · |>.le) tendsto_one_div_add_atTop_nhds_zero_nat)
  simpa only [sq_sqrt (T.coh_nonneg c _ p)] using this.pow 2

variable {T c} {φ ψ : M.TypeIndex → Z → ℝ}

theorem Slide.translate (h : T.Slide c M φ) (z : Z) : T.Slide c M fun i ζ => φ i (ζ * z) :=
  ⟨fun i => (h.1 i).comp (measurable_mul_const z), fun i => (h.2 i).translate z, fun {N A A' _} p f s => by
    rw [← T.coh_translate c A p z⁻¹, ← T.coh_translate c A' p z⁻¹]
    exact h.3 p f (by simpa using s.translate z⁻¹)⟩

theorem Slide.congr (h : T.Slide c M φ) (k : ∀ i, Measurable (ψ i) ∧ IsLocallyBounded (ψ i) ∧ φ i =ᵐ[volume] ψ i) : T.Slide c M ψ := by
  refine ⟨(k · |>.1), (k · |>.2.1), fun {N A A' _} p f s => ?_⟩
  rw [← h.3 p f (A.shifted_addShift (h.keeps p f).1)]
  refine tendsto_nhds_unique tendsto_const_nhds (T.tendsto_coh c (A' := fun _ => A') p ⟨A'.narrow.bounded.imp fun _ h _ => h, ?_⟩)
  filter_upwards [ae_all_iff.2 (k · |>.2.2)] with ζ e
  simp +contextual [Metric.tendstoUniformly_iff, s.1, s.2, s.3, e]

end GaussianFoundations.SlidingFunctions.Tower
