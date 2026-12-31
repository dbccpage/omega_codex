import Gln.Reciprocity.FontaineMazur.Cover.Quadratic.Defs
import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.BaseDivisors
import Gln.Reciprocity.FontaineMazur.Cover.Divisor
import Gln.Reciprocity.FontaineMazur.WeilPairing.ExplicitFormula

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {G : Ground Λ} {E E' : Bundle Λ} {d d' u R C τ M ε : ℝ} {S : (Pt K → ℝ) → E.Sub}
  {S' : (Pt K → ℝ) → E'.Sub} {D D' Ψ Ψ' : Pt K → ℝ} {c : ℝ → ℝ}

theorem HasBoundedSlopes.eventually_controls (h : HasBoundedSlopes G V) (R : ℝ) :
    ∀ᶠ C in atTop, Controls G V R C := by
  obtain ⟨C₀, pos, h⟩ := h R
  filter_upwards [eventually_ge_atTop (exp R), eventually_ge_atTop C₀, eventually_ge_atTop 1,
    eventually_ge_atTop (2 * |R|)] with C h₁ h₂ h₃ h₄
  refine ⟨h₁, fun {E d S} hS u τ D hD lt => ?_⟩
  have hτ := hD.normLE.nonneg
  have hd := hS.pos
  obtain ⟨τ', a, b⟩ := exists_between ((lt_div_iff₀' pos).2 (by nlinarith : C₀ * τ < d))
  rw [lt_div_iff₀' pos] at b
  obtain ⟨ge, le⟩ := h hS (hτ.trans_lt a) (hD.mono le_rfl a.le) b
  exact ⟨hD.isBump, (hD.mono (le_abs_self R) le_rfl).admissible (abs_nonneg R) (by nlinarith),
    ge.mono (neg_le_neg (mul_le_mul_of_nonneg_right (by nlinarith) (exp_pos u).le)), le.mono (by gcongr)⟩

theorem IsPrecurve.halfSquare_zero (h : IsPrecurve V d S) : halfSquare d S 0 = 0 := by
  have := h.isNeutral
  simp [halfSquare, h.map_zero]

theorem IsPrecurve.halfSquare_base (h : IsPrecurve V d S) {c : ℝ → ℝ} (hc : IsTestDivisor (base c : Pt K → ℝ))
    (adm : Admissible d (base c : Pt K → ℝ)) : halfSquare d S (base c) = Weil.form c c / 2 := by
  have test : Weil.IsTest c := hc.sheet 1
  rw [halfSquare, mul_add, h.deg_base test.isSmooth (fun u => hc.nonneg ⟨u, 1⟩) (by simpa using adm.deg_lt hc.integrable),
    Weil.form_self test.regular, BaseCurve.exactHeight, wt_base]
  ring

theorem IsControlled.finDeg (h : IsControlled d S M D) : (S D).FinDeg := h.slopesGE.finDeg_right

theorem Controls.pos (h : Controls G V R C) : 0 < C := (exp_pos R).trans_le h.exp_le

theorem Controls.mono (h : Controls G V R C) {R' : ℝ} (le : R' ≤ R) : Controls G V R' C :=
  ⟨(exp_le_exp.2 le).trans h.exp_le, fun hS _ _ _ hD => h.isControlled hS (hD.mono le le_rfl)⟩

theorem Controls.exists_gt (h : Controls G V R C) (lt : C * τ < d) : ∃ τ' > τ, C * τ' < d := by
  simpa only [lt_div_iff₀' h.pos] using exists_between ((lt_div_iff₀' h.pos).2 lt)

theorem Controls.halfSquare_le (h : Controls G V R C) (hS : IsWeakCurveIn G V d S) (hD : IsSmall u R τ D)
    (hD' : IsSmall u R τ D') (lt : C * τ < d) :
    halfSquare d S D' - halfSquare d S D ≤ 2 * (C * d * exp u) * ∫ x, |D' x - D x| := by
  have c := h.isControlled hS hD lt
  have hd := hS.pos
  have hC := h.pos
  have h₁ := c.slopesGE.deg_le_add c.slopesLE (h.isControlled hS hD' lt).finDeg bot_le le_top
  have h₂ := hS.dist_le hD'.isDivisor hD.isDivisor
  have test := hD'.toIsTest.sub hD.toIsTest
  have h₃ : wt D' - wt D ≤ C * exp u * ∫ x, |D' x - D x| := by
    rw [← hD'.toIsTest.wt_sub hD.toIsTest, ← integral_const_mul]
    refine integral_mono test.integrable_wt (test.integrable.abs.const_mul _) fun x => ?_
    by_cases zero : D' x - D x = 0
    · simp [zero]
    · have := (hD'.livesNear.sub hD.livesNear).frequency_le_of_livesNear zero
      rw [exp_add, mul_comm] at this
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) x.frequency_pos₂.le).trans
        (mul_le_mul_of_nonneg_right (this.trans (by gcongr; exact h.exp_le)) (abs_nonneg _))
  rw [dist_eq_relVal_add_relVal] at h₂
  unfold halfSquare
  linear_combination d * h₁ + C * d * exp u * h₂ + d * h₃

theorem Controls.abs_halfSquare_sub_le (h : Controls G V R C) (hS : IsWeakCurveIn G V d S) (hD : IsSmall u R τ D)
    (hD' : IsSmall u R τ D') (lt : C * τ < d) :
    |halfSquare d S D' - halfSquare d S D| ≤ 2 * (C * d * exp u) * ∫ x, |D' x - D x| :=
  abs_sub_le_iff.2 ⟨h.halfSquare_le hS hD hD' lt, by simpa only [abs_sub_comm] using h.halfSquare_le hS hD' hD lt⟩

theorem IsSmall.left_of_near (h : IsSmall 0 1 τ D) {x : Pt K} (hx : |x.u - u| ≤ R) : IsSmall u (R + 1) τ (left x D) :=
  ((h.left x).recentre u).mono (by rw [add_zero]; linarith) le_rfl

theorem IsSmall.add_left_of_near (hD : IsSmall u R τ D) {τ' : ℝ} (h : IsSmall 0 1 (τ' - τ) Ψ) {x : Pt K}
    (hx : |x.u - u| ≤ R) : IsSmall u (R + 1) τ' (D + left x Ψ) := by
  simpa using (hD.mono (by linarith) le_rfl).add (h.left_of_near hx)

theorem IsSmall.eventually_add_left (hD : IsSmall u R τ D) {τ' : ℝ} (lt : τ < τ') :
    ∀ᶠ Δ in thin K, IsTest Δ → ∀ x : Pt K, |x.u - u| ≤ R → IsSmall u (R + 1) τ' (D + left x Δ) :=
  (thin_isSmall one_pos (sub_pos.2 lt)).mono fun _ h test _ hx => hD.add_left_of_near (h test) hx

theorem Controls.eventually_abs_probe_le (h : Controls G V (R + 1) C) (hS : IsWeakCurveIn G V d S) (hD : IsSmall u R τ D)
    (lt : C * τ < d) : ∀ᶠ Δ in thin K, IsTest Δ → ContinuousOn (probe d S D Δ) {x | |x.u - u| ≤ R} ∧
      ∀ x : Pt K, |x.u - u| ≤ R → |probe d S D Δ x| ≤ 2 * (C * d * exp u) := by
  obtain ⟨τ', gt, lt'⟩ := h.exists_gt lt
  have hd := hS.pos
  have hC := h.pos
  filter_upwards [hD.eventually_add_left gt, thin_isBump, thin_deg_pos] with Δ small bump pos test
  refine ⟨(ContinuousOn.sub (Metric.continuousOn_iff.2 fun x hx ε hε => ?_) continuousOn_const).div_const _, fun x hx => ?_⟩
  · obtain ⟨η, hη, lt⟩ := exists_pos_mul_lt hε (2 * (C * d * exp u))
    obtain ⟨r, hr, near⟩ := exists_integral_left_le bump.integrable hη
    refine ⟨r, hr, fun y hy dist => (h.abs_halfSquare_sub_le hS (small test x hx) (small test y hy) lt').trans_lt
      (lt.trans_le' ?_)⟩
    gcongr
    simpa using near y x dist.le
  · rw [probe, abs_div, abs_of_pos pos, div_le_iff₀ pos, ← deg_left x Δ]
    simpa [abs_of_nonneg (bump.apply_nonneg _), deg] using
      h.abs_halfSquare_sub_le hS (hD.mono (by linarith) gt.le) (small test x hx) lt'

theorem isCompact_near (u R : ℝ) : IsCompact {x : Pt K | |x.u - u| ≤ R} :=
  Pt.isCompact_preimage_u (isCompact_closedBall u R)

theorem LivesNear.integrable_mul_of_continuousOn (h : LivesNear u R Ψ) (cont : Continuous Ψ) {f : Pt K → ℝ}
    (hf : ContinuousOn f {x | |x.u - u| ≤ R}) : Integrable fun x => f x * Ψ x :=
  ((hf.mul cont.continuousOn).integrableOn_compact (isCompact_near u R)).integrable_of_forall_notMem_eq_zero
    fun x hx => by simp [h.eq_zero (not_le.1 hx)]

theorem LivesNear.integral_mul_le_add (h : LivesNear u R Ψ) (bump : IsBump Ψ) {f g : Pt K → ℝ}
    (hf : ContinuousOn f {x | |x.u - u| ≤ R}) (hg : ContinuousOn g {x | |x.u - u| ≤ R})
    (le : ∀ x : Pt K, |x.u - u| ≤ R → f x ≤ g x + ε) : ∫ x, f x * Ψ x ≤ (∫ x, g x * Ψ x) + ε * deg Ψ := by
  have i := @h.integrable_mul_of_continuousOn _ _ _ _ _ _ bump.continuous
  have := bump.isDivisor.integral_mul_le (a := ε) (i (hf.sub hg)) fun x hx => sub_le_iff_le_add'.2 (le x (h x hx.ne'))
  simp only [Pi.sub_apply, sub_mul, integral_sub (i hf) (i hg)] at this
  linarith

end FontaineMazurTheory.Cover
