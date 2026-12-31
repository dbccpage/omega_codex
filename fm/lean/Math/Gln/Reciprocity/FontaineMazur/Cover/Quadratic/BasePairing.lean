import Gln.Reciprocity.FontaineMazur.Cover.Quadratic.TwoStepInequality
import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.Operations

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {G : Ground Λ} {E E' : Bundle Λ} {d d' u R C τ M ε : ℝ} {S : (Pt K → ℝ) → E.Sub}
  {S' : (Pt K → ℝ) → E'.Sub} {D D' Ψ Ψ' : Pt K → ℝ} {c : ℝ → ℝ}

theorem exists_radius_near {f : ℝ → ℝ} (hf : Continuous f) (u R : ℝ) (pos : 0 < ε) :
    ∃ r > 0, ∀ a v, |a - u| ≤ R → |v - a| < r → |f v - f a| < ε := by
  have := (isCompact_closedBall u R).uniformContinuousAt_of_continuousAt f (fun _ _ => hf.continuousAt)
    (Metric.dist_mem_uniformity pos)
  obtain ⟨r, hr, h⟩ := Metric.mem_uniformity_dist.1 this
  exact ⟨r, hr, fun a v ha hv => abs_sub_comm (f a) _ ▸ h (a := a) (b := v) (by rwa [dist_comm]) ha⟩

theorem IsPrecurve.thin_slopesGE_base (h : IsPrecurve V d S) (hc : Weil.IsTest c) (h0 : 0 ≤ c) (lt : Weil.deg c < d)
    (u R : ℝ) (pos : 0 < ε) : ∀ᶠ Δ in thin K, ∀ x : Pt K, |x.u - u| ≤ R → (S (base c + left x Δ)).FinDeg →
      SlopesGE Bundle.Sub.deg (S (base c + left x Δ)) (S (base c)) (d * x.freq - Weil.pairing c x.u - ε) := by
  have := hc.isSmooth.continuous_pairing
  obtain ⟨r, hr, near⟩ := exists_radius_near (f := fun v => d * exp v - Weil.pairing c v) (by fun_prop) u R (half_pos pos)
  refine eventually_thin.2 ⟨r / 2, half_pos hr, fun χ hχ _ supp => ?_⟩
  obtain ⟨b, hb, b0, le, lives⟩ : ∃ b, Weil.IsTest b ∧ 0 ≤ b ∧ χ ≤ base b ∧ ∀ v, b v ≠ 0 → |v| < r := by
    obtain ⟨M, hM, le⟩ := hχ.exists_le
    have nonneg := smul_nonneg hM.le (Weil.plateau_nonneg (half_pos hr) (by linarith : -r ≤ r / 2))
    refine ⟨_, (Weil.isTest_plateau (half_pos hr) _ _).smul M, nonneg, fun x => ?_, fun v hv => ?_⟩
    · by_cases zero : χ x = 0
      · exact zero.trans_le (nonneg _)
      · have := abs_lt.1 (x.abs_u_le.trans_lt (supp x zero))
        simpa [Weil.plateau_eq_one (a := -r) (half_pos hr) (by linarith) this.2.le] using le x
    · have := right_ne_zero_of_mul hv
      contrapose! this
      rcases le_abs'.1 this with h | h
      exacts [Weil.plateau_of_le (half_pos hr) (by linarith) h, Weil.plateau_of_ge (half_pos hr) (by linarith) (by linarith)]
  obtain ⟨M, bound⟩ := (isCompact_closedBall (0 : ℝ) r).exists_bound_of_continuousOn hb.isSmooth.continuous_pairing.continuousOn
  have small : ∀ a, ∀ η > 0, ∀ᶠ t : ℝ in 𝓝[>] 0, t * a < η := fun a η hη =>
    nhdsWithin_le_nhds (((continuous_mul_const a).tendsto' 0 0 (zero_mul a)).eventually_lt_const hη)
  filter_upwards [self_mem_nhdsWithin, small (exp (u + R) * M) _ (half_pos pos), small (Weil.deg b) _ (sub_pos.2 lt)]
    with t (ht : 0 < t) t₁ t₂ x hx fin
  have test := (hb.translate x.u).smul t
  have nonneg : 0 ≤ t • translate x.u b := fun v => mul_nonneg ht.le (b0 _)
  have dc := (isTestDivisor_base (K := K) hc h0).isDivisor
  have dχ := ((hχ.smul ht.le).left x).isDivisor
  refine (h.slopesGE_base hc.isSmooth h0 test.isSmooth nonneg ?_ fun s hs v hv => ?_).quot fin
    (h.anti (dc.add dχ) (dc.add (isTestDivisor_base test nonneg).isDivisor) fun y => ?_) (h.add_le_left dc dχ)
  · rw [Weil.deg_add hc.regular test.regular, Weil.deg_smul, Weil.deg_translate]
    linarith
  · have close : |v - x.u| < r := lives _ (right_ne_zero_of_mul hv.ne')
    have h₁ := (abs_lt.1 (near _ _ hx close)).1
    have h₂ : |Weil.pairing b (v - x.u)| ≤ M := bound _ (by simpa using close.le)
    have h₃ : s * (t * (exp x.u * Weil.pairing b (v - x.u))) ≤ 1 * (t * (exp (u + R) * M)) := by
      have := hs.1
      have := (abs_nonneg _).trans h₂
      grw [le_abs_self (Weil.pairing b _), h₂, hs.2, show x.u ≤ u + R by linarith [le_abs_self (x.u - u)]]
    rw [Weil.pairing_smul, Weil.pairing_translate, Pt.freq]
    linarith
  · simpa [ht, neg_add_eq_sub] using le (x⁻¹ * y)

theorem Controls.eventually_probe_base_le_pairing (h : Controls G V (R + 1) C) (hS : IsWeakCurveIn G V d S)
    (hc : IsSmall u R τ (base c : Pt K → ℝ)) (lt : C * τ < d) (pos : 0 < ε) :
    ∀ᶠ Δ in thin K, IsTest Δ → ∀ x : Pt K, |x.u - u| ≤ R → probe d S (base c) Δ x ≤ Weil.pairing c x.u + ε := by
  obtain ⟨τ', gt, lt'⟩ := h.exists_gt lt
  have hd := hS.pos
  have adm := (h.isControlled hS (hc.mono (by linarith) le_rfl) lt).admissible
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt (half_pos pos) (d * exp (u + R))
  filter_upwards [hc.eventually_add_left gt, thin_isBump, thin_deg_pos, thin_abs_wt_sub_le hη,
    hS.thin_slopesGE_base (c := c) (hc.sheet 1) (fun u => hc.nonneg ⟨u, 1⟩) (by simpa using adm.deg_lt hc.integrable) u R
      (half_pos pos)] with Δ hΔ bump dpos hwt slopes test x hx
  have ctl := h.isControlled hS (hΔ test x hx) lt'
  have h₁ := (slopes x hx ctl.finDeg).le_deg
  have h₂ := hS.relVal_add_of_admissible hc.isDivisor (bump.left x).isDivisor ctl.admissible
  rw [relVal_of_ge (slopes x hx ctl.finDeg).le, deg_left] at h₂
  have h₃ : x.freq ≤ exp (u + R) := exp_le_exp.2 (by linarith [le_abs_self (x.u - u)])
  rw [probe, div_le_iff₀ dpos, halfSquare, halfSquare, hc.isBump.wt_add (bump.left x), wt_left]
  linear_combination d * h₁ - (d * x.freq - Weil.pairing c x.u - ε / 2) * h₂ + d * x.freq * (abs_le.1 hwt).2 +
    d * η * deg Δ * h₃ + deg Δ * small.le

theorem Controls.eventually_integral_base_le_pairing (h : Controls G V (R + 1) C) (hS : IsWeakCurveIn G V d S)
    (hc : IsSmall u R τ (base c : Pt K → ℝ)) (lt : C * τ < d) {τ' : ℝ} (hΨ : IsSmall u R τ' Ψ) (pos : 0 < ε) :
    ∀ᶠ Δ in thin K, IsTest Δ → ∫ x, probe d S (base c) Δ x * Ψ x ≤ (∫ x, Weil.pairing c x.u * Ψ x) + ε := by
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt pos (deg Ψ)
  have : Continuous (Weil.pairing c) := (hc.sheet 1).isSmooth.continuous_pairing
  filter_upwards [h.eventually_abs_probe_le hS hc lt, h.eventually_probe_base_le_pairing hS hc lt hη] with Δ cont le test
  linarith [hΨ.livesNear.integral_mul_le_add hΨ.isBump (cont test).1 (by fun_prop) (le test)]

theorem HasBoundedSlopes.exists_crossTerm_le (bounded : HasBoundedSlopes G V) (R : ℝ) : ∃ A ≥ 1, ∃ C > 0, ∀ u, ∀ τ > 0,
    ∃ c, IsSmall u (R + 1) (A * τ) (base c : Pt K → ℝ) ∧ ∀ {Ψ}, IsSmall u R τ Ψ → Ψ ≤ base c ∧
      ∀ {E E' : Bundle Λ} {d d'} {S : (Pt K → ℝ) → E.Sub} {S' : (Pt K → ℝ) → E'.Sub}, IsWeakCurveIn G V d S →
      IsWeakCurveIn G V d' S' → C * τ < d' → 2 * d' ≤ d → ∀ {D}, IsSmall u R τ D → ∀ ε > 0, ∀ᶠ Δ in thin K, IsTest Δ →
        crossTerm d S Ψ D ≤ (∫ x, probe d' S' D Δ x * Ψ x) + ε ∧
        crossTerm d S (base c) D - crossTerm d S Ψ D ≤ (∫ x, probe d' S' D Δ x * (c x.u - Ψ x)) + ε := by
  obtain ⟨b, -, -, -, -, A, hA, plateau⟩ := exists_base_plateau (K := K) R
  obtain ⟨C₁, pos₁, steps⟩ := bounded.two_steps (R + 1)
  obtain ⟨C, ctl, hC⟩ := ((bounded.eventually_controls (R + 1 + 1)).and (eventually_ge_atTop C₁)).exists
  have := ctl.pos
  refine ⟨A + 1, by linarith, C * (A + 1), by positivity, fun u τ hτ => ?_⟩
  have hc : IsSmall u (R + 1) ((A + 1) * τ) (base (τ • translate u b) : Pt K → ℝ) :=
    ((plateau u).1.smul hτ.le).mono le_rfl (by linarith)
  refine ⟨_, hc, fun {Ψ} hΨ => ?_⟩
  have le : Ψ ≤ base (τ • translate u b) := (plateau u).2 hΨ.livesNear hΨ.normLE
  generalize τ • translate u b = c at hc le
  refine ⟨le, fun {E E' d d' S S'} hS hS' lt two D hD ε hε => ?_⟩
  have up : ∀ {D : Pt K → ℝ}, IsSmall u R τ D → IsSmall u (R + 1) ((A + 1) * τ) D := fun h => h.mono (by linarith) (by nlinarith)
  have zero : IsSmall u (R + 1) ((A + 1) * τ) (0 : Pt K → ℝ) := up (.zero hτ.le)
  rw [mul_assoc] at lt
  have lt₁ : C₁ * ((A + 1) * τ) < d' := lt.trans_le' (by gcongr)
  have eq := hS.halfSquare_base hc.toIsTestDivisor
    (ctl.isControlled hS (hc.mono (by linarith) le_rfl) (by linarith [hS'.pos])).admissible
  filter_upwards [steps hS hS' (by positivity) (up hΨ) hc le (up hD) zero lt₁ two _ (half_pos hε),
    steps hS hS' (by positivity) (up hΨ) hc le zero (up hD) lt₁ two _ (half_pos hε),
    ctl.eventually_integral_base_le_pairing (c := 0) hS' zero lt (up hΨ) (half_pos hε),
    ctl.eventually_integral_base_le_pairing (c := 0) hS' zero lt (hc.sub (up hΨ) le) (half_pos hε)] with Δ h₁ h₂ h₃ h₄ test
  simp only [test, forall_const, add_zero, hS.halfSquare_zero, base_zero, Weil.pairing_zero, zero_mul, integral_zero,
    Pi.sub_apply, base_apply] at h₁ h₂ h₃ h₄
  unfold crossTerm
  constructor <;> linarith

theorem HasBoundedSlopes.crossTerm_base (bounded : HasBoundedSlopes G V) (R : ℝ) : ∃ C > 0,
    ∀ {E : Bundle Λ} {d} {S : (Pt K → ℝ) → E.Sub}, IsWeakCurveIn G V d S → ∀ {u τ Ψ b}, 0 < τ → IsSmall u R τ Ψ →
      IsSmall u R τ (base b : Pt K → ℝ) → C * τ < d → crossTerm d S Ψ (base b) = ∫ x, Weil.pairing b x.u * Ψ x := by
  obtain ⟨A, hA, C₁, pos₁, h⟩ := bounded.exists_crossTerm_le R
  obtain ⟨C, ctl, hC⟩ := ((bounded.eventually_controls (R + 1 + 1)).and (eventually_ge_atTop C₁)).exists
  have := ctl.pos
  refine ⟨2 * C * A, by positivity, fun {E d S} hS u τ Ψ b hτ hΨ hb lt => ?_⟩
  obtain ⟨c, hc, h⟩ := h u τ hτ
  obtain ⟨le, h⟩ := h hΨ
  obtain ⟨S', hS'⟩ := hS.exists_degree (half_pos hS.pos)
  have lt' : C * τ < d / 2 := by nlinarith [mul_pos this hτ]
  have up : ∀ {D : Pt K → ℝ}, IsSmall u R τ D → IsSmall u (R + 1) τ D := fun h => h.mono (by linarith) le_rfl
  have tb : Weil.IsTest b := hb.sheet 1
  have tc : Weil.IsTest c := hc.sheet 1
  have cont : Continuous fun x : Pt K => Weil.pairing b x.u := tb.isSmooth.continuous_pairing.comp Pt.continuous_u
  have whole : crossTerm d S (base c) (base b) = ∫ x : Pt K, Weil.pairing b x.u * c x.u := by
    have adm := (ctl.isControlled hS ((hc.add (up hb)).mono (by linarith) le_rfl) (by linarith)).admissible
    rw [crossTerm, hS.halfSquare_base hc.toIsTestDivisor (adm.of_add_left hb.nonneg),
      hS.halfSquare_base hb.toIsTestDivisor (adm.of_add_right hc.nonneg), ← base_add,
      hS.halfSquare_base (c := c + b) (hc.add (up hb)).toIsTestDivisor adm,
      show ∫ x : Pt K, Weil.pairing b x.u * c x.u = Weil.form b c from deg_base fun v => Weil.pairing b v * c v,
      Weil.form_add_left tc.regular tb.regular (tc.add tb).regular, Weil.form_add_right tc.regular tc.regular tb.regular,
      Weil.form_add_right tb.regular tc.regular tb.regular, Weil.form_comm tc.regular tb.regular]
    ring
  have split := integral_sub (hc.integrable_mul cont) (hΨ.integrable_mul cont)
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨Δ, ⟨test, -⟩, h₁, h₂, h₃⟩ := (frequently_thin_isTestDivisor.and_eventually
    ((h hS hS' (lt'.trans_le' (by gcongr)) (by linarith) hb _ (half_pos hε)).and
    ((ctl.eventually_integral_base_le_pairing hS' (up hb) lt' (up hΨ) (half_pos hε)).and
    (ctl.eventually_integral_base_le_pairing hS' (up hb) lt' (hc.sub (up hΨ) le) (half_pos hε))))).exists
  simp only [test, forall_const, Pi.sub_apply, base_apply, ← mul_sub] at h₁ h₂ h₃ split
  exact abs_le.2 ⟨by linarith, by linarith⟩

end FontaineMazurTheory.Cover
