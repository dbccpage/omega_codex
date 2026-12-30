import Gln.GaussianModel.Foundations.Zeros.ExplicitFormula.LowFrequencyEnergy

noncomputable section
namespace GaussianFoundations.Zeros.Formula
open MeasureTheory Filter Topology Set Function ArithmeticFunction
open Complex (I)
open scoped ContDiff Convolution
variable {Z : Flow} {𝓔 : Energy Z} {A B : Z → ℝ} {κ : Measure Z} {a : ℝ → ℝ}

theorem tr_plain (t) (a : ℝ → ℝ) : (Mode.plain t).tr (fun z => a (Z.pos z)) = tilde a t := by
  rw [tilde, ← integral_comp_pos (Z := Z)]; simp [trace, Mode.plain]

theorem conv_plain (b : IsBdd B) (d : ContDiff ℝ ∞ a) (k : HasCompactSupport a) :
    ∃ c : ℝ → ℝ, ContDiff ℝ ∞ c ∧ HasCompactSupport c ∧ (conv B fun z => a (Z.pos z)) = (fun z => c (Z.pos z)) ∧
      ∀ t, tilde c t = tilde a t * (Mode.plain t).tr B := by
  have i : IsBdd fun z => a (Z.pos z) := .of_continuous (d.continuous.comp Z.continuous_pos) (hasCompactSupport_comp_pos k)
  let c := (fun x => ∫ g, B (Z.real x * g) ∂haar Z) ⋆ a
  have e : (conv B fun z => a (Z.pos z)) = fun z => c (Z.pos z) := by
    ext z; have := d.continuous
    rw [conv_apply', integral_split (by exact b.integrable_smul (by fun_prop))]; simp [c, convolution, integral_mul_const, neg_add_eq_sub]
  refine ⟨c, k.contDiff_convolution_right _ (integrable_split.2 b.integrable).integral_prod_left.locallyIntegrable d, ?_, e, fun t => ?_⟩
  · simpa [e, comp_def] using (b.conv i).compact.comp_isClosedEmbedding Z.isometry_real.isClosedEmbedding
  · rw [← tr_plain (Z := Z), ← e, Mode.tr_conv _ b i (by simp [Central, add_comm]), Mode.val, tr_plain]; simp [Mode.plain]

theorem exists_tilde (t : ℝ) : ∃ a : ℝ → ℝ, ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧ 0 ≤ a ∧ tilde a t ≠ 0 := by
  have c : Continuous fun x : ℝ => Complex.exp ((1 / 2 + t * I) * x) := by fun_prop
  obtain ⟨δ, p, h⟩ := Metric.eventually_nhds_iff_ball.1 (((Complex.continuous_re.comp c).tendsto 0).eventually_const_lt (u := 0) (by simp))
  let b : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, half_pos p, half_lt_self p⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, b.nonneg', Complex.ne_zero_of_re_pos (lt_of_lt_of_eq ?_ (integral_re
    ((b.continuous.smul c).integrable_of_hasCompactSupport b.hasCompactSupport.smul_right)))⟩
  simp only [Pi.smul_apply', RCLike.smul_re]
  refine (b.continuous.mul (Complex.continuous_re.comp c)).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0) b.hasCompactSupport.mul_right
    (fun x => ?_) (by simpa using (b.pos_of_mem_ball (Metric.mem_ball_self p)).ne')
  by_cases e : b x = 0
  · simp [e]
  · exact mul_nonneg b.nonneg (h x (b.support_eq.subset e)).le

def loss (κ : Measure Z) (n : ℕ) : ℝ := max (vonMangoldt n - κ.real {z | Z.pos z = Real.log n}) 0

theorem primes_le (h : 𝓔.Crosses κ) (c : Continuous a) (k : HasCompactSupport a) (p : ∀ x, 0 ≤ a x) (s : ∀ x, a x ≠ 0 → 1 ≤ x)
    (u : Summable fun n => loss κ n * a (Real.log n)) :
    ∫ x, a x ∂primeMeasure ≤ (∫ x, 2 * a x) + (∑' n, loss κ n * a (Real.log n) + ∫ z, a (Z.pos z) ∂cut κ) := by
  have := (isClass h).finite
  have q (n) : 0 ≤ loss κ n * a (Real.log n) := mul_nonneg (le_max_right ..) (p _)
  have p2 (x) : 0 ≤ 2 * a x := by linarith [p x]
  have n1 : 0 ≤ ∫ z, a (Z.pos z) ∂cut κ := integral_nonneg fun _ => p _
  have n2 := add_nonneg (tsum_nonneg (L := .unconditional _) q) n1
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall p) c.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (add_nonneg (integral_nonneg p2) n2) ?_
  rw [ENNReal.ofReal_add (integral_nonneg p2) n2, ENNReal.ofReal_add (tsum_nonneg q) n1, ENNReal.ofReal_tsum_of_nonneg q u,
    ofReal_integral_eq_lintegral_ofReal ((c.integrable_of_hasCompactSupport k).const_mul 2) (.of_forall p2),
    ofReal_integral_eq_lintegral_ofReal ((c.comp' Z.continuous_pos).integrable_of_hasCompactSupport (hasCompactSupport_comp_pos k)) (.of_forall fun _ => p _),
    primeMeasure, lintegral_add_measure, lintegral_sum_measure, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  refine add_le_add (lintegral_mono' Measure.restrict_le_self fun x => ?_) ?_
  · by_cases e : a x = 0
    · simp [e]
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul' (p x)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (inv_le_of_inv_le₀ two_pos ?_) (p x))
    linarith [Real.exp_le_exp.2 (show -2 * x ≤ -1 by linarith [s x e]), Real.exp_neg_one_lt_half]
  let S (n : ℕ) := Z.exp ⁻¹' {(n : ℝ)}
  have m (n) : MeasurableSet (S n) := Z.measurable_exp (.singleton _)
  grw [← setLIntegral_le_lintegral (μ := cut κ) (⋃ n, S n), lintegral_iUnion m fun i j n => .preimage _ (by simpa), ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun n => ?_
  by_cases e : a (Real.log n) = 0
  · simp [e]
  have l := s _ e
  have o : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rintro rfl; norm_num at l))
  have e : S n = {z | Z.pos z = Real.log n} := by ext z; rw [mem_ofPred, ← Real.exp_eq_exp, Real.exp_log o]; rfl
  have f : κ (S n) ≠ ⊤ := e ▸ (h.finite (Z.isCompact_preimage_pos isCompact_singleton) (by simp; linarith)).ne
  rw [setLIntegral_congr_fun (m n) (g := fun _ => .ofReal (a (Real.log n))) fun z k => by simp [(e ▸ k).out], setLIntegral_const, cut,
    κ.restrict_eq_self (t := {z | 1 ≤ Z.pos z}) fun z k => l.trans (e ▸ k).out.ge, ← ofReal_measureReal f, lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
    ← ENNReal.ofReal_mul' (p _), ← ENNReal.ofReal_mul (p _), e]
  refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
  linarith [mul_le_mul_of_nonneg_right (show _ ≤ loss κ n from le_max_left ..) (p (Real.log n))]

def slide (a : ℝ → ℝ) (x ξ : ℝ) : ℝ := (Real.exp (x / 2))⁻¹ * a (ξ - x)

theorem tilde_slide (x t : ℝ) : tilde (slide a x) t = tilde a t * Complex.exp (t * x * I) := by
  rw [tilde, ← integral_add_right_eq_self _ x, tilde, ← integral_mul_const]
  congr 1; ext ξ
  simp [slide, ← Complex.exp_neg, mul_comm _ (a ξ : ℂ), mul_assoc, ← Complex.exp_add]; left; ring_nf

theorem slide_far (k : HasCompactSupport a) (r : ℝ) : ∀ᶠ x in atTop, ∀ ξ, slide a x ξ ≠ 0 → r ≤ ξ :=
  have ⟨b, h⟩ := k.isCompact.bddBelow
  (eventually_ge_atTop (r - b)).mono fun x l ξ n => by linarith [h (subset_tsupport a (right_ne_zero_of_mul n))]

theorem loss_slide (l : FiniteLoss κ) (c : Continuous a) (k : HasCompactSupport a) :
    (∀ x, Summable fun n => loss κ n * slide a x (Real.log n)) ∧ Tendsto (fun x => ∑' n, loss κ n * slide a x (Real.log n)) atTop (𝓝 0) := by
  obtain ⟨M, h⟩ := (show Continuous fun x => Real.exp (x / 2) * a x by fun_prop).bounded_above_of_compact_support k.mul_left
  have b (x n) : ‖loss κ n * slide a x (Real.log n)‖ ≤ loss κ n / √n * M := by
    rcases n.eq_zero_or_pos with rfl | p
    · simp [loss]
    refine le_of_eq_of_le (congrArg _ ?_) (norm_mul_le_of_le (a₁ := loss κ n / √n) (abs_of_nonneg (by unfold loss; positivity)).le (h (Real.log n - x)))
    rw [sub_div, Real.exp_sub, Real.exp_half (Real.log n), Real.exp_log (by positivity), slide]; field_simp
  refine ⟨fun x => (l.mul_right M).of_norm_bounded (b x), ?_⟩
  simpa using tendsto_tsum_of_dominated_convergence (g := fun _ => 0) (l.mul_right M) (fun n => tendsto_nhds_of_eventually_eq
    ((slide_far k (Real.log n + 1)).mono fun x h => mul_eq_zero_of_right _ (Not.imp_symm (h (Real.log n)) (by simp)))) (.of_forall b)

variable [Riemann]

theorem explicit_le (h : 𝓔.Crosses κ) (l : FiniteLoss κ) (d : ContDiff ℝ ∞ a) (k : HasCompactSupport a) (p : 0 ≤ a) {ε : ℝ} (q : 0 < ε) :
    ∃ L : ℕ, ∀ z, L ≤ Z.pos z → ∃ y : ℝ, HasSum (fun t => zetaOrder t * tilde a t * Complex.exp (t * Z.pos z * I)) y ∧
      W κ (fun z => a (Z.pos z)) z ≤ y + ε := by
  obtain ⟨u, t⟩ := loss_slide l d.continuous k
  have m : Tendsto (fun x => ∫ ξ, slide a x ξ) atTop (𝓝 0) := by
    simpa [slide, integral_const_mul, integral_sub_right_eq_self] using
      (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const two_pos)).inv_tendsto_atTop.mul_const (∫ ξ, a ξ)
  obtain ⟨r, b⟩ := ((slide_far k 1).and (((m.const_mul 2).add t).eventually_le_const (u := ε) (by simpa))).exists_forall_of_atTop
  refine ⟨⌈r⌉₊, fun z le => ?_⟩
  obtain ⟨s, b⟩ := b _ ((Nat.le_ceil r).trans le)
  have d' : ContDiff ℝ ∞ (slide a (Z.pos z)) := by unfold slide; fun_prop
  have k' : HasCompactSupport (slide a (Z.pos z)) := (k.comp_homeomorph (.subRight _)).mul_left
  have e := Riemann.explicit d' k' ((closure_minimal s isClosed_Ici).trans (Ici_subset_Ioi.2 one_pos))
  simp only [tilde_slide, ← mul_assoc] at e
  refine ⟨_, e, ?_⟩
  have := primes_le h d'.continuous k' (fun x => mul_nonneg (by positivity) (p _)) s (u _)
  have e : ((half z)⁻¹ • shift z fun z => a (Z.pos z)) = fun y => slide a (Z.pos z) (Z.pos y) := by ext; simp [shift, slide, half, sub_eq_add_neg]
  rw [W, ← weil_smul, e, weil, cut, setIntegral_eq_integral_of_forall_compl_eq_zero (s := {z | 1 ≤ Z.pos z}) fun y => Not.imp_symm (s _), integral_comp_pos,
    show comass _ = _ from integral_comp_pos fun ξ => Real.exp ξ * slide a (Z.pos z) ξ]
  rw [integral_const_mul] at this; linarith

omit [Riemann] in
theorem mean_series {b : ℝ → ℂ} (s : Summable b) (t : ℝ) :
    Tendsto (mean · fun z : Z => (Mode.plain t).e z * ∑' u, b u * Complex.exp (u * Z.pos z * I)) flat (𝓝 (b t)) := by
  have f := eventually_flat 0
  have n (u : ℝ) (z : Z) : ‖(Mode.plain t).e z * (b u * Complex.exp (u * Z.pos z * I))‖ = ‖b u‖ := by simp [Mode.plain_e, Complex.norm_exp]
  have := tendsto_tsum_of_dominated_convergence (g := fun u => if u = t then b u else 0) (s.norm.mul_left 1) (fun u => ?_)
    (f.mono fun w h u => h.norm_mean_le fun z => (n u z).le)
  · rw [tsum_ite_eq] at this
    refine this.congr' (f.mono fun w h => ?_)
    simp only [mean, ← tsum_mul_left]
    have := s.countable_support.to_subtype
    have e {g : ℝ → ℂ} (h : ∀ u, b u = 0 → g u = 0) : ∑' u, g u = ∑' u : support b, g u := (tsum_subtype_eq_of_support_subset fun u => mt (h u)).symm
    rw [e (by simp +contextual), integral_tsum_of_summable_integral_norm fun _ => h.integrable_mul (by fun_prop)]
    · exact congrArg _ (funext fun z => Eq.symm (e (by simp +contextual)))
    · simp only [norm_mul (w _ : ℂ), n, integral_mul_const]; exact (s.norm.subtype _).mul_left _
  simpa [← mean_const_mul, Mode.char, Mode.plain, mul_left_comm, eq_comm] using ((Mode.plain (Z := Z) u).tendsto_mean (.plain t)).const_mul (b u)

theorem Weights.j_tilde (J : Weights 𝓔 κ) (l : FiniteLoss κ) (d : ContDiff ℝ ∞ a) (k : HasCompactSupport a) (x : 𝓔.Tame A) (y : 𝓔.Tame B)
    (e : conv A B = fun z => a (Z.pos z)) (t : ℝ) : zetaOrder t * tilde a t = J.j (.plain t) * tilde a t := by
  have p : 0 ≤ a := fun ξ => by simpa [e] using (tame_conv x y).nonneg (Z.real ξ)
  have ex := e ▸ @explicit_le _ _ _ _ _ J.crosses l d k p
  obtain ⟨L, h⟩ := ex one_pos
  have s : Summable fun t => zetaOrder t * tilde a t := .of_norm <| by
    simpa [Complex.norm_exp] using (h (Z.real L) (by simp)).choose_spec.1.summable.norm
  let Y (z : Z) := ∑' t, zetaOrder t * tilde a t * Complex.exp (t * Z.pos z * I)
  have c : Continuous Y := continuous_tsum (by fun_prop) s.norm (by simp [Complex.norm_exp])
  have := continuous_W J.crosses (tame_conv x y)
  have m (t) : Tendsto (mean · fun z => ((Y z).re - W κ (conv A B) z : ℝ) * (Mode.plain t).e z) far (𝓝 (zetaOrder t * tilde a t - J.j (.plain t) * tilde a t)) := by
    have := ((mean_series (Z := Z) s t).mono_left far_le).sub (J.tendsto (.plain t) x y)
    rw [show (Mode.plain t).tr (conv A B) = _ from e ▸ tr_plain t a] at this
    refine this.congr' (((eventually_flat L).filter_mono far_le).mono fun w f => ?_)
    refine (f.mean_sub (V := fun z => _ * Y z) (by fun_prop) (by fun_prop)).symm.trans (congrArg (integral _) (funext fun z => ?_))
    rcases lt_or_ge (Z.pos z) L with l | l
    · simp [f.far l]
    obtain ⟨y, h, -⟩ := h z l
    simp only [Y, h.tsum_eq, Complex.ofReal_re, Complex.ofReal_sub]; ring
  have o := m 0
  simp only [Mode.plain_e, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one] at o
  refine sub_eq_zero.1 (tendsto_nhds_unique (m t) (mean_null (by fun_prop) (fun ε q => (ex q).imp fun L h z l => ?_) o ?_ (by simp [Mode.plain_e, Complex.norm_exp])))
  · obtain ⟨y, h, l⟩ := h z l
    simp only [Y, h.tsum_eq, Complex.ofReal_re]; linarith
  have : tilde a 0 = (∫ ξ, a ξ * Real.exp (2⁻¹ * ξ) : ℝ) := by simp [tilde, ← integral_complex_ofReal]
  simpa [Riemann.centre, this, Weights.m] using mul_nonneg J.m_one_nonneg (integral_nonneg (μ := volume) fun ξ => mul_nonneg (p ξ) (Real.exp_pos (2⁻¹ * ξ)).le)

theorem Weights.j_plain (J : Weights 𝓔 κ) (l : FiniteLoss κ) (t : ℝ) : J.j (.plain t) = zetaOrder t := by
  obtain ⟨β, ⟨b, -, -⟩, n⟩ := (Mode.plain t).exists_mollifierFilter 𝓔
  have n := left_ne_zero_of_mul n
  obtain ⟨a, d, k, p, o⟩ := exists_tilde t
  have y := (smooth b.1 (.of_continuous (d.continuous.comp' Z.continuous_pos) (hasCompactSupport_comp_pos k)) fun _ => p _).1
  obtain ⟨a₁, d, k, e₁, t₁⟩ := conv_plain (bdd b) d k
  obtain ⟨a₂, d, k, e₂, t₂⟩ := conv_plain (bdd b) d k
  exact mul_right_cancel₀ (by simp [t₂, t₁, n, o]) (J.j_tilde l d k b (e₁ ▸ y) e₂ t).symm

end GaussianFoundations.Zeros.Formula
