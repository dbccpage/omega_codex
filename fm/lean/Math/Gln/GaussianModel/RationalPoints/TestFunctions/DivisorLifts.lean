import Gln.GaussianModel.RationalPoints.TestFunctions.IdealsAndIdempotents

noncomputable section
namespace GaussianFoundations.Zeros.Spectrum
open Filter Topology MeasureTheory Set Points Tests
open scoped RealInnerProductSpace
variable {Z : Flow} {S : Spectrum Z} {ε : ℝ}

structure Lifts (S : Spectrum Z) (V : Submodule ℝ S.N) (D : S.N → Z → ℝ) : Prop where
  divisor (x) : S.Divisor (D x)
  classOf {x} : x ∈ V → S.classOf (D x) = x
  smul {c : ℝ} (x) : 0 ≤ c → D (c • x) = c • D x
  converges (x) : Converges (𝓝 x) D (D x)

theorem exists_test_half (lie : Z.Lie) (x : S.N) : ∃ f, Test f ∧ S.cls f = x.val ∧ ∀ᶠ ξ in atBot, ∀ z, Z.pos z ≤ ξ → f z = 0 := by
  obtain ⟨s, sub, c⟩ := exists_closed x.support
  obtain ⟨f, -, t, v, e⟩ := exists_cls_eq_trunc c
  obtain ⟨y, m, q⟩ := x.real s
  rw [show x.val = S.cls f * y from funext fun π => by
    by_cases n : π ∈ s; exacts [by simp [e, trunc_apply, n, q], by simp [e, trunc_apply, n, N.mem_block sub π n]]]
  clear q
  induction m using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨u, rfl⟩ := h
    exact ⟨_, ((t lie).shift u).smul (√(Z.exp u))⁻¹, by rw [cls_smul, cls_shift (t lie), inv_smul_smul₀ (sqrt_exp_pos u).ne'],
      (eventually_lt_atBot (Z.pos u)).mono fun ξ l z k => mul_eq_zero_of_right _ (v _ (by simp; linarith))⟩
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ a b =>
    obtain ⟨g, t, e, v⟩ := a; obtain ⟨g', t', e', v'⟩ := b
    exact ⟨_, t.add t', by rw [cls_add t t', e, e', mul_add], (v.and v').mono fun _ h z l => by simp [h.1 z l, h.2 z l]⟩
  | smul c _ _ a => obtain ⟨g, t, e, v⟩ := a; exact ⟨_, t.smul c, by simp [e], v.mono fun _ h z l => by simp [h z l]⟩

theorem exists_lifts (lie : Z.Lie) (V : Submodule ℝ S.N) [FiniteDimensional ℝ V] :
    ∃ D C ξ, S.Lifts V D ∧ ∀ x, Rules.mass (D x) ≤ C * ‖x‖ ∧ ∀ z, Z.pos z ≤ ξ → D x z = 0 := by
  let b := stdOrthonormalBasis ℝ V
  choose f t e v using fun i => exists_test_half lie (b i).1
  obtain ⟨ξ, v⟩ := (eventually_all.2 v).exists
  choose A p a using fun i => (t i).rough.le
  obtain ⟨R, s, pr, r⟩ := S.exists_principal_right (ξ - 5)
  have fin (i) := FinTest.of_eq (t i) (e i)
  have le (x : S.N) (z) : |(∑ i, ⟪(b i).1, x⟫ • f i) z| ≤ (‖x‖ • (∑ i, A i) • R) z := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    refine norm_sum_le_of_le (E := ℝ) _ fun i _ => norm_mul_le_of_le ((norm_inner_le_norm _ _).trans (by simp [Submodule.norm_coe])) ?_
    rcases le_total (Z.pos z) ξ with l | l
    · simpa [v i z l] using mul_nonneg (p i) (s.nonneg z)
    · exact (a i z).trans (mul_le_mul_of_nonneg_left ((r z).2 (by linarith)) (p i))
  replace pr := pr.smul (∑ i, A i)
  have sum (x : S.N) : S.FinTest (∑ i, ⟪(b i).1, x⟫ • f i) := .sum fun i _ => (fin i).smul _
  refine ⟨fun x => ∑ i, ⟪(b i).1, x⟫ • f i + ‖x‖ • (∑ i, A i) • R, 2 * Rules.mass ((∑ i, A i) • R), ξ - 5,
    ⟨fun x => ⟨(sum x).add (pr.smul _).fin, fun z => neg_le_iff_add_nonneg.1 (neg_le_of_abs_le (le x z))⟩, fun {x} m => ?_, fun x p => ?_,
      fun x => (Converges.sum fun i _ => (Converges.const (t i)).smul (tendsto_const_nhds.inner tendsto_id)).add ((Converges.const pr.1).smul tendsto_norm)⟩,
    fun x => ⟨?_, fun z l => by simp [(r z).1 l, fun i => v i z (by linarith)]⟩⟩
  · rw [classOf_add (sum x) (pr.smul _).fin, (pr.smul _).classOf, classOf_sum fun i _ => (fin i).smul _]
    simpa [classOf_smul (fin _), fun i => N.ext ((fin i).val_classOf.trans (e i))] using congrArg Subtype.val (b.sum_repr' ⟨x, m⟩)
  · simp only [inner_smul_right, norm_smul_of_nonneg p, mul_smul, smul_add, Finset.smul_sum]
  · have : Rules.mass _ ≤ Rules.mass _ := integral_mono (sum x).1.integrable (pr.smul _).1.integrable fun z => le_of_abs_le (le x z)
    grw [(sum x).1.mass_add (pr.smul _).1, this, Rules.mass_smul]; linarith

theorem exists_lifts_high [S.Growth] (V : Submodule ℝ S.N) [FiniteDimensional ℝ V] (ξ : ℝ) (pos : 0 < ε) :
    ∃ D, S.Lifts V D ∧ ∀ x, Rules.mass (D x) ≤ ε * ‖x‖ ∧ ∀ z, Z.pos z ≤ ξ → D x z = 0 := by
  obtain ⟨u, -, one⟩ := N.exists_central V
  obtain ⟨D, C, η, h, k⟩ := exists_lifts (Growth.lie S) u.ideal
  obtain ⟨t, l, small⟩ := ((eventually_ge_atTop (ξ - η)).and
    ((Real.tendsto_exp_neg_atTop_nhds_zero.sqrt.const_mul C).eventually_le_const (u := ε) (by simpa))).exists
  refine ⟨fun x => Z.shift (Z.real t) (D (N.shift (Z.real (-t)) x)), ⟨fun x => (h.divisor _).shift _, fun {x} m => ?_, fun x p => ?_,
    fun x => ((h.converges _).comp ((N.shift _).continuous.tendsto x)).shift tendsto_const_nhds⟩, fun x => ⟨?_, fun z q => (k _).2 _ (by simp; linarith)⟩⟩
  · rw [classOf_shift (h.divisor _).fin, h.classOf (x := N.shift _ x) (Submodule.smul_mem _ _ (N.rot_mem_ideal ⟨x, one x m⟩ _))]
    simp [N.shift_shift, Z.real_neg]
  · rw [map_smul, h.smul _ p, Flow.shift_smul]
  · grw [Rules.mass_shift, (k _).1, N.norm_shift, Z.exp_real, ← mul_assoc, small]

theorem exists_lifts_low [S.Growth] (V : Submodule ℝ S.N) [FiniteDimensional ℝ V] (ξ : ℝ) (pos : 0 < ε) :
    ∃ D, S.Lifts V D ∧ ∀ x, Rules.comass (D x) ≤ ε * ‖x‖ ∧ ∀ z, ξ ≤ Z.pos z → D x z = 0 := by
  obtain ⟨D, h, k⟩ := exists_lifts_high (V.map (⟨⟨star, star_add⟩, by simp⟩ : S.N →ₗ[ℝ] S.N)) (-ξ) pos
  exact ⟨fun x => Z.adj (D (star x)), ⟨fun x => (h.divisor _).adj,
    fun {x} m => by rw [classOf_adj (h.divisor _).fin, h.classOf (x := star x) ⟨x, m, rfl⟩, star_star],
    fun x p => by rw [star_smul, star_trivial, h.smul _ p]; exact transpose_smul ..,
    fun x => ((h.converges _).comp (continuous_star.tendsto x)).adj⟩,
    fun x => ⟨by simpa using (k (star x)).1, fun z l => mul_eq_zero_of_right _ ((k _).2 _ (by simpa))⟩⟩

theorem exists_divisor_low [S.Growth] (x : S.N) (ξ : ℝ) (pos : 0 < ε) :
    ∃ ψ, S.Divisor ψ ∧ S.classOf ψ = x ∧ Rules.comass ψ ≤ ε ∧ ∀ z, ξ ≤ Z.pos z → ψ z = 0 :=
  let ⟨δ, p, l⟩ := exists_pos_mul_lt pos ‖x‖; let ⟨D, h, k⟩ := exists_lifts_low x.ideal ξ p
  ⟨D x, h.divisor x, h.classOf x.self_mem_ideal, (k x).1.trans (by linarith), (k x).2⟩

theorem exists_divisor_high [S.Growth] (x : S.N) (ξ : ℝ) (pos : 0 < ε) :
    ∃ ψ, S.Divisor ψ ∧ S.classOf ψ = x ∧ Rules.mass ψ ≤ ε ∧ ∀ z, Z.pos z ≤ ξ → ψ z = 0 :=
  let ⟨δ, p, l⟩ := exists_pos_mul_lt pos ‖x‖; let ⟨D, h, k⟩ := exists_lifts_high x.ideal ξ p
  ⟨D x, h.divisor x, h.classOf x.self_mem_ideal, (k x).1.trans (by linarith), (k x).2⟩

end GaussianFoundations.Zeros.Spectrum
