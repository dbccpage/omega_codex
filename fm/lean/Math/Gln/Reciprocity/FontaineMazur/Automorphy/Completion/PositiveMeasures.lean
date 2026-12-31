import Gln.Reciprocity.FontaineMazur.Automorphy.Completion.PlaceMeasure
import Gln.Reciprocity.FontaineMazur.Zeros.Spectrum.Pairing
import Gln.Reciprocity.FontaineMazur.Cover.Divisor.TestFunctions

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ContDiff CompactlySupported

namespace FontaineMazurTheory.Automorphy.Completion

open Zeros Zeros.Spectrum
open Cover (Form FrobeniusLaw)

variable {K : Type} [Group K] [SheetGroup K] {Q : Form K} {law : FrobeniusLaw K} {D w : ℝ → ℝ} {e : K → ℝ}

theorem exists_norm_le_sheet {X : Type} [NormedAddCommGroup X] {f : K → X} (hf : Continuous f) : ∃ C, ∀ k, ‖f k‖ ≤ C :=
  hf.bounded_above_of_compact_support (.of_compactSpace f)

theorem integrable_of_sheet {X : Type} [NormedAddCommGroup X] {f : K → X} (hf : Continuous f) (μ : Measure K)
    [IsFiniteMeasure μ] : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace f)

theorem integrable_mul_kernel {𝕜 : Type} [RCLike 𝕜] {μ : Measure ℝ} {g : ℝ → 𝕜} {f : K → 𝕜} (σ : Kernel ℝ K) [IsMarkovKernel σ]
    (hg : Integrable g μ) (hf : Continuous f) : Integrable (fun u => g u * ∫ k, f k ∂σ u) μ := by
  obtain ⟨C, hC⟩ := exists_norm_le_sheet hf
  exact hg.mul_bdd (c := C) hf.stronglyMeasurable.integral_kernel.aestronglyMeasurable
    (.of_forall fun u => by simpa using norm_integral_le_of_norm_le_const (μ := σ u) (.of_forall hC))

private theorem exists_measure (sees : SeesPrimes Q law) (hw : ContDiff ℝ ∞ w) (w0 : 0 ≤ w) (zero : w 0 = 0) :
    ∃ M : Measure (ℝ × K), IsFiniteMeasureOnCompacts M ∧ ∀ D e, Weil.IsTest D → IsSmoothInEntries e →
      Integrable (fun x => D x.1 * e x.2) M ∧ atOne Q e (w * D) = ∫ x, D x.1 * e x.2 ∂M := by
  let J : C_c(ℝ × K, ℝ) →ₗ[ℝ] Pt K → ℝ :=
    ⟨⟨fun f x => w x.u * f (x.u, x.sheet), fun f g => by ext; simp [mul_add]⟩, fun c f => by ext; simp [mul_left_comm]⟩
  let T : Submodule ℝ (Pt K → ℝ) := ⟨⟨⟨{D | Cover.IsTest D}, Cover.IsTest.add⟩, Cover.IsTest.zero⟩, fun c _ h => Cover.IsTest.smul h c⟩
  let F : C_c(ℝ × K, ℝ) →ₗ.[ℝ] ℝ := ⟨T.comap J,
    ⟨fun f => Q (J f) 1, fun f g => by simpa using Q.map_add f.2 g.2 1⟩, fun c f => by simpa using Q.map_smul f.2 c 1⟩
  have prod {D e} (hD : Weil.IsTest D) (he : IsSmoothInEntries e) :
      ∃ f : F.domain, J f = outer (w * D) e ∧ ⇑f.1 = fun x : ℝ × K => D x.1 * e x.2 := by
    let f : C_c(ℝ × K, ℝ) := ⟨⟨fun x => D x.1 * e x.2, hD.continuous.fst'.mul he.continuous.snd'⟩,
      .intro (hD.2.prod isCompact_univ) fun x hx => mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport (by simpa using hx)) _⟩
    have eq : J f = outer (w * D) e := funext fun x => (mul_assoc ..).symm
    exact ⟨⟨f, show Cover.IsTest (J f) from eq ▸ isTest_outer (hD.mul_left hw) he⟩, eq, rfl⟩
  obtain ⟨g, eq, pos⟩ := riesz_extension
    ⟨⟨⟨{f | ∀ x, 0 ≤ f x}, fun h h' x => add_nonneg (h x) (h' x)⟩, fun _ => le_rfl⟩, fun c _ h x => mul_nonneg c.2 (h x)⟩ F
    (fun f hf => sees.nonneg f.2 (fun x => mul_nonneg (w0 _) (hf _)) (mul_eq_zero_of_left zero _)) fun y => by
      obtain ⟨C, hC⟩ := (map_continuous y).bounded_above_of_compact_support y.hasCompactSupport
      obtain ⟨D, hD, D0, le⟩ := Weil.exists_test_ge (D := (Prod.fst '' tsupport y).indicator fun _ => C) (C := C)
        (.intro (y.hasCompactSupport.image continuous_fst) fun u hu => indicator_of_notMem hu _)
        (indicator_le_self' fun _ _ => (norm_nonneg _).trans (hC (0, 1)))
      obtain ⟨f, -, hf⟩ := prod hD .one
      refine ⟨f, fun x => ?_⟩
      change 0 ≤ f.1 x + y x
      simp only [hf, Pi.one_apply, mul_one]
      by_cases hx : x ∈ tsupport y
      · linarith [(indicator_of_mem (mem_image_of_mem Prod.fst hx) _).ge.trans (le x.1), (abs_le.1 (hC x)).1]
      · simpa [image_eq_zero_of_notMem_tsupport hx] using D0 x.1
  refine ⟨RealRMK.rieszMeasure (.mk₀ g pos), inferInstance, fun D e hD he => ?_⟩
  obtain ⟨f, h1, h2⟩ := prod hD he
  rw [← h2, atOne, ← h1]
  exact ⟨f.1.integrable, ((RealRMK.integral_rieszMeasure _ f.1).trans (eq f)).symm⟩

private theorem exists_kernel_aux (sees : SeesPrimes Q law) : ∃ σ : Kernel ℝ K, IsMarkovKernel σ ∧
    ∀ D e, Weil.IsTest D → IsSmoothInEntries e → D =ᶠ[𝓝 0] 0 → atOne Q e D = ∫ u, D u * ∫ k, e k ∂σ u ∂weilMeasure := by
  let w (u : ℝ) := u ^ 2 * exp (-u ^ 2 - 3)
  have hw : ContDiff ℝ ∞ w := by fun_prop
  have w0 (u) : 0 ≤ w u := by positivity
  have int : Integrable w weilMeasure := (integrable_peak one_lt_two).mono' (by fun_prop) <| .of_forall fun u => by
    rw [norm_of_nonneg (w0 u), show w u = |u| * (|u| * exp (-u ^ 2 - 3)) by simp [w, ← mul_assoc, sq]]
    gcongr
    grw [show |u| ≤ exp |u| by linarith [add_one_le_exp |u|], ← exp_add, peak, exp_le_exp]
    have : -2 * |u| ≤ -2 * max u 0 + min u 0 := by clear * -; grind
    nlinarith [sq_nonneg (|u| - 3 / 2), sq_abs u]
  obtain ⟨M, _, hM⟩ := exists_measure sees hw w0 (by simp [w])
  have finite := isFiniteMeasure_withDensity_ofReal int.2
  have : IsFiniteMeasureOnCompacts M.fst := ⟨fun s hs => by
    rw [Measure.fst_apply hs.measurableSet, ← prod_univ]; exact (hs.prod isCompact_univ).measure_lt_top⟩
  have dens := integral_withDensity_ofReal (X := ℝ) (μ := weilMeasure) hw.continuous.measurable (.of_forall w0)
  have fst : M.fst = weilMeasure.withDensity fun u => .ofReal (w u) := measure_eq_of_test fun D hD => by
    have := (hM D 1 hD .one).2
    rw [atOne_one _ (hD.mul_left hw), pairing_eq_integral (hD.mul_left hw) (by simp [w])] at this
    rw [dens, Measure.fst, integral_map (by fun_prop) hD.continuous.aestronglyMeasurable]
    simpa using this.symm
  have : IsFiniteMeasure M := ⟨by rw [← Measure.fst_univ, fst]; exact finite.1⟩
  refine ⟨M.condKernel, inferInstance, fun D e hD he zero => ?_⟩
  obtain ⟨E, hE, rfl⟩ : ∃ E, Weil.IsTest E ∧ w * E = D := by
    refine ⟨D / w, ⟨contDiff_iff_contDiffAt.2 fun u => ?_, hD.2.mono fun u h e => h (by simp [e])⟩, funext fun u => ?_⟩ <;>
      rcases eq_or_ne u 0 with rfl | hu
    · exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq (zero.mono fun u h => by simp [h])
    · exact hD.1.contDiffAt.div hw.contDiffAt (by positivity)
    · simp [zero.eq_of_nhds]
    · exact mul_div_cancel₀ _ (by positivity)
  obtain ⟨h1, h2⟩ := hM E e hE he
  rw [h2, ← Measure.integral_condKernel h1, fst, dens]
  simp [integral_const_mul, mul_assoc]

variable (Q) in
def Disintegrates (σ : Kernel ℝ K) : Prop :=
  ∀ D e, Weil.IsTest D → IsSmoothInEntries e → D 0 = 0 → atOne Q e D = ∫ u, D u * ∫ k, e k ∂σ u ∂weilMeasure

theorem exists_kernel (sees : SeesPrimes Q law) : ∃ σ : Kernel ℝ K, IsMarkovKernel σ ∧ Disintegrates Q σ := by
  obtain ⟨σ, markov, away⟩ := exists_kernel_aux sees
  suffices le : ∀ D e, Weil.IsTest D → IsSmoothInEntries e → D 0 = 0 → atOne Q e D ≤ ∫ u, D u * ∫ k, e k ∂σ u ∂weilMeasure by
    refine ⟨σ, markov, fun D e hD he zero => (le D e hD he zero).antisymm ?_⟩
    simpa [(isTestLinear_atOne Q he).neg hD, integral_neg] using le (-D) e hD.neg he (by simpa)
  intro D e hD he zero
  obtain ⟨χ, hχ, lim⟩ := exists_shrinking 0
  obtain ⟨X, hX, X0, big⟩ := Weil.exists_test_ge (D := (tsupport D).indicator 1) (C := 1)
    (.intro hD.2 fun u hu => indicator_of_notMem hu _) (indicator_le_self' fun _ _ => zero_le_one)
  have sq : IsSmoothInEntries fun k => (e k - e 1) ^ 2 := he.comp (F := fun x => (x - e 1) ^ 2) (by fun_prop)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt hε (atOne Q (fun k => (e k - e 1) ^ 2) X)
  let E := e 1 • D + η⁻¹ • (D * D)
  have hE : Weil.IsTest E := (hD.smul _).add ((hD.mul hD).smul _)
  have E0 : E 0 = 0 := by simp [E, zero]
  have int {D} (hD : Weil.IsTest D) (zero) := integrable_mul_kernel σ (integrable_test hD zero) he.continuous
  have t := ((lim _ _ (integrable_test hE E0)).sub (lim _ _ (int hD zero))).const_add
    ((∫ u, D u * ∫ k, e k ∂σ u ∂weilMeasure) + ε)
  simp only [E0, zero, zero_mul, mul_zero, sub_zero, add_zero] at t
  refine ge_of_tendsto' t fun n => ?_
  obtain ⟨test, mem, one⟩ := hχ n
  have h1 := away (D - χ n * D) e (hD.sub (test.mul hD)) he (one.mono fun u h => by simp [h])
  simp only [Pi.sub_apply, sub_mul] at h1
  rw [(isTestLinear_atOne Q he).sub hD (test.mul hD), integral_sub (int hD zero) (int (test.mul hD) (by simp [zero]))] at h1
  have t1 := isTest_outer hX sq
  have t2 := isTest_outer (test.mul hD) he
  have t3 := isTest_outer (K := K) (test.mul hE) .one
  have h2 := sees.nonneg ((isTest_add_smul t1 t2 η (-1)).add t3) (fun x => by
    change 0 ≤ η * (X x.u * (e x.sheet - e 1) ^ 2) + -1 * (χ n x.u * D x.u * e x.sheet) +
      χ n x.u * (e 1 * D x.u + η⁻¹ * (D x.u * D x.u)) * 1
    by_cases hx : x.u ∈ tsupport D
    · have le : χ n x.u ≤ X x.u := (mem _).2.trans (by simpa [hx] using big x.u)
      have am : 0 ≤ η * (e x.sheet - e 1) ^ 2 - D x.u * (e x.sheet - e 1) + η⁻¹ * (D x.u * D x.u) :=
        (by positivity : 0 ≤ η⁻¹ * ((η * (e x.sheet - e 1) - D x.u / 2) ^ 2 + 3 / 4 * D x.u ^ 2)).trans_eq (by field_simp; ring)
      grw [← le]
      linarith [mul_nonneg (mem x.u).1 am]
    · simpa [image_eq_zero_of_notMem_tsupport hx] using mul_nonneg hη.le (mul_nonneg (X0 x.u) (sq_nonneg (e x.sheet - e 1))))
    (by simp [outer, zero, E0])
  rw [Q.map_add (isTest_add_smul t1 t2 _ _) t3, map_add_smul Q t1 t2, ← atOne, ← atOne, ← atOne, atOne_one _ (test.mul hE),
    pairing_eq_integral (test.mul hE) (by simp [E0])] at h2
  simp only [Pi.mul_apply, mul_assoc] at h1 h2
  linarith

variable {σ : Kernel ℝ K} [IsMarkovKernel σ] {p j : ℕ}

theorem Disintegrates.complexPairing_eq (h : Disintegrates Q σ) {D : ℝ → ℂ} {e : K → ℂ} (hD : IsComplexTest D)
    (he : IsSmoothInEntries e) (zero : D 0 = 0) : complexPairing Q e D = ∫ u, D u * ∫ k, e k ∂σ u ∂weilMeasure := by
  have e1 : IsSmoothInEntries fun k => (e k).re := he.comp Complex.reCLM.contDiff
  have e2 : IsSmoothInEntries fun k => (e k).im := he.comp Complex.imCLM.contDiff
  have re {D} (hD : IsComplexTest D) (zero : D 0 = 0) : Q (reOuter D e) 1 = (∫ u, D u * ∫ k, e k ∂σ u ∂weilMeasure).re := by
    have im : Weil.IsTest fun u => (D u).im := by simpa using (hD.smul (-.I)).re
    have int : Integrable D weilMeasure := by simpa [zero] using integrable_sub_peak (contDiff_infty.1 hD.1 1) hD.2
    rw [show reOuter D e = (1 : ℝ) • outer (fun u => (D u).re) (fun k => (e k).re) +
        (-1 : ℝ) • outer (fun u => (D u).im) fun k => (e k).im by ext; simp [reOuter, outer, sub_eq_add_neg],
      map_add_smul Q (isTest_outer hD.re e1) (isTest_outer im e2), ← atOne, ← atOne, h _ _ hD.re e1 (by simp [zero]),
      h _ _ im e2 (by simp [zero]), one_mul, neg_one_mul, ← sub_eq_add_neg]
    refine (integral_sub (integrable_mul_kernel σ int.re e1.continuous) (integrable_mul_kernel σ int.im e2.continuous)).symm.trans
      (.trans (integral_congr_ae (.of_forall fun u => ?_)) (integral_re (integrable_mul_kernel σ int he.continuous)))
    have := integrable_of_sheet he.continuous (σ u)
    simp only [RCLike.mul_re, ← integral_re this, ← integral_im this]; rfl
  refine eq_of_re_mul fun z => ?_
  rw [re_mul_complexPairing Q hD he, re (hD.smul z) (by simp [zero]), ← integral_const_mul]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

private theorem Disintegrates.le_good (h : Disintegrates Q σ) (sees : SeesPrimes Q law) (hp : p.Prime) (he : IsSmoothInEntries e)
    (e0 : 0 ≤ e) (j : ℕ) : ∫ g, e (g ^ (j + 1)) ∂law.measure p ≤ ∫ k, e k ∂σ (log (p ^ (j + 1) : ℕ)) := by
  have pos : 0 < log (p ^ (j + 1) : ℕ) := log_pos (Nat.one_lt_cast.2 (Nat.one_lt_pow (by simp) hp.one_lt))
  obtain ⟨χ, hχ, lim⟩ := exists_shrinking (log (p ^ (j + 1) : ℕ))
  obtain ⟨D, hD, D0, zero, one⟩ : ∃ D, Weil.IsTest D ∧ 0 ≤ D ∧ D 0 = 0 ∧ D (log (p ^ (j + 1) : ℕ)) = 1 :=
    ⟨_, Weil.isTest_plateau pos _ _, Weil.plateau_nonneg pos pos.le, Weil.plateau_of_le pos pos.le le_rfl,
      Weil.plateau_eq_one pos (zero_add _).le le_rfl⟩
  have t := lim _ _ (integrable_mul_kernel σ (integrable_test hD zero) he.continuous)
  rw [weilMeasure_log (pow_pos hp.pos _), ArithmeticFunction.vonMangoldt_apply_pow (by simp),
    ArithmeticFunction.vonMangoldt_apply_prime hp, one, one_mul] at t
  refine le_of_mul_le_mul_left (ge_of_tendsto' t fun n => ?_) (log_pos (mod_cast hp.one_lt))
  obtain ⟨test, mem, near⟩ := hχ n
  have nonneg (u) : 0 ≤ (χ n * D) u := mul_nonneg (mem u).1 (D0 u)
  have int (f : K → K) : 0 ≤ ∫ g, e (f g) ∂law.measure p := integral_nonneg fun g => e0 (f g)
  have le := sees.sum_le (test.mul hD) nonneg he e0 (by simp [zero]) (s := {p}) (by simpa) (j + 1)
  rw [h _ _ (test.mul hD) he (by simp [zero]), Finset.sum_singleton, Finset.sum_range_succ] at le
  simp only [← mul_assoc]
  refine le_trans (le_add_of_nonneg_of_le (Finset.sum_nonneg fun i _ => ?_) ?_) le
  · exact mul_nonneg (log_natCast_nonneg p) (add_nonneg (mul_nonneg (nonneg _) (int _))
      (mul_nonneg (div_nonneg (nonneg _) (Nat.cast_nonneg _)) (int _)))
  · refine mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg ?_ (mul_nonneg (div_nonneg (nonneg _) (Nat.cast_nonneg _)) (int _)))
      (log_natCast_nonneg p)
    rw [Pi.mul_apply, near.eq_of_nhds, one]; simp

theorem Disintegrates.good (h : Disintegrates Q σ) (sees : SeesPrimes Q law) (hp : law.Good p) {e : K → ℂ} (he : IsSmoothInEntries e)
    (j : ℕ) : ∫ k, e k ∂σ (log (p ^ (j + 1) : ℕ)) = ∫ g, e (g ^ (j + 1)) ∂law.measure p := by
  have : IsProbabilityMeasure (law.measure p) := ⟨(law.measure_univ p).trans (if_pos hp)⟩
  have mean (μ : Measure K) [IsProbabilityMeasure μ] {f : K → ℂ} (hf : Continuous f) (z : ℂ) (C : ℝ) :
      ∫ k, (z * f k).re + C ∂μ = (z * ∫ k, f k ∂μ).re + C := by
    rw [integral_add (integrable_of_sheet (by fun_prop) μ) (integrable_const C), ← integral_const_mul]
    exact congrArg₂ _ (integral_re ((integrable_of_sheet hf μ).const_mul z)) (by simp)
  have cont := he.continuous
  have le (z : ℂ) : (z * ∫ g, e (g ^ (j + 1)) ∂law.measure p).re ≤ (z * ∫ k, e k ∂σ (log (p ^ (j + 1) : ℕ))).re := by
    obtain ⟨C, hC⟩ := exists_norm_le_sheet (f := fun k => (z * e k).re) (by fun_prop)
    have := h.le_good sees hp.1 (he.comp (F := fun x => (z * x).re + C)
      ((Complex.reCLM.contDiff.comp (contDiff_const.mul contDiff_id)).add contDiff_const))
      (fun k => neg_le_iff_add_nonneg.1 (abs_le.1 (hC k)).1) j
    rwa [mean _ (by fun_prop), mean _ cont, add_le_add_iff_right] at this
  exact eq_of_re_mul fun z => le_antisymm (by simpa only [neg_mul, Complex.neg_re, neg_le_neg_iff] using le (-z)) (le z)

end FontaineMazurTheory.Automorphy.Completion
