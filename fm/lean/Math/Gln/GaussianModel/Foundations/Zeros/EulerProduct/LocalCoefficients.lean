import Gln.GaussianModel.Foundations.Zeros.EulerProduct.ExplicitFormula
import Gln.GaussianModel.Foundations.Zeros.RiemannZeta.PrimeCounting

noncomputable section
namespace GaussianFoundations.Zeros
open Filter Topology Set MeasureTheory Metric ProbabilityTheory Zeta
open scoped ContDiff
variable {Z : Flow} {𝓔 : Energy Z} {κ : Measure Z} {S : Spectrum Z} {N : ℕ} {θ : ℕ → Z}

theorem Zeta.measure_le {μ ν : Measure ℝ} (f : ∀ {K}, IsCompact K → K ⊆ Ioi 0 → μ K < ⊤) (g : ∀ {K}, IsCompact K → K ⊆ Ioi 0 → ν K < ⊤)
    (e : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi 0 → ∫ ξ, φ ξ ∂μ = ∫ ξ, φ ξ ∂ν)
    {K} (c : IsCompact K) (p : K ⊆ Ioi 0) : μ K ≤ ν K := by
  obtain ⟨δ, δ₀, s⟩ := c.exists_cthickening_subset_open isOpen_Ioi p
  refine ge_of_tendsto (tendsto_measure_thickening_of_isClosed
    ⟨δ, δ₀, ((measure_mono (thickening_subset_cthickening δ K)).trans_lt (g c.cthickening s)).ne⟩ c.isClosed) (eventually_mem_nhdsWithin.mono fun r r₀ => ?_)
  obtain ⟨φ, d, k, s, m, one⟩ := exists_cutoff c (isOpen_Ioi.inter isOpen_thickening) (subset_inter p (self_subset_thickening r₀ K))
  rw [subset_inter_iff] at s
  refine ((integrable_right f d.continuous k s.1).measure_le_integral (.of_forall fun ξ => (m ξ).1) fun ξ n => (one ξ n).ge).trans ?_
  rw [e φ d k s.1]
  exact integral_le_measure (fun ξ _ => (m ξ).2) fun ξ n => (image_eq_zero_of_notMem_tsupport (n <| s.2 ·)).le

instance [Riemann] : IsFull := ⟨fun {Z _ κ S} h G => by
  have e (φ : ℝ → ℝ) (d : ContDiff ℝ ∞ φ) (c : HasCompactSupport φ) (p : tsupport φ ⊆ Ioi 0) : ∫ ξ, φ ξ ∂κ.map Z.pos = ∫ ξ, φ ξ ∂primeMeasure := by
    rw [integral_map (by fun_prop) d.continuous.aestronglyMeasurable]
    simpa [integral_complex_ofReal] using (explicit_irr h G one_mem_irr d c p).unique
      ((Riemann.explicit d c p).congr_fun fun t => by simp [← S.conj 1 (-t), S.zeta t])
  have u : Ioi (0 : ℝ) = ⋃ n : ℕ × ℕ, Icc (1 / (n.1 + 1) : ℝ) n.2 := subset_antisymm
    (fun ξ p => by obtain ⟨n, l⟩ := exists_nat_one_div_lt p.out; exact mem_iUnion.2 ⟨(n, ⌈ξ⌉₊), l.le, Nat.le_ceil ξ⟩)
    (iUnion_subset fun n ξ m => n.1.one_div_pos_of_nat.trans_le m.1)
  rw [Full, ← Measure.restrict_eq_self_of_ae_mem (s := Ioi 0) primeMeasure_ae_pos, u, Measure.restrict_iUnion_congr]
  intro n
  have p := (subset_iUnion _ n).trans u.ge
  have := isFiniteMeasure_restrict.2 (map_lt_top h isCompact_Icc p).ne
  refine Measure.ext_of_Iic _ _ fun x => ?_
  simp only [Measure.restrict_apply measurableSet_Iic]
  exact (measure_le (map_lt_top h) primeMeasure_lt_top e (isCompact_Icc.inter_left isClosed_Iic) (inter_subset_right.trans p)).antisymm
    (measure_le primeMeasure_lt_top (map_lt_top h) (e · · · · |>.symm) (isCompact_Icc.inter_left isClosed_Iic) (inter_subset_right.trans p))⟩

theorem Full.exists_local (full : Full κ) {χ : Z → ℂ} {d : ℝ} (m : Measurable χ) (b : ∀ z, ‖χ z‖ ≤ d) : ∃ a : ℝ → ℂ, Measurable a ∧ (∀ ξ, ‖a ξ‖ ≤ d) ∧
    ∀ f : ℝ → ℝ, Measurable f → Integrable f primeMeasure → f.support ⊆ Ioi 0 → ∫ z, f (Z.pos z) * χ z ∂κ = ∫ ξ, f ξ * a ξ ∂primeMeasure := by
  set μ := κ.restrict (Z.pos ⁻¹' Ioi 0)
  have P : MeasurePreserving Z.pos μ primeMeasure := ⟨Z.measurable_pos, (Measure.restrict_map Z.measurable_pos measurableSet_Ioi).symm.trans full⟩
  let ν := μ.withDensity fun z => ‖rampExponential 2 (Z.pos z)‖₊
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity (P.integrable_comp_of_integrable (integrable_expTestFunction_primeMeasure (s := 2) (by simp))).2.ne
  have ma : Measurable fun ξ => ∫ z, χ z ∂condDistrib id Z.pos ν ξ := m.stronglyMeasurable.integral_kernel.measurable
  refine ⟨_, ma, fun ξ => by simpa using norm_integral_le_of_norm_le_const (μ := condDistrib id Z.pos ν ξ) (.of_forall b), fun f mf i s => ?_⟩
  let g (ξ) : ℂ := (f ξ / ‖rampExponential 2 ξ‖ : ℝ)
  have mg : Measurable g := by fun_prop
  have cancel (ξ) (x : ℂ) : ‖rampExponential 2 ξ‖₊ • (g ξ * x) = f ξ * x := by
    rw [NNReal.smul_def, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, coe_nnnorm,
      mul_div_cancel_of_imp' (not_imp_not.1 fun n => by simpa [rampExponential] using s n)]
  have e (w : Z → ℂ) : ∫ z, f (Z.pos z) * w z ∂μ = ∫ z, g (Z.pos z) * w z ∂ν := by
    rw [integral_withDensity_eq_integral_smul (by fun_prop)]; simp only [cancel]
  have split := compProd_map_condDistrib (μ := ν) Z.measurable_pos.aemeasurable aemeasurable_id
  have mF : Measurable fun p : ℝ × Z => g p.1 * χ p.2 := by fun_prop
  have := Measure.integral_compProd (split ▸ (integrable_map_measure mF.aestronglyMeasurable (by fun_prop)).2
    ((integrable_withDensity_iff_integrable_smul (by fun_prop)).2 (by
      simp only [Function.comp, cancel]; exact (P.integrable_comp_of_integrable i).ofReal.mul_bdd m.aestronglyMeasurable (.of_forall b))) :
    Integrable _ (ν.map Z.pos ⊗ₘ condDistrib id Z.pos ν))
  simp only [integral_const_mul, split] at this
  rw [integral_map (by fun_prop) mF.aestronglyMeasurable, integral_map (by fun_prop) (mg.fun_mul ma).aestronglyMeasurable] at this
  rw [← P.map_eq, integral_map (by fun_prop) (mf.complex_ofReal.fun_mul ma).aestronglyMeasurable, e, ← this, ← e]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun z n => by simp [not_not.1 (n <| s ·)]).symm

theorem exists_obeys [Riemann] (h : 𝓔.Crosses κ) (G : S.Gives 𝓔) (int : S.Integral) (frob : Frobenius κ N θ) (σ : URep Z)
    {ι : Type} [Fintype ι] {χ : ι → Z → ℂ} (irr : ∀ i, χ i ∈ Irr Z) (sum : σ.char = ∑ i, χ i) :
    ∃ a n, Obeys a σ.dim (∫ g, σ.char g ∂haar Z) n ∧ (∀ t, n t = ∑ i, S.m (χ i) (-t)) ∧
      ∀ p : ℕ, p.Prime → N ≤ p → ∀ j : ℕ, 0 < j → a (j * Real.log p) = σ.char (θ p ^ j) := by
  have full := IsFull.out h G
  obtain ⟨a, ma, le, e⟩ := full.exists_local σ.continuous_char.measurable σ.norm_char_le
  choose n hn using int
  refine ⟨a, fun t => ∑ i, n (χ i) (-t), ⟨ma, le, ?_, fun {φ} d c p => ?_⟩, by simp [hn], fun p hp l j j₀ => ?_⟩
  · simpa [← hn, Finset.sum_div] using summable_sum (s := .univ) fun i _ => (S.summable (χ i)).comp_injective neg_injective
  · have k (i) := Irr.continuous (irr i)
    rw [← e φ d.continuous.measurable (integrable_right primeMeasure_lt_top d.continuous c p) ((subset_tsupport _).trans p)]
    convert hasSum_sum (s := .univ) fun i _ => explicit_irr h G (irr i) d c p using 1
    · simp [hn, Finset.sum_mul]
    simp only [sum, Finset.sum_apply, Finset.mul_sum, Finset.sum_sub_distrib]
    rw [integral_finsetSum _ fun i _ => integrable_haar (by fun_prop), Finset.sum_mul, integral_finsetSum _ fun i _ => ?_]
    exact integrable_crosses h (by have := d.continuous; fun_prop) ((hasCompactSupport_comp_pos c).comp_left Complex.ofReal_zero).mul_right
      fun z m => p (tsupport_pos φ (tsupport_comp_subset Complex.ofReal_zero _ (tsupport_mul_subset_left m)))
  obtain ⟨pos, big⟩ := frob p hp l
  have l₀ := hp.log_pos
  have right : {j * Real.log p} ⊆ Ioi 0 := by simp; positivity
  have atom := primeMeasure_log (pow_ne_zero j hp.ne_zero)
  rw [Nat.cast_pow, Real.log_pow, ArithmeticFunction.vonMangoldt_apply_pow j₀.ne', ArithmeticFunction.vonMangoldt_apply_prime hp] at atom
  have slice := atom
  rw [← full, Measure.restrict_eq_self _ right, Measure.map_apply Z.measurable_pos (.singleton _)] at slice
  have ms : MeasurableSet {z | Z.pos z = j * Real.log p ∧ σ.char z = σ.char (θ p ^ j)} :=
    ((isClosed_eq Z.continuous_pos continuous_const).and (isClosed_eq σ.continuous_char continuous_const)).measurableSet
  have ae := ae_eq_of_subset_of_measure_ge (μ := κ) (t := Z.pos ⁻¹' {j * Real.log p}) (fun _ m => m.1)
    (slice.le.trans ((big j j₀).trans (measure_mono fun z m => by
      obtain ⟨g, rfl⟩ := isConj_iff.1 m
      exact ⟨by simp [pos], by rw [σ.char_comm]; simp⟩))) ms.nullMeasurableSet (by simp [slice])
  have := e (({j * Real.log p} : Set ℝ).indicator fun _ => 1) (measurable_const.indicator (.singleton _))
    ((integrableOn_const (by simp [atom])).integrable_indicator (.singleton _)) (support_indicator_subset.trans right)
  rw [integral_congr_ae (g := (Z.pos ⁻¹' {j * Real.log p}).indicator fun _ => σ.char (θ p ^ j)) (ae.mem_iff.mono fun z m => ?_),
    integral_congr_ae (μ := primeMeasure) (g := ({j * Real.log p} : Set ℝ).indicator fun _ => a (j * Real.log p)) (.of_forall fun ξ => ?_),
    integral_indicator_const _ (.singleton _), integral_indicator_const _ (Z.measurable_pos (.singleton _)), Measure.real, Measure.real, atom, slice] at this
  · exact (smul_right_injective ℂ (by simpa [l₀.le] using l₀.ne') this).symm
  · by_cases e : ξ = j * Real.log p <;> simp [e]
  · by_cases e : Z.pos z = j * Real.log p
    · simp [e, (m.2 e).2]
    · simp [e]

end GaussianFoundations.Zeros
