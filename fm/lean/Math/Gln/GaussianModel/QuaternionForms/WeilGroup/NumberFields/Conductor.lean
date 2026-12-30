import Gln.GaussianModel.QuaternionForms.WeilGroup.NumberFields.AtomAtZero
import Gln.GaussianModel.QuaternionForms.WeilGroup.NumberFields.DedekindZetaZeros
import Gln.GaussianModel.QuaternionForms.Cone.Theorems
import Gln.GaussianModel.Foundations.Motives.Conductors.CrossingMeasures
import Gln.GaussianModel.Foundations.SlidingFunctions.Consequences.ExplicitFormulas

noncomputable section
namespace QuaternionForms.Weil.Numbers
open GaussianFoundations Motives Conductors Statement Zeros Zeta Filter Topology Set MeasureTheory Cone Metric MulAction
open scoped ContDiff
variable {Z : Flow} {𝓔 : Energy Z} {κ : Measure Z} {S : Zeros.Spectrum Z} {f : Z → ℝ} {γ : Z →ₜ* GalQ}

theorem integrable_peak (h : IsCrossing κ S) (c : Continuous f) {M} (le : ∀ z, ‖f z‖ ≤ M) (one : 1 ∉ tsupport f) :
    Integrable (fun z => peak 4 (Z.pos z) * f z) κ := by
  obtain ⟨𝓔, k, -⟩ := h.energy
  have a : Integrable (fun z => rampExponential 2 (Z.pos z)) κ := .comp_measurable (g := rampExponential 2) ((integrableOn_iff_integrable_of_support_subset (rampExponential_eq_indicator ▸ support_indicator_subset)).1
    (by rw [IntegrableOn, h.full]; exact integrable_expTestFunction_primeMeasure (by simp))) Z.measurable_pos
  have b : Integrable (fun z => rampExponential 1 (Z.pos z)) (κ.map (·⁻¹)) := by
    rw [k.inv, integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)]
    convert a using 2 with z
    simp [Flow.exp, Real.exp_nonneg, rampExponential, two_mul, Complex.exp_add, Complex.exp_neg, mul_left_comm]
  have K := (Z.isCompact_preimage_pos (isCompact_Icc (a := -1) (b := 1))).inter_right (isClosed_tsupport f)
  refine (((a.norm.sup (b.comp_measurable measurable_inv).norm).sup ((integrableOn_const (C := (1 : ℝ)) (k.finite K (one ·.2)).ne).integrable_indicator
    K.measurableSet)).mul_bdd c.aestronglyMeasurable (.of_forall le)).mono (by fun_prop) (.of_forall fun z => ?_)
  by_cases n : f z = 0
  · simp [n]
  simp only [norm_mul, Real.norm_eq_abs, peak, Real.abs_exp]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_abs_self _)) (abs_nonneg _)
  have := le_abs_self (Z.pos z); have := neg_le_abs (Z.pos z)
  obtain l | l := le_total 1 (Z.pos z)
  · exact le_sup_of_le_left (le_sup_of_le_left ((le_mul_of_one_le_left (by positivity) (le_max_of_le_left l)).trans norm_rampExponential.ge |>.trans' (by simp; linarith)))
  obtain r | r := le_total 1 (Z.pos z⁻¹)
  · exact le_sup_of_le_left (le_sup_of_le_right ((le_mul_of_one_le_left (by positivity) (le_max_of_le_left r)).trans norm_rampExponential.ge |>.trans' (by simp; linarith)))
  refine le_sup_of_le_right ?_
  rw [indicator_of_mem (by exact ⟨⟨by simpa [neg_le] using r, l⟩, subset_tsupport _ n⟩), Real.exp_le_one_iff]; linarith

theorem tendsto_atom (h : IsCrossing κ S) {ι : Type} [Fintype ι] {χ : ι → Z → ℂ} (irr : ∀ i, χ i ∈ Irr Z) (a : ι → ℝ)
    (sum : ∀ z, f z = ∑ i, a i * χ i z) (one : 1 ∉ tsupport f) {M} (le : ∀ z, ‖f z‖ ≤ M) :
    Tendsto (fun y => 2 * ∑' t, (∑ i, a i * S.m (χ i) (-t)) * (y / (y ^ 2 + t ^ 2))) atTop (𝓝 (-∫ z in Z.pos ⁻¹' {0}, f z ∂κ)) := by
  classical
  have cont i := Irr.continuous (irr i)
  have c : Continuous f := Complex.isometry_ofReal.comp_continuous_iff.1 (by simp only [Function.comp_def, sum]; fun_prop)
  have real t z : f (Z.real t * z) = f z := Complex.ofReal_injective (by simp only [sum, Irr.real_mul (irr _)])
  obtain ⟨𝓔, k, -⟩ := h.energy
  have : SigmaFinite κ := by
    obtain ⟨C, c, n, e, -⟩ := (isOpen_compl_singleton (x := (1 : Z))).exists_iUnion_isClosed
    refine Measure.sigmaFinite_of_countable ((countable_range fun i : ℕ × ℕ => C i.1 ∩ closedBall 1 i.2).insert {1})
      (forall_mem_insert.2 ⟨by simp [k.one], forall_mem_range.2 fun i => k.finite ((isCompact_closedBall ..).inter_left (c _)) (n _ ·.1 rfl)⟩) ?_
    rw [sUnion_insert, sUnion_range, iUnion_prod']; simp only [← inter_iUnion, iUnion_closedBall_nat, inter_univ, e, union_compl_self]
  have A := hasAtom_integral (μ := volume) (π := fun ξ => ξ) (w := fun ξ => (1 + Real.exp ξ) * ∫ g, f g ∂haar Z) measurable_id (by fun_prop) (by
    simp only [← mul_assoc]
    refine (((integral_exp_neg_abs_add_mul_I one_pos 0).1.norm.const_mul 2).mono' (by fun_prop) (.of_forall fun x => ?_)).mul_const _
    rw [peak, Real.norm_of_nonneg (by positivity), mul_add, two_mul, ← Real.exp_add]
    apply add_le_add <;> simp [Complex.norm_exp] <;> linarith [le_abs_self x, neg_le_abs x])
  simpa using ((A.sub (hasAtom_integral Z.measurable_pos c.measurable (integrable_peak h c le one))).tendsto (N := fun t => ∑ i, a i * S.m (χ i) (-t))
    (by simpa [Finset.sum_div, mul_div_assoc] using summable_sum (s := .univ) fun i _ => ((S.summable (χ i)).comp_injective neg_injective).mul_left (a i))
    fun φ d k => by
      have t : (fun z => φ (Z.pos z) * f z) ∈ flowTestFunctions Z := by
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← sum, Complex.ofReal_re] using flowTestFunctions.mem d k (p := ∑ i, (a i : ℂ) • χ i)
          (sum_mem fun i _ => (polys Z).smul_mem (let ⟨σ, _, e⟩ := irr i; e ▸ σ.char_mem) _)
      have s := S.hasSum_τ t
      have := d.continuous
      rw [h.explicit t fun m => one (tsupport_mul_subset_right m)] at s
      convert ((Equiv.prodComm ..).hasSum_iff.2 s).prod_fiberwise fun t => (hasSum_sum (s := .univ) fun i _ =>
        hasSum_ite_eq (star (χ i)) (a i * S.m (χ i) (-t) * (tilde φ t).re)).congr_fun fun ψ => ?_ using 2
      · exact Finset.sum_mul ..
      · simp only [Zeros.mass, Zeros.comass, ← mul_assoc, Flow.exp]
        rw [integral_pos_mul φ real, integral_pos_mul (fun ξ => Real.exp ξ * φ ξ) real, integral_mul_const, ← add_mul,
          ← integral_add (this.integrable_of_hasCompactSupport k) (Continuous.integrable_of_hasCompactSupport (by fun_prop) (by exact k.mul_left))]
        congr 2; ext; ring
      change S.m ψ t * (Zeros.trace ψ t _).re = _
      by_cases z : S.m ψ t = 0
      · rw [z, zero_mul, Finset.sum_eq_zero]; exact fun i _ => ite_eq_right_iff.2 fun e => by simp [← S.conj (χ i), ← e, z]
      have n := S.irr z
      have := Irr.continuous n
      have e : Zeros.trace ψ t (fun z => φ (Z.pos z) * f z) = tilde φ t * ∑ i, a i * (if ψ = star (χ i) then 1 else 0 : ℂ) := by
        simp only [← Irr.orthonormal n (Irr.star (irr _)), ← integral_const_mul, Pi.star_apply, Complex.star_def, Complex.conj_conj]
        rw [← integral_finsetSum _ fun i _ => integrable_haar (by fun_prop), tilde,
          ← integral_pos_mul _ (c := fun z => ∑ i, a i * (ψ z * χ i z)) (by simp [Irr.real_mul (irr _), Irr.real_mul n]), Zeros.trace]
        congr 1; ext z; simp only [mul_left_comm _ (ψ z), ← Finset.mul_sum, ← sum]; push_cast; ring
      rw [e, Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with q
      · simp [q, ← S.conj (χ i) (-t)]; ring
      · simp)

def moved (V : Subgroup GalQ) (g : GalQ) : ℕ := (fixedBy (GalQ ⧸ V) g)ᶜ.ncard

theorem lintegral_moved (h : Setting 𝓔 κ S γ) (F : IntermediateField ℚ Qbar) [NumberField F] :
    ∫⁻ z in Z.pos ⁻¹' {0}, moved F.fixingSubgroup (γ z) ∂κ = .ofReal (Real.log (NumberField.discr F).natAbs) := by
  have side {K : Type} [Field K] [NumberField K] {f} (r : Reciprocal f (1 : Hecke K)) := 
    let xi := ((1 : Hecke K).exists_xi_zero (Hecke.primitive_of_top _ rfl) (congrFun Hecke.one_t _)).choose_spec.choose_spec
    And.intro xi (h.compare r xi).2
  obtain ⟨xi, ι, _, χ, n, irr, sum, zeros, s, e⟩ := side (reciprocal_field F)
  obtain ⟨P, d, T⟩ := exists_log xi s e
  obtain ⟨xi, ι', _, χ', n', irr', sum', zeros', s', e⟩ := side (K := ℚ) (f := (1 : GalQ →* ℂ))
    ⟨isChar_hom _ (by simp), .of_forall fun p hp j pos _ _ => by simp [mangoldt_rat hp pos]⟩
  obtain ⟨P', d', T'⟩ := exists_log xi s' e
  have := Subgroup.quotient_finite_of_isOpen _ F.fixingSubgroup_isOpen
  have card g : (fixedBy (GalQ ⧸ F.fixingSubgroup) g).ncard + moved F.fixingSubgroup g = Module.finrank ℚ F :=
    (ncard_add_ncard_compl _).trans F.finrank_eq_fixingSubgroup_index.symm
  have eq z : (moved F.fixingSubgroup (γ z) : ℂ) = Module.finrank ℚ F - ∑ i, χ i z := by simp [← sum, ← card (γ z)]
  have c : Continuous fun z => moved F.fixingSubgroup (γ z) := (Complex.isometry_ofReal.isEmbedding.comp Nat.isClosedEmbedding_coe_real.isEmbedding).continuous_iff.2 (by
    have cont i := Irr.continuous (irr i)
    simp only [Function.comp_def, Complex.ofReal_natCast, eq]; fun_prop)
  have le z : ‖(moved F.fixingSubgroup (γ z) : ℝ)‖ ≤ Module.finrank ℚ F := by simp [← card (γ z)]
  have one : 1 ∉ tsupport fun z => (moved F.fixingSubgroup (γ z) : ℝ) := notMem_tsupport_iff_eventuallyEq.2 (by
    simpa [EventuallyEq, show moved F.fixingSubgroup 1 = 0 by simp [moved]] using c.tendsto 1)
  have cross : IsCrossing κ S := ⟨⟨𝓔, h.crosses, h.gives⟩, h.integral⟩
  have A := tendsto_atom cross (f := -fun z => (moved F.fixingSubgroup (γ z) : ℝ)) (χ := Sum.elim χ χ') (Sum.forall.2 ⟨irr, irr'⟩) (Sum.elim 1 fun _ => -Module.finrank ℚ F)
    (fun z => by simp [eq, ← Finset.mul_sum, ← sum', sub_eq_add_neg]) (by simpa using one) (M := Module.finrank ℚ F) (by simpa using le)
  have D y (l : 0 < y) := (d y l).fun_sub ((d' y l).const_mul (Module.finrank ℚ F : ℝ))
  choose! u m slope using fun y (l : 1 ≤ y) => exists_hasDerivAt_eq_slope _ _ (lt_add_of_pos_right y two_pos)
    (HasDerivAt.continuousOn fun x m => D x (by linarith [m.1])) fun x m => D x (by linarith [m.1])
  have := tendsto_nhds_unique (T.sub (T'.const_mul (Module.finrank ℚ F : ℝ))) <|
    (A.comp (tendsto_atTop_mono' _ ((eventually_ge_atTop 1).mono fun y l => (m y l).1.le) tendsto_id)).congr' <| (eventually_ge_atTop 1).mono fun y l => by
      have S {n : ℝ → ℕ} (s : LFun.Sparse fun t => n t) := summable_poisson (N := fun t => n t) (by simpa using s.summable) (l.trans (m y l).1.le)
      simp only [Function.comp, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.one_apply, one_mul, ← Finset.mul_sum, ← zeros, ← zeros', add_mul, mul_assoc]
      rw [(S s).tsum_add ((S s').mul_left _), tsum_mul_left, Module.finrank_self]
      have := slope y l
      rw [add_sub_cancel_left] at this; push_cast; linarith
  simp only [NumberField.discr_rat, Int.natAbs_one, Nat.cast_one, Real.log_one, mul_zero, sub_zero, Pi.neg_apply, integral_neg, neg_neg] at this
  rw [this, ofReal_integral_eq_lintegral_ofReal _ (.of_forall fun _ => Nat.cast_nonneg _)]
  · simp
  exact (integrable_peak cross (by fun_prop) le one).integrableOn.congr_fun (fun z e => by simp [peak, show Z.pos z = 0 from e]) (Z.measurable_pos (.singleton 0))

end QuaternionForms.Weil.Numbers
