import Gln.Reciprocity.FontaineMazur.Automorphy.ShalikaSeries.Nilmanifold
import Gln.Reciprocity.FontaineMazur.Automorphy.Basic.Degree

noncomputable section

open MeasureTheory Set Filter Topology NumberField
open scoped ENNReal
open LocalHarmonicAnalysis.FlathNumberField (φK ArchimedeanCompletionProduct)

namespace FontaineMazurTheory.Automorphy

variable (K : Type) [Field K] [NumberField K] (n : ℕ)

private theorem finite_code {M : ℕ} (hM : 0 < M) : ∃ (ι : Type) (_ : Finite ι) (code : Adele K → ι),
    Nat.card ι = M ^ Module.finrank ℤ (𝓞 K) ∧ ∀ x y, (∀ v, ‖at_ v x‖ ≤ 1) → (∀ v, ‖at_ v y‖ ≤ 1) → code x = code y →
      ∀ v, ‖at_ v (x - y)‖ ≤ ‖(M : v.adicCompletion K)‖ := by
  have card : Nat.card (𝓞 K ⧸ Ideal.span {(M : 𝓞 K)}) = M ^ Module.finrank ℤ (𝓞 K) := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, Ideal.absNorm_span_singleton,
      ← map_natCast (algebraMap ℤ (𝓞 K)), Algebra.norm_algebraMap]; simp
  have integral (q : K) (v : Place K) : ‖at_ v (φK K q)‖ ≤ 1 ↔ v.valuation K q ≤ 1 := by
    rw [Valued.toNormedField.norm_le_one_iff, ← v.valuedAdicCompletion_eq_valuation' q]; rfl
  have add {v : Place K} {x y : Adele K} {c : ℝ} (hx : ‖at_ v x‖ ≤ c) (hy : ‖at_ v y‖ ≤ c) : ‖at_ v (x - y)‖ ≤ c := by
    rw [map_sub, sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx (by simpa))
  have mul {v : Place K} {x : Adele K} (hx : ‖at_ v x‖ ≤ 1) : ‖at_ v (M * x)‖ ≤ ‖(M : v.adicCompletion K)‖ := by
    rw [map_mul, map_natCast, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hx
  have near (x : Adele K) (hx : ∀ v, ‖at_ v x‖ ≤ 1) :
      ∃ a : 𝓞 K, ∀ v, ‖at_ v (φK K a + x)‖ ≤ ‖(M : v.adicCompletion K)‖ := by
    obtain ⟨z, rfl⟩ := (isUnit_natCast (K := K) hM).dvd (a := x)
    obtain ⟨q, hq, -⟩ := RankinSelbergTheory.existsUnique_add_mem_DA z
    have le (v : Place K) : ‖at_ v (φK K (M * q) + M * z)‖ ≤ ‖(M : v.adicCompletion K)‖ := by
      rw [map_mul, map_natCast, ← mul_add]; exact mul (hq.2 v)
    obtain ⟨a, ha⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K (M * q) fun v =>
      (integral _ v).1 <| by
        simpa only [add_sub_cancel_right] using add ((le v).trans (IsUltrametricDist.norm_natCast_le_one _ M)) (hx v)
    rw [← ha] at le
    exact ⟨a, le⟩
  choose! a ha using near
  refine ⟨_, Nat.finite_of_card_ne_zero (card ▸ (pow_pos hM _).ne'), fun x => Ideal.Quotient.mk _ (a x), card,
    fun x y hx hy e v => ?_⟩
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 e)
  convert add (add (ha x hx v) (ha y hy v)) (mul ((integral b v).2 (v.valuation_le_one b))) using 3
  simp only [eq_add_of_sub_eq hb, map_add, map_mul, map_natCast]; ring

private theorem arch_code : ∃ c : ℕ, ∀ᶠ M : ℕ in atTop, ∃ (ι : Type) (_ : Finite ι) (code : ArchimedeanCompletionProduct K → ι),
    Nat.card ι = M ^ c ∧ ∀ x y, ‖x‖ ≤ M → ‖y‖ ≤ M → code x = code y → M * ‖x - y‖ ≤ 1 := by
  let e := (Module.finBasis ℝ (ArchimedeanCompletionProduct K)).equivFunL
  obtain ⟨A, -, hA⟩ := e.toContinuousLinearMap.bound
  obtain ⟨B, -, hB⟩ := e.symm.toContinuousLinearMap.bound
  refine ⟨5 * Module.finrank ℝ (ArchimedeanCompletionProduct K), ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop A, tendsto_natCast_atTop_atTop.eventually_ge_atTop B,
    eventually_ge_atTop 3] with M a b three
  have : NeZero M := ⟨by omega⟩
  have three' : (3 : ℝ) ≤ M := mod_cast three
  refine ⟨Fin _ → ZMod (M ^ 5), inferInstance, fun x i => ⌊M ^ 2 * e x i⌋, by simp [pow_mul], fun x y hx hy eq => ?_⟩
  have bound {x : ArchimedeanCompletionProduct K} (hx : ‖x‖ ≤ M) (i) : |⌊M ^ 2 * e x i⌋| ≤ M ^ 4 := by
    have h : |e x i| ≤ M * M := (norm_le_pi_norm (e x) i).trans ((hA x).trans (by gcongr))
    rw [abs_le] at h ⊢
    rw [Int.le_floor, Int.floor_le_iff]; push_cast
    constructor <;> nlinarith [h.1, h.2, sq_nonneg (M : ℝ)]
  have small : ‖(M : ℝ) ^ 2 • e (x - y)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
    have d := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun eq i).symm
    have z := Int.eq_zero_of_abs_lt_dvd d (by
      grw [abs_sub, bound hx, bound hy]; push_cast; nlinarith [show (0 : ℤ) < M ^ 4 by positivity])
    rw [map_sub, Pi.smul_apply, Pi.sub_apply, smul_sub]
    exact (Int.abs_sub_lt_one_of_floor_eq_floor (sub_eq_zero.1 z)).le
  have back : ‖x - y‖ ≤ B * ‖e (x - y)‖ := by simpa using hB (e (x - y))
  rw [norm_smul, norm_pow, Real.norm_natCast] at small
  grw [back, b]; linarith

theorem exists_ball_le_near : ∃ c : ℕ, ∀ᶠ N : ℕ in atTop,
    groupMeasure K n (ball K n N) ≤ N ^ c * groupMeasure K n (near K n N) := by
  obtain ⟨c, hc⟩ := arch_code K
  refine ⟨3 * (c + Module.finrank ℤ (𝓞 K)) * n * n, ?_⟩
  filter_upwards [(tendsto_pow_atTop three_ne_zero).eventually hc, eventually_gt_atTop n] with N ⟨ι, _, a, ca, ha⟩ hN
  have pos : 0 < N := by omega
  obtain ⟨κ, _, b, cb, hb⟩ := finite_code K (pow_pos pos 3)
  let code (g : G K n) (i j : Fin n) := (a (g.val i j).1, b ((N • g.val) i j))
  have diff (g h : G K n) : (g⁻¹ * h).val - 1 = (g⁻¹).val * (h.val - g.val) := by rw [mul_sub, Units.inv_mul, Units.val_mul]
  have level {g h : G K n} (hg : g ∈ ball K n N) (hh : h ∈ ball K n N) (e : code h = code g) (v : Place K) :
      finNorm v ((g⁻¹ * h).val - 1) ≤ ‖(N : v.adicCompletion K)‖ := by
    have h1 : finNorm v (N • h.val - N • g.val) ≤ _ := (finNorm_le_iff (norm_nonneg _)).2 fun i j =>
      hb _ _ (hh.1.1 · i j) (hg.1.1 · i j) (congrArg Prod.snd (congrFun₂ e i j)) v
    have h2 := finNorm_mul_le (hg.2.1.le v) h1
    rw [← smul_sub, smul_mul_assoc, mul_smul_comm, finNorm_nsmul, finNorm_nsmul, ← diff, Nat.cast_pow, norm_pow] at h2
    exact le_of_mul_le_mul_left (by linarith) (pow_pos (norm_natCast_pos v pos) 2)
  have fibre (t) : groupMeasure K n {g ∈ ball K n N | code g = t} ≤ groupMeasure K n (near K n N) := by
    rcases {g ∈ ball K n N | code g = t}.eq_empty_or_nonempty with e | ⟨g, hg, rfl⟩
    · simp [e]
    rw [← measure_preimage_mul _ g⁻¹ (near K n N)]
    refine measure_mono fun h ⟨hh, e⟩ => ⟨.of_finNorm (level hg hh e) ?_, ?_⟩
    · simp only [mul_inv_rev, inv_inv]; exact .of_sub_one (level hh hg e.symm)
    have size {g : G K n} (hg : g ∈ ball K n N) (i j) : ‖(g.val i j).1‖ ≤ (N ^ 3 : ℕ) :=
      (le_archNorm _ i j).trans (hg.1.2.trans (mod_cast Nat.le_self_pow three_ne_zero N))
    have h1 : archNorm (h.val - g.val) ≤ n * (1 / (N ^ 3 : ℕ)) := archNorm_le_mul (by positivity) fun i j =>
      (le_div_iff₀' (by positivity)).2 (ha _ _ (size hh i j) (size hg i j) (congrArg Prod.fst (congrFun₂ e i j)))
    dsimp only
    grw [displacement, diff, archNorm_mul_le_of_le hg.2.2 h1, hN.le]
    push_cast; field_simp; rfl
  have := Fintype.ofFinite (Fin n → Fin n → ι × κ)
  calc _ ≤ groupMeasure K n (⋃ t, {g ∈ ball K n N | code g = t}) := measure_mono fun g hg => mem_iUnion.2 ⟨_, hg, rfl⟩
    _ ≤ _ := (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun t _ => fibre t)
    _ = _ := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_fun, Nat.card_prod, ca, cb]
      simp [pow_mul, pow_add]

private theorem large {a : ℝ≥0∞} (h : a < ⊤) : ∀ᶠ N : ℕ in atTop, a ≤ N :=
  ENNReal.tendsto_nat_nhds_top.eventually_const_le h

theorem exists_groupMeasure_ball_le : ∃ c : ℕ, ∀ᶠ N : ℕ in atTop, groupMeasure K n (ball K n N) ≤ N ^ c := by
  obtain ⟨c, hc⟩ := exists_ball_le_near K n
  refine ⟨c + 1, ?_⟩
  filter_upwards [hc, eventually_ge_atTop 2, large ((isCompact_ball two_pos).measure_lt_top (μ := groupMeasure K n))]
    with N h two le
  grw [h, near_subset_ball two le_rfl, le, pow_succ]

theorem exists_le_groupMeasure_near : ∃ c : ℕ, ∀ᶠ N : ℕ in atTop, 1 ≤ N ^ c * groupMeasure K n (near K n N) := by
  obtain ⟨c, hc⟩ := exists_ball_le_near K n
  have pos := (groupMeasure K n).measure_pos_of_mem_nhds (near_mem_nhds two_pos)
  refine ⟨c + 1, ?_⟩
  filter_upwards [hc, eventually_ge_atTop 2, large (ENNReal.inv_lt_top.2 pos)] with N h two le
  rw [← ENNReal.inv_mul_cancel pos.ne' (isCompact_near le_rfl).measure_ne_top, pow_succ', mul_assoc]
  exact mul_le_mul' le ((measure_mono (near_subset_ball le_rfl two)).trans h)

theorem exists_le_quotientMeasure : ∃ c : ℕ, ∀ᶠ N : ℕ in atTop, ∀ (Γ : Subgroup (GL (Fin n) K)) S,
    (∀ γ ∈ Γ, ∀ g ∈ near K n N, rat K γ * g ∈ S) → 1 ≤ N ^ c * quotientMeasure Γ S := by
  obtain ⟨c, hc⟩ := exists_le_groupMeasure_near K n
  obtain ⟨k, hk⟩ := (finite_rat_mem (isCompact_ball (K := K) (n := n) (N := 2 * 2) (by norm_num))).exists_encard_eq_coe
  refine ⟨c + 1, ?_⟩
  filter_upwards [hc, eventually_ge_atTop 2, eventually_ge_atTop k] with N h two le Γ S hS
  have m := (isCompact_near (K := K) (n := n) two).measurableSet
  grw [h, pow_succ, mul_assoc, ← lintegral_indicator_const_le, ← lintegral_indicator_one m,
    ← (tiles_quotientMeasure Γ).lintegral (measurable_one.indicator m)]
  gcongr with g
  change ∑' γ : Γ, {γ : Γ | rat K γ.1 * g ∈ near K n N}.indicator (fun _ => (1 : ℝ≥0∞)) γ ≤ _
  rcases {γ : Γ | rat K γ.1 * g ∈ near K n N}.eq_empty_or_nonempty with e | ⟨δ, hδ⟩
  · simp [e]
  rw [← tsum_subtype, ENNReal.tsum_set_one, indicator_of_mem (by simpa using hS _ δ⁻¹.2 _ hδ), ← ENat.toENNReal_coe,
    ENat.toENNReal_le]
  refine (encard_le_encard_of_injOn (f := fun γ => γ.1 * δ.1⁻¹) (fun γ hγ => ?_) fun _ _ _ _ => by simp).trans
    (hk.trans_le (mod_cast le))
  simpa [mul_assoc] using mul_mem_ball (near_subset_ball two le_rfl hγ) (inv_mem_ball (near_subset_ball two le_rfl hδ))

theorem exists_quotientMeasure_ball_le : ∃ c : ℕ, ∀ᶠ N : ℕ in atTop,
    quotientMeasure (unipotent n K) {g | ∃ x, upper x * g ∈ ball K n N} ≤ N ^ c := by
  obtain ⟨c, hc⟩ := exists_groupMeasure_ball_le K n
  obtain ⟨C, compact, hC⟩ := exists_isCompact_unipotent K n
  obtain ⟨M, hM, pos⟩ := ((eventually_subset_ball compact).and (eventually_ge_nat 1)).exists
  refine ⟨2 * c, ?_⟩
  filter_upwards [(tendsto_id.const_mul_atTop' pos).eventually hc, eventually_ge_atTop M] with N h le
  refine le_trans (quotientMeasure_le fun g ⟨x, hx⟩ => ?_) (h.trans (by rw [pow_mul, sq, id, Nat.cast_mul]; gcongr))
  obtain ⟨γ, hγ, mem⟩ := hC _ (inv_mem (upper_mem x))
  exact ⟨γ, hγ, by simpa [mul_assoc] using mul_mem_ball (hM mem) hx⟩

theorem exists_quotientMeasure_degree_Icc_le (hn : 0 < n) : ∃ C : ℝ, 0 ≤ C ∧ ∀ a b,
    quotientMeasure ⊤ {g : G K n | degree g ∈ Icc a b} ≤ .ofReal (C * (b - a)) := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨D, m, hD⟩ := RankinSelbergTheory.L2.exists_fd (AutomorphicRepresentationsGL.Γ1 K (Fin n))
  have fin := (LocalHarmonicAnalysis.reductionTheoryStatement_numberField K n .haar D inferInstance (hD _)).1
  let : MeasurableSpace (Multiplicative ℝ) := inferInstanceAs (MeasurableSpace ℝ)
  have : BorelSpace (Multiplicative ℝ) := inferInstanceAs (BorelSpace ℝ)
  have : SecondCountableTopology (Multiplicative ℝ) := inferInstanceAs (SecondCountableTopology ℝ)
  obtain ⟨l, _, hl⟩ : ∃ l : Measure (Multiplicative ℝ), l.IsHaarMeasure ∧ ∀ s, l (Multiplicative.toAdd ⁻¹' s) = volume s :=
    ⟨(volume : Measure ℝ),
      { toIsFiniteMeasureOnCompacts := inferInstanceAs (IsFiniteMeasureOnCompacts (volume : Measure ℝ))
        toIsOpenPosMeasure := inferInstanceAs (volume : Measure ℝ).IsOpenPosMeasure
        map_mul_left_eq_self := map_add_left_eq_self (volume : Measure ℝ) }, fun _ => rfl⟩
  let e := (LocalHarmonicAnalysis.StrongMultiplicityOne₂.eK K n).trans (productEquiv K n)
  have : SigmaCompactSpace (Multiplicative ℝ) := inferInstanceAs (SigmaCompactSpace ℝ)
  have := Measure.prod.instIsHaarMeasure l (.haar : Measure (AutomorphicRepresentationsGL.G1 K (Fin n)))
  have := e.isHaarMeasure_map (l.prod .haar)
  obtain ⟨c, hc⟩ : ∃ c : NNReal, groupMeasure K n = c • (l.prod .haar).map e := ⟨_, Measure.isMulLeftInvariant_eq_smul _ _⟩
  obtain ⟨d, pos, hd⟩ : ∃ d ≥ (0 : ℝ), ∀ g, (e.symm g).1.toAdd = -degree g * d :=
    ⟨(Fintype.card (Fin n) * AutomorphicRepresentationsGL.dK K)⁻¹, by unfold AutomorphicRepresentationsGL.dK; positivity, fun g => by rw [degree, neg_neg]; rfl⟩
  refine ⟨c * (Measure.haar D).toReal * d, by positivity, fun a b => (quotientMeasure_le
    (A := e.symm ⁻¹' (Multiplicative.toAdd ⁻¹' Icc (-b * d) (-a * d)) ×ˢ D) fun g hg => ?_).trans_eq ?_⟩
  · obtain ⟨δ, hδ⟩ := Measure.ae_count_iff.1 (hD .count).ae_covers (e.symm g).2
    obtain ⟨γ, eq⟩ := AutomorphicRepresentationsGL.mem_Γ1.1 δ.2
    refine ⟨γ, trivial, ?_, ?_⟩
    · rw [mem_preimage, hd, degree_mul, degree_rat, zero_add]
      constructor <;> nlinarith [hg.1, hg.2]
    · rw [map_mul, Prod.snd_mul, ← productEquiv_rat, eq, show (e.symm (productEquiv K n δ.1.1)).2 = δ.1 from AutomorphicRepresentationsGL.normOneProj_coe _]
      exact hδ
  · rw [hc, Measure.smul_apply, show ((l.prod .haar).map e) _ = (l.prod .haar) (e ⁻¹' _) from
      e.toHomeomorph.measurableEmbedding.map_apply _ _, preimage_preimage]
    simp only [e.symm_apply_apply, preimage_id', Measure.prod_prod, hl, Real.volume_Icc]
    rw [mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_toReal fin.ne,
      ENNReal.ofReal_coe_nnreal, ENNReal.smul_def, smul_eq_mul, show -a * d - -b * d = d * (b - a) by ring]
    ring

end FontaineMazurTheory.Automorphy
