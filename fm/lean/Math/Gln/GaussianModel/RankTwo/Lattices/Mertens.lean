import Gln.GaussianModel.RankTwo.Lattices.DegreeOnePrimes
import Gln.GaussianModel.RankTwo.Lattices.PrimeSums

noncomputable section
namespace RankTwoForms
open Filter Topology MeasureTheory Real

private theorem image_subset {ι : Type} {S : Finset ι} {g : ι → ℕ} {x : ℝ} (P : ∀ p, (g p).Prime) (l : ∀ p ∈ S, g p ≤ x) :
    S.image g ⊆ {q ∈ Finset.Ioc 0 ⌊x⌋₊ | q.Prime} := Finset.image_subset_iff.2 fun p m => by simp [P p, (P p).pos, Nat.le_floor (l p m)]
private theorem image_theta {ι : Type} {S : Finset ι} {g : ι → ℕ} {x : ℝ} (P : ∀ p, (g p).Prime) (l : ∀ p ∈ S, g p ≤ x) (z : 0 ≤ x) :
    ∑ q ∈ S.image g, log q ≤ log 4 * x :=
  (Finset.sum_le_sum_of_subset_of_nonneg (image_subset P l) fun _ _ _ => by positivity).trans (Chebyshev.theta_le_log4_mul_x z)

namespace SplitPrime

theorem chebyshev : ∃ C > 0, ∀ x ≥ 0, ∑ p ∈ upTo x, log p.1 ≤ C * x := ⟨fldDeg * log 4, by have := fldDeg_pos; positivity, fun x z => by
  grw [sum_le (f := (log ·)) _ fun _ _ => by positivity, image_theta prop (fun _ => mem_upTo.1) z, mul_assoc]⟩
theorem finite_ramified : {w : IsDedekindDomain.HeightOneSpectrum FldInt | w.asIdeal.absNorm.Prime ∧ w ∉ Set.range ideal}.Finite :=
  (Ideal.finite_factors (differentIdeal_ne_bot (A := ℤ))).subset fun w ⟨P, n⟩ => by
    have := Fact.mk P
    simpa using pow_sub_one_dvd_differentIdeal ℤ (p := .span {(w.asIdeal.absNorm : ℤ)}) w.asIdeal 2 (by simp [P.ne_zero])
      (by simpa [Ideal.map_span, Ideal.dvd_span_singleton] using mt (exists_ideal_eq P) n)
theorem mertens : ∃ C > 0, ∀ x ≥ 1, |∑ p ∈ upTo x, log p.1 / p.1 - log x| ≤ C := by
  simpa using Lattices.PrimeSums.mertens ideal_injective finite_ramified (S := upTo) (by simp)

end SplitPrime

namespace RayPrime

theorem chebyshev : ∃ C > 0, ∀ x ≥ 0, ∑ p ∈ upTo x, log p.1 ≤ C * x := ⟨classDeg * log 4, by have := classDeg_pos; positivity, fun x z => by
  grw [sum_le (f := (log ·)) _ fun _ _ => by positivity, image_theta prop (fun _ => mem_upTo.1) z, mul_assoc]⟩
theorem card_upTo_le : ∃ C > 0, ∀ x > 1, (upTo x).card ≤ C * x / log x := by
  obtain ⟨C, p, h⟩ := chebyshev
  refine ⟨2 * C + C / log 2 * 2, by positivity, fun x o => (le_div_iff₀ (log_pos o)).2 ?_⟩
  have z : 0 < x := by positivity
  have a : (upTo √x).card ≤ C * √x / log 2 := (le_div_iff₀ (by positivity)).2 <| le_trans (by
    simpa using (upTo √x).card_nsmul_le_sum (log ·.1) _ fun p _ => log_le_log two_pos (mod_cast p.2.two_le)) (h _ (sqrt_nonneg x))
  have b p (_ : p ∈ upTo x) : log x ≤ 2 * log p.1 + if p ∈ upTo √x then 2 * √x else 0 := by
    split_ifs with m
    · linarith [log_sqrt z.le, log_le_self (sqrt_nonneg x), log_natCast_nonneg p.1]
    · linarith [log_sqrt z.le, log_le_log (sqrt_pos.2 z) (le_of_not_ge (mt mem_upTo.2 m))]
  grw [← nsmul_eq_mul, Finset.card_nsmul_le_sum _ _ _ b, Finset.sum_add_distrib, ← Finset.mul_sum, h x z.le, Finset.sum_ite_mem, Finset.sum_const,
    nsmul_eq_mul, Finset.inter_subset_right, a]
  linear_combination C / log 2 * 2 * mul_self_sqrt z.le
theorem mertens : ∃ C > 0, ∀ x ≥ 1, |∑ p ∈ upTo x, log p.1 / p.1 - log x| ≤ C := by
  have e : ∀ p : RayPrime, _ = p.1 := absNorm_above
  simpa only [e] using Lattices.PrimeSums.mertens above_injective (datum.cofinite.subset fun w h => ⟨h.1, fun m => h.2 ⟨equiv.symm ⟨w, m⟩, rfl⟩⟩)
    (S := upTo) fun _ p => by rw [e, mem_upTo]
theorem upTo_mono : Monotone upTo := fun _ _ l _ m => mem_upTo.2 ((mem_upTo.1 m).trans l)
theorem window_le : ∃ C > 0, ∀ x > 0, ∀ y ≥ x, ∑ p ∈ upTo y \ upTo x, log p.1 / p.1 ≤ log y - log x + C := by
  obtain ⟨C, p, h⟩ := mertens
  refine ⟨2 * C, by positivity, fun x z y l => ?_⟩
  have e {x : ℝ} (l : x < 1) : upTo x = ∅ := Finset.eq_empty_of_forall_notMem fun p m => l.not_ge (le_trans (mod_cast p.2.pos) (mem_upTo.1 m))
  rcases lt_or_ge y 1 with a | a
  · simp [e a]; linarith [log_le_log z l]
  have := le_of_abs_le (h y a)
  rcases lt_or_ge x 1 with b | b
  · simp [e b]; linarith [log_neg z b]
  rw [Finset.sum_sdiff_eq_sub (upTo_mono l)]; linarith [(abs_le.1 (h x b)).1]

theorem finite_frob (t : ℝ) {S} (k : IsCompact S) : {p : RayPrime | p.frob - (t, 0) ∈ S}.Finite := (k.image continuous_fst).bddAbove.elim fun y b =>
  (finite_le (exp (y + t))).subset fun _ m => le_exp_of_log_le (sub_le_iff_le_add.1 (b ⟨_, m, rfl⟩))
theorem equidistributed {f : Posn → ℝ} (c : Continuous f) (k : HasCompactSupport f) :
    Tendsto (fun t : ℝ => ∑' p : RayPrime, log p.1 / p.1 * f (p.frob - (t, 0))) atTop (𝓝 (∫ z, f z)) := by
  classical
  have i (e : RayClass) : IsClosedEmbedding fun z : ℝ × (Fin datum.d → UnitAddCircle) => ((z.1, z.2, e) : Posn) :=
    (Isometry.of_dist_eq fun _ _ => by simp [Prod.dist_eq]).isClosedEmbedding
  have h := tendsto_finsetSum .univ fun (e : RayClass) _ => datum.equidistributed (fun i => (RayClass.equiv e i).val) _ (fun _ => ZMod.val_lt _)
    (c.comp (i e).continuous) (k.comp_isClosedEmbedding (i e))
  convert h using 2 with t
  · simp only [← equiv.tsum_eq]
    have e (p : RayPrime) e : (datum.cls p.out = fun i => (RayClass.equiv e i).val) ↔ p.frob.2.2 = e := by
      rw [← (Function.LeftInverse.injective rayClass_lift).eq_iff (b := e), frob_cls, lift_cls]; simp only [funext_iff, cls_apply, RayClass.lift, Nat.cast_inj, natCls]
    have s : Summable fun p : RayPrime => log p.1 / p.1 * f (p.frob - (t, 0)) :=
      summable_of_hasFiniteSupport ((finite_frob t k).subset fun _ n => subset_tsupport f (right_ne_zero_of_mul n))
    refine .trans (by simp [Set.indicator]) ((Summable.tsum_finsetSum (s := .univ) fun e _ => s.indicator {p | p.frob.2.2 = e}).trans
      (Finset.sum_congr rfl fun a _ => tsum_congr fun p => (Set.indicator_apply ..).trans (ite_congr (propext (e p a).symm) (fun h => ?_) fun _ => rfl)))
    obtain rfl := (e p a).1 h
    simp [equiv, p.norm_eq, frob, leg]
  · have m := volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := Fin datum.d → UnitAddCircle) (γ₁ := RayClass)
    have j := m.integrable_comp_of_integrable (c.integrable_of_hasCompactSupport k)
    rw [← m.integral_comp', ← Finset.sum_div]
    refine (integral_prod_symm _ j).trans ?_
    rw [RayClass.volume_eq, integral_smul_measure, integral_count, ENNReal.toReal_inv, ENNReal.toReal_natCast, RayClass.card_eq, Nat.cast_prod, div_eq_inv_mul]; rfl
open Set in
theorem portmanteau {ι Y : Type} [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y} [μ.Regular]
    {l : Filter ι} {x : ι → RayPrime → Y} (fin : ∀ i S, IsCompact S → (x i ⁻¹' S).Finite)
    (h : ∀ f : Y → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun i => ∑' v : RayPrime, log v.1 / v.1 * f (x i v)) l (𝓝 (∫ u, f u ∂μ)))
    {O : Set Y} (b : Bornology.IsBounded O) (null : μ (frontier O) = 0) : Tendsto (fun i => ∑' v : RayPrime, log v.1 / v.1 * O.indicator 1 (x i v)) l (𝓝 (μ.real O)) := by
  have sum (i) {f : Y → ℝ} (k : HasCompactSupport f) : Summable fun v : RayPrime => log v.1 / v.1 * f (x i v) :=
    summable_of_hasFiniteSupport ((fin i _ k).subset fun _ n => subset_tsupport f (right_ne_zero_of_mul n))
  have supp : HasCompactSupport (O.indicator (1 : Y → ℝ)) := .intro b.isCompact_closure fun _ n => indicator_of_notMem (mt (subset_closure ·) n) _
  have between {S U : Set Y} (k : IsCompact S) (o : IsOpen U) (sub : S ⊆ U) (fin : μ U ≠ ⊤) : ∃ f : Y → ℝ, Continuous f ∧ HasCompactSupport f ∧
      S.indicator 1 ≤ f ∧ f ≤ U.indicator 1 ∧ μ.real S ≤ ∫ u, f u ∂μ ∧ ∫ u, f u ∂μ ≤ μ.real U := by
    obtain ⟨f, one, zero, supp, m⟩ := exists_continuous_one_zero_of_isCompact k o.isClosed_compl (disjoint_compl_right_iff_subset.2 sub)
    have a : S.indicator 1 ≤ ⇑f := indicator_le' (fun _ k => (one k).ge) fun u _ => (m u).1
    have b : ⇑f ≤ U.indicator 1 := le_indicator (fun u _ => (m u).2) fun _ k => (zero k).le
    have i : Integrable f μ := f.2.integrable_of_hasCompactSupport supp
    rw [← integral_indicator_one k.measurableSet, ← integral_indicator_one o.measurableSet]
    exact ⟨f, f.2, supp, a, b, integral_mono ((integrableOn_const k.measure_ne_top).integrable_indicator k.measurableSet) i a,
      integral_mono i ((integrableOn_const fin).integrable_indicator o.measurableSet) b⟩
  refine tendsto_order.2 ⟨fun a lt => ?_, fun a lt => ?_⟩
  · obtain neg | pos := lt_or_ge a 0
    · exact .of_forall fun _ => neg.trans_le (tsum_nonneg fun _ => mul_nonneg (by positivity) (indicator_nonneg (by simp) _))
    obtain ⟨S, sub, k, lt⟩ := isOpen_interior.exists_lt_isCompact
      (((ENNReal.ofReal_lt_iff_lt_toReal pos b.measure_lt_top.ne).2 lt).trans_eq (measure_interior_of_null_frontier null).symm)
    obtain ⟨f, c, s, -, le, i, -⟩ := between k isOpen_interior sub (b.subset interior_subset).measure_lt_top.ne
    filter_upwards [(h f c s).eventually_const_lt (((ENNReal.ofReal_lt_iff_lt_toReal pos k.measure_ne_top).1 lt).trans_le i)] with i lt
    refine lt.trans_le ((sum i s).tsum_le_tsum (fun v => ?_) (sum i supp))
    gcongr; exact (le _).trans (indicator_le_indicator_of_subset interior_subset zero_le_one _)
  · obtain ⟨U, sub, o, lt⟩ := (closure O).exists_isOpen_lt_of_lt _
      ((measure_closure_of_null_frontier null).trans_lt ((ENNReal.lt_ofReal_iff_toReal_lt b.measure_lt_top.ne).2 lt))
    obtain ⟨f, c, s, le, -, -, i⟩ := between b.isCompact_closure o sub lt.ne_top
    filter_upwards [(h f c s).eventually_lt_const (i.trans_lt (ENNReal.toReal_lt_of_lt_ofReal lt))] with i lt
    refine lt.trans_le' ((sum i supp).tsum_le_tsum (fun v => ?_) (sum i s))
    gcongr; exact (indicator_le_indicator_of_subset subset_closure zero_le_one _).trans (le _)
theorem tendsto_set {A : Set Posn} (b : Bornology.IsBounded A) (z : volume (frontier A) = 0) :
    Tendsto (fun t : ℝ => ∑' p : RayPrime, log p.1 / p.1 * A.indicator 1 (p.frob - (t, 0))) atTop (𝓝 (volume.real A)) :=
  have : (volume : Measure Posn).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure ..
  have : (volume : Measure Posn).Regular := .of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  portmanteau (μ := volume) (x := fun t p => p.frob - (t, 0)) (fun t _ => finite_frob t) (fun _ => equidistributed) b z

section
variable (U : Finset RayClass)

theorem tendsto_window_in {c : ℝ} (o : 1 ≤ c) :
    Tendsto (fun x => ∑ p ∈ upTo (c * x) \ upTo x with p.frob.2.2 ∈ U, log p.1 / p.1) atTop (𝓝 (log c * (U.card / Fintype.card RayClass))) := by
  have := (tendsto_set (A := Set.Ioc 0 (log c) ×ˢ .univ ×ˢ U) ((Metric.isBounded_Ioc ..).prod (.all _))
    (by simp [frontier_prod_eq, Measure.volume_eq_prod, (convex_Ioc 0 (log c)).addHaar_frontier volume])).comp tendsto_log_atTop
  rw [show volume.real (Set.Ioc 0 (log c) ×ˢ .univ ×ˢ U : Set Posn) = log c * (U.card / Fintype.card RayClass) by
    simp only [Measure.real, Measure.volume_eq_prod, Measure.prod_prod]; simp [volume_pi, Measure.pi_univ, log_nonneg o, RayClass.volume_eq, div_eq_inv_mul]] at this
  refine this.congr' ((eventually_gt_atTop 0).mono fun x z => (tsum_congr fun p => ?_).trans (sum_eq_tsum_indicator ..).symm)
  have a : (0 : ℝ) < p.1 := mod_cast p.2.pos
  have b : 0 < c := by positivity
  simp [Set.indicator, ← log_mul b.ne' z.ne', log_le_log_iff a (mul_pos b z), log_lt_log_iff z a, and_comm]
theorem tendsto_theta_in : Tendsto (fun x => (∑ p ∈ upTo x with p.frob.2.2 ∈ U, log p.1) / x) atTop (𝓝 (U.card / Fintype.card RayClass)) := by
  have w := @tendsto_window_in U
  generalize (U.card / _ : ℝ) = δ at w ⊢
  obtain ⟨C, -, b⟩ := window_le
  have e {x : ℝ} (z : 0 < x) s : ∑ p ∈ upTo x with p.frob.2.2 ∈ U, (Set.Iio (p.1 / x)).indicator (fun _ => log p.1 / p.1) s = ∑ p ∈ upTo x \ upTo (s * x) with p.frob.2.2 ∈ U, log p.1 / p.1 := by
    simp [Finset.sdiff_eq_filter, Finset.sum_filter, Set.indicator, lt_div_iff₀ z, ← ite_and, and_comm]
  have := tendsto_integral_filter_of_dominated_convergence (l := atTop) (μ := volume.restrict (.Ioc 0 1)) (f := (-log · * δ))
    (F := fun x s => ∑ p ∈ upTo x with p.frob.2.2 ∈ U, (Set.Iio (p.1 / x)).indicator (fun _ => log p.1 / p.1) s) (C - log ·)
    (.of_forall fun _ => Finset.aestronglyMeasurable_fun_sum _ fun _ _ => aestronglyMeasurable_const.indicator measurableSet_Iio)
    ((eventually_gt_atTop 0).mono fun x z => ae_restrict_of_forall_mem measurableSet_Ioc fun s m => by
      grw [e z, norm_of_nonneg (by positivity), Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) fun _ _ _ => by positivity,
        b _ (mul_pos m.1 z) _ (mul_le_of_le_one_left z.le m.2), log_mul m.1.ne' z.ne']; linarith)
    ((integrable_const C).sub intervalIntegral.intervalIntegrable_log'.1) (ae_restrict_of_forall_mem measurableSet_Ioc fun s m =>
      log_inv s ▸ ((w ((one_le_inv₀ m.1).2 m.2)).comp (tendsto_id.const_mul_atTop m.1)).congr'
        ((eventually_gt_atTop 0).mono fun x z => by simp [e z, m.1.ne']))
  rw [show ∫ s in .Ioc 0 1, -log s * δ = δ by simp [← intervalIntegral.integral_of_le]] at this
  refine this.congr' ((eventually_gt_atTop 0).mono fun x z => ?_)
  dsimp only
  rw [integral_finsetSum _ fun _ _ => by exact (integrable_const _).indicator measurableSet_Iio, Finset.sum_div]
  refine Finset.sum_congr rfl fun p m => ?_
  have a : (0 : ℝ) < p.1 := mod_cast p.2.pos
  have := (div_le_one z).2 (mem_upTo.1 (Finset.mem_filter.1 m).1)
  rw [integral_indicator_const _ measurableSet_Iio, measureReal_restrict_apply measurableSet_Iio, show Set.Iio (p.1 / x) ∩ .Ioc 0 1 = .Ioo 0 (p.1 / x) by grind,
    volume_real_Ioo_of_le (by positivity), smul_eq_mul, sub_zero]
  field_simp
theorem tendsto_card_in {c : ℝ} (o : 1 ≤ c) :
    Tendsto (fun x => {p ∈ upTo (c * x) \ upTo x | p.frob.2.2 ∈ U}.card * log x / x) atTop (𝓝 ((c - 1) * (U.card / Fintype.card RayClass))) := by
  have p : 0 < c := by positivity
  have t := (((tendsto_theta_in U).comp (tendsto_id.const_mul_atTop p)).const_mul c).sub (tendsto_theta_in U)
  rw [← sub_one_mul] at t
  replace t : Tendsto (fun x => (∑ p ∈ upTo (c * x) \ upTo x with p.frob.2.2 ∈ U, log p.1) / x) atTop _ := t.congr' <| (eventually_gt_atTop 0).mono fun x z => by
    simp only [Finset.sum_filter, Finset.sum_sdiff_eq_sub (upTo_mono (le_mul_of_one_le_left z.le o)), Function.comp, id]; field_simp
  have u := t.div ((tendsto_log_atTop.const_div_atTop (log c)).add_const 1) (by simp)
  rw [zero_add, div_one] at u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' u t ?_ ?_ <;> filter_upwards [eventually_gt_atTop 1] with x l
  · have := log_pos l; have := log_nonneg o
    grw [Pi.div_apply, Finset.sum_le_card_nsmul _ _ (log (c * x)) fun p m => log_le_log (mod_cast p.2.pos) (mem_upTo.1 (Finset.mem_sdiff.1 (Finset.mem_filter.1 m).1).1),
      log_mul p.ne' (by positivity), nsmul_eq_mul]
    exact le_of_eq (by field_simp)
  grw [← Finset.card_nsmul_le_sum _ _ (log x) fun p m => log_le_log (by positivity) (le_of_not_ge (mt mem_upTo.2 (Finset.mem_sdiff.1 (Finset.mem_filter.1 m).1).2)), nsmul_eq_mul]
end

theorem tendsto_window {c : ℝ} (o : 1 ≤ c) : Tendsto (fun x => ∑ p ∈ upTo (c * x) \ upTo x, log p.1 / p.1) atTop (𝓝 (log c)) := by
  simpa using tendsto_window_in .univ o
theorem tendsto_theta : Tendsto (fun x => (∑ p ∈ upTo x, log p.1) / x) atTop (𝓝 1) := by simpa using tendsto_theta_in .univ
theorem tendsto_card {c : ℝ} (o : 1 ≤ c) : Tendsto (fun x => (upTo (c * x) \ upTo x).card * log x / x) atTop (𝓝 (c - 1)) := by
  simpa using tendsto_card_in .univ o
theorem tendsto_window_principal {c : ℝ} (o : 1 ≤ c) :
    Tendsto (fun x => ∑ p ∈ upTo (c * x) \ upTo x with p.Principal, log p.1 / p.1) atTop (𝓝 (log c / Fintype.card RayClass)) := by
  simpa [principal_iff_frob, div_eq_mul_inv] using tendsto_window_in {0} o
theorem tendsto_card_principal {c : ℝ} (o : 1 ≤ c) :
    Tendsto (fun x => {p ∈ upTo (c * x) \ upTo x | p.Principal}.card * log x / x) atTop (𝓝 ((c - 1) / Fintype.card RayClass)) := by
  simpa [principal_iff_frob, div_eq_mul_inv] using tendsto_card_in {0} o
theorem exists_near {ε : ℝ} (p : 0 < ε) : ∃ T, ∀ z : Posn, T ≤ z.1 → ∃ p : RayPrime, dist p.frob z < ε := by
  obtain ⟨S, -, f, h⟩ := (isCompact_univ (X := PositionAngleClass)).finite_cover_balls (half_pos p)
  have k (w : Posn) : ∀ᶠ t : ℝ in atTop, ∃ p : RayPrime, dist (p.frob - (t, 0)) w < ε / 2 := by
    have c : Continuous fun z => max 0 (ε / 2 - dist z w) := by fun_prop
    have k : HasCompactSupport fun z => max 0 (ε / 2 - dist z w) := .intro (isCompact_closedBall w (ε / 2)) (by simp +contextual [le_of_lt])
    refine ((equidistributed c k).eventually_ne (c.integral_pos_of_hasCompactSupport_nonneg_nonzero k (fun _ => le_max_left ..) (x := w) (by simpa)).ne').mono fun t h => ?_
    contrapose! h; simp only [max_eq_left (sub_nonpos.2 (h _)), mul_zero, tsum_zero]
  obtain ⟨T, k⟩ := (f.eventually_all.2 fun w _ => k (0, w)).exists_forall_of_atTop
  refine ⟨T, fun z l => ?_⟩
  obtain ⟨w, m, d⟩ := Set.mem_iUnion₂.1 (h (Set.mem_univ z.2))
  refine (k _ l w m).imp fun q h => ?_
  obtain ⟨a, b⟩ := max_lt_iff.1 h
  simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, dist_zero_right, ← dist_eq_norm] at a b
  exact max_lt (by linarith) (by linarith [dist_triangle_right q.frob.2 z.2 w, Metric.mem_ball.1 d])
theorem exists_near_class {ε : ℝ} (p : 0 < ε) : ∃ T, ∀ z : Posn, T ≤ z.1 → ∃ p : RayPrime, p.frob.2.2 = z.2.2 ∧ dist p.frob z < ε :=
  (exists_near (ε := min 4⁻¹ ε) (by positivity)).imp fun _ h z l => (h z l).imp fun p h => (lt_min_iff.1 h).imp_left fun h => by_contra fun n => by
    simpa [dist_eq_norm, RayClass.norm_eq, sub_eq_zero, n] using (max_lt_iff.1 (max_lt_iff.1 h).2).2
theorem exists_class (e : RayClass) (x : ℝ) : ∃ p : RayPrime, rayClass p.cls = e ∧ x < p.1 := by
  obtain ⟨T, h⟩ := exists_near_class one_pos
  refine (h (max T (x + 1), 0, e) (le_max_left ..)).imp fun p => .imp_right fun h => ?_
  linarith [(abs_lt.1 (max_lt_iff.1 h).1).1, le_max_right T (x + 1), p.frob_fst, log_le_self p.1.cast_nonneg]
theorem frequently_class (e : RayClass) : ∃ᶠ p : RayPrime in cofinite, rayClass p.cls = e := fun h =>
  let ⟨P, h⟩ := eventually_iff.1 h; let ⟨p, k, l⟩ := exists_class e P; h p (mod_cast l.le) k
theorem exists_principal (x : ℝ) : ∃ p : RayPrime, p.Principal ∧ x < p.1 := (exists_class 0 x).imp fun _ => .imp_left principal_iff_frob.2
theorem frequently_principal : ∃ᶠ p : RayPrime in cofinite, p.Principal := (frequently_class 0).mono fun _ => principal_iff_frob.2
instance instInfinite : Infinite RayPrime := Set.infinite_univ_iff.1 ((frequently_cofinite_iff_infinite.1 frequently_principal).mono (Set.subset_univ _))

end RayPrime
end RankTwoForms
