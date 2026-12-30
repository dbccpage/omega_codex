import Gln.GaussianModel.Foundations.Galois.Main

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Imaginaries
open Galois MeasureTheory Filter Topology Set
open scoped symmDiff

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {K : SubField Ω} {T T' : Type} [MeasurableSpace T] [MeasurableSpace T'] {S : Set Site}

theorem mem_of_isRoots (p : K.HasPackings) (cl : IsClosure K K) {R : Set (Ω.Sub Unit)} (h : K.IsRoots R) {X} (m : X ∈ R) : K X := by
  have g : IsGaloisExt K (K ⊔ ⨆ Y : R, .single Y.1) := SubField.Splits.isGaloisExt ⟨le_sup_left, fun F l k => sup_le l (iSup_le fun Y =>
    SubField.single_le.2 (k h (fun Z z => SubField.sup_right (SubField.mem_iSup (F := fun Y : R => .single Y.1) ⟨Z, z⟩ (SubField.single_self Z))) _ Y.2))⟩ p
  exact cl.le g (SubField.sup_right (SubField.mem_iSup (F := fun Y : R => .single Y.1) ⟨X, m⟩ (SubField.single_self X)))

theorem ae_mem (p : K.HasPackings) (cl : IsClosure K K) {u : Label Ω T} {A : T → Ω.Sub Unit} {X} {C : Set (Ω.Sub Unit)} {r : ℝ}
    (o : u.In (On S)) (h : u.HasIntegral A X) (x : K X) (c : IsCompact C) (a : ∀ Y ∈ C, On Sᶜ Y ∧ rk Y = r) (m : ∀ᵐ t ∂u.law, A t ∈ C) :
    ∃ Y ∈ C, K Y := by
  classical
  borelize (Ω.Sub Unit)
  have mA := h.measurable.measurable
  let μ := u.law.map A
  let R := C ∩ μ.support
  have cR : IsCompact R := c.inter_right μ.isClosed_support
  have mR : ∀ᵐ t ∂u.law, A t ∈ R := by
    have : CompactSpace C := isCompact_iff_compactSpace.1 c
    have l : IsLindelof (C \ μ.support) := by
      convert (HereditarilyLindelofSpace.isLindelof {Y : C | Y.1 ∉ μ.support}).image continuous_subtype_val; ext; simp [and_comm]
    have z : (C \ μ.support)ᶜ ∈ ae μ := l.compl_mem_sets fun Y y => by
      obtain ⟨U, n, z⟩ := Measure.notMem_support_iff_exists.1 y.2
      exact mem_inf_of_inter n (compl_mem_ae_iff.2 z) (by simp)
    filter_upwards [m, ae_of_ae_map mA.aemeasurable z] with t a b
    exact ⟨a, not_not.1 fun n => b ⟨a, n⟩⟩
  obtain ⟨t₀, m₀⟩ := mR.exists
  have : CompactSpace R := isCompact_iff_compactSpace.1 cR
  let f (t : T) : R := ⟨if A t ∈ R then A t else A t₀, by split <;> assumption⟩
  have mf : Measurable f := (Measurable.ite (mA cR.measurableSet) mA measurable_const).subtype_mk
  have full : (u.map f mf).law.IsOpenPosMeasure := ⟨by
    rintro _ ⟨U, op, rfl⟩ ⟨Y, y⟩ z
    refine ((Measure.mem_support_iff_forall _).1 Y.2.2 U (op.mem_nhds y)).ne' ?_
    rw [Label.law_map, Measure.map_apply mf (measurable_subtype_coe op.measurableSet)] at z
    rw [Measure.map_apply mA op.measurableSet, ← z]
    exact measure_congr (mR.mono fun t m => show (A t ∈ U) = ((f t).1 ∈ U) by simp [f, m])⟩
  have i := Label.hasIntegral_of_continuous (u := u.map f mf) (A := fun Y : R => Y.1) continuous_subtype_val o.map fun Y => (a _ Y.2.1).1
  have e := h.dist_eq (i.of_map fun Y V => (On.indep_compl (o V) (a _ Y.2.1).1).symm)
  rw [integral_eq_zero_of_ae (mR.mono fun t m => by simp [f, m]), dist_eq_zero] at e
  exact ⟨_, m₀.1, mem_of_isRoots p cl ⟨⟨u.map f mf, full⟩, Subtype.val, continuous_subtype_val, fun Y Z => (a _ Y.2.1).2.trans (a _ Z.2.1).2.symm,
    .of_hasIntegral (o.map (k := mf)) (fun Y => (a _ Y.2.1).1) i (e ▸ x), Subtype.range_val⟩ m₀⟩

structure Code (K : SubField Ω) (U : Label Ω T) (f g : T → ℕ → ℝ) (h : T → ℝ) (S : Set Site) : Prop where
  mf : Measurable f
  mg : Measurable g
  mh : Measurable h
  onf : (U.map f mf).In (On Sᶜ)
  map_right_on : (U.map g mg).In (On S)
  rational : (U.map h mh).In K.toClass
  triangle : ∀ᵐ t ∂U.law, ∀ k, |f t k - h t| ≤ g t k
  net : ∀ ε > 0, ∃ N, ∀ᵐ t ∂U.law, ∃ k < N, g t k ≤ ε
  same (k) {V Z} : MeasurableSet V → K Z → dist (U {t | f t k ∈ V}) Z = dist (U {t | f t 0 ∈ V}) Z

namespace Code
variable {U : Label Ω T} {f g : T → ℕ → ℝ} {h : T → ℝ} (c : Code K U f g h S) (p : K.HasPackings) (cl : IsClosure K K)
include c

omit [Complete Ω] in
theorem law (k) {V} (m : MeasurableSet V) : U.law.real {t | f t k ∈ V} = U.law.real {t | f t 0 ∈ V} := by
  have mk k : Measurable (f · k) := c.mf.eval
  refine (U.rk_eq (mk k m)).symm.trans (.trans ?_ (U.rk_eq (mk 0 m)))
  simpa [dist_comm _ ⊥, dist_of_le bot_le, rk_bot, preimage] using c.same k m K.bot

theorem exists_integral {r : ℝ} (z : U.law {t | f t 0 = r} = 0) : ∃ A X, (U.map g c.mg).HasIntegral A X ∧ K X ∧
    ∀ ε > 0, ∃ N, ∀ᵐ a ∂(U.map g c.mg).law, A a ∈ ⋃ k ∈ Iio N, Metric.closedBall (U {t | f t k < r}) ε := by
  have mf := c.mf; have mg := c.mg; have mh := c.mh
  have mk k : Measurable (f · k) := c.mf.eval
  let u := U.map g mg; let v := U.map f mf
  have i V V' : Indep (u V) (v V') := On.indep_compl (c.map_right_on V) (c.onf V')
  have e : U.map (fun t => (g t, f t)) = u.prod v i := Label.ext_prod (by simp [u]) (by simp [v])
  let H (q : (ℕ → ℝ) × (ℕ → ℝ)) := ⨅ k, q.1 k + q.2 k
  have mH : Measurable H := .iInf fun k => by fun_prop
  choose N net using fun n : ℕ => c.net (1 / (n + 1)) (by positivity)
  have eH : ∀ᵐ t ∂U.law, H (g t, f t) = h t := by
    filter_upwards [c.triangle, ae_all_iff.2 net] with t a b
    refine ciInf_eq_of_forall_ge_of_forall_gt_exists_lt (fun k => by linarith [(abs_le.1 (a k)).1]) fun w l => ?_
    obtain ⟨n, l⟩ := exists_nat_one_div_lt (half_pos (sub_pos.2 l))
    exact (b n).imp fun k b => by linarith [(abs_le.1 (a k)).2, b.2]
  have mW : MeasurableSet {q | H q < r} := mH measurableSet_Iio
  have int := u.hasIntegral_prod v i mW
  have rat : K (u.prod v i {q | H q < r}) := by
    have := c.rational (Iio r)
    rwa [← Label.map_congr_ae (m := by fun_prop) eH, Label.map_apply _ measurableSet_Iio, ← show _ = U ((fun t => H (g t, f t)) ⁻¹' Iio r) from
      U.map_apply (f := fun t => (g t, f t)) (m := by fun_prop) mW, e] at this
  have tri : ∀ᵐ a ∂u.law, ∀ᵐ b ∂v.law, ∀ k, |b k - H (a, b)| ≤ a k := by
    refine Measure.ae_ae_of_ae_prod (p := fun q : (ℕ → ℝ) × (ℕ → ℝ) => ∀ k, |q.2 k - H q| ≤ q.1 k) ?_
    rw [← u.law_prod v i, ← e, Label.law_map, ae_map_iff (by fun_prop) (measurableSet_setOfPred.2 (by fun_prop))]
    filter_upwards [c.triangle, eH] with t a b; rwa [b]
  refine ⟨_, _, int, rat, fun ε e0 => ?_⟩
  · have t : Tendsto (fun n : ℕ => U.law.real {t | |f t 0 - r| ≤ 1 / (n + 1)}) atTop (𝓝 (U.law.real {t | f t 0 = r})) := by
      refine (ENNReal.tendsto_toReal (by finiteness)).comp (tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure _ _ (fun n => measurableSet_setOfPred.2 (by fun_prop)) fun t => ?_)
      by_cases q : f t 0 = r
      · exact .of_forall fun n => by simp [q]; positivity
      · exact (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (abs_pos.2 (sub_ne_zero.2 q))).mono (by simp [q])
    obtain ⟨n, l⟩ := (t.eventually_lt_const (show _ < ε by simpa [Measure.real, z])).exists
    refine ⟨N n, ?_⟩
    filter_upwards [tri, (ae_map_iff mg.aemeasurable (p := fun a => ∃ k < N n, a k ≤ 1 / (n + 1)) (measurableSet_setOfPred.2 (by fun_prop))).2 (net n)] with a x ⟨k, lt, y⟩
    refine mem_iUnion₂.2 ⟨k, lt, Metric.mem_closedBall.2 (le_trans ?_ l.le)⟩
    rw [Label.map_apply _ (measurable_prodMk_left mW)]
    refine (U.dist_eq (mf (measurable_prodMk_left mW)) (mk k measurableSet_Iio)).trans_le
      (le_of_le_of_eq ?_ (c.law k (V := {x : ℝ | |x - r| ≤ 1 / (n + 1)}) (measurableSet_setOfPred.2 (by fun_prop))))
    refine ENNReal.toReal_mono (by finiteness) (measure_mono_ae ((ae_of_ae_map mf.aemeasurable x).mono fun t x m => show |f t k - r| ≤ _ from ?_))
    have := abs_le.1 (x k)
    obtain ⟨a : H _ < r, b : ¬f t k < r⟩ | ⟨a : f t k < r, b : ¬H _ < r⟩ := m <;> rw [abs_le] <;> constructor <;> linarith

include p cl

theorem event_eq {r : ℝ} (z : U.law {t | f t 0 = r} = 0) (k) : U {t | f t k < r} = U {t | f t 0 < r} := by
  have mk k : Measurable (f · k) := c.mf.eval
  let Y k := U {t | f t k < r}
  obtain ⟨A, X, int, rat, near⟩ := c.exists_integral z
  choose M near using fun n : ℕ => near (1 / (n + 1)) (by positivity)
  let C := ⋂ n : ℕ, ⋃ k ∈ Iio (M n), Metric.closedBall (Y k) (1 / (n + 1))
  have cov (ε : ℝ) (e0 : 0 < ε) : ∃ n, ∀ Z ∈ C, ∃ k < n, dist Z (Y k) < ε :=
    let ⟨n, l⟩ := exists_nat_one_div_lt e0
    ⟨M n, fun Z m => let ⟨k, a, b⟩ := mem_iUnion₂.1 (mem_iInter.1 m n); ⟨k, a, l.trans_le' b⟩⟩
  have cC : IsCompact C := TotallyBounded.isCompact_of_isClosed (Metric.totallyBounded_iff.2 fun ε e0 =>
    let ⟨n, a⟩ := cov ε e0; ⟨Y '' Iio n, (finite_Iio n).image Y, fun Z m => by simpa using a Z m⟩)
    (isClosed_iInter fun n => (finite_Iio _).isClosed_biUnion fun _ _ => Metric.isClosed_closedBall)
  have sub : C ⊆ closure (range Y) := fun Z m => Metric.mem_closure_range_iff.2 fun ε e0 => let ⟨_, a⟩ := cov ε e0; (a Z m).imp fun _ => And.right
  have good : closure (range Y) ⊆ {Z | On Sᶜ Z} ∩ {Z | rk Z = rk (Y 0)} := by
    refine closure_minimal (range_subset_iff.2 fun k => ⟨?_, ?_⟩) ((On.closed Sᶜ Unit).inter (isClosed_eq continuous_rk continuous_const))
    · have := c.onf ((· k) ⁻¹' Iio r); rwa [Label.map_apply _ (measurable_pi_apply k measurableSet_Iio)] at this
    · exact (U.rk_eq (mk k (measurableSet_Iio (a := r)))).trans ((c.law k measurableSet_Iio).trans (U.rk_eq (mk 0 measurableSet_Iio)).symm)
  obtain ⟨Z, m, z⟩ := ae_mem p cl c.map_right_on int rat cC (r := rk (Y 0)) (fun _ m => good (sub m)) ((ae_all_iff.2 near).mono fun _ h => mem_iInter.2 h)
  have d k : dist (Y k) Z = dist (Y 0) Z := by simpa only [mem_Iio] using c.same k (V := Iio r) measurableSet_Iio z
  have cl : closure (range Y) ⊆ {X | dist X Z = dist (Y 0) Z} := 
    (Metric.isClosed_sphere (x := Z)).closure_subset_iff.2 (by rintro _ ⟨k, rfl⟩; exact d k)
  have : dist Z Z = dist (Y 0) Z := cl (sub m)
  rw [dist_self] at this
  have e k : Y k = Z := dist_eq_zero.1 ((d k).trans this.symm)
  exact (e k).trans (e 0).symm

theorem ae_eq (k) : ∀ᵐ t ∂U.law, f t k = f t 0 := by
  have mk k : Measurable (f · k) := by have := c.mf; fun_prop
  obtain ⟨s, l, n, d⟩ := ((Measure.countable_meas_level_set_pos (μ := U.law) (mk 0)).dense_compl ℝ).exists_countable_dense_subset
  have : ∀ᵐ t ∂U.law, ∀ r ∈ s, f t k < r ↔ f t 0 < r := (ae_ball_iff n).2 fun r m => by
    have := (U.dist_eq (mk k measurableSet_Iio) (mk 0 measurableSet_Iio)).symm.trans (dist_eq_zero.2 (c.event_eq p cl (r := r) (by simpa using l m) k))
    exact (measure_symmDiff_eq_zero_iff.1 ((measureReal_eq_zero_iff).1 this)).mem_iff
  refine this.mono fun t a => le_antisymm (not_lt.1 fun l => ?_) (not_lt.1 fun l => ?_) <;> obtain ⟨r, m, x, y⟩ := d.exists_between l
  exacts [y.not_gt ((a r m).2 x), y.not_gt ((a r m).1 x)]

end Code
end GaussianFoundations.Nullstellensatz.Imaginaries
