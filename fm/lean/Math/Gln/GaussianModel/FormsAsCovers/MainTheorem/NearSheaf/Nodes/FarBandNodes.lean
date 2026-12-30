import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Nodes.GlobalTestSum
import Gln.GaussianModel.FormsAsCovers.NearClass.CrossingNumbers.Node

namespace FormsAsCovers.Summit.Near

open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Sheaves FormsAsCovers.Tests.Space NumberField Fibres Filter Topology
open Grand (HasField Fld frank)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Graph (Pair graph step IsGauss)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Infinity.True (IsFamily)
open FormsAsCovers.Infinity.True.Finite (on)
open GaussianFoundations.Ideles (Place)
open MvPolynomial (X)

variable {P : Type} [Divisors P] {n N d : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] [NeZero d] [IsGauss (Fld n)]
  {pr : P → Pair n} {𝔭 : Place (Fld n)} {s : Finset (Place (Fld n))} {f : Lattices n N → ℝ} {ψ : ℝ → ℝ} {σ η r L c t t' : ℝ} {G V D : P → ℝ} {p : P}

theorem res_profile (h : IsFamily pr) (three : 3 ≤ frank n) (good : ↑N ∉ 𝔭.asIdeal) (w : IsShort f σ) (smooth : ContDiff ℝ 1 ψ) (g : G ∈ (whole P).Div)
    (div : D ∈ (whole P).Div) (pos : 0 ≤ D) (below : Below D (leg pr 𝔭)) (node : Below ((G ⊔ 0) ⊓ leg pr 𝔭) (special pr 𝔭))
    {E} (part : Period.IsPart (whole P) E (leg pr 𝔭))
    (eq : ∀ p t, 0 < G p → 0 < leg pr 𝔭 p → |t - σ| ≤ 1 / 4 → graph (pr p).det t ≠ 0 → D p = ψ t * E p ∧ E p ≤ graph (pr p).det t) :
    ∀ᶠ T in theories P d, ∀ ⦃a χ⦄, T.IsTest (T.LiesOn (special pr 𝔭)) a χ → ∀ ⦃M⦄, T.LiesOn G M →
      T.res D (test pr T f (special pr 𝔭) χ) M = T.res E (test pr T (ψ ∘ spot * f) (special pr 𝔭) χ) M := by
  have sp := isSpecial h (by omega) good
  have ins := isInside_leg h 𝔭
  let K := sp.charts
  obtain ⟨⟨_, adm⟩, _, _, bdd⟩ := And.intro (sp.2.admits K σ) K.net_bounded
  have x := w.rapid K
  have sψ := K.smooth_profile smooth
  have y : K.net.Rapid _ (ψ ∘ spot * f) := ⟨mul_mem sψ x.1, (Function.support_mul_subset_right ..).trans x.2, fun e => by
    obtain ⟨⟨A, pos, l⟩, B, q, k⟩ := And.intro (x.3 e) ((isCompact_closedBall σ (1 / 4)).image smooth.continuous).isBounded.exists_pos_norm_le
    refine ⟨B * A, by positivity, fun i z out => ?_⟩
    by_cases ne : f z = 0
    · rw [Pi.mul_apply, ne, mul_zero, abs_zero]; positivity
    rw [Pi.mul_apply, abs_mul, mul_div_assoc]; exact mul_le_mul (k _ ⟨_, w.2 ne, rfl⟩) (l i z out) (abs_nonneg _) q.le⟩
  have g' := sup_div g (zero_mem _)
  have dS := inf_div g' sp.1.div
  have sD := mem_small.2 ⟨on_div (Ω := sharp pr) div, below_on below⟩
  refine of_pads sp.1 ins ?_
  filter_upwards [eventually_inner_of_rich (eventually_countable_forall.2 fun l => FormsAsCovers.Near.Cross.signed_deep (K.patch (K.net.chart l)) (ψ := K.atlas.weight (K.net.chart l) (ψ ∘ spot))
      (w := K.atlas.weight (K.net.chart l) (K.net.part l * f)) three (on_div part.1) (part.2 ·) (below_on part.3) sD (on_div dS) adm.div (fun _ => min_le_right ..) fun p q e ne => by
        replace ne := (Atlas.weight_eq (K.net.part_smooth l x.1) e).symm.trans_ne ne
        have k := eq p _ (by simpa using (lt_min_iff.1 q).1) (lt_min_iff.1 (lt_min_iff.1 q).2).1 (w.2 (right_ne_zero_of_mul ne)) (((pr p).chain.fibreWeight_nonneg N).trans_lt (sp.2.lt_graph K e)).ne'
        refine ⟨k.1.trans (congrArg (· * _) (Atlas.weight_eq sψ e).symm), ?_⟩
        rw [(K.of_core e (K.net.part_core l f ne)).1, (K.isChart _).main e, Tube.view_zParameter, sp.2.level p (lt_min_iff.1 q).2, sub_zero, add_sub_cancel]
        exact k.2), sp.inner_test x.1 x.2, sp.inner_test y.1 y.2, eventually_inner_of_rich (K.net.isTest bdd adm sp.2.convexOn x), eventually_inner_of_rich (K.net.isTest bdd adm sp.2.convexOn y),
    eventually_inner_of_rich (K.net.isFar adm x.1 x.2), eventually_inner_of_rich (K.net.isFar adm y.1 y.2), inner_res div pos below, inner_res part.1 part.2 part.3, inner_mem dS,
    inner_whole (eventually_theories_of_rich (eventually_cones g' ins.1 node)), inner_whole (eventually_theories_of_rich (eventually_inf g' sp.1.div))]
    with I deep e e' ⟨_, sum⟩ ⟨_, sum'⟩ far far' res res' mem cones inf pads a χ t M m
  rw [← liesOn_sup_zero] at m
  obtain ⟨F, c⟩ := pads.exists_formal (cones m)
  have t' := I.isTest_iff.2 t
  replace e : test pr I.S f _ χ ∘ I.ι = _ := funext (e t)
  replace e' : test pr I.S _ _ χ ∘ I.ι = _ := funext (e' t)
  rw [res pads c (I.additive_iff.1 (e ▸ (sum _ _ t').2.1)), res' pads c (I.additive_iff.1 (e' ▸ (sum' _ _ t').2.1)), e, e']
  have all {t : ℕ → I.T.Ob → ℝ} (h : ∀ M, I.T.LiesOn (on _ (special pr 𝔭)) M → Summable (t · M)) (u) : HasSum (fun l => F.signed u (t l)) (F.signed u fun M => ∑' l, t l M) :=
    have k (G) := (thick_liesOn _).hasSum_act (fun N m => (h N m).hasSum) (I.T.todd G) (I.liesOn (F.cone G)); (k _).sub (k _)
  refine (all (sum _ _ t').1 _).unique ((all (sum' _ _ t').1 _).congr_fun fun l => deep l F (fun E a b => ?_) _ _ _ _ t' (far l _ _ t') ((far' l _ _ t').congr fun p q => ?_))
  · exact (I.inside.liesOn mem (le_inf le_sup_right sp.1.nonneg)).2 (inf _ (c a b ▸ (thick_liesOn _).cone (pads.eff a b) m) (I.inside.mem _))
  rw [Weight.mul_apply, Atlas.weight_eq sψ q, Atlas.weight_eq (K.net.part_smooth l x.1) q, Atlas.weight_eq (K.net.part_smooth l y.1) q]; exact mul_left_comm ..

set_option linter.unusedSectionVars false

theorem graph_mass (𝔭) (ne : graph (pr p).det t ≠ 0) :
    graph (pr p).det t = min (leg pr 𝔭 p) (Real.exp (-t) * leg' pr 𝔭 p) ∨ Real.exp (-t) * leg' pr 𝔭 p = leg pr 𝔭 p :=
  have := Graph.GraphBandOrders.graph_mass (pr p).det_fixed ne 𝔭; this.1.eq_or_lt'.imp_right this.2

theorem min_graph_le (𝔭) (ne : graph (pr p).det t ≠ 0) (l : -t ≤ 1) : min (graph (pr p).det t) (leg pr 𝔭 p) ≤ Real.exp 1 * special pr 𝔭 p := by
  rw [min_graph 𝔭 ne, special, Pi.inf_apply, mul_min_of_nonneg _ _ (Real.exp_pos 1).le]
  exact min_le_min (le_mul_of_one_le_left (leg_nonneg p) (by simp)) (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 l) (leg'_nonneg p))

theorem graph_deep (q : 0 < leg pr 𝔭 p) (deep : leg pr 𝔭 p ≤ graph (pr p).det t) (ne : graph (pr p).det t' ≠ 0) (lt : t' < t) : graph (pr p).det t' = leg pr 𝔭 p := by
  have l := min_eq_left_iff.1 ((min_graph 𝔭 (q.trans_le deep).ne').symm.trans (min_eq_right deep))
  replace l := l.trans_lt (mul_lt_mul_of_pos_right (Real.exp_lt_exp.2 (neg_lt_neg lt)) (pos_of_mul_pos_right (q.trans_le l) (Real.exp_pos _).le))
  exact ((graph_mass 𝔭 ne).resolve_right l.ne').trans (min_eq_left l.le)

theorem band_eq_graph_mul (near : ∀ t, ψ t ≠ 0 → |t - σ| ≤ 1 / 4) (ne : graph (pr p).det t ≠ 0) (l : |t - σ| ≤ 1 / 4) : Graph.band (pr p).det ψ = graph (pr p).det t * ψ t :=
  tsum_eq_single t fun r => not_imp_comm.1 fun n => graph_apart (pr p).det_fixed (left_ne_zero_of_mul n) ne <| by
    rw [abs_lt]; constructor <;> linarith [abs_le.1 l, abs_le.1 (near r (right_ne_zero_of_mul n)), Real.log_two_gt_d9]

theorem finite_of_special (q : 0 < special pr 𝔭 p) : Graph.IsFinite (pr p).det :=
  ⟨Graph.GraphBandOrders.sharp_of_pos (pos_of_mul_pos_left (lt_min_iff.1 q).1 Graph.GraphBandOrders.step_pos.le),
    by simpa using Graph.GraphBandOrders.sharp_of_pos (pos_of_mul_pos_left (lt_min_iff.1 q).2 Graph.GraphBandOrders.step_pos.le)⟩

theorem leg_null (h : IsFamily pr) (𝔭) : X (leg pr 𝔭) ∈ (whole P).null (special pr 𝔭) := by
  obtain ⟨G, rfl⟩ := Period.exists_good (n := n) (N := 1) (𝔭 := 𝔭) (by simpa using 𝔭.isPrime.one_notMem)
  have u := Set.mem_of_eq_of_mem (funext fun p => (Graph.val_anomalyExponent (pr p).det G.b).symm) (h.dets.unit _)
  have e (p) (q : 0 < special pr G.v p) : leg pr G.v p = (pr p).det.fieldAnomaly G.b := by
    have e : leg pr G.v p = max _ 0 := (Period.Local.zeros_fieldAnomaly G (pr p).det_fixed).1
    exact e.trans (max_eq_left (le_of_lt (by simpa using (lt_min_iff.1 q).1.trans_eq e)))
  exact cls_eq_zero.1 (cls_flat ⟨⟨_, unit_convex u, e⟩, _, unit_convex (neg_mem u), fun p q => congrArg Neg.neg (e p q)⟩ (isInside_leg h _).1)

theorem exists_meet (h : IsFamily pr) (band : OnBand pr η V) (div : D ∈ (whole P).Div) (pos : 0 ≤ D) (apart : ∀ p ∉ sharp pr, min (V p) (D p) ≤ 0) (long : η + r < L)
    (far : ∃ c > 0, ∀ p ∈ sharp pr, 0 < V p → 0 < D p → ∃ t, |t + L| ≤ r ∧ D p ≤ c * graph (pr p).det t) (all : ∀ 𝔭 (j : ℕ), |L - j * step 𝔭| ≤ η + r → 𝔭 ∈ s) :
    ∀ᶠ c in atTop, Meet V D c pr s := by
  obtain ⟨⟨a, pa, near⟩, b, pb, far⟩ := And.intro band.le far
  filter_upwards [eventually_ge_atTop ((a + b) * Real.exp 1), eventually_ge_atTop 0] with c big pc
  refine ⟨h, band.div, div, pos, pc, fun p => ?_⟩
  rw [Pi.smul_apply, Finset.sum_apply]
  obtain q | q := le_or_gt (min (V p) (D p)) 0
  · exact q.trans (mul_nonneg pc (Finset.sum_nonneg fun _ _ => special_nonneg p))
  have m := not_not.1 (mt (apart p) q.not_ge)
  obtain ⟨⟨t, x, l⟩, t', y, l'⟩ := And.intro (near p m (lt_min_iff.1 q).1) (far p m (lt_min_iff.1 q).1 (lt_min_iff.1 q).2)
  have g := pos_of_mul_pos_right ((lt_min_iff.1 q).1.trans_le l) pa.le
  have g' := pos_of_mul_pos_right ((lt_min_iff.1 q).2.trans_le l') pb.le
  rw [abs_le] at x y
  have lt : t' < t := by linarith
  obtain ⟨(𝔭 : Place (Fld n)), u, v⟩ := (Graph.graph_cases (pr p).det_fixed g.ne').resolve_right fun k => g'.ne' (k.2 _ lt.ne)
  obtain ⟨_, prog⟩ := (Graph.isProgression (pr p).det_fixed u v).support
  obtain ⟨⟨i, e⟩, i', e'⟩ := And.intro ((prog _).1 g.ne') ((prog _).1 g'.ne')
  obtain ⟨j, rfl⟩ := Int.le.dest (Int.cast_le (R := ℝ).1 (le_of_mul_le_mul_right (by linarith) (Graph.GraphBandOrders.step_pos (n := Graph.base n) (v := 𝔭))) : i' ≤ i)
  have mem := all 𝔭 j (by rw [show j * step (n := n) 𝔭 = t - t' by rw [e, e']; push_cast; simp only [step]; ring, abs_le]; constructor <;> linarith)
  have key : min (graph (pr p).det t) (graph (pr p).det t') ≤ min (graph (pr p).det t) (leg pr 𝔭 p) := le_min (min_le_left ..) <|
    (le_total _ _).elim min_le_of_left_le fun k => min_le_of_right_le (graph_deep (mul_pos u Graph.GraphBandOrders.step_pos) k g'.ne' lt).le
  refine .trans ?_ (mul_le_mul big (Finset.single_le_sum (fun _ _ => special_nonneg p) mem) (special_nonneg p) pc)
  calc _ ≤ (a + b) * min (graph (pr p).det t) (graph (pr p).det t') := by rw [mul_min_of_nonneg _ _ (by positivity)]; exact min_le_min (by nlinarith) (by nlinarith)
    _ ≤ _ := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (key.trans (min_graph_le (pr := pr) (p := p) 𝔭 g.ne' (by linarith [band.small]))) (by positivity)

open scoped ContDiff in
theorem res_band_eq_sum_fibres (three : 3 ≤ frank n) (band : OnBand pr η V) (meet : ∀ᶠ c in atTop, Meet V D c pr s) (good : ∀ 𝔭 ∈ s, ↑N ∉ 𝔭.asIdeal) (w : IsShort f σ)
    (w' : IsShort (ψ ∘ spot * f) σ) (long : σ < -1) (smooth : ContDiff ℝ ∞ ψ) (near : ∀ t, ψ t ≠ 0 → |t - σ| ≤ 1 / 4)
    (eq : ∀ 𝔭 ∈ s, ∀ p, 0 < special pr 𝔭 p → D p = Graph.band (pr p).det ψ) :
    ∀ᶠ T in theories P d, ∀ ⦃χ : _ → _⦄ ⦃u⦄, (∀ 𝔭 ∈ s, ∃ a, T.IsTest (T.LiesOn (special pr 𝔭)) a (χ 𝔭)) → Glues pr T s (fun 𝔭 => test pr T f (special pr 𝔭) (χ 𝔭)) u →
      ∀ M, T.LiesOn V M → T.res D u M = ∑ 𝔭 ∈ s, T.res (leg pr 𝔭) (test pr T (ψ ∘ spot * f) (special pr 𝔭) (χ 𝔭)) M := by
  obtain ⟨a, pa, le⟩ := band.le
  obtain ⟨c, h, big⟩ := (meet.and (eventually_ge_atTop (a * Real.exp 1))).exists
  have sp (𝔭 m) := isSpecial h.family (by omega) (good 𝔭 m)
  have ins := isInside_leg h.family
  have profile (𝔭 m) := res_profile (d := d) h.family three (good 𝔭 m) w (smooth.of_le (by simp)) h.deep_div (h.part 𝔭).1 (h.part 𝔭).2.1
    ((h.part 𝔭).2.2.trans (.of_le special_nonneg inf_le_left)) ((band.mono (sup_div h.deep_div (zero_mem _)) le_sup_right (sup_le h.deep_le band.nonneg)).below 𝔭)
    (.self (isInside_leg h.family 𝔭).1 leg_nonneg) fun p t q z l ne => by
      have sum : ∑ 𝔮 ∈ s, special pr 𝔮 p = special pr 𝔭 p := Finset.sum_eq_single_of_mem 𝔭 m fun 𝔮 _ n =>
        (special_nonneg p).antisymm' (not_lt.1 fun k => n (leg_unique (lt_min_iff.1 k).1 z))
      have low := sum ▸ h.le_deep q
      replace q : c * special pr 𝔭 p < V p := by simpa [sum] using q
      have v := (mul_nonneg h.pos (special_nonneg p)).trans_lt q
      obtain ⟨r, x, k⟩ := le p (sharp_of_leg z) v
      have g := pos_of_mul_pos_right (v.trans_le k) pa.le
      have small := min_graph_le 𝔭 g.ne' (by linarith [abs_le.1 x, band.small])
      have e := graph_deep z (min_eq_right_iff.1 ((min_choice ..).resolve_left fun e => q.not_ge (by
        have := special_nonneg (pr := pr) (𝔭 := 𝔭) p
        grw [k, ← e, small, ← big, mul_assoc]))) ne (by linarith [abs_le.1 x, abs_le.1 l, band.small] : t < r)
      exact ⟨(min_eq_left low).trans (by rw [eq 𝔭 m p (pos_of_mul_pos_right ((lt_min g z).trans_le small) (Real.exp_pos 1).le), band_eq_graph_mul near ne l, e, mul_comm]), e.ge⟩
  have flat (𝔭) (m : 𝔭 ∈ s) : X D ∈ (whole P).null (special pr 𝔭) := by
    obtain ⟨B, B', cB, cB', e⟩ := h.family.dets.flatOn_finite_band smooth (.of_support_subset_isCompact (isCompact_closedBall σ _) near)
    replace e (p) (q : 0 < special pr 𝔭 p) := (e p (finite_of_special q)).imp (eq 𝔭 m p q).trans (eq 𝔭 m p q).trans
    exact cls_eq_zero.1 (cls_flat ⟨⟨B, cB, fun p q => (e p q).1⟩, B', cB', fun p q => neg_eq_iff_eq_neg.2 (e p q).2⟩ h.div)
  filter_upwards [eventually_theories_of_rich (eventually_induct s h.special_div h.left c h.pos), eventually_theories_of_rich h.res_deep, eventually_theories_of_rich (eventually_inf h.left h.div), eventually_theories_of_rich (eventually_div h.div),
    s.eventually_all.2 profile, s.eventually_all.2 fun 𝔭 m => ((sp 𝔭 m).isLocal w).bound, s.eventually_all.2 fun 𝔭 m => ((sp 𝔭 m).isLocal w').bound,
    s.eventually_all.2 fun 𝔭 _ => eventually_theories_of_rich (eventually_res band.div (ins 𝔭).1 (ins 𝔭).2 (band.below 𝔭)),
    s.eventually_all.2 fun 𝔭 m => eventually_theories_of_rich ((eventually_null (flat 𝔭 m) (h.special_div 𝔭)).and (eventually_null (leg_null h.family 𝔭) (h.special_div 𝔭))),
    s.eventually_all.2 fun 𝔭 _ => s.eventually_all.2 fun 𝔮 _ => eventually_imp_distrib_left.2 fun n : 𝔭 ≠ 𝔮 =>
      eventually_theories_of_rich (eventually_away (h.special_div 𝔭) (ins 𝔮).1 (ins 𝔮).2 fun p q => not_lt.1 fun k => n (leg_unique (lt_min_iff.1 k).1 q))]
    with T induct deep inf div profile x y res null away χ u t g
  replace y (𝔭 m) := (y 𝔭 m).choose_spec (t 𝔭 m).choose_spec
  refine induct _ (fun A B C e a b c p q => ?_) (fun 𝔭 m M _ k => ?_) fun M _ k => (deep g k).trans (Finset.sum_congr rfl fun 𝔭 m => profile 𝔭 m (t 𝔭 m).choose_spec k)
  · rw [(thick_liesOn V).additive_res ⟨div, h.nonneg⟩ (g.1.mono fun N k => h.liesOn (inf N k.1 k.2)) e a b c, p, q, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun 𝔭 m => ((res 𝔭 m).2.1 (y 𝔭 m).1 e a b c).symm
  replace x := (x 𝔭 m).choose_spec (t 𝔭 m).choose_spec
  rw [(thick_liesOn _).res_congr ⟨div, h.nonneg⟩ (fun N k _ => g.eq m k) k, (thick_liesOn _).res_eq_op ⟨div, h.nonneg⟩ x.1 k, (null 𝔭 m).1 x k]
  refine (Finset.sum_eq_zero fun 𝔮 i => ?_).symm
  obtain rfl | ne := eq_or_ne 𝔭 𝔮
  exacts [((thick_liesOn _).res_eq_op (res 𝔭 m).1 (y 𝔭 m).1 k).trans ((null 𝔭 m).2 (y 𝔭 m) k), away 𝔭 m 𝔮 i ne (y 𝔮 i).1 k]

end FormsAsCovers.Summit.Near
