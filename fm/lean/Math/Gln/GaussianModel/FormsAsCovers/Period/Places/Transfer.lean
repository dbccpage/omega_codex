import Gln.GaussianModel.FormsAsCovers.Period.Places.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.HeightScalingEmbedding
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.HeightPreservingCopies

namespace FormsAsCovers.Period.Fast
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Graphs GaussianFoundations.Sheaf Lin.Sub FormsAsCovers.Close LanglandsGroupTheory Filter Topology MeasureTheory Set
open FormsAsCovers.Graph.Base (Stretches HasZeros le_rk_map lenAt_le_of_dist)
open LanglandsGroupTheory.Primes (placesOf)

variable {L D : Lin} [World L] [Sheaves L] [Places L] [World D] [Sheaves D] [Places D] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {V : L.Div}
  {X Y : L.Sub Unit} {δ ε t : ℝ} {g z : Z} {x : Grand.Auto L} {Q : L.Place → Prop}

theorem frequently_smul (p : 0 ≤ V) (n : 0 < t) : (∃ᵐ v, 0 < order (t • V) v ∧ Q v) ↔ ∃ᵐ v, 0 < order V v ∧ Q v :=
  frequently_congr ((order_smul p n.le).mono fun v e => by rw [e, mul_pos_iff_of_pos_left n])

theorem frequently_iff_places : (∃ᵐ v, 0 < order V v ∧ Q v) ↔ placesOf (order V) {v | Q v} ≠ 0 :=
  .trans (not_congr (.symm ((ae_withDensity_iff (measurable_order V).ennreal_ofReal).trans (by simp)))) frequently_ae_iff

theorem frequently_ext (φ : Ext L D) (p : 0 ≤ V) (d : 0 < ddeg V) (x : Bdl X) (y : Bdl Y) :
    (∃ᵐ v, 0 < order (φ.div V) v ∧ dist (val v (φ X)) (val v (φ Y)) ≤ δ) ↔ ∃ᵐ v, 0 < order V v ∧ dist (val v X) (val v Y) ≤ δ := by
  have q := φ.div_nonneg p
  wlog one : ddeg V = 1 generalizing V
  · have i := inv_pos.2 d
    rw [← frequently_smul p i, ← frequently_smul q i, ← map_smul]
    exact this (smul_nonneg i.le p) (by simp [d.ne']) (φ.div_nonneg (smul_nonneg i.le p)) (by simp [d.ne'])
  have i : Primes.IsImage (φ.toFieldEmbedding.toPartialFieldEmb ⊤) (order V) (order (φ.div V)) :=
    ⟨fun _ _ _ _ b => ⟨φ.bdl_iff.2 b, φ.ht_eq b⟩, ⟨order_nonneg _, (integral_order p).trans one⟩,
      ⟨order_nonneg _, by rw [integral_order q, φ.divisorDegree_div, one]⟩, fun f X t _ b n => by
      have := φ.lenAt_eq (t • V) f X
      rw [map_smul, lenAt_eq_lenMod _ (smul_nonneg n p) b, lenAt_eq_lenMod _ (smul_nonneg n q) (φ.bdl_iff.2 b)] at this
      exact (lenMod_congr (order_smul q n) _).symm.trans (this.trans (lenMod_congr (order_smul p n) _))⟩
  simp only [frequently_iff_places]
  exact not_congr (i.joint_law (X := fun _ : Unit => X) (Y := fun _ => Y) (fun _ => ⟨trivial, x⟩) (fun _ => ⟨trivial, y⟩)
    (s := {f | f () ≤ δ}) (measurableSet_le (by fun_prop) measurable_const)).congr_left

omit [Sheaves L] [Places L] [Sheaves D] [Places D] in
theorem hasZeros_ext (h : HasZeros ε V x) (φ : Ext L D) : HasZeros ε (φ.div V) (Grand.Auto.hom φ.toHom x) := by
  obtain ⟨B, b, l, d⟩ := h.size
  constructor <;> rw [Grand.Auto.graph_hom, φ.divisorDegree_div]
  exacts [⟨φ B, φ.bdl_iff.2 b, (φ.ht_eq b).trans_le l, (φ.dist_eq ..).trans_le d⟩, (φ.lenAt_eq ..).trans_le h.le]

theorem exists_median (p : 0 ≤ V) (n : 0 ≤ t) (e : 0 < ε) : ∃ δ > 0, ∀ ⦃x A⦄, HasZeros δ (t • V) x → Bdl A → dist x.1.graph A < δ →
    sheafCorank ((sheaf A).map .snd) < 1 / 2 ∧ ∫ v, |quantile ((sheaf A).map .snd) (1 / 2) v - t * order V v| < ε := by
  obtain ⟨δ, pos, small, lt⟩ := ((eventually_le_nhds (show (0 : ℝ) < 1 / 16 by simp)).and
    (ContinuousAt.eventually_lt (f := fun δ => 36 * δ * ddeg (t • V)) (g := fun _ => ε) (by fun_prop) (by fun_prop) (by simpa))).exists_gt
  refine ⟨δ, pos, fun x A h a d => ?_⟩
  replace d := (dist_comm ..).trans_le d.le
  rw [integral_congr_ae ((order_smul p n).mono fun v e => congrArg (|quantile _ _ v - ·|) e.symm)]
  replace p := smul_nonneg n p
  obtain ⟨B, b, l, d'⟩ := h.size
  have c : sheafCorank ((sheaf A).map .snd) < 1 / 2 := by rw [sheafCorank_unit, Hom.map_map, sat_sheaf a]; linarith [le_rk_map d]
  refine ⟨c, ((Graph.Base.integral_median_le (F := (sheaf B).map .snd) (integrable_order _) (order_nonneg _) ?_ c fun v u => ?_).trans ?_).trans_lt lt⟩
  · rw [Hom.map_map, sat_sheaf b]; linarith [le_rk_map d']
  · rw [← tailOf_eq _ a, ← tailOf_eq _ b]
    linarith [(le_abs_self _).trans (abs_tailOf_sub_le .snd A B v u), dist_triangle_right A B x.1.graph]
  rw [← lenAt_eq_lenMod _ p a, ← lenAt_eq_lenMod _ p b, Hom.map_map, sat_sheaf b, integral_order p, height_map_sheaf _ b]
  nlinarith [lenAt_le_of_dist .snd p d, lenAt_le_of_dist .snd p d', h.le, le_rk_map d', divisor_degree_nonneg p,
    ht_nonneg (X := B ⊓ ker .snd) (Bdl.inf b (Bdl.comap Bdl.bot))]

theorem tendsto_integral_min {A : L.Place → ℝ} (m : Measurable A) (p : 0 ≤ A) :
    Tendsto (fun t : ℝ => ENNReal.ofReal (t * ∫ v, min (t⁻¹ * order V v) (A v))) atTop (𝓝 (placesOf (order V) {v | 0 < A v})) := by
  have s := measurableSet_lt (measurable_const (a := 0)) m
  rw [placesOf, withDensity_apply _ s, ← ofReal_integral_eq_lintegral_ofReal (integrable_order V).restrict (.of_forall (order_nonneg V)), ← integral_indicator s]
  refine ENNReal.tendsto_ofReal ((tendsto_integral_filter_of_dominated_convergence (F := fun t v => min (order V v) (t * A v)) (order V)
    (.of_forall fun t => ((measurable_order V).min (m.const_mul t)).aestronglyMeasurable) ((eventually_ge_atTop 0).mono fun t n => .of_forall fun v =>
      (Real.norm_of_nonneg (le_min (order_nonneg V v) (mul_nonneg n (p v)))).trans_le (min_le_left ..)) (integrable_order V) (.of_forall fun v => ?_)).congr'
    ((eventually_gt_atTop 0).mono fun t n => by simp [← integral_const_mul, mul_min_of_nonneg _ _ n.le, n.ne']))
  obtain (e : 0 = A v) | (l : 0 < A v) := (p v).eq_or_lt
  · simp [← e, order_nonneg]
  · exact tendsto_nhds_of_eventually_eq (((tendsto_id.atTop_mul_const l).eventually_ge_atTop (order V v)).mono (by simp [l]))

variable [Integers.Large L]

omit [Sheaves L] [Places L] in
theorem exists_subbundle_dist_lt₂ {ι : Type} [Finite ι] {X : L.Sub ι} (m : N.field X) (p : 0 < ε) : ∃ B, (N.field B ∧ Bdl B) ∧ dist X B < ε := by
  obtain ⟨A, a, ⟨_, fin⟩, -, gen⟩ := N.exists_generator
  let K : SubField L := ⟨(N.field.toClass ⊓ Bdl).closure, Class.closed_closure _, fun g _ h => by
    obtain ⟨B, b, t⟩ := Class.closure_iff_seq.1 h
    exact Class.closure_iff_seq.2 ⟨_, fun n => ⟨N.field.perm_mem g (b n).1, by simpa using (b n).2⟩, ((perm g).continuous.tendsto _).comp t⟩⟩
  exact Metric.mem_closure_iff.1 ((fieldOf_le (F := K)).2 ⟨fun _ _ _ n => subset_closure ⟨N.act.constants_le n, Neutral.bdl n⟩,
    fun z => subset_closure ⟨N.act.mem z a, (fin z).1⟩⟩ (gen.ge m)) ε p

omit [Sheaves L] [Places L] in
variable (N) in
theorem stretches (g) : Stretches ((N.act g).toPartialRankEmbedding.restrict (inf_le_left (b := Bdl))) (Z.exp g) := by
  obtain ⟨D, _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  have k {ι : Type} [Finite ι] {X : L.Sub ι} (h : N.field X ∧ Bdl X) := R.tr_ext h.1 g ▸ R.curve.bundle_translate_and_height (R.alg h.1) (R.ext.bdl_iff.2 h.2) g
  exact ⟨⟨(·.2), fun h => R.ext.bdl_iff.1 (k h).1, fun s _ h => ⟨⟨N.field.perm_mem s h.1, by simpa using h.2⟩, (N.act g).map_perm s h.1⟩,
    fun ι _ _ => (World.exists_packing (L := L) ι).imp fun _ h => ⟨h.1, h.2, ⟨N.act.constants_le h.2, h.2.1⟩, N.act.const g h.2⟩⟩,
    Real.exp_pos _, fun h => (R.ext.ht_eq (R.ext.bdl_iff.1 (k h).1)).symm.trans (R.ext.ht_eq h.2 ▸ (k h).2)⟩

theorem places_le (p : 0 ≤ V) (e : Z.pos g = 0) (h : ∀ t > (0 : ℝ), ∀ ε > 0, ∃ x, HasZeros ε (t • V) x ∧ N.field x.1.graph ∧ N.act g x.1.graph = x.1.graph)
    (x : N.field X) (y : N.field Y) (l : δ < ε) :
    placesOf (order V) {v | dist (val v X) (val v Y) ≤ δ} ≤ placesOf (order V) {v | dist (val v (N.act g X)) (val v (N.act g Y)) ≤ ε} := by
  suffices key : ∀ {X Y : L.Sub Unit} δ, N.field X ∧ Bdl X → N.field Y ∧ Bdl Y →
      placesOf (order V) {v | dist (val v X) (val v Y) < δ} ≤ placesOf (order V) {v | dist (val v (N.act g X)) (val v (N.act g Y)) ≤ δ} by
    obtain ⟨A, a, d⟩ := exists_subbundle_dist_lt₂ x (ε := (ε - δ) / 4) (by linarith)
    obtain ⟨B, b, d'⟩ := exists_subbundle_dist_lt₂ y (ε := (ε - δ) / 4) (by linarith)
    have lip (v : L.Place) (X Y A B : L.Sub Unit) :=
      abs_sub_le_iff.1 ((dist_dist_dist_le ..).trans (add_le_add ((val v).dist_le X A) ((val v).dist_le Y B)))
    refine (measure_mono fun v (m : _ ≤ δ) => ?_).trans ((key ((δ + ε) / 2) a b).trans (measure_mono fun v (m : _ ≤ (δ + ε) / 2) => ?_)) <;> rw [mem_ofPred_eq]
    · linarith [lip v X Y A B]
    · linarith [lip v (N.act g X) (N.act g Y) (N.act g A) (N.act g B), (N.act g).dist_eq x a.1, (N.act g).dist_eq y b.1]
  intro X Y δ x y
  have d := (N.act g).dist_eq x.1 y.1
  obtain l | l := le_or_gt (dist X Y) δ
  · exact measure_mono fun v _ => ((val v).dist_le ..).trans (d.trans_le l)
  have key {X Y : L.Sub Unit} (x : Bdl X) (y : Bdl Y) (l : δ < dist X Y) {t} (r : t = 1 - (rk X + rk Y + δ) / 2) : sheafCorank (sheaf X ⊔ sheaf Y) < t ∧
      placesOf (order V) {v | 0 < quantile (sheaf X ⊔ sheaf Y) t v} = placesOf (order V) {v | dist (val v X) (val v Y) < δ} := by
    have k : sheafCorank (sheaf X ⊔ sheaf Y) < t := by
      rw [dist_eq_excess_add_excess, exc, exc, sup_comm Y] at l
      rw [sheafCorank_unit, Hom.map_sup, sat_sheaf x, sat_sheaf y]; linarith
    refine ⟨k, measure_congr ((withDensity_absolutelyContinuous ..).ae_eq (eventuallyEqSet_iff.2 ?_))⟩
    filter_upwards [ae_lt_quantile_iff (sheaf X ⊔ sheaf Y), ae_excAt_zero X Y, ae_excAt_zero Y X] with v q a b
    rw [q t k 0 le_rfl, dist_eq_excess_add_excess, ← a, ← b, excessAtDepth_swap X Y, excAt_eq x y, Nat.card_unique, Nat.cast_one]
    constructor <;> intro <;> linarith
  have s := stretches N g
  rw [Flow.exp, e, Real.exp_zero] at s
  have a := key x.2 y.2 l rfl
  have a' := key (X := N.act g X) (Y := N.act g Y) (s.isBundleCondition x) (s.isBundleCondition y) (d ▸ l) (t := 1 - (rk X + rk Y + δ) / 2) (by simp [x.1, y.1])
  refine le_trans (le_of_eq ?_) (a'.2.trans_le (measure_mono fun _ (m : _ < δ) => m.le))
  refine a.2 ▸ tendsto_nhds_unique_of_eventuallyEq (tendsto_integral_min (measurable_quantile ..) (quantile_nonneg _ _))
    (tendsto_integral_min (measurable_quantile ..) (quantile_nonneg _ _)) ((eventually_gt_atTop 0).mono fun t n => ?_)
  replace n := inv_pos.2 n
  have := s.integral_min_of_near ((integrable_order V).const_mul t⁻¹) (s.quantile ((twin_sheaf x).sup s.1 (twin_sheaf y)) a.1 a'.1) fun ε e => by
    obtain ⟨δ, pos, med⟩ := exists_median p n.le e
    obtain ⟨x, z, m, fix⟩ := h _ n δ pos
    obtain ⟨B, b, d⟩ := exists_subbundle_dist_lt₂ m pos
    have q := med z b.2 d
    have q' := med z (A := N.act g B) (s.isBundleCondition b) (by rwa [← fix, (N.act g).dist_eq m b.1])
    exact ⟨1, _, _, one_pos, s.quantile ((twin_sheaf b).map .snd) q.1 q'.1, by simpa using q.2.le, by simpa using! q'.2.le⟩
  simp only [one_mul] at this
  exact congrArg (ENNReal.ofReal <| t * ·) this.symm

variable {F : Type} [Field F] [NumberField F] {Λ : Labels N F} (R : Realisation N D)

namespace IsRational
variable (h : IsRational Λ V) (p : 0 ≤ V)
include h p

omit [Sheaves L] [Places L] [Integers.Large L] in
theorem regular ⦃t : ℝ⦄ (n : 0 ≤ t) : R.curve.Regular (t • order (R.ext.div V)) := by
  obtain rfl | n := n.eq_or_lt
  · simpa using R.curve.C.regularLaws.zero
  refine R.curve.C.regularLaws.closed ((integrable_order _).smul t) fun ε e => ?_
  obtain ⟨δ, pos, med⟩ := exists_median (R.ext.div_nonneg p) n.le e
  obtain ⟨x, z, m, -⟩ := h t n δ pos
  obtain ⟨A, a, d⟩ := Metric.mem_closure_iff.1 (R.alg m) δ pos
  have q := med (map_smul R.ext.div t V ▸ hasZeros_ext z R.ext) (R.curve.isBundle_of_expr a) (by rwa [Grand.Auto.graph_hom])
  exact ⟨_, R.curve.C.regularLaws.quantile ⟨_, _, A, .snd, R.curve.reg_of_alg (R.curve.alg_of_expr a), R.curve.isBundle_of_expr a, rfl⟩ q.1,
    by simpa [abs_sub_comm] using q.2⟩

theorem frequently_stab (d : 0 < ddeg V) (m : z ∈ periods N V) (k : g ∈ Λ.group) :
    ∀ U ∈ 𝓝 (g⁻¹ * (z * g)), ∃ᵐ v, 0 < order (R.ext.div V) v ∧ ∃ u ∈ R.curve.stab v, u ∈ U := by
  wlog e : Z.pos g = 0 generalizing g
  · convert this (mul_mem (RayClassTheory.real_mem Λ.isOpen (-Z.pos g)) k) (by simp) using 4
    rw [← mul_assoc z, ← Z.real_comm _ z]; group
  intro U n
  obtain ⟨r, pos, sub⟩ := Metric.mem_nhds_iff.1 n
  obtain ⟨K, δ, expr, -, δ0, near, -⟩ := R.curve.exists_near_recurrence pos
  refine Frequently.mono ?_ fun v => And.imp_right fun l => (near v g (z * g) l).imp fun _ => .imp_right (sub ·)
  obtain ⟨s, div, inv, copy⟩ := Motives.GaloisCurveConstruction.exists_span R (TopologicalSpace.isSeparable_range (R.curve.continuous_tr K)) fun _ : Unit => V
  obtain ⟨W, w, i, rfl⟩ : ∃ W, 0 ≤ W ∧ s.i.div W = R.ext.div V ∧ s.j.div W = V := (div ()).elim fun W h =>
    ⟨W ⊔ 0, le_sup_right, by simp [Ext.div_sup, h, p, R.ext.div_nonneg p]⟩
  obtain ⟨mem, act⟩ := copy K ⟨1, by simp⟩ (R.curve.alg_of_expr expr)
  replace inv u := inv (R.curve.tr u K) ⟨u, rfl⟩
  have b u : Bdl (s.inv (R.curve.tr u K)) := s.i.bdl_iff.1 ((inv u).symm ▸ R.curve.isBundle_of_expr (R.curve.expr_tr u expr))
  rw [s.j.divisorDegree_div] at d
  rw [← i, ← inv g, ← inv (z * g), frequently_ext s.i w d (b _) (b _), ← frequently_ext s.j w d (b _) (b _), ← act, ← act, N.act.mul_apply _ _ mem,
    frequently_iff_places]
  refine ne_bot_of_le_ne_bot (frequently_iff_places.1 ?_)
    (places_le p e (fun t n ε q => (h t n ε q).imp fun _ h => ⟨h.1, h.2.1, h.2.2 g k e⟩) mem (N.act.mem z mem) (half_lt_self δ0))
  exact (m _ (Metric.tendsto_nhds.1 ((N.act.continuous mem).tendsto z) _ (half_pos δ0))).mono fun v => .imp_right fun ⟨u, per, l⟩ =>
    per _ _ mem ▸ ((val v).dist_le ..).trans (le_of_lt l)

end IsRational
end FormsAsCovers.Period.Fast
