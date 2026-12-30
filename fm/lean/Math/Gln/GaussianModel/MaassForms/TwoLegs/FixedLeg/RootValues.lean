import Gln.GaussianModel.MaassForms.TwoLegs.FixedLeg.JetsToRoots
import Gln.GaussianModel.MaassForms.TwoLegs.FixedLeg.GenericTranslates

noncomputable section
namespace Maass.Legs.Frozen
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology MeasureTheory Set Rules
open GaussianFoundations.Fibres (corank sec)

variable {L Ω : Lin} [Tensor Ω] {Z : GaussianFoundations.Flow} {O : Set Z} {X Y : L.Sub Unit}

theorem map_sup_of_indep [Tensor L] {C P : Class L} (x : GaussianFoundations.PPoint C P Ω) (a : P X) (b : P Y) (i : Indep X Y) : x (X ⊔ Y) = x X ⊔ x Y :=
  (eq_of_le_of_rk_le (x.sup_le a b) (by rw [x.rk_eq (P.sup a b), i.rk_sup, (x.indep a b i).rk_sup, x.rk_eq a, x.rk_eq b])).symm

theorem exists_uniform {β : Type} [MetricSpace β] [MeasurableSpace β] [BorelSpace β] {q : Z → β} (c : Continuous q) (o : IsOpen O) (b : Bornology.IsBounded O)
    (n : O.Nonempty) : ∃ μ : Measure (closure (q '' O)), IsProbabilityMeasure μ ∧ μ.IsOpenPosMeasure ∧
      ∃ m > 0, ∀ V, MeasurableSet V → volume.real (q ⁻¹' (Subtype.val '' V) ∩ O) = m * μ.real V := by
  have pos := o.measure_ne_zero volume n
  have fin : volume O ≠ ⊤ := b.measure_lt_top.ne
  obtain ⟨μ, e⟩ : ∃ μ : Measure (closure (q '' O)), ∀ V, MeasurableSet V → μ V = (volume O)⁻¹ * volume (q ⁻¹' (Subtype.val '' V) ∩ O) :=
    ⟨(volume O)⁻¹ • ((volume.restrict O).map q).comap Subtype.val, fun V v => by
      rw [Measure.smul_apply, (MeasurableEmbedding.subtype_coe measurableSet_closure).comap_apply,
        Measure.map_apply c.measurable (measurableSet_closure.subtype_image v), Measure.restrict_apply' o.measurableSet]; rfl⟩
  have sub : q ⁻¹' closure (q '' O) ∩ O = O := inter_eq_right.2 (image_subset_iff.1 subset_closure)
  refine ⟨μ, ⟨?_⟩, ⟨?_⟩, _, ENNReal.toReal_pos pos fin, fun V v => ?_⟩
  · rw [e _ .univ, image_univ, Subtype.range_coe, sub, ENNReal.inv_mul_cancel pos fin]
  · rintro _ ⟨U, u, rfl⟩ ⟨t, m⟩
    rw [e _ (measurable_subtype_coe u.measurableSet), image_preimage_eq_inter_range, preimage_inter, inter_assoc, Subtype.range_coe, sub]
    obtain ⟨_, h, z, k, rfl⟩ := mem_closure_iff.1 t.2 _ u m
    exact mul_ne_zero (by simpa) (((u.preimage c).inter o).measure_ne_zero _ ⟨z, h, k⟩)
  · rw [Measure.real, Measure.real, ← ENNReal.toReal_mul, e V v, ENNReal.mul_inv_cancel_left pos fin]

variable [World L] [Sheaves L] [Places L] {c : Curve L Z} {K : SubField Ω} (x : c.Valued Ω)

theorem remainders {U : Bool → Set Z} (m : ∀ i, MeasurableSet (U i)) (b : ∀ i, Bornology.IsBounded (U i))
    (apart : Pairwise fun i j => ∀ s ∈ U i, ∀ t ∈ U j, s⁻¹ * t ∉ c.periods x) {h ε : ℝ} (pos : 0 < h) (e : 0 < ε) : ∀ᶠ k in atTop,
      (∑ i, volume.real (U i) - ε) * h ≤ corank (inter fun i => x (c.K k ((U i).indicator fun _ => h))) := by
  have (i : Bool) : ∃ W ⊆ U i, IsCompact W ∧ volume.real (U i) ≤ volume.real W + ε / 3 := by
    have e : 0 < ε / 3 := by positivity
    obtain ⟨W, l, c, h⟩ := (m i).exists_isCompact_lt_add (μ := volume) (b i).measure_lt_top.ne (ENNReal.ofReal_pos.2 e).ne'
    exact ⟨W, l, c, by simpa [e.le, Measure.real] using ENNReal.toReal_le_add h.le c.measure_ne_top (by simp)⟩
  choose W l k big using this
  have p i := isProfile_indicator (k i).measurableSet (k i).isBounded pos
  have t := c.tendsto_corank (x := fun _ => x) (by simp) k (fun i => c.pureOn_graph (p i) support_indicator_subset)
    fun i j n s a t b e => apart n s (l i a) t (l j b) (c.meet_self.1 e)
  simp only [c.mass_graph (p _), integral_indicator_const _ (k _).measurableSet, smul_eq_mul, ← Finset.sum_mul] at t
  refine (t.eventually_const_le (mul_lt_mul_of_pos_right (b := ∑ i, volume.real (U i) - ε) (by simp; linarith [big true, big false]) pos)).mono
    fun n h => h.trans (sub_le_sub_left (rk_mono ?_) _)
  rw [inter_eq_inf, inter_eq_inf]
  exact Finset.inf_mono_fun fun i _ => x.mono (c.alg_K _ _) (c.alg_K _ _)
    (c.K_anti (p i) (isProfile_indicator (m i) (b i) pos) (indicator_le_indicator_of_subset (l i) fun _ => pos.le) n)

theorem exists_roots [Complete Ω] (rich : K.Rich) (const : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, c.C X → K (x X)) (o : IsOpen O)
    (bdd : Bornology.IsBounded O) (some : O.Nonempty) (a : c.Alg X) (off : On c.σ.sitesᶜ X) (apart : ∀ s ∈ O, ∀ t ∈ O, s⁻¹ * t ∈ c.periods x → c.tr s X = c.tr t X)
    (band : ∀ h > 0, ∀ k : ℕ, mass (O.indicator fun _ => h) < k → K (x (c.K k (O.indicator fun _ => h)))) :
    ∃ (I : Type) (𝒰 : Ultrafilter I), (K.upow 𝒰).IsRoots (range fun Y : closure ((c.tr · X) '' O) => udiag 𝒰 Ω (x Y.1)) := by
  borelize (L.Sub Unit)
  have co := c.continuous_tr X
  have := isCompact_iff_compactSpace.1 ((bdd.isCompact_closure.image co).closure_of_subset (image_mono (subset_closure (s := O))))
  obtain ⟨μ, _, spread, m, mpos, vol⟩ := exists_uniform co o bdd some
  have (n : ℕ) : ∃ B, c.Alg B ∧ Bdl B ∧ On c.σ.sitesᶜ B ∧ dist X B < 1 / (n + 1) := by
    obtain ⟨B, (b : c.Expr B), d⟩ := Metric.mem_closure_iff.1 a _ (Nat.one_div_pos_of_nat (n := n))
    obtain ⟨g, e, o⟩ := exists_perm_off c.σ.countable off B
    replace b := Constants.expr_perm g b
    exact ⟨_, c.alg_of_expr b, c.isBundle_of_expr b, o, by rwa [← e, Emb.dist_eq]⟩
  choose B aB bB oB near using this
  choose δ dpos val using fun n => values_of_low (aB n) (bB n) (oB n) (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨S, sub, count, on, on'⟩ : ∃ S ⊆ c.σ.sitesᶜ, S.Countable ∧ On S X ∧ ∀ n, On S (B n) :=
    let ⟨S, k, h⟩ := exists_on_family fun n : Option ℕ => n.elim X B
    ⟨S ∩ _, inter_subset_right, k.mono inter_subset_left, On.inter (h none) off, fun n => On.inter (h (.some n)) (oB n)⟩
  have all (t : closure ((c.tr · X) '' O)) : c.Alg t.1 ∧ On S t.1 ∧ rk t.1 = rk X :=
    closure_minimal (t := {Y | c.Alg Y ∧ On S Y ∧ rk Y = rk X}) (image_subset_iff.2 fun z _ => ⟨c.alg_tr z a, c.on_tr z on, c.rk_tr z X⟩)
      ((c.closed_alg _).inter ((On.closed S _).inter (isClosed_eq continuous_rk continuous_const))) t.2
  obtain ⟨w, big⟩ := exists_nat_ge m
  choose f width dis using fun k => exists_frame c (k + w).succ_pos count
  obtain ⟨h, pos, low, wide⟩ : ∃ h : ℕ → ℝ, (∀ n, 0 < h n) ∧ h ≤ δ ∧ ∀ n k, h n * m < (f k).k := ⟨δ ⊓ 1, fun n => lt_min (dpos n) one_pos, inf_le_left,
    fun _ _ => (mul_le_of_le_one_left mpos.le inf_le_right).trans_lt (big.trans_lt (Nat.cast_lt.2 (by simp [width])))⟩
  let l : Filter (ℕ × ℕ) := atTop.curry atTop
  have : l.NeBot := (frequently_true_iff_neBot _).1 ((frequently_curry_iff _).2 (.of_forall fun _ => .of_forall fun _ => trivial))
  have ev (p : ℕ → ℕ → Prop) {ε : ℝ} (e : 0 < ε) (h : ∀ n : ℕ, 1 / (n + 1) ≤ ε → ∀ᶠ k in atTop, p n k) : ∀ᶠ i in l, p i.1 (f i.2).k :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const e).mono fun n k =>
      (tendsto_atTop_mono (g := fun k => (f k).k) (fun k => by simp [width]; omega) tendsto_id).eventually (h n k)
  let U (V : Set (closure ((c.tr · X) '' O))) := (c.tr · X) ⁻¹' (Subtype.val '' V) ∩ O
  let φ n V := (U V).indicator fun _ => h n
  have meas {V} (v : MeasurableSet V) : MeasurableSet (U V) := (co.measurable (measurableSet_closure.subtype_image v)).inter o.measurableSet
  have prof n {V} (v : MeasurableSet V) : IsProfile (φ n V) := isProfile_indicator (meas v) (bdd.subset inter_subset_right) (pos n)
  have size n {V} (v : MeasurableSet V) : mass (φ n V) = h n * m * μ.real V := by rw [mass, integral_indicator_const _ (meas v), vol V v]; simp; ring
  have whole n : φ n univ = O.indicator fun _ => h n := by
    simp only [φ, U]; rw [image_univ, Subtype.range_coe, inter_eq_right.2 (image_subset_iff.1 subset_closure)]
  have rank n k {V} (v : MeasurableSet V) : rk (x (c.K (f k).k (φ n V))) = (f k).k - h n * m * μ.real V := by
    rw [x.rk_eq (c.alg_K _ _), c.rk_K (prof n v), ← mass, size _ v, max_eq_left_iff, sub_nonneg]
    exact (mul_le_of_le_one_right (mul_pos (pos n) mpos).le measureReal_le_one).trans (wide n k).le
  have packed i {Y Y'} (a : c.Alg Y) (a' : c.Alg Y') (o : On (f i).Sᶜ Y) (o' : On (f i).Sᶜ Y') :
      exc (x (pack (f i).Φ Y)) (x (pack (f i).Φ Y')) = exc (x Y) (x Y') / (f i).k := by
    have n := (f i).const; have p := (f i).packing
    rw [x.map_pack n p a ((f i).indep o), x.map_pack n p a' ((f i).indep o'),
      (x.isPacking n p).excess_pack_eq_div_card (x.indep a (x.le n) ((f i).indep o)) (x.indep a' (x.le n) ((f i).indep o')), Nat.card_fin]
  have oK i ψ := (f i).off (c.on_K (f i).k ψ)
  have away i : Disjoint S (f i).sites := (subset_compl_iff_disjoint_right.1 sub).union_right (dis i).symm
  have oΓ n k : On (f k).Sᶜ (sec c.σ (f k).k (B n)) :=
    Class.reindex _ ((f k).off_Γ ((f k).dom_sheaf ⟨⟨c.reg_of_alg (aB n), On.mono (on' n) (away k).subset_compl_right⟩, bB n⟩))
  have rank' n k {V} (v : MeasurableSet V) : rk (x ((f k).K (φ n V))) = 1 - h n * m / (f k).k * μ.real V := by
    rw [x.rk_eq ((f k).alg_K _), Frame.K, (f k).packing.rk_pack ((f k).indep (oK k _)), ← x.rk_eq (c.alg_K _ _), rank n k v, Nat.card_fin]
    have := (f k).pos; field_simp
  have same t := (x.rk_eq (all t).1).trans (all t).2.2
  refine ⟨_, _, Jets.isRoots (A := fun t : closure _ => x t.1) (l := l) (E := fun i V => x ((f i.2).K (φ i.1 V)))
    (Γ := fun i => x (pack (f i.2).Φ (sec c.σ _ (B i.1)))) (j := fun i => h i.1 * m / (f i.2).k) ?_ rich spread count (fun t => x.on (all t).1 (all t).2.1)
    (x.continuous (all · |>.1) continuous_subtype_val) fun _ _ => (same _).trans (same _).symm⟩
  refine ⟨fun i => div_pos (mul_pos (pos _) mpos) (f _).pos,
    fun i => ⟨_, (f i.2).factor.countable, away _, fun _ => x.on ((f _).alg_K _) ((f _).factor.on_K _)⟩,
    fun (n, k) => ⟨?_, const (Class.pack _ (f k).const (Fibres.const_sec ..))⟩, fun i V W v w l => x.mono ((f _).alg_K _) ((f _).alg_K _)
      ((f _).factor.K_anti (prof _ v) (prof _ w) (indicator_le_indicator_of_subset (by unfold U; gcongr) fun _ => (pos _).le)),
    fun _ => rank' _ _, fun V W v w d ε e => ?_, fun ε e t => ?_, fun ε e t => ?_⟩
  · rw [Frame.K, x.map_pack (f k).const (f k).packing (c.alg_K _ _) ((f k).indep (oK k _)), whole]
    exact Class.pack _ (const (f k).const) (band _ (pos n) _ (by simpa [← whole, size] using wide n k))
  · refine (ev (fun n k => (m * μ.real V + m * μ.real W - m * ε) * h n ≤ k - rk (x (c.K k (φ n V)) ⊓ x (c.K k (φ n W)))) e fun n _ => ?_).mono fun (n, k) l => ?_
    · have := remainders x (U := fun i => U (bif i then V else W)) (fun i => meas (by cases i <;> assumption)) (fun _ => bdd.subset inter_subset_right)
        (fun i j n s ⟨⟨S, p, e⟩, a⟩ t ⟨⟨T, q, e'⟩, b⟩ h => by
          obtain rfl : S = T := Subtype.ext (e.trans ((apart s a t b h).trans e'.symm))
          cases i <;> cases j; exacts [n rfl, disjoint_left.1 d q p, disjoint_left.1 d p q, n rfl]) (pos n) (mul_pos mpos e)
      rw [← vol V v, ← vol W w]; simpa [corank, inter_eq_inf] using this
    have e := packed k (c.alg_K _ (φ n V)) (c.alg_K _ (φ n W)) (oK k _) (oK k _)
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← Frame.K, ← Frame.K, rank n k v, rank' n k v] at e
    linear_combination div_le_div_of_nonneg_right l (f k).pos.le - e
  · have e : 0 < ε / 3 := by positivity
    refine (ev (fun n k => (rk X - 2 * (ε / 3)) * corank (x (c.K k (φ n univ))) - ε / 3 * (h n * m) ≤ exc (x (sec c.σ k (B n))) (x (c.K k (φ n univ)))) e
      fun n l => (enough (Ω := Ω) (aB n) (bB n) (oB n) e (mul_pos e (mul_pos (pos n) mpos))).mono fun k h => ?_).mono fun (n, k) l => ?_
    · exact (sub_le_sub_right (mul_le_mul_of_nonneg_right (by linarith [near n, abs_le.1 (abs_rk_sub_le X (B n))]) (Fibres.corank_nonneg _)) _).trans
        (h x _ (x.on (c.alg_K _ _) (c.on_K _ _)))
    rw [corank, rank n k .univ] at l
    rw [Frame.K, packed k (x.le (Fibres.const_sec ..)) (c.alg_K _ _) (oΓ n k) (oK k _), same, ← mul_div_assoc]
    gcongr; simp at l; linarith
  replace e : 0 < ε / 3 := by positivity
  filter_upwards [eventually_smallSets_subset.2 (Metric.closedBall_mem_nhds t e)] with V close v
  filter_upwards [ev (fun n _ => 1 / (n + 1) ≤ ε / 3) e fun _ h => .of_forall fun _ => h] with (n, k) small
  have o := On.mono (all t).2.1 (away k).subset_compl_right
  replace val := val n (η := ε / 3 + ε / 3) (prof n v) (indicator_le' (fun _ _ => low n) fun _ _ => (dpos n).le) (all t).1 (On.mono (all t).2.1 sub) (fun z m => by
    obtain ⟨s, m, e⟩ := (support_indicator_subset m).1
    grw [excess_le_dist₂, dist_triangle_left _ _ (c.tr z X), (c.tr z).dist_eq a (aB n), near, small, ← show s.1 = c.tr z X from e]
    gcongr; exact close m) (f k).k
  grw [← excess_pack _ (oΓ n k) o, size n v, ← le_div_iff₀' (f k).pos] at val
  have := pos n
  grw [← map_sup_of_indep x ((f k).alg_K _) (all t).1 (On.indep_compl ((f k).factor.on_K _) o),
    x.exc_point_le₂ (x.le (Class.pack _ (f k).const (Fibres.const_sec ..))) (Class.sup _ ((f k).alg_K _) (all t).1), val, small]
  apply le_of_eq; ring

end Maass.Legs.Frozen
