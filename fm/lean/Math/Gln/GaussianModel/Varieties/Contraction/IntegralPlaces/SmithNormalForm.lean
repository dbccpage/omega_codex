import Gln.GaussianModel.Varieties.Contraction.IntegralPlaces.IntegralOperators
import Gln.GaussianModel.Foundations.Galois.Label.IndependentProducts
import Gln.GaussianModel.Foundations.MovingDivisors.RegularDivisors.Quantile

noncomputable section
namespace GaussianVarieties.Integral
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Sheaf Lin.Sub MeasureTheory Set Filter Topology Maass.Reduction.ValuationRanks.Valuations
open GaussianFoundations.Laurent (Op)
open scoped ENNReal
attribute [local simp] Lin.Map.mem_graph

theorem exists_limit {X : Type*} [MetricSpace X] [CompleteSpace X] {P : X → ℝ → Prop} (step : ∀ x t, P x t → ∀ ε > 0, ∃ y, P y ε ∧ dist x y ≤ t + ε)
    {x t} (h : P x t) {ε : ℝ} (pos : 0 < ε) : ∃ y, dist x y ≤ t + ε ∧ (y, 0) ∈ closure {p : X × ℝ | P p.1 p.2} := by
  choose! f p d using step
  let u (n : ℕ) : X := n.rec (f x t (ε / 4 * 2⁻¹ ^ 0)) fun n y => f y (ε / 4 * 2⁻¹ ^ n) (ε / 4 * 2⁻¹ ^ (n + 1))
  have k (n) : P (u n) (ε / 4 * 2⁻¹ ^ n) := n.rec (p _ _ h _ (by positivity)) fun _ h => p _ _ h _ (by positivity)
  have l (n) : dist (u n) (u (n + 1)) ≤ 3 * ε / 8 * 2⁻¹ ^ n := (d _ _ (k n) _ (by positivity)).trans_eq (by ring)
  obtain ⟨y, lim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ (by norm_num) l)
  refine ⟨y, ?_, mem_closure_of_tendsto (lim.prodMk_nhds (mul_zero (ε / 4) ▸ (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _)) (.of_forall k)⟩
  exact (dist_triangle _ (u 0) _).trans ((add_le_add (d _ _ h _ (by positivity)) (dist_le_of_le_geometric_of_tendsto₀ _ _ (by norm_num) l lim)).trans_eq (by ring))

theorem prod_lt_le {μ ν : Measure ℝ≥0∞} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s ε : ℝ} (s0 : 0 ≤ s) (e0 : 0 ≤ ε)
    (h : ∀ b, s ≤ 1 - μ.real (Ioi (.ofReal b)) → ν.real (Ioi (.ofReal b)) ≤ ε) : (μ.prod ν).real {e | e.1 < e.2} ≤ s + ε := by
  let q := sInf {e | ν.real (Ioi e) ≤ ε}
  refine (measureReal_mono (s₂ := Iio q ×ˢ univ ∪ univ ×ˢ Ioi q) fun e m => by simpa using (lt_or_ge e.1 q).imp_right (·.trans_lt m)).trans ((measureReal_union_le ..).trans ?_)
  simp only [measureReal_prod_prod, probReal_univ, mul_one, one_mul]
  refine add_le_add (not_lt.1 fun l => ?_) (not_lt.1 fun l => ?_)
  · obtain ⟨K, sub, c, l⟩ := measurableSet_Iio.exists_lt_isCompact_of_ne_top (μ := μ) (by simp) ((ENNReal.ofReal_lt_iff_lt_toReal s0 (by simp)).2 l)
    obtain ⟨e, m, top⟩ := c.exists_isGreatest (nonempty_of_measure_ne_zero l.ne_bot)
    have := h e.toReal
    rw [ENNReal.ofReal_toReal (sub m).out.ne_top, ← probReal_compl_eq_one_sub measurableSet_Ioi, compl_Ioi] at this
    exact (sub m).out.not_ge (sInf_le (this ((ENNReal.ofReal_le_iff_le_toReal (by simp)).1 (l.le.trans (measure_mono top)))))
  · have n : q ≠ ∞ := fun e => l.not_ge (by simpa [e])
    obtain ⟨b, k, l⟩ := exists_lt_real_Ioi (ν := ν) ((ENNReal.ofReal_toReal n).symm ▸ l)
    obtain ⟨e, m, k⟩ := sInf_lt_iff.1 ((ENNReal.lt_ofReal_iff_toReal_lt n).2 k)
    exact l.not_ge ((measureReal_mono (Ioi_subset_Ioi k.le)).trans m)

variable {L : Lin} [World L] [Sheaves L] [Places L] {v : L.Place} {ι κ : Type} [Finite ι] [Finite κ] {s t ε : ℝ} {X Y : L.Sub ι}

theorem exists_kernel (b : Bdl X) (f : Mat ι Unit) (t) (pos : 0 < ε) : ∃ K ≤ sheaf X, images ⊤ K ∧ 1 - ε ≤ tail (K.map f) v t ∧
    rk X - rk (image v K) ≤ 1 - tail ((sheaf X).map f) v t + ε := by
  set I := (sheaf X).map f
  have n0 := sub_nonneg.2 (tail_le_one I v t)
  obtain ⟨⟨g, sep⟩, k, lim⟩ := And.intro (Vanishing.exists_separate_all I) (Galois.exists_threshold (1 - tail I v t + ε / 4))
  obtain ⟨m, lo, hi⟩ := (((lim _ n0 (by simp)).eventually_le_const (u := ε) (by rwa [ite_eq_right (by linarith)])).and (eventually_imp_distrib_left.2 fun l =>
    (lim (1 - tail I v t + ε / 2) (by positivity) l).eventually_const_le (u := 1 - ε / 2) (by rw [ite_eq_left (by linarith)]; linarith))).exists
  obtain ⟨J, i, a, e⟩ : ∃ J : L.Sheaf Unit, images ⊤ J ∧ Sheaf.Apart J (sheaf X) ∧ ∀ w a, tail J w a = 1 - binTail (1 - tail I w a) m (k m) := by
    obtain ⟨h, a⟩ := exists_apart (sheaf X) (sorted (fun i => move (g i) I) m (k m))
    refine ⟨_, ?_, a.symm, fun w a => by rw [tail_move, tail_sorted (sep m) fun _ _ => by rw [tail_move]]⟩
    rw [Hom.map_sorted]; exact Class.sorted _ fun _ _ => by simp only [I, Hom.map_map, move_sheaf]; exact Class.map _ (images_sheaf trivial)
  refine ⟨sheaf X ⊓ J.comap f, inf_le_left, Class.inf _ (images_sheaf trivial) (Class.comap _ i), (tail_anti (map_le_iff.2 inf_le_right) v t).trans' (by rw [e]; linarith), ?_⟩
  have : share (sheaf X ⊓ J.comap f) v ≤ Nat.card ι - rk X + (1 - tail I v t + ε / 2 + ε / 2) := by
    refine (isClosed_le (continuous_share _) continuous_const).closure_subset (Measure.dense_of_ae (μ := volume) ?_ v)
    filter_upwards [tail_inf_comap f b a, ae_tail_zero (sheaf X ⊓ J.comap f)] with w x y
    grw [← y, x, prod_lt_le (s := 1 - tail I v t + ε / 2) (ε := ε / 2) (by positivity) (by positivity) fun c (l : _ ≤ 1 - tail I w c) => (e w c).trans_le ?_]
    linarith [hi (l.trans (by simp)), binTail_mono (by positivity) l (by simp) m (k m)]
  unfold share at this; linarith

theorem tail_le_of_lenTo {F G : L.Sheaf ι} (p : 0 < t) (h : ∀ s ∈ Icc 0 t, lenTo F v s ≤ lenTo G v s + ε * s) : tail G v 0 ≤ tail F v 0 + ε :=
  le_of_tendsto ((continuousWithinAt_tail G v 0).mono Ioi_subset_Ici_self) <| mem_of_superset (Ioc_mem_nhdsGT p) fun s m =>
    le_of_mul_le_mul_left (by linarith [h s ⟨m.1.le, m.2⟩, le_lenTo F v m.1.le, Places.lenTo_le G v m.1.le]) m.1

variable [Integers.Large L]

theorem exists_complement (v : L.Place) (X : L.Sub ι) (f : Mat ι κ) : ∃ C, Neutral C ∧ IsCompl ((val v X).map f) (val v C) :=
  let ⟨Q, a, b⟩ := exists_complements (v := v) countable_empty
  (b (Q.map (a (by simpa using on_univ X)))).imp fun _ => .imp_right And.right

theorem exists_span (b : Bdl X) (f : Mat ι Unit) (q : Mat ι κ) (inj : ∀ x ∈ val v X, q.app x = 0 → x = 0) (t) (pos : 0 < ε) : ∃ D, Neutral D ∧
    rk (X ⊓ D.comap q) ≤ 1 - tail ((sheaf X).map f) v t + ε ∧ rk D + rk X ≤ rk (X ⊓ D.comap q) + Nat.card κ ∧
      ∀ s ∈ Icc 0 t, lenTo ((sheaf X).map f) v s ≤ lenTo ((sheaf (X ⊓ D.comap q)).map f) v s + ε * s := by
  obtain ⟨K, l, i, deep, big⟩ := exists_kernel (v := v) b f t pos
  obtain ⟨D, n, c⟩ : ∃ D, Neutral D ∧ IsCompl ((image v K).map q) (val v D) := by
    obtain ⟨_, _, Y, g, -, b, rfl⟩ := images_iff.1 i
    rw [image_map, image_sheaf v b, Lin.Sub.map_map]; exact exists_complement ..
  have b' : Bdl (X ⊓ D.comap q) := Bdl.inf b (Class.comap _ n.1)
  have le : image v K ≤ val v X := image_sheaf v b ▸ (image v).mono l
  have sum : rk (image v (K ⊔ sheaf (X ⊓ D.comap q))) = rk (image v K) + rk (X ⊓ D.comap q) := by
    simpa [b', show image v K ⊓ val v (X ⊓ D.comap q) = ⊥ from eq_bot_iff.2 fun x m => inj x (le m.1) (c.1.le_bot ⟨⟨x, m.1, rfl⟩, (val v).le_comap inf_le_right m.2⟩)] using
      rk_sup_add_inf (image v K) (val v (X ⊓ D.comap q))
  have sub := sup_le l (sheaf_mono b (inf_le_left (b := D.comap q)))
  have up := rk_mono ((image v).mono sub); have all := rk_sup_add_inf ((image v K).map q) (val v D)
  rw [sum, image_sheaf v b, Spec.rk_eq] at up
  rw [c.sup_eq_top, c.inf_eq_bot, rk_map_eq fun x m => inj x (le m), Spec.rk_eq, rk_top, rk_bot] at all
  have low : rk D + rk X ≤ rk (X ⊓ D.comap q) + Nat.card κ := by
    have := rk_comap q D; unfold exc at this
    linarith [rk_sup_add_inf X (D.comap q), rk_le_card (X ⊔ D.comap q), rk_le_card (Lin.Sub.map q ⊤ ⊔ D)]
  refine ⟨D, n, by linarith, low, fun s ⟨p, m⟩ => ?_⟩
  have x := lenTo_map_le f sub v s; have y := le_lenTo (K ⊔ sheaf (X ⊓ D.comap q)) v p; have z := Places.lenTo_le (K.map f) v p
  rw [lenTo_sheaf b v p, Lin.Sub.map_sup] at x
  grw [tail_le_share, share, sum, sub_sub_cancel, ← show rk X ≤ rk (image v K) + rk (X ⊓ D.comap q) by linarith] at y
  grw [← antitone_tail _ v m, ← deep, Nat.card_unique, Nat.cast_one] at z
  linarith [lenTo_sup_add_inf (K.map f) ((sheaf (X ⊓ D.comap q)).map f) v s, lenTo_nonneg (K.map f ⊓ (sheaf (X ⊓ D.comap q)).map f) v s]

theorem mem_of_pol {x : Op L} (b : Bdl x.graph) (h : pol (val v) (asMap x) = 0) : x ∈ integralOperators₂ v := .of_pol (by rwa [Class.HasMap, graph_asMap]) h

theorem exists_proj (v : L.Place) {Z : L.Sub Unit} (b : Bdl Z) : ∃ p ∈ integralOperators₂ v, pol (val v) (asMap p) = 0 ∧ p * p = p ∧ p.range = Z ∧ Neutral p.ker := by
  obtain ⟨D, n, c⟩ := exists_complement v Z (1 : Mat Unit Unit)
  rw [Lin.Sub.map_one] at c
  obtain ⟨p, i, rfl, rfl⟩ := Laurent.Op.exists_proj (isCompl_of_val c)
  have k := @Laurent.Op.idem_apply L p (i := i)
  have z : pol (val v) (asMap p) = 0 := pol_proj c.1 (by simp) (by simp [k])
  refine ⟨p, mem_of_pol ?_ z, z, i, rfl, n⟩
  convert Bdl.inf (Class.comap (f := .snd) _ b) (Class.comap (f := .fst - .snd) _ n.1)
  ext; simp [← graph_asMap, funext_iff, Unique.forall_iff, sub_eq_zero]; grind

theorem exists_retraction (v : L.Place) {P : Class L} (l : Neutral ≤ P) (b : P X) : ∃ e : L.Map ι ι, P.HasMap e ∧ pol (val v) e = 0 ∧ (∀ u, e u ∈ X) ∧ ∀ u ∈ X, e u = u := by
  obtain ⟨D, n, c⟩ := exists_complement v X (1 : Mat ι ι)
  rw [Lin.Sub.map_one] at c
  have h := isCompl_of_val c
  obtain ⟨e, g⟩ : ∃ e : L.Map ι ι, e.graph = X.comap .snd ⊓ D.comap (.fst - .snd) := ⟨_, Lin.Map.graph_ofGraph _
    (top_unique fun x m => by obtain ⟨a, p, b, q, rfl⟩ := Lin.Sub.mem_sup.1 (h.sup_eq_top.ge m); exact mem_map_fst.2 ⟨a, by simpa [Lin.Sub.Rel, -Pi.add_apply, p]⟩)
    (bot_unique fun x m => (show X ⊓ D ≤ ⊥ from h.inf_eq_bot.le) (by simpa [← Pi.zero_def] using m))⟩
  have k (u w) : e u = w ↔ w ∈ X ∧ u - w ∈ D := by simpa using SetLike.ext_iff.1 g (Sum.elim u w)
  exact ⟨e, show P _ from g ▸ P.inf (P.comap b) (P.comap (l n)), pol_proj c.1 (fun u => ((k u _).1 rfl).1) (fun u => ((k u _).1 rfl).2), fun u => ((k u _).1 rfl).1, by simp +contextual [k]⟩

theorem exists_section {X : L.Sub (Unit ⊕ Unit)} (b : Bdl X) (pos : 0 < ε) : ∃ y ∈ integralOperators₂ v, 1 - tail ((sheaf X).map .fst) v 0 - ε ≤ rk (X ⊓ y.graph) := by
  let P (Y : L.Sub (Unit ⊕ Unit)) (t) := (Bdl Y ∧ ht Y ≤ ht X) ∧ Y ≤ X ∧ rk Y - (1 - tailOf .fst Y v 0) ≤ t
  have le {Y : L.Sub (Unit ⊕ Unit)} (b : Bdl Y) : 1 - tail ((sheaf Y).map .fst) v 0 ≤ rk (Y.map .fst) := by simpa [tailOf_eq _ b, add_comm] using le_tailOf .fst Y v 0
  obtain ⟨Y, d, m⟩ := exists_limit (P := P) (fun Y t ⟨⟨b, h⟩, l, k⟩ ε pos => by
    obtain ⟨a, p, u⟩ := exists_lt_tail (sub_lt_self (tail ((sheaf Y).map .fst) v 0) (half_pos pos))
    obtain ⟨D, n, r, -, s⟩ := exists_span (v := v) b .fst (1 : Mat _ (Unit ⊕ Unit)) (by simp) a (ε := ε / 4) (by positivity)
    rw [comap_one] at r s; rw [tailOf_eq _ b] at k
    have b' := Bdl.inf b n.1; have := tail_le_of_lenTo p s
    refine ⟨Y ⊓ D, ⟨⟨b', by linarith [ht_inf_le b n.1, n.2]⟩, inf_le_left.trans l, by rw [tailOf_eq _ b']; linarith⟩, ?_⟩
    rw [dist_comm, dist_of_le inf_le_left]; linarith [le b', rk_map_le .fst (Y ⊓ D)]) ⟨⟨b, le_rfl⟩, le_rfl, le_rfl⟩ pos
  obtain ⟨⟨c, -⟩, l, k⟩ : P Y 0 := (((Degrees.closed _).preimage continuous_fst).inter ((isClosed_le continuous_fst continuous_const).inter
    (isClosed_le (f := fun p : L.Sub _ × ℝ => rk p.1 - (1 - tailOf .fst p.1 v 0)) (by fun_prop) continuous_snd))).closure_subset m
  rw [tailOf_eq _ c] at k; rw [dist_comm, dist_of_le l, tailOf_eq _ b] at d
  obtain ⟨D, n, i⟩ := exists_complement v (Y.map .fst) (1 : Mat Unit Unit)
  rw [Lin.Sub.map_one] at i
  have z := Class.map (f := .fst) _ c; have g : Bdl (Y ⊔ D.map .inl) := Bdl.sup c (Class.map _ n.1)
  have full : tail ((sheaf (Y ⊔ D.map .inl)).map .fst) v 0 = 0 := tail_full fun t p => by
    have x := lenTo_sup_sub_le (map_sheaf_le .fst z (map_le_iff.1 le_rfl)) (sheaf D) v t
    rw [lenTo_sheaf z v p, lenTo_full (((tail_le_share ..).trans (by simp [share, z, n.1, i.sup_eq_top])).antisymm (tail_nonneg ..)) p] at x
    refine (lenTo_mono (F := (sheaf Y).map .fst ⊔ sheaf D) (sup_le (map_mono _ (sheaf_mono g le_sup_left))
      ((Lin.Sub.map_mono .fst (map_sheaf_le (X := D) .inl g fun x m => le_sup_right (a := Y) (Lin.Sub.mem_map.2 ⟨x, m, rfl⟩))).trans_eq' ((map_map_eq _ _ _ 1).trans (Lin.Sub.map_one _)))) v le_rfl).trans' ?_
    have y := le_lenTo ((sheaf Y).map .fst) v p
    rw [Nat.card_unique, Nat.cast_one] at x y ⊢; nlinarith [rk_map_le .fst Y]
  have all := rk_sup_add_inf (val v (Y.map .fst)) (val v D); have one := le g
  simp only [i.sup_eq_top, i.inf_eq_bot, Spec.rk_eq, rk_top, rk_bot, Nat.card_unique, Nat.cast_one] at all
  rw [full] at one
  obtain ⟨y, e⟩ := (Laurent.Op.exists_graph (Γ := Y ⊔ D.map .inl)).2 ⟨rk_eq_card.1 ((rk_le_card _).antisymm (by simpa using one)), rk_eq_zero.1 <| (rk_nonneg _).antisymm' (by
    linarith [show rk ((Y ⊔ D.map .inl).comap .inr) = rk (Y ⊔ D.map .inl) - rk ((Y ⊔ D.map .inl).map .fst) from rk_poles (Emb.id L).toSpec _, rk_sup_le Y (D.map .inl), le c, rk_map_le (.inl (κ := Unit)) D])⟩
  rw [← e, ← graph_asMap] at g full
  exact ⟨y, ⟨g, full⟩, by linarith [rk_mono (le_inf l (le_sup_left.trans e.ge))]⟩

theorem exists_span_of_pol {Q : L.Map ι Unit} (b : Bdl.HasMap Q) (z : pol (val v) Q = 0) (p : 0 ≤ t) (pos : 0 < ε) :
    ∃ y ∈ integralOperators₂ v, ‖y‖ ≤ 1 - tail (im Q) v t + ε ∧ lenTo (im ((asMap (1 - y)).comp Q)) v t = 0 := by
  have q := IsWhole.of_pol b z
  choose! y int val idem range _ using fun C (n : Neutral C) => exists_proj v (b.image n.1)
  let R (C) := (asMap (1 - y C)).comp Q
  have w {C} (n : Neutral C) : IsWhole v (asMap (1 - y C)) := sub_mem (one_mem (integralOperators₂ v)) (int C n)
  have kill {C} (n : Neutral C) {u} (m : u ∈ Q.image C) : y C (u ()) = u () := (Laurent.Op.mem_range_idem (idem C n)).1 ((range C n).ge m)
  have step {C} (n : Neutral C) {a} (l : t < a) {ε} (pos : 0 < ε) : ∃ D, Neutral D ∧ rk D ≤ 1 - tail (im (R C)) v a + ε ∧ 1 - tail (im (R (C ⊔ D))) v t ≤ ε := by
    have a0 := p.trans l.le; have r : IsWhole v (R C) := (w n).comp q
    obtain ⟨_, h⟩ := exists_value (x := Places.val v) (a := R C) ((pol_comp ..).trans (by
      obtain ⟨_, h⟩ := exists_value (val C n).le
      rw [z, ((HasValue.one.sub h).congr (b := asMap (1 - y C)) (by simp [funext_iff]) fun _ => rfl).pol_eq, add_zero]))
    obtain ⟨η, η0, small⟩ := exists_pos_mul_lt (mul_pos (sub_pos.2 l) pos) a
    obtain ⟨D, d, x, k, s⟩ := exists_span (v := v) r.bdl .snd .fst (by rw [h]; simp +contextual [funext_iff, eq_comm]) a (lt_min η0 pos)
    have n' := Neutral.sup n d
    refine ⟨D, d, by rw [Lin.Map.rk_graph] at k; unfold im; linarith [min_le_right η ε], le_of_mul_le_mul_left ?_ (sub_pos.2 l)⟩
    obtain ⟨e, ne, we, mem, i⟩ := exists_retraction v le_rfl d
    replace we := IsWhole.of_pol ne.1 we
    have f := (w n').frobenius r we a0; have g := le_lenTo_sub (im (R (C ⊔ D))) v p l.le
    rw [← Lin.Map.comp_assoc e (R C), show (asMap (1 - y (C ⊔ D))).comp (R C) = R (C ⊔ D) by
      ext u; simp [R, kill n' (u := fun _ => y C (Q u ())) (Lin.Map.image_mono _ le_sup_left ((range C n).le (by simp)))],
      show (R (C ⊔ D)).comp e = (0 : L.Map ι Unit) by ext u; simp [R, kill n' (u := Q (e u)) (Lin.Map.mem_image.2 ⟨_, le_sup_right (a := C) (mem u), rfl⟩)]] at f
    replace s := s a ⟨a0, le_rfl⟩
    grw [lenTo_mono (Lin.Sub.map_mono .snd (sheaf_mono (X := (R C).graph ⊓ D.comap .fst) (r.comp we).bdl fun u h => by simp at h ⊢; grind)) v le_rfl, min_le_left] at s
    have o := lenTo_le_rk (im (0 : L.Map ι Unit)) v a0
    rw [im, Hom.map_map, sat_sheaf (Class.HasMap.zero (P := Bdl)), show (0 : L.Map ι Unit).graph.map .snd = ⊥ from eq_bot_iff.2 (map_le_iff.2 fun _ => by simp [eq_comm]), rk_bot] at o
    simp only [im, Nat.card_unique, Nat.cast_one] at f g ⊢; linarith [lenTo_nonneg ((sheaf (R (C ⊔ D)).graph).map .snd) v t]
  obtain ⟨C, d, m⟩ := exists_limit (P := fun C s => Neutral C ∧ 1 - tail (im (R C)) v t ≤ s) (fun C s ⟨n, l⟩ ε pos => by
    obtain ⟨a, p, u⟩ := exists_lt_tail (sub_lt_self (tail (im (R C)) v t) (half_pos pos))
    obtain ⟨D, d, x, y⟩ := step n p (half_pos pos)
    exact ⟨C ⊔ D, ⟨Neutral.sup n d, by linarith⟩, by rw [dist_of_le le_sup_left]; linarith [rk_sup_le C D]⟩) (x := ⊥) ⟨Neutral.bot, le_rfl⟩ pos
  have n : Neutral C := closure_minimal (fun _ => And.left) ((closed_neutral ..).preimage continuous_fst) m
  rw [dist_of_le bot_le, rk_bot, show R ⊥ = Q by ext u ⟨⟩; simpa [R, funext_iff] using (range ⊥ Neutral.bot).le (x := fun _ => y ⊥ (Q u ())) (by simp)] at d
  refine ⟨y C, int C n, by grw [← Laurent.Op.rk_range, range C n, Lin.Map.rk_image_le, ← d, sub_zero], le_antisymm ?_ (lenTo_nonneg ..)⟩
  refine (closure_minimal (t := {x | lenTo (im (R C)) v t ≤ t * x.2 + exc x.1 C * t}) (fun ⟨D, s⟩ ⟨d, l⟩ => ?_) (isClosed_le continuous_const (by fun_prop)) m).trans (by simp)
  have a := (w n).comp ((w d).comp q); have c : IsWhole v (asMap ((1 - y C) * y D)) := (integralOperators₂ v).mul_mem (w n) (int D d)
  dsimp only [mem_ofPred_eq] at l ⊢
  grw [show R C = (asMap (1 - y C)).comp (R D) + (asMap ((1 - y C) * y D)).comp Q by ext; simp [R]; abel, a.lenTo_add (c.comp q) p, ((w n).comp_le ((w d).comp q) p).1,
    (c.comp_le q p).2, lenTo_le_norm c p, Places.lenTo_le _ v p, Nat.card_unique, Nat.cast_one, l]
  gcongr
  refine le_trans ?_ (Lin.Map.excess_image_le₄ Q D C)
  rw [← range C n, ← range D d]
  refine le_of_eq_of_le ?_ (Lin.Map.excess_image_le₄ (asMap (1 - y C)) ..)
  rw [show (asMap (1 - y C)).image (y C).range = ⊥ from eq_bot_iff.2 fun u m => by
    obtain ⟨u, k, rfl⟩ := Lin.Map.mem_image.1 m; simp [kill n ((range C n).le k), funext_iff], excess_bot₂, ← Laurent.Op.rk_range]
  congr 1; ext; simp [Laurent.exists_unit_fun, funext_iff, Unique.forall_iff]

end GaussianVarieties.Integral
