import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.TameFibres
import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.TermRepresentatives

noncomputable section

namespace SteinbergForms.Cover
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass RankTwoForms Filter Topology Filling Lin.Sub

namespace Lengths

variable {K : Lin} [Tensor K] [Complete K] [IsRich K] {P ι κ J : Type} [Finite ι] [Finite κ] [Fintype J] {G : DimGroup} [MulAction G P] {V : Variety K G P}
  (v : V.Var) (u : Width) {A B : K.Sub ι} {c d w ε : ℝ} {𝒰 : Ultrafilter ℕ}

structure Lacks (A : K.Sub ι) (d : ℝ) : Prop where
  field : v.field A
  le : ∀ᶠ R in Site.large, ∀ Q ∈ v.frames, Q.width = u → Disjoint Q.sites R → v.dom Q A ∧ v.deficit Q A ≤ d

variable {v u}

namespace Lacks

theorem of_le (a : v.field A) {U : Set Site} (c : U.Countable) (o : On U A) (h : ∀ Q ∈ v.frames, Q.width = u → Disjoint Q.sites U → v.deficit Q A ≤ d) : Lacks v u A d :=
  ⟨a, (Site.eventually_subset c).mono fun _ s Q m e k => ⟨⟨a, On.compl o (k.mono_right s)⟩, h Q m e (k.mono_right s)⟩⟩

theorem const (c : v.const A) : Lacks v u A 0 :=
  have ⟨_, u, o⟩ := exists_on A; of_le (v.const_le c) u o fun _ m _ d => (v.deficit_const m c (On.compl o d)).le

theorem imp (h : Lacks v u A c) {C : K.Sub κ} (m : ∀ P : Class K, P A → P C) (l : ∀ Q ∈ v.frames, v.dom Q A → v.deficit Q A ≤ c → v.deficit Q C ≤ d) : Lacks v u C d :=
  ⟨m _ h.1, h.le.mono fun _ h Q k e d => have ⟨a, b⟩ := h Q k e d; ⟨m _ a, l Q k a b⟩⟩

theorem mono (h : Lacks v u A c) (l : c ≤ d) : Lacks v u A d := h.imp (fun _ => id) fun _ _ _ => l.trans'

theorem inf (h : Lacks v u A c) (k : Lacks v u B d) : Lacks v u (A ⊓ B) (c + d) := ⟨Class.inf _ h.1 k.1, (h.le.and k.le).mono fun _ h Q m e o =>
  have ⟨a, x⟩ := h.1 Q m e o; have ⟨b, y⟩ := h.2 Q m e o
  ⟨Class.inf _ a b, by linarith [v.deficit_sup_inf m a b, v.deficit_nonneg m (Class.sup _ a b)]⟩⟩

protected theorem map (h : Lacks v u A c) (f : Mat ι κ) : Lacks v u (A.map f) c := h.imp (fun P => P.map) fun _ m a l => by
  linarith [v.deficit_exact m a f, v.deficit_nonneg m (Class.inf _ a (Class.comap _ (f := f) (Class.bot _)))]

protected theorem comap (h : Lacks v u A c) (f : Mat κ ι) : Lacks v u (A.comap f) c := h.imp (fun P => P.comap) fun _ m a => (v.deficit_comap_le m a f).trans

protected theorem inter {A : κ → K.Sub ι} (h : ∀ k, Lacks v u (A k) c) : Lacks v u (inter A) (Nat.card κ * c) := by
  let := Fintype.ofFinite κ
  suffices ∀ s : Finset κ, Lacks v u (s.inf A) (s.card * c) from (this .univ).mono (by simp)
  intro s
  induction s using Finset.cons_induction with
  | empty => simpa using const (Class.top _)
  | cons k s _ ih => simpa [add_mul, add_comm] using (h k).inf ih

theorem box {T T' α β} (m : T ∈ v.frames) (m' : T' ∈ v.frames) (apart : Disjoint T.sites T'.sites) (f : V.Fits T α) (f' : V.Fits T' β)
    (l : ∀ k, T.width k ≤ w ∧ T'.width k ≤ w) (wide : ∀ k, 2 * w ≤ u k) :
    Lacks v u (T.box T' v.pt α β) (T.unit * α.area * (T'.unit * β.area) * (G.vol (u + both (4 * w)) / G.vol u - 1)) := by
  have a := v.field_K m α; have b := v.field_K m' β; have c := v.const_le (v.const_space m); have c' := v.const_le (v.const_space m')
  refine of_le (by unfold Frame.box; in_class) (T.countable.union T'.countable) (T.on_box ..) ?_
  rintro Q q rfl d
  obtain ⟨d, d'⟩ := Set.disjoint_union_right.1 d
  have small k : V.bound * α.peak k ≤ T.width k ∧ V.bound * β.peak k ≤ T'.width k := ⟨f.wide k, f'.wide k⟩
  have star := V.star_le (T := Q) (L := (cond · T T')) (α := (cond · α β)) ⟨v.subset q, fun k => by simp; linarith [small k, l k, wide k], by simp [f, f'], by simp [d, d'],
    by simp [Pairwise, apart, apart.symm]⟩
  have o : On Q.sitesᶜ (T.space ⊓ T'.space) := Class.inf _ (On.compl T.on_space d) (On.compl T'.on_space d')
  have le : Q.space ⊓ (T.space ⊓ T'.space) ⊓ (Q.D T α ⊔ Q.D T' β) ≤ v.Γ Q (T.box T' v.pt α β) := by
    rw [show T.box T' v.pt α β = T.space ⊓ T'.space ⊓ (T.K v.pt α ⊔ T'.K v.pt β) by
      rw [inf_comm, ← inf_assoc, sup_inf_assoc_of_le _ (T.K_le ..), sup_comm, sup_inf_assoc_of_le _ (inf_le_of_left_le (T'.K_le ..)), sup_comm, Frame.box, inf_comm T.space],
      v.Γ_inf q ⟨Class.inf _ c c', o⟩ ⟨Class.sup _ a b, Class.sup _ (On.compl (T.on_K ..) d) (On.compl (T'.on_K ..) d')⟩,
      v.Γ_const q (Class.inf _ (v.const_space m) (v.const_space m')) o, ← v.Γ_K q m d ⟨v.subset q, f.small, fun k => ?_⟩ f, ← v.Γ_K q m' d' ⟨v.subset q, f'.small, fun k => ?_⟩ f']
    · exact inf_le_inf (by simp [inf_comm]) (sup_le (v.Γ_mono _ le_sup_left) (v.Γ_mono _ le_sup_right))
    all_goals simp; linarith [small k, l k, wide k, T.width_pos k]
  have e := Frame.excess_box_eq_mul apart v.pt α β
  rw [V.exc_K f, V.exc_K f', excess_of_ge₂ (T.box_le ..)] at e
  simp only [Fintype.univ_bool, Finset.inf_insert, Finset.sup_insert, Finset.inf_singleton, Finset.sup_singleton, Finset.sum_pair Bool.false_ne_true.symm,
    Finset.prod_pair Bool.false_ne_true.symm, cond] at star
  have := Q.unit_pos; have := T.unit_pos; have := T'.unit_pos; have := α.area_nonneg; have := β.area_nonneg; have := G.vol_pos Q.width_pos
  have vol : G.vol (Q.width + (T.width + V.bound • α.peak + (T'.width + V.bound • β.peak))) ≤ G.vol (Q.width + both (4 * w)) := G.vol_mono
    (fun k => by simp; linarith [Q.width_pos k, T.width_pos k, T'.width_pos k, mul_nonneg V.bound_pos.le (α.peak_nonneg k), mul_nonneg V.bound_pos.le (β.peak_nonneg k)])
    fun k => by simp [both]; linarith [small k, l k]
  grw [excess_eq_rank_sub_rank_inf₂, le, (On.indep_compl Q.on_space o).rk_inf, vol, Q.rk_space] at star
  rw [Variety.Var.deficit, Q.rk_space]; field_simp; linear_combination star - Q.unit * G.vol Q.width * e

end Lacks

theorem ultralimit_kerOf (X : ℕ → J → K.Sub _) : ulim 𝒰 (fun i => kerOf (X i)) = kerOf fun j => ulim 𝒰 (X · j) := by simp [kerOf]

theorem exists_lacks {s : J → Op (FieldUltrapower 𝒰 K)} (h : v.Formulas 𝒰 w s) (wide : ∀ k, 2 * w ≤ u k) (lt : G.vol (u + both (4 * w)) / G.vol u - 1 < d) (z : 0 < d) (p : 0 < ε) :
    ∃ B : ℕ → K.Sub J, (∀ᶠ i in 𝒰, Lacks v u (B i) d) ∧ exc ⊤ (ulim 𝒰 B) ≤ 1 + ε ∧ exc (ulim 𝒰 B) (kerOf (s · |>.graph)) ≤ ε := by
  obtain ⟨X, e, h⟩ := h
  obtain ⟨c, lo, hi⟩ := exists_between (max_lt lt z)
  obtain ⟨lo, z⟩ := max_lt_iff.1 lo
  obtain ⟨δ, q, a, b, small⟩ := ((eventually_le_nhds p).and ((((continuous_const_mul (Fintype.card J : ℝ)).tendsto 0).eventually_le_const (u := ε) (by simpa)).and
    (((by fun_prop : Continuous fun δ => (1 + δ) * c).tendsto 0).eventually_le_const (u := d) (by simpa)))).exists_gt
  suffices ∀ᶠ i in 𝒰, ∃ B, Lacks v u B d ∧ exc ⊤ B ≤ 1 + ε ∧ exc B (kerOf (X i)) ≤ ε by
    obtain ⟨B, h⟩ := this.choice
    simp only [eventually_and, e, ← ultralimit_kerOf, ← ultralimit_top₂] at h ⊢
    exact ⟨B, h.1, excess_ultralimit_le h.2.1, excess_ultralimit_le h.2.2⟩
  filter_upwards [h δ q] with i ⟨T, m, T', m', α, β, κ, _, apart, f, f', _, _, l, size, q, g, _, kills, k⟩
  let r : K.Map J κ := ∑ j, (g j).comp (.ofMat (.pull fun _ => j))
  have := T.unit_pos; have := T'.unit_pos; have := α.area_nonneg; have := β.area_nonneg
  refine ⟨r.preimage ((T.box T' v.pt α β).pow κ), .mono (.map (.inf (.comap (.inter fun _ => .comap (.box m m' apart f f' l wide) _) _)
    (.const (Class.HasMap.sum fun j _ => .comp (k j).1 (.ofMat _)))) _) (by grw [add_zero, ← mul_assoc, lo, Nat.card_eq_fintype_card, size, small]), ?_, ?_⟩
  · rw [← top_unique (a := r.preimage ((T.space ⊓ T'.space).pow κ)) fun x _ => Lin.Map.mem_preimage.2 (by
      rw [Lin.Map.sum_apply]; exact sum_mem fun j _ => (k j).2.1 (Lin.Map.mem_image.2 ⟨_, trivial, rfl⟩))]
    grw [r.excess_preimage_le₄, excess_pow, Frame.excess_box_eq_mul apart, V.exc_K f, V.exc_K f', Nat.card_eq_fintype_card, size, a]
  have le : r.preimage ((T.box T' v.pt α β).pow κ) ≤ kerOf fun j => (q.comp (g j)).graph := fun x m => (mem_kerOf _).2 (by simpa [r] using kills (Lin.Map.mem_preimage.1 m))
  grw [excess_mono₃ le le_rfl, excess_le_dist₂, dist_kerOf, Finset.sum_le_sum fun j _ => (k j).2.2]; simpa

theorem mem_kerOf_op (s : J → Op K) {x} : x ∈ kerOf (s · |>.graph) ↔ ∑ j, s j (x j) = 0 := by
  convert mem_kerOf (fun j => Twigs.mat (.of fun _ _ => s j)) (x := x) with j
  · exact rel_ext (by simp [unit_fun_eq])
  simp [unit_fun_eq]

theorem exists_lacks_hom {𝒜 L} (h : v.IsForms 𝒰 𝒜) (l : 𝒜.IsLine L) {s : J → Op (FieldUltrapower 𝒰 K)} (m : ∀ j, s j ∈ 𝒜.Hom 1 L) (pos : 0 < w) (narrow : ∀ k, 𝒜.width L k ≤ w)
    (wide : ∀ k, 2 * w ≤ u k) (lt : G.vol (u + both (4 * w)) / G.vol u - 1 < d) (p : 0 < ε) :
    ∃ A : ℕ → K.Sub J, (∀ᶠ i in 𝒰, Lacks v u (A i) d) ∧ Fintype.card J - 1 - ε < rk (ulim 𝒰 A) ∧ exc (ulim 𝒰 A) (kerOf (s · |>.graph)) < ε := by
  have up : u.Pos := fun k => by linarith [wide k]
  have vol := G.vol_pos up
  obtain ⟨c, lo, hi⟩ := exists_between lt
  obtain ⟨δ, q, small⟩ := exists_pos_mul_lt (lt_min (sub_pos.2 hi) (half_pos p)) (Fintype.card J + 1)
  rw [lt_min_iff] at small
  obtain ⟨w', z, le, tiny⟩ := ((eventually_le_nhds pos).and (((by unfold both; fun_prop : Continuous fun w => G.vol (u + both (4 * w)) / G.vol u - 1).tendsto 0).eventually_lt_const
    (u := δ) (by simpa [show both 0 = 0 from rfl, vol.ne']))).exists_gt
  obtain ⟨N, n, width, twigs⟩ := h.twigs pos
  obtain ⟨θ, mθ, uθ⟩ := 𝒜.exists_unit l n (width ▸ narrow)
  obtain ⟨t, -, ut, f, f'⟩ := twigs (θ * s ·) (fun j => 𝒜.comp_mem mθ (m j)) w' ⟨z, le⟩
  obtain ⟨B, b, big, near⟩ := exists_lacks f wide lo (lo.trans_le' (sub_nonneg.2 ((one_le_div vol).2 (G.vol_mono (up · |>.le) fun _ => by simp [both, pos.le])))) q
  obtain ⟨C, k, big', near'⟩ := exists_lacks f' (fun k => by linarith [wide k]) tiny q q
  let lift {Ω : Lin} (B : Ω.Sub J) (C : Ω.Sub (Fin 2)) : Ω.Sub (J ⊕ J) := B.comap .fst ⊓ (C.right J).comap (.pull fun p => ![.inr p.1, .inl p.1] p.2)
  have lip (B B' : (FieldUltrapower 𝒰 K).Sub J) (C C') : exc (lift B C) (lift B' C') ≤ exc B B' + Fintype.card J * exc C C' := by
    unfold lift; grw [excess_inf_inf, excess_comap_le₄, excess_comap_le₄]; simp
  refine ⟨fun i => (lift (B i) (C i)).map .snd, (b.and k).mono fun i ⟨b, k⟩ => (((b.comap _).inf (.comap (.inter fun _ => k.comap _) _)).map _).mono (by simp; linarith), ?_⟩
  rw [show (ulim 𝒰 fun i => (lift (B i) (C i)).map .snd) = (lift (ulim 𝒰 B) (ulim 𝒰 C)).map .snd by simp [lift]]
  replace big := (lip ⊤ _ ⊤ _).trans (add_le_add big (mul_le_mul_of_nonneg_left big' (by positivity)))
  replace near := (lip ..).trans (add_le_add near (mul_le_mul_of_nonneg_left near' (by positivity)))
  have inj {t : Op (FieldUltrapower 𝒰 K)} (u : IsUnit t) {x} (e : t x = 0) : x = 0 := by simpa [e, eq_comm] using congr($(u.exists_left_inv.choose_spec) x)
  have exact x (m : x ∈ lift (kerOf fun j => (θ * s j * t).graph) (kerOf fun j => (![1, t] j).graph)) :
      (Mat.snd.app x = 0 → x = 0) ∧ Mat.snd.app x ∈ kerOf (s · |>.graph) := by
    obtain ⟨a, b⟩ : ∑ j, θ (s j (t (x (.inl j)))) = 0 ∧ ∀ j, x (.inr j) = -t (x (.inl j)) := by simpa [lift, mem_kerOf_op, eq_neg_iff_add_eq_zero] using m
    exact ⟨fun e => funext (Sum.forall.2 ⟨fun j => inj ut (by simpa [b] using congrFun e j), fun j => by simpa using congrFun e j⟩),
      (mem_kerOf_op _).2 (inj uθ (by simpa [b] using a))⟩
  generalize lift (kerOf fun j => (θ * s j * t).graph) _ = E at near exact
  rw [show lift (⊤ : (FieldUltrapower 𝒰 K).Sub J) ⊤ = ⊤ by ext; simp [lift], excess_of_ge₂ le_top, rk_top] at big
  generalize lift (ulim 𝒰 B) _ = X at near big
  refine ⟨lt_of_lt_of_le ?_ (rk_mono (map_mono _ (inf_le_left (b := E)))),
    ((excess_mono₃ le_rfl ((map_le_iff (f := .snd) (X := E)).2 fun x m => Lin.Sub.mem_comap.2 (exact x m).2)).trans ((excess_map_le₃ ..).trans near)).trans_lt (by linarith)⟩
  rw [rk_map_eq (X := X ⊓ E) fun x m => (exact x m.2).1]
  simp [excess_eq_rank_sub_rank_inf₂] at near big; linarith

end Lengths

open Lengths in
theorem Mapped.exists_relations [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Γ P J : Type} [Group Γ] [Fintype J] {G : DimGroup}
    [MulAction G P] {Y : Fibre n K} {V : Variety K G P} {T : Y.Toric Γ} {v : V.Var} (φ : Mapped T v) {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)] {𝒜 L}
    (h : v.IsForms 𝒰 𝒜) (l : 𝒜.IsLine L) {F : J → Frac Y 𝒰} {R : J → _} (hom : ∀ j, F j ∈ φ.Hom 1 L) (rep : ∀ j, Tame.Rep Y.gauss (F j) (R j)) {Q U} (mem : Q ∈ v.frames)
    (u : U.Countable) (d : Disjoint U Q.sites) (off : ∀ j, Lies (U ∪ Q.sites)ᶜ (F j)) (avoid : ∀ j i y, (R j i y).On Q.sitesᶜ) {w c ε : ℝ} (pos : 0 < w) (narrow : ∀ k, (φ.data h).width L k ≤ w)
    (wide : ∀ k, 2 * w ≤ Q.width k) (lt : G.vol (Q.width + both (4 * w)) < c * G.vol Q.width) (p : 0 < ε) :
    ∀ᶠ i in 𝒰, ∃ Γ ≤ Q.space.pow J, v.const Γ ∧ On Uᶜ Γ ∧ (Fintype.card J - c) * rk Q.space ≤ rk Γ ∧ ∀ᶠ β : Cell G in G.thin,
      (Y.gauss.mean fun y => exc Γ ((rowOf (R · i y)).ker ⊔ (Q.K (φ.pt y) β).pow J)) ≤ ε * (Q.unit * β.area) := by
  choose s m eq using fun j => (φ.mem_hom h).1 (hom j)
  obtain rfl := funext eq
  have on j : On (U ∪ Q.sites)ᶜ (s j).graph := (off j).imp fun _ k => ⟨k.1, k.2.1, fun g f => (Op.graph_smul g).symm.trans <| congrArg _ <| φ.dominant.pull_inj
    (h.field (𝒜.smul_mem g (m j))) (h.field (m j)) ((φ.dominant.pull_smul g (h.field (m j))).trans (k.2.2 g f))⟩
  choose x lim field on using fun j => Twigs.exists_limOp (fun _ => v.rich_field) (h.field (m j)) (u.union Q.countable) (on j)
  replace lim j := (congrArg Op.graph (lim j)).symm.trans (Twigs.graph_limOp _)
  obtain ⟨b, lo, hi⟩ := exists_between ((div_lt_iff₀ (G.vol_pos Q.width_pos)).2 lt)
  have q : 0 < ε / 3 := by positivity
  obtain ⟨A, lacks, big, near⟩ := exists_lacks_hom h l m pos (narrow ·.2) wide (sub_lt_sub_right lo 1) (lt_min q (sub_pos.2 hi))
  simp only [lim, ← ultralimit_kerOf] at near
  have t j : Tendsto (fun i => Y.gauss.mean fun y => dist (SteinbergRankThree.Bop.val (R j i y)).graph (φ.emb y (x j i).graph)) 𝒰 (𝓝 0) := by
    have k := φ.dominant.hasGraph (field j) (lim j).symm
    rw [← Frac.on_gauss, (rep j).eq, Rand.hasGraph_mk] at k
    exact k.le.antisymm (Weight.nonneg _ fun _ => dist_nonneg) ▸ tendsto_joint 𝒰 (fun _ => Y.gauss.mean) _
  filter_upwards [lacks, (tendsto_rk_ultralimit ..).eventually_const_lt big, (tendsto_exc_ultralimit ..).eventually_lt_const near,
    (tendsto_finsetSum .univ fun j _ => t j).eventually_le_const (Finset.sum_const_zero.trans_lt q)] with i lacks big near close
  obtain ⟨S, cS, few, o⟩ := Site.exists_large (lacks.le.and (eventually_on (A i)))
  obtain ⟨W, sub, cW, oW⟩ := On.exists_countable (kerOf_mem _ (on · i))
  obtain ⟨g, fix, apart⟩ := exists_perm_disjoint cW cS (u.union Q.countable) (Set.subset_compl_iff_disjoint_left.1 sub)
  replace few := (few (Q.move g⁻¹) (v.move_mem mem _) rfl (by
    simpa [Set.image_image] using (Set.disjoint_image_iff g⁻¹.injective).2 (apart.mono_left Set.subset_union_right))).2
  rw [← v.deficit_move g, Frame.move_move, mul_inv_cancel, Frame.move_one] at few
  rw [← (perm g).excess_hom_eq, On.fixed oW fix] at near
  rw [← (perm g).rk_eq] at big
  have a := v.field.perm_mem g lacks.field
  replace o := On.compl (On.image o g) apart
  generalize perm g (A i) = B at a o few near big
  have oQ : On Q.sitesᶜ B := On.mono o (by simp)
  refine ⟨_, v.Γ_le Q B, v.const_Γ .., On.mono (v.on_Γ Q o) (by simp [d.subset_compl_left]), (le_div_iff₀ Q.rk_pos).1 (by
    rw [Variety.Var.deficit] at few; linarith [min_le_right (ε / 3) (c - b)]), ?_⟩
  filter_upwards [(v.isSection_Γ mem ⟨a, oQ⟩).thin (mul_pos q Q.unit_pos), V.thin_fits (v.subset mem)] with β thin fit
  have ν := mul_nonneg Q.unit_pos.le β.area_nonneg
  refine (Y.gauss.mean.mono (g := fun y => (ε / 3 + ε / 3 + ∑ j, dist (SteinbergRankThree.Bop.val (R j i y)).graph (φ.emb y (x j i).graph)) * (Q.unit * β.area)) fun y => ?_).trans
    (by rw [Weight.mul_const]; gcongr; simp; linarith)
  have k := v.field_K mem β
  replace thin := (excess_mono₃ le_rfl (show Q.mark v.pt β B ≤ B ⊔ (Q.K v.pt β).pow J from sup_le le_sup_right (inf_le_of_left_le le_sup_left))).trans thin
  rw [← (φ.emb y).exc_apply_apply (v.const_le (v.const_Γ ..)) (by in_class), φ.emb_const y (v.const_Γ ..), PHom.map_sup _ a (Class.pow _ k), PHom.map_pow _ k,
    φ.emb_K (φ.generic y) mem] at thin
  grw [Twigs.excess_sup_pow_le_add_mul ((φ.emb y).on a oQ) (Class.HasMap.preimage (f := rowOf (R · i y)) (HodgeMetricFramesVote.on_ev.2 fun _ => (avoid · i y)) (Class.bot _)) Q.on_space
    (Q.on_K (φ.pt y) β) (v.Γ_le Q B), thin, V.exc_K fit, excess_triangle₄ _ (φ.emb y (kerOf (x · i |>.graph))), (φ.emb y).exc_apply_apply a (kerOf_mem _ (field · i)), near,
    min_le_left, excess_le_dist₂, dist_comm, dist_kerOf_emb _ _ (field · i)]
  linarith

end SteinbergForms.Cover
