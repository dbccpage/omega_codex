import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.DestabilisingCell

noncomputable section

namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples FormsAsCovers.Labels Lin.Sub Filter Topology Maass
open Ground.Cell (limit)

variable {B : Ground} {I J N : Type} [Countable I] [Countable J] {𝒰 : Ultrafilter I} {𝒮 : Ultrafilter J} {T : Set Site} {C e e' : ℝ} {A : B.Tame 𝒮} {A' : B.Tame 𝒰}
  {π : I → J}

def Ground.Tame.Contains (A' : B.Tame 𝒰) (A : B.Tame 𝒮) : Prop := ∀ {π} (h : 𝒰.map π = 𝒮) (γ x), ∃ y, A'.ι y = B.move h γ (A.ι x)

namespace Ground.Tame.Contains
variable (big : A'.Contains A) (h : 𝒰.map π = 𝒮) (γ : I → B.G) (c : B.Cell 𝒰)
include big

theorem exists_hom : ∃ f : Op A.L →ₒ Op A'.L, ∀ x, A'.ι (f x) = B.move h γ (A.ι x) := by
  choose f e using big h γ
  exact ⟨⟨.mk' ⟨⟨f, A'.ι.injective (by simp [e])⟩, fun _ _ => A'.ι.injective (by simp [e])⟩ fun _ _ => A'.ι.injective (by simp [e]),
    fun g x => A'.ι.injective (show A'.ι (f _) = A'.ι (g • f x) by simp [e]), fun _ => rank_hom ..⟩, e⟩

def hom : Op A.L →ₒ Op A'.L := (exists_hom big h γ).choose

@[simp] theorem ι_hom : ∀ x, A'.ι (hom big h γ x) = B.move h γ (A.ι x) := (exists_hom big h γ).choose_spec

theorem act_twist : ∀ x, c.act A' (hom big h γ x) = ((c.twist γ).along π h).act A x :=
  A.hom_ext ((c.act A').comp (hom big h γ).toRingHom) _ fun _ a e =>
    (c.act_eq (a := B.conj γ (B.pull π a)) ((ι_hom big h γ _).trans (by simp [e]))).trans (((c.twist γ).along π h).act_eq e).symm

theorem act_along : ∀ x, c.act A' (hom big h 1 x) = (c.along π h).act A x :=
  A.hom_ext ((c.act A').comp (hom big h 1).toRingHom) _ fun _ a e =>
    (c.act_eq (a := B.pull π a) ((ι_hom big h 1 _).trans (by simp [e, B.act_one]))).trans ((c.along π h).act_eq e).symm

theorem emb_along (Y : A.L.Sub Unit) : c.emb A' ((hom big h 1).toSitedFieldEmbedding Y) = (c.along π h).emb A Y := by
  obtain ⟨p, -, rfl⟩ := exists_idem Y
  rw [OpHom.toFEmb_range, ← Op.range_map, ← Op.range_map, Cell.map_emb, Cell.map_emb, act_along]; rfl

end Ground.Tame.Contains

theorem dist_ker_le {L : Lin} [Tensor L] [Complete L] [Products L] (a b : Op L) : dist a.ker b.ker ≤ 2 * ‖a - b‖ := by
  have h (a b : Op L) : exc a.ker b.ker ≤ ‖a - b‖ := by
    grw [← show a.ker ⊓ (a - b).ker ≤ b.ker from fun v => by simp +contextual, excess_inf_le₂, excess_self₃, le_top (a := a.ker)]; simp [excess_eq_rank_sub_rank_inf₂]
  linarith [h a b, h b a, norm_sub_rev a b, dist_eq_excess_add_excess a.ker b.ker]

namespace Tuple.Test
variable {V : Tuple A} (t : V.Test C) (s : B.SplitsAt 𝒮) (pos : 0 ≤ C)
include s pos

theorem val_twist (big : A'.Contains A) (s' : B.SplitsAt 𝒰) (h : 𝒰.map π = 𝒮) (c : B.Cell 𝒰) {γ : I → B.G} (mem : ∀ i, γ i ∈ V.group) {x} {x' : Op A.L}
    (k : V.IsKernel T x) (y : V.IsSub x'.ker) :
    t.val (c.along π h) x'.ker ≤ t.val ((c.twist γ).along π h) x.ker + (2 + 4 * C) * ‖B.move h 1 (A.ι x') - B.move h γ (A.ι x)‖ + C * (V.irr x.ker + V.irr x'.ker) := by
  let f := Ground.Tame.Contains.hom big h
  let X := c.space (A'.ι (f γ x))
  have sub : c.IsSub _ X := c.isSub_space ((B.countable.mono Set.subset_union_left).union k.1) (A'.ι.lies_iff.2 ((f γ).lies_iff.2 k.3))
  have fix {a} (m : a ∈ V.ops) : B.move h γ (A.ι a) = B.move h 1 (A.ι a) := by obtain ⟨b, e, k⟩ := V.fixed m; simp [e, k _ _ (mem _), B.act_one]
  have same m a (e : a ∈ V.ops) : ((c.twist γ).along π h).loc m (A.ι a) = (c.along π h).loc m (A.ι a) :=
    ((V.isLocal e).loc_twist s' h γ c m).symm.trans (fix e ▸ (V.isLocal e).loc_along s' h c m)
  have keeps a (m : a ∈ V.ops) (l : Lies Tᶜ a) n : Keeps ((c.along π h).loc n (A.ι a)) (X n) := by
    obtain ⟨z, e⟩ := keeps_ker.1 (k.4 a m l)
    rw [← (V.isLocal m).loc_along s', ← fix m]
    exact ((V.isLocal m).move s' h γ).keeps_space s' (c := c) (y := A'.ι (f γ z)) (by simpa [f] using congr(A'.ι (f γ $e))) n
  have one : V.IsTrue (c.along π h) X := ⟨T, k.1, k.2, sub.along h, keeps⟩
  have two : V.IsTrue ((c.twist γ).along π h) X := ⟨T, k.1, k.2, Ground.Cell.IsSub.along (c := c.twist γ) ⟨sub.lies, fun m a o =>
    sub.keeps m (a := B.conj γ a) (lies_pi.2 fun i => (B.act _).lies_iff.2 (lies_pi.1 o i))⟩ h, fun a m l n => same n a m ▸ keeps a m l n⟩
  have lim : limit X = (c.act A' (f γ x)).ker := c.limit_space A' s' _
  have e : limit (c := (c.twist γ).along π h) X = ((c.twist γ).along π h).emb A x.ker := by
    rw [← Op.ker_map, Ground.Cell.map_emb]; exact lim.trans (congrArg _ (Ground.Tame.Contains.act_twist ..))
  have flaw : V.cellKoszulLength (c.along π h) ⊥ X = V.irr x.ker := by
    rw [← irregularity_emb' (c := (c.twist γ).along π h), ← e, Ground.Cell.lim]; simp only [same _ _ V.d_mem]
    exact congrArg (irregularity _ · _) Ground.Cell.limit_bot
  have a := (abs_le.1 (t.twist c h γ same one two)).1
  have b := t.on_near (c := c.along π h) (y.isLimit s) ⟨X, one, rfl⟩ pos
  have d : dist ((c.along π h).emb A x'.ker) (limit (c := c.along π h) X) ≤ 2 * ‖B.move h 1 (A.ι x') - B.move h γ (A.ι x)‖ := by
    rw [← Op.ker_map, Ground.Cell.map_emb, ← Ground.Tame.Contains.act_along big]
    refine (congrArg (dist _) lim).trans_le ((dist_ker_le ..).trans_eq ?_)
    change 2 * ‖c.act A' (f 1 x') - c.act A' (f γ x)‖ = _
    rw [← map_sub, rank_hom, ← A'.ι.norm_map']; simp [f]
  rw [flaw, ← t.on_bot one, ← t.on_bot two, e] at a
  grw [d, irregularity_emb'] at b
  rw [val, val]; linarith

theorem isConvex {Y} (y : V.IsSub Y) : IsConvex (t.val · Y) (2 * C * V.err Y) ∧ IsConvex (-t.val · Y) (C * V.err Y) := by
  obtain ⟨T, y⟩ := y
  obtain ⟨p, idem, rfl⟩ := exists_idem Y
  obtain ⟨S, -, cS, l⟩ := (Nominal.lies p).exists_countable
  have k := (B.countable.union y.1).union cS
  have true {c : B.Cell 𝒮} {Z} (o : c.Off (B.sites ∪ T ∪ S) Z) := (IsSub.isLimit s ⟨T, y⟩).inf (o.mono (S := B.sites) fun _ m => .inl (.inl m)).isLimit
  have short {c : B.Cell 𝒮} {u} (h : IsShort (V.IsLimit c) 1 u) : ∃ D, IsShort (c.Off (B.sites ∪ T ∪ S)) D fun Z Z' => u (c.emb A p.range ⊓ Z) (c.emb A p.range ⊓ Z') :=
    ⟨1, fun _ _ _ _ a b d e u v => (h (true a) (true b) (true d) (true e) (inf_le_inf_left _ u) (inf_le_inf_left _ v)).trans (by
      simp only [dist_eq_excess_add_excess]; gcongr _ + 1 * (?_ + ?_ + (?_ + ?_)) <;> grw [excess_inf_inf, excess_self₃, zero_add])⟩
  refine ⟨⟨_, k, fun c => ?_⟩, _, k, fun c => ⟨fun Z Z' => -t.on c (c.emb A p.range ⊓ Z) (c.emb A p.range ⊓ Z'),
    short (u := (-t.on c · ·)) fun X Y X' Y' a b d e u v => by linarith [t.on_short c d e a b v u, dist_comm X X', dist_comm Y Y'], fun o => by simpa using t.abs_on (true o) (true o) le_rfl,
    fun a b d u v => by linarith [(t.on_add (true a) (true b) (true d) (inf_le_inf_left _ u) (inf_le_inf_left _ v)).1],
    fun q d => by simpa only [mul_neg, neg_sub_neg, abs_sub_comm] using t.on_piece s y q (Set.disjoint_union_left.1 d).1⟩⟩
  obtain ⟨u, lip, h⟩ := t.on_upper c
  refine ⟨fun Z Z' => u (c.emb A p.range ⊓ Z) (c.emb A p.range ⊓ Z'), short lip, fun o => ?_, fun a b d u v => (h (true a) (true b) (inf_le_inf_left _ u)).2 _ (true d) (inf_le_inf_left _ v),
    fun {U Z Z' c'} q d => ?_⟩
  · obtain ⟨a, b⟩ := (h (true o) (true o) le_rfl).1
    grw [irregularity_le_rk] at b; linarith [abs_le.1 (t.abs_on (true o) (true o) le_rfl)]
  have le : limit Z ≤ limit Z' := ultralimit_mono₄ (.of_forall q.le)
  obtain ⟨a, b⟩ := (h (true ⟨U, q.1, d, _, q.2, rfl⟩) (true ⟨U, q.1, d, _, q.3, rfl⟩) (inf_le_inf_left _ le)).1
  rw [Set.disjoint_union_left] at d
  replace l := l.mono d.2.subset_compl_right
  have l' : Lies Uᶜ (V.d * p) := (lying _ _).mul_mem (V.d_lies.mono (Set.disjoint_union_left.1 d.1).1.subset_compl_right) l
  have e : c.emb A p.range ⊓ limit Z' = img (c.act A p) (limit Z') := by
    rw [← Op.range_map, c.map_emb]
    refine le_antisymm (fun v m => ?_) (le_inf (img_top ▸ img_mono le_top) (c.keeps_act q.1 ⟨_, q.3, rfl⟩ l))
    obtain ⟨w, e⟩ := Op.mem_range.1 m.1
    exact mem_img.2 ⟨v (), m.2, by simpa [← e] using congr(c.act A $idem w)⟩
  have flaw : irregularity (c.lim A V.d) (c.emb A p.range ⊓ limit Z) (c.emb A p.range ⊓ limit Z') ≤ V.irr p.range * (rk (limit Z') - rk (limit Z)) := by
    have x := q.excess_img_act_limit l; have y := q.excess_img_act_limit l'
    rw [← e, excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 le, excess_of_ge₂ le] at x
    rw [map_mul, img_mul, ← e, (V.isLocal V.d_mem).act_eq, excess_of_ge₂ le] at y
    rw [show V.irr p.range = ‖p‖ - 2 * ‖V.d * p‖ by rw [Tuple.irr, irregularity, ← img_top, ← img_mul]; simp, irregularity]
    linarith [excess_mono₃ (le_refl (img (c.lim A V.d) (c.emb A p.range ⊓ limit Z'))) (inf_le_right (a := c.emb A p.range) (b := limit Z))]
  have := abs_le.1 (t.on_piece s y q d.1)
  grw [flaw.trans (mul_le_mul_of_nonneg_right (V.le_err _) (sub_nonneg.2 (rk_mono le)))] at b
  rw [abs_le]; constructor <;> linarith

end Tuple.Test

theorem Ground.eventually_fixes [TopologicalSpace.PseudoMetrizableSpace B.G] (U : Subgroup B.G) (closed : IsClosed (U : Set B.G)) {ι : Type} [Finite ι] (w : I → ι → B.E) {δ : ℝ} (pos : 0 < δ)
    (orbit : ∀ k, TotallyBounded ((fun g => UltraPower.mk 𝒰 fun i => B.act g (w i k)) '' U)) :
    ∀ᶠ g in 𝓝[U] 1, ∃ h : (ι → B.E) → B.G, Tendsto (h ∘ w) 𝒰 (𝓝 g) ∧ ∀ x, h x ∈ U ∧ ∀ k, ‖x k - B.act (h x) (x k)‖ ≤ δ := by
  let _ := TopologicalSpace.pseudoMetrizableSpacePseudoMetric B.G
  let K (x : ι → B.E) : Set B.G := U ∩ ⋂ k, {g | ‖x k - B.act g (x k)‖ ≤ δ}
  have cK x : IsCompact (K x) := (closed.inter (isClosed_iInter fun _ => isClosed_le (continuous_const.sub (B.continuous _)).norm continuous_const)).isCompact
  have : ∀ᶠ g in 𝓝[U] 1, g ∈ closure {g | ∀ᶠ i in 𝒰, g ∈ K (w i)} := mem_iff_ultrafilter.2 fun 𝒱 l => by
    obtain ⟨l, u⟩ := le_inf_iff.1 l
    replace u : ∀ᶠ g in 𝒱, g ∈ U := le_principal_iff.1 u
    have near k := (cauchy_map_iff.1 (𝒱.map _ |>.cauchy_of_totallyBounded (orbit k) (le_principal_iff.2 (image_mem_map u)))).2.eventually (Metric.dist_mem_uniformity pos)
    filter_upwards [(eventually_all.2 near).curry, u] with g near m
    refine mem_closure_of_tendsto (f := (·⁻¹ * g)) (b := 𝒱) (by simpa using (Tendsto.inv (f := id) l).mul_const g) ((near.and u).mono fun g' ⟨near, m'⟩ => ?_)
    simp only [dist_eq_norm', ← map_sub] at near
    filter_upwards [eventually_all.2 fun k => (UltraPower.tendsto_rank 𝒰 _).eventually_le_const (near k)] with i h
    refine ⟨U.mul_mem (U.inv_mem m') m, Set.mem_iInter.2 fun k => le_of_eq_of_le ?_ (h k)⟩
    rw [← rank_hom (B.act g').toRingHom]; simp [← B.act_mul]
  filter_upwards [this] with g m
  choose h mem best using fun x => (cK x).exists_isMinOn ⟨1, U.one_mem, by simp [B.act_one, pos.le]⟩ (f := (dist · g)) (by fun_prop)
  refine ⟨h, Metric.tendsto_nhds.2 fun ε p => ?_, fun x => ⟨(mem x).1, fun k => (Set.mem_iInter.1 (mem x).2 k :)⟩⟩
  obtain ⟨g', k, d⟩ := Metric.mem_closure_iff.1 m ε p
  exact k.mono fun i k => lt_of_le_of_lt (best _ k) ((dist_comm ..).trans_lt d)

structure IsEarly (Γ : N → Subgroup B.G) (pair : I → I → I) (f : B.Cell 𝒰 → ℝ) (e : ℝ) : Prop where
  convex : IsConvex f e
  bounded : ∃ D, ∀ c, |f c| ≤ D
  same {c c' : B.Cell 𝒰} : c.Embeds c' (fun a => ∀ j, B.pull (pair j) a = a) → f c ≤ f c' + 2 * e
  steady : ∃ (s : Finset N) (w : Finset (I → B.E)), ∃ δ > 0,
    (∀ x ∈ w, (∀ j i, x (pair j i) = x i) ∧ ∃ n ∈ s, TotallyBounded ((fun g => UltraPower.mk 𝒰 fun i => B.act g (x i)) '' Γ n)) ∧
    ∀ c, ∃ W ∈ 𝓝 (1 : B.G), ∀ γ : I → B.G, (∀ᶠ i in 𝒰, γ i ∈ W) → (∀ i, (∀ n ∈ s, γ i ∈ Γ n) ∧ ∀ x ∈ w, ‖x i - B.act (γ i) (x i)‖ ≤ δ) → f c ≤ f (c.twist γ) + 2 * e

variable {Γ : N → Subgroup B.G} {pair : I → I → I} {f f' : B.Cell 𝒰 → ℝ}

theorem IsEarly.add {r : ℝ} (pos : 0 ≤ r) (h : IsEarly Γ pair f e) (k : IsEarly Γ pair f' e') : IsEarly Γ pair (f + r • f') (e + r * e') := by
  classical
  obtain ⟨D, b⟩ := h.bounded; obtain ⟨D', b'⟩ := k.bounded
  obtain ⟨s, w, δ, p, old, x⟩ := h.steady; obtain ⟨s', w', δ', p', old', y⟩ := k.steady
  refine ⟨h.1.add pos k.1, ⟨D + r * D', fun c => by dsimp; grw [abs_add_le, abs_mul, abs_of_nonneg pos, b, b']⟩, fun q => by dsimp; linear_combination h.same q + r * k.same q,
    s ∪ s', w ∪ w', min δ δ', lt_min p p', Finset.forall_mem_union.2 ⟨fun x m => (old x m).imp_right (.imp fun _ => .imp_left (by simp +contextual)),
      fun x m => (old' x m).imp_right (.imp fun _ => .imp_left (by simp +contextual))⟩, fun c => ?_⟩
  obtain ⟨W, m, x⟩ := x c; obtain ⟨W', m', y⟩ := y c
  refine ⟨_, inter_mem m m', fun γ u v => ?_⟩
  simp only [Finset.forall_mem_union, le_min_iff] at v
  dsimp; linear_combination x γ (u.mono fun _ => And.left) (fun i => ⟨(v i).1.1, fun x m => ((v i).2.1 x m).1⟩) +
    r * y γ (u.mono fun _ => And.right) fun i => ⟨(v i).1.2, fun x m => ((v i).2.2 x m).2⟩

theorem IsEarly.exists_twist [TopologicalSpace.PseudoMetrizableSpace B.G] (k : IsEarly Γ pair f e) (closed : ∀ n, IsClosed (Γ n : Set B.G))
    (bind : 𝒰.bind (fun j => 𝒰.map (pair j)) = 𝒰) (h : 𝒰.map π = 𝒮) (new : ∀ j i, π (pair j i) = π j) (c) : ∃ s : Finset N, ∃ W ∈ 𝓝 (1 : B.G),
    ∀ γ : J → B.G, (∀ j, γ j ∈ W ∧ ∀ n ∈ s, γ j ∈ Γ n) → ∃ c', f c ≤ f c' + 2 * e ∧ ((c.along π h).twist γ).Embeds (c'.along π h) := by
  obtain ⟨s, w, δ, p, old, x⟩ := k.steady
  obtain ⟨W, m, x⟩ := x c
  have fix := B.eventually_fixes (𝒰 := 𝒰) (⨅ n ∈ s, Γ n) (by simpa using isClosed_iInter fun n => isClosed_iInter fun _ : n ∈ s => closed n) (fun i (x : w) => x.1 i) p fun x =>
    let ⟨n, m, b⟩ := (old x x.2).2; b.subset (Set.image_mono (iInf₂_le (f := fun n _ => Γ n) n m))
  refine ⟨s, _, (eventually_nhdsWithin_iff.1 fix).and (eventually_mem_nhds_iff.2 m), fun γ mem => ?_⟩
  choose g lim good using fun j => (mem j).1.1 (by simpa using (mem j).2)
  have late {p : J → B.G → Prop} (k : ∀ j, ∀ᶠ u in 𝓝 (γ j), p j u) : ∀ᶠ i in 𝒰, p (π i) (g (π i) (·.1 i)) := by
    rw [← bind]
    exact eventually_bind.2 (.of_forall fun j => ((lim (π j)).eventually (k _)).mono fun i => by simp [new, fun x : w => (old x x.2).1])
  refine ⟨_, x _ (late (p := fun _ u => u ∈ W) fun j => (mem j).1.2) fun i => by simpa [Subgroup.mem_iInf] using good (π i) (·.1 i), fun m => ⟨.id _, fun a _ => ?_⟩⟩
  refine (c.ρ_congr (a := B.pull π (B.conj γ a)) (b := B.conj _ (B.pull π a)) ((UltraPower.mk_eq_mk 𝒰).2 (Metric.tendsto_nhds.2 fun ε p => ?_)) m)
  simpa [dist_eq_norm', norm_sub_rev] using late fun j => Metric.tendsto_nhds.1 ((B.continuous (a.1 j)).tendsto (γ j)) ε p

def Tuple.IsAlgebraic (V : Tuple A) (Y : A.L.Sub Unit) : Prop :=
  ∃ T x, x.ker = Y ∧ V.IsKernel T x ∧ TotallyBounded ((fun g => B.move 𝒮.map_id (fun _ => g) (A.ι x)) '' V.group)

theorem Tuple.IsAlgebraic.isSub {V : Tuple A} {Y} : V.IsAlgebraic Y → V.IsSub Y | ⟨T, _, e, k, _⟩ => ⟨T, e ▸ k.isSubOn⟩

theorem Tuple.IsAlgebraic.isEarly {V : N → Tuple A} {n Y} (y : (V n).IsAlgebraic Y) (t : (V n).Test C) (s : B.SplitsAt 𝒮) (s' : B.SplitsAt 𝒰) (pos : 0 < C) (big : A'.Contains A)
    (h : 𝒰.map π = 𝒮) (old : ∀ j i, π (pair j i) = π i) (small : (V n).err Y ≤ e) (ep : 0 < e) (σ : ℤˣ) :
    IsEarly (fun n => (V n).group) pair (fun c : B.Cell 𝒰 => (σ : ℤ) * t.val (c.along π h) Y) (2 * C * e) := by
  have sub := y.isSub
  have conv : IsConvex ((σ : ℤ) * t.val · Y) (2 * C * e) := by
    obtain rfl | rfl := Int.units_eq_one_or σ
    exacts [by simpa using (t.isConvex s pos.le sub).1.mono (by gcongr), by simpa using (t.isConvex s pos.le sub).2.mono (by nlinarith)]
  obtain ⟨T, x, rfl, k, orbit⟩ := y
  obtain ⟨b, rep⟩ := UltraPower.mk_surjective 𝒮 (A.ι x)
  obtain ⟨δ, dp, less⟩ := exists_pos_mul_lt (show 0 < 2 * C * e by positivity) (2 + 4 * C)
  have key (c : B.Cell 𝒰) (γ : I → B.G) (mem : ∀ i, γ i ∈ (V n).group) (near : ∀ i, ‖b (π i) - B.act (γ i) (b (π i))‖ ≤ δ) : t.val (c.along π h) x.ker ≤ t.val ((c.twist γ).along π h) x.ker + 2 * (2 * C * e) := by
    grw [t.val_twist s pos.le big s' h c mem k sub, ← rep, Ground.move_mk, Ground.move_mk, ← map_sub, le_of_tendsto' (b := δ) (UltraPower.tendsto_rank 𝒰 _) (by simpa [B.act_one]), Tuple.le_err, small]
    linarith
  refine ⟨conv.along h, ⟨_, fun c => by grw [abs_mul, t.abs_val _ s sub]⟩, fun q => conv.le (f := ((σ : ℤ) * t.val · x.ker)) fun m => let ⟨f, q⟩ := q m; ⟨f, fun a _ => q (B.pull π a) fun j => by ext; simp [old]⟩,
    {n}, {b ∘ π}, δ, dp, by simpa [old, ← rep, Set.image_image, B.act_one] using orbit.image (AddMonoidHomClass.isometry_of_norm (B.move h 1) (B.move h 1).norm_map').uniformContinuous, fun c => ⟨_, univ_mem, fun γ _ good => ?_⟩⟩
  simp only [Finset.mem_singleton, forall_eq, forall_and] at good
  obtain rfl | rfl := Int.units_eq_one_or σ
  · simpa using key c γ good.1 good.2
  have := key (c.twist γ) γ⁻¹ (fun i => inv_mem (good.1 i)) fun i => by
    rw [← rank_hom (B.act (γ i)).toRingHom]; simpa [← B.act_mul, B.act_one, norm_sub_rev] using good.2 i
  rw [show (c.twist γ).twist γ⁻¹ = c by
    cases c with | mk Λ ρ => simp only [Ground.Cell.twist]; congr with m a : 2; exact congrArg (ρ m) (by ext; simp [← B.act_mul, B.act_one])] at this
  simpa [add_comm] using this

end FormsAsCovers.Summit.Prime
