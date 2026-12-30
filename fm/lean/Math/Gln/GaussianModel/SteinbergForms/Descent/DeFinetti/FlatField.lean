import Gln.GaussianModel.SteinbergForms.Descent.DeFinetti.FlatModule
import Gln.GaussianModel.SteinbergForms.Descent.DeFinetti.Idempotents
import Gln.GaussianModel.MaassForms.RichFields.GenericMaps

noncomputable section

namespace SteinbergForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Equiv Set Twigs
open GaussianFoundations.Nullstellensatz (FlatExt FlatTheory)
open GaussianFoundations.Laurent (Op)

variable {K L N : Lin} {ι κ β : Type} [Finite ι] [Finite κ] [Fintype β] {S V H : Set Site} {X : L.Sub ι} {Y : L.Sub κ} {s t : Set (Op L)}

def made (s : Set (Op L)) : Class L where
  Mem X := ∀ P : Class L, (∀ a ∈ s, P a.graph) → P X
  top P _ := P.top
  inf x y P h := P.inf (x P h) (y P h)
  map x P h := P.map (x P h)
  comap x P h := P.comap (x P h)

theorem made_mono (x : made s X) (l : s ⊆ t) : made t X := fun P h => x P fun a m => h a (l m)

variable [Sited L]

theorem made_perm (x : made s X) (g : Perm Site) : made ((g • ·) '' s) (perm g X) := fun P h =>
  x (P.preimage (perm g).toHom) fun a m => by simpa using h _ ⟨a, m, rfl⟩

theorem exists_op_map [Sited N] [Complete N] (τ : SitedFieldEmbedding N L) {a : Op L} (h : τ.range a.graph) : ∃ b : Op N, b.map τ.toHom = a := by
  obtain ⟨Γ, e⟩ := τ.range_apply.1 h
  obtain ⟨b, rfl⟩ := (Op.exists_graph (Γ := Γ)).2 ⟨τ.eq_iff.1 (by simp [e]), τ.eq_iff.1 (by simp [e])⟩
  exact ⟨b, Op.graph_inj.1 (by simpa)⟩

def swapped {θ : Op L} (u : IsUnit θ) (g : Perm Site) : Class L where
  Mem X := turn θ.graph X = perm g X
  top := by simp [Op.turn_eq_iff u]
  inf := by simp_all [Op.turn_eq_iff u]
  map {_ _ _ _ f _} h := by
    have e x : f.app (fun i => θ (x i)) = fun i => θ (f.app x i) := funext (f.app_natural (θ : L.M →+ L.M) x)
    ext; simp [← h, Op.mem_turn_graph, e]
  comap {_ _ _ _ f _} := by
    have e x : f.app (fun i => θ (x i)) = fun i => θ (f.app x i) := funext (f.app_natural (θ : L.M →+ L.M) x)
    simp_all [Op.turn_eq_iff u]

theorem rk_tens_closure {C : Class L} (st : ∀ {ι : Type} [Finite ι] (g) {X : L.Sub ι}, C X → C (perm g X))
    (h : ∀ {X : L.Sub ι} {Y : L.Sub κ}, C X → C Y → Indep X Y → rk (X.tens Y) = rk X * rk Y) (x : C.closure X) (y : C.closure Y) (i : Indep X Y) :
    rk (X.tens Y) = rk X * rk Y := by
  obtain ⟨S, T, s, t, d, ox, oy⟩ := i.exists_countable
  obtain ⟨e, x, tx⟩ := mem_closure_iff_seq_limit.1 x; obtain ⟨e', y, ty⟩ := mem_closure_iff_seq_limit.1 y
  choose A a oa using fun n => exists_on (e n); choose B b ob using fun n => exists_on (e' n)
  obtain ⟨g, k, f, f', d⟩ := Site.exists_move_apart s t (countable_iUnion a) (countable_iUnion b) d
  replace tx : Tendsto (fun n => perm g (e n)) atTop (𝓝 X) := ((perm g).continuous.tendsto' _ _ (On.fixed ox f)).comp tx
  replace ty : Tendsto (fun n => perm k (e' n)) atTop (𝓝 Y) := ((perm k).continuous.tendsto' _ _ (On.fixed oy f')).comp ty
  have rk' {ι : Type} [Finite ι] {e : ℕ → L.Sub ι} {X} (t : Tendsto e atTop (𝓝 X)) := (continuous_rk.tendsto X).comp t
  exact tendsto_nhds_unique ((rk' (Lin.Sub.tendsto_tens tx ty)).congr fun n => h (st g (x n)) (st k (y n))
    (On.indep (On.image (On.mono (oa n) (subset_iUnion A n)) g) (On.image (On.mono (ob n) (subset_iUnion B n)) k) d)) ((rk' tx).mul (rk' ty))

variable [Tensor K] {j : SitedFieldEmbedding K L}

variable (j) in
structure Letters where
  R : Set Site → Set (Op L)
  mono : Monotone R
  smul {a V} (g : Perm Site) : a ∈ R V → g • a ∈ R (g '' V)
  «on» {a V} : a ∈ R V → On V a.graph
  comm {a b V H} : a ∈ R V → b ∈ R H → Disjoint V H → Commute a b
  const {c : Op K} {V} : V.Countable → On V c.graph → c.map j.toHom ∈ R V
  swaps (g : Perm Site) {V H : Set Site} {s} : V.Countable → H.Countable → (∀ x ∈ H, g x = x) → s ⊆ R V → s.Finite →
    ∃ θ T, T.Countable ∧ θ ∈ R T ∧ On Hᶜ θ.graph ∧ (∃ η ∈ R T, θ * η = 1 ∧ η * θ = 1) ∧ ∀ a ∈ s, θ * a = g • a * θ

namespace Letters

variable (A : Letters j)

def cls : Class L where
  Mem X := ∃ V s, V.Countable ∧ s ⊆ A.R V ∧ s.Finite ∧ made s X
  top := ⟨∅, ∅, by simp, by simp, by simp, Class.top _⟩
  inf := fun ⟨_, _, v, l, f, x⟩ ⟨_, _, w, m, g, y⟩ => ⟨_, _, v.union w, union_subset (l.trans (A.mono subset_union_left)) (m.trans (A.mono subset_union_right)),
    f.union g, Class.inf _ (made_mono x subset_union_left) (made_mono y subset_union_right)⟩
  map := fun ⟨V, s, v, l, f, x⟩ => ⟨V, s, v, l, f, Class.map _ x⟩
  comap := fun ⟨V, s, v, l, f, x⟩ => ⟨V, s, v, l, f, Class.comap _ x⟩

def ring : Subring (Op L) := .closure {a | ∃ V, V.Countable ∧ a ∈ A.R V}

theorem mem_ring {a} (v : V.Countable) (m : a ∈ A.R V) : a ∈ A.ring := Subring.subset_closure ⟨V, v, m⟩

theorem const_mem (c : Op K) : c.map j.toHom ∈ A.ring := let ⟨_, v, o⟩ := exists_on c.graph; A.mem_ring v (A.const v o)

theorem smul_mem {a} (g : Perm Site) (m : a ∈ A.ring) : g • a ∈ A.ring :=
  (Subring.closure_le.2 fun _ ⟨_, v, m⟩ => A.mem_ring (v.image g) (A.smul g m) : A.ring ≤ A.ring.comap (MulSemiringAction.toRingHom _ _ g)) m

theorem ring_le : A.ring ≤ ops A.cls := Subring.closure_le.2 fun a ⟨V, v, m⟩ => ⟨V, {a}, v, by simpa, by simp, fun _ h => h a rfl⟩

theorem cls_perm {ι : Type} [Finite ι] (g) {X : L.Sub ι} : A.cls X → A.cls (perm g X) := fun ⟨_, _, v, l, f, x⟩ =>
  ⟨_, _, v.image g, image_subset_iff.2 fun _ m => A.smul g (l m), f.image _, made_perm x g⟩

variable {A}

theorem exists_off (x : A.cls X) (o : On S X) (h : H.Countable) (d : Disjoint H S) : ∃ V, V.Countable ∧ Disjoint H V ∧ made (A.R V) X := by
  obtain ⟨V, s, v, l, -, x⟩ := x
  obtain ⟨T, m, t, o⟩ := On.exists_countable o
  obtain ⟨g, f, k⟩ := exists_perm_disjoint t v h (d.mono_right m)
  exact ⟨_, v.image g, k, On.fixed o f ▸ made_mono (made_perm x g) (image_subset_iff.2 fun _ m => A.smul g (l m))⟩

theorem exists_apart (x : A.cls X) (y : A.cls Y) (i : Indep X Y) : ∃ V H, V.Countable ∧ H.Countable ∧ Disjoint V H ∧ made (A.R V) X ∧ made (A.R H) Y := by
  obtain ⟨S, T, -, t, d, ox, oy⟩ := i.exists_countable
  obtain ⟨V, v, d, x⟩ := exists_off x ox t d.symm
  obtain ⟨H, h, d, y⟩ := exists_off y oy v d.symm
  exact ⟨V, H, v, h, d, x, y⟩

theorem keeps {a : Op L} (x : A.cls X) (y : A.cls a.graph) (i : Indep X a.graph) : kept a X := by
  obtain ⟨V, H, -, -, d, x, y⟩ := exists_apart x y i
  refine x _ fun b m => kept_graph (Op.ext fun v => ?_)
  exact mem_graph.1 (y (kept b) (fun _ n => kept_graph (A.comm m n d)) (Sum.elim (fun _ => v) fun _ => a v) (mem_graph.2 rfl))

variable (A) [Complete K] [IsRich K]

theorem cls_const (X : K.Sub ι) : A.cls (j X) := by
  have := Fintype.ofFinite ι
  obtain ⟨f, rfl, -⟩ := exists_mat_range (b := ι) (B := X) rich_top countable_empty trivial (by simp) (rk_le_card X)
  simpa [onMap_mat] using (hasMap_mat (P := A.cls) (f := f.map (Op.mapHom j.toHom)) fun _ _ => A.ring_le (A.const_mem _)).image A.cls.top

variable [Complete L]

theorem exists_field_of_mul (flat : FlatExt j)
    (h : ∀ {ι κ : Type} [Finite ι] [Finite κ] {X : L.Sub ι} {Y : L.Sub κ}, A.cls X → A.cls Y → Indep X Y → rk (X.tens Y) = rk X * rk Y) :
    ∃ (N : Lin) (_ : Tensor N) (_ : Complete N) (_ : IsRich N) (i : SitedFieldEmbedding K N) (τ : SitedFieldEmbedding N L), FlatExt i ∧ τ.comp i = j ∧ ∀ a ∈ A.ring, τ.range a.graph := by
  let C := A.cls.closure
  have st {ι : Type} [Finite ι] (g) {X : L.Sub ι} (x : C X) : C (perm g X) := map_mem_closure (perm g).continuous x fun _ => A.cls_perm g
  let _ : Tensor C.lin := { toSited := C.stableClassSited st, rk_tens := fun {_ _ _ _ S X Y} x y => by
                              rw [← C.rk_incl]
                              simpa [Lin.Sub.tens] using rk_tens_closure A.cls_perm h (C.incl_mem X) (C.incl_mem Y) ⟨S, (C.on_incl @st).2 x, (C.on_incl @st).2 y⟩ }
  have := C.complete_lin A.cls.closed_closure
  obtain ⟨τ, mem, onto⟩ : ∃ τ : SitedFieldEmbedding C.lin L, (∀ {ι : Type} [Finite ι] (X : C.lin.Sub ι), C (τ X)) ∧ ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, A.cls X → τ.range X :=
    ⟨⟨C.emb, C.incl_perm st⟩, C.incl_mem, fun {_ _ X} x => (SitedFieldEmbedding.range_apply _).2 ⟨C.toLin X (subset_closure x), rfl⟩⟩
  obtain ⟨i, e⟩ := τ.exists_lift j fun _ _ X => onto (A.cls_const X)
  have comp : τ.comp i = j := SitedFieldEmbedding.ext fun _ _ => e
  refine ⟨_, _, this, ⟨(rich_top.image i).packings.mono le_top, fun g H c f ι _ X _ ε p => ?_⟩, i, τ, FlatTheory.of_comp τ (comp ▸ flat), comp,
    fun a m => onto (A.ring_le m)⟩
  obtain ⟨Y, y, near⟩ := Metric.mem_closure_iff.1 (mem X) _ (half_pos p)
  obtain ⟨Y, rfl⟩ := τ.range_apply.1 (onto y)
  obtain ⟨V, s, v, l, fin, y⟩ := y
  obtain ⟨θ, T, t, m, o, ⟨η, -, u⟩, k⟩ := A.swaps g v c f l fin
  replace u : IsUnit θ := isUnit_iff_exists.2 ⟨η, u⟩
  have q : turn θ.graph (τ Y) = perm g (τ Y) := y (swapped u g) fun a m => by
    change turn _ _ = _; rw [← Op.graph_smul, Op.turn_graph u]; exact k a m
  obtain ⟨θ, rfl⟩ := exists_op_map τ (onto (A.ring_le (A.mem_ring t m)))
  rw [Op.graph_map, ← map_turn, ← τ.map_perm, τ.eq_iff] at q
  have pack : IsPacking θ.graph := isPacking_iff_rk.2 (by simpa only [Op.graph_map, ← Hom.map_map, Emb.rk_eq] using isPacking_iff_rk.1 (Op.isPacking_graph.2 u))
  refine ⟨θ.graph, trivial, by simpa using o, pack, ?_⟩
  grw [dist_triangle_right _ _ (perm g Y)]; rw [Emb.dist_eq] at near ⊢; rw [← q, dist_turn pack]; linarith

theorem exists_field (flat : FlatExt j) {U : Set Site} (u : U.Countable) (c : Set (β → ℝ)) (a : β → A.ring) (o : ∀ t, On U (a t).1.graph)
    (good : ∀ V : Set Site, V.Countable → Disjoint U V → Good c (fun t => (a t).1.graph) (made (A.R V))) :
    ∃ (N : Lin) (_ : Tensor N) (_ : Complete N) (_ : IsRich N) (i : SitedFieldEmbedding K N) (ρ : A.ring →+* Op N), FlatExt i ∧ (∀ c, ρ ⟨_, A.const_mem c⟩ = c.map i.toHom) ∧
      (∀ g a, ρ ⟨_, A.smul_mem g a.2⟩ = g • ρ a) ∧ (∀ w ∈ c, ∑ t, w t * ‖ρ (a t)‖ ≤ 0) ∧ ∀ (b : A.ring) (S) (r : ℝ), 0 ≤ r → On S b.1.graph →
        (∀ k, ∃ g : Fin k → Perm Site, (Pairwise fun i l => Disjoint (g i '' S) (g l '' S)) ∧ ‖(List.ofFn (g · • b.1)).prod‖ ≤ r ^ k) → ‖ρ b‖ ≤ r := by
  classical
  let _ := A.cls.stableClassSited A.cls_perm
  let e : SitedFieldEmbedding A.cls.lin L := ⟨A.cls.emb, A.cls.incl_perm A.cls_perm⟩
  have : IsInvariantSubring (Perm Site) A.ring := ⟨fun g _ => A.smul_mem g⟩
  obtain ⟨i, ei⟩ : ∃ i : SitedFieldEmbedding K A.cls.lin, ∀ {ι : Type} [Finite ι] (X : K.Sub ι), e (i X) = j X := by
    have q {ι : Type} [Finite ι] (X : K.Sub ι) : e (A.cls.toLin _ (A.cls_const X)) = j X := rfl
    refine ⟨⟨⟨.mk' (fun X => A.cls.toLin _ (A.cls_const X)) ?_ ?_ ?_, fun X => (e.rk_eq _).symm.trans (j.rk_eq X)⟩, fun g X =>
      e.eq_iff.1 ((j.map_perm g X).trans (e.map_perm g (A.cls.toLin _ (A.cls_const X))).symm)⟩, q⟩ <;> intros <;> apply e.eq_iff.1 <;> rw [q] <;> simp [q]
  let P : Problem K A.cls.lin β A.ring := ⟨i, fun a => A.cls.toLin _ (A.ring_le a.2), U, c, a, fun g a => e.eq_iff.1 (by rw [e.map_perm]; exact Op.graph_smul g),
    u, fun t => (A.cls.on_incl A.cls_perm).1 (o t)⟩
  let s : FlatModuleStage P := ⟨L, j, e.toLax, A.ring.subtype, flat, ei, e.map_perm, fun _ => rfl,
    fun {_ _ X a} ⟨S, x, y⟩ => kept_iff.1 (keeps (A.cls.incl_mem X) (A.ring_le a.2) ⟨S, e.on x, e.on y⟩), fun {V} _ d => by
      refine ⟨A.cls ⊓ On V, fun _ _ X o => ⟨A.cls.incl_mem X, e.on o⟩, fun _ _ X Y x y => ?_⟩
      obtain ⟨S, s, k, x⟩ := exists_off x.1 x.2 u d; obtain ⟨T, t, l, y⟩ := exists_off y.1 y.2 u d
      exact good _ (s.union t) (k.union_right l) (made_mono x (A.mono subset_union_left)) (made_mono y (A.mono subset_union_right))⟩
  have on (t : FlatModuleStage P) {a : A.ring} {S} (o : On S a.1.graph) : On S (t.ρ a).graph := t.graph a ▸ t.on ((A.cls.on_incl A.cls_perm).1 o)
  have field (t : FlatModuleStage P) (pure : t.Pure) : ∃ (N : Lin) (_ : Tensor N) (_ : Complete N) (_ : IsRich N) (i : SitedFieldEmbedding K N) (ρ : A.ring →+* Op N), FlatExt i ∧
      (∀ c, ρ ⟨_, A.const_mem c⟩ = c.map i.toHom) ∧ (∀ (g : Perm Site) a, ρ (g • a) = g • ρ a) ∧ (∀ a, ‖ρ a‖ = ‖t.ρ a‖) ∧
        ∀ {a S}, On S a.1.graph → On S (ρ a).graph := by
    have const c : t.ρ ⟨_, A.const_mem c⟩ = c.map t.j.toHom := Op.graph_inj.1 (by
      rw [t.graph, Op.graph_map, ← t.const]; exact congrArg _ (e.eq_iff.1 ((Op.graph_map ..).trans (ei _).symm)))
    let A' : Letters t.j := by
      refine ⟨fun V => t.ρ '' {a | a.1 ∈ A.R V}, fun _ _ l => image_mono fun _ m => A.mono l m, ?_, ?_, ?_, fun v o => ⟨_, A.const v o, const _⟩, fun g V H s v h f l fin => ?_⟩
      · rintro _ V g ⟨a, m, rfl⟩; exact ⟨g • a, A.smul g m, t.ρ_smul g a⟩
      · rintro _ V ⟨a, m, rfl⟩; exact on t (A.on m)
      · rintro _ _ V H ⟨a, m, rfl⟩ ⟨b, n, rfl⟩ d; exact Commute.map (x := a) (y := b) (Subtype.ext (A.comm m n d)) t.ρ
      obtain ⟨s, le, fin', rfl⟩ := exists_subset_image_finite_and.1 ⟨s, l, fin, rfl⟩
      obtain ⟨θ, T, c, m, o, ⟨η, n, u⟩, k⟩ := A.swaps g (s := Subtype.val '' s) v h f (image_subset_iff.2 le) (fin'.image _)
      refine ⟨t.ρ ⟨θ, A.mem_ring c m⟩, T, c, ⟨_, m, rfl⟩, on t o, ⟨t.ρ ⟨η, A.mem_ring c n⟩, ⟨_, n, rfl⟩, ?_⟩, forall_mem_image.2 fun a m => ?_⟩
      · simp only [← map_mul, ← t.ρ.map_one]; exact u.imp (congrArg _ <| Subtype.ext ·) (congrArg _ <| Subtype.ext ·)
      · simp only [← t.ρ_smul, ← map_mul]; exact congrArg _ (Subtype.ext (k _ ⟨a, m, rfl⟩))
    have form {ι : Type} [Finite ι] {X : t.L.Sub ι} {V} (x : made (A'.R V) X) : ∃ B : SteinbergRankThree.Bundles.DeFinettiTheory.Formula _ ι, On V B.X ∧ B.eval t.φ = X := by
      let φ (_ : Unit) := t.φ.comp (On V : Class A.cls.lin).emb.toLax
      let Φ := SteinbergRankThree.Bundles.DeFinettiTheory.formulas φ
      obtain ⟨B, q⟩ := x ⟨fun X => Φ fun _ => X, Φ.top, Φ.inf, Φ.map, Φ.comap⟩ (forall_mem_image.2 fun a m =>
        t.graph a ▸ SteinbergRankThree.Bundles.DeFinettiTheory.formulas_value φ ((On V).toLin (P.Γ a) ((A.cls.on_incl A.cls_perm).1 (A.on m))))
      exact ⟨⟨(On V).emb B.X, B.f, B.p⟩, Class.incl_mem .., q ()⟩
    obtain ⟨N, _, _, _, i, τ, flat, comp, mem⟩ := A'.exists_field_of_mul t.flat fun x y i => by
      obtain ⟨V, H, -, -, d, x, y⟩ := exists_apart x y i
      obtain ⟨B, b, rfl⟩ := form x; obtain ⟨C, c, rfl⟩ := form y
      exact pure _ _ B C (On.indep b c d)
    have m (a : A.ring) : t.ρ a ∈ A'.ring := ((Subring.closure_le.2 fun a ⟨V, v, m⟩ => ⟨⟨a, A.mem_ring v m⟩, A'.mem_ring v ⟨_, m, rfl⟩, rfl⟩ :
      A.ring ≤ (A'.ring.comap t.ρ).map A.ring.subtype) a.2).elim fun b h => Subtype.ext h.2 ▸ h.1
    choose ρ q using fun a => exists_op_map τ (mem _ (m a))
    have inj {x y} (h : Op.mapHom τ.toHom x = Op.mapHom τ.toHom y) : x = y := by simpa [-Op.graph_inj, ← Op.graph_inj] using h
    replace q a : Op.mapHom τ.toHom (ρ a) = t.ρ a := q a
    have gr a : τ (ρ a).graph = (t.ρ a).graph := by simp [← q]
    refine ⟨N, _, ‹_›, ‹_›, i, .mk' ⟨⟨ρ, inj ?_⟩, fun _ _ => inj ?_⟩ fun _ _ => inj ?_, flat, fun c => Op.graph_inj.1 (τ.eq_iff.1 ((gr _).trans (by simp [const, ← comp]))),
      fun g a => Op.graph_inj.1 (τ.eq_iff.1 ((gr _).trans (by simp [t.ρ_smul, RingHom.mk', gr]))), fun a => by simp [← q, RingHom.mk'],
      fun o => by simpa [← gr, RingHom.mk'] using on t o⟩ <;> simp only [MonoidHom.coe_mk, OneHom.coe_mk, _root_.map_one, map_mul, map_add, q]
  let T := {p : A.ring × ℝ | ∃ S r, 0 ≤ r ∧ r < p.2 ∧ On S p.1.1.graph ∧
    ∀ k, ∃ g : Fin k → Perm Site, (Pairwise fun i l => Disjoint (g i '' S) (g l '' S)) ∧ ‖(List.ofFn (g · • p.1.1)).prod‖ ≤ r ^ k}
  have fin (u : Finset T) : ∃ t : FlatModuleStage P, t.Pure ∧ ∀ p ∈ u, ‖t.ρ p.1.1‖ ≤ p.1.2 := by
    choose S r r0 lt o g d le using fun p : T => p.2
    have pos p := (r0 p).trans_lt (lt p)
    obtain ⟨k, small⟩ := ((tendsto_finsetSum u fun p _ => tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (r0 p) (pos p).le)
      ((div_lt_one (pos p)).2 (lt p))).eventually_lt_const (u := 1) (by simp)).exists
    obtain ⟨t, pure, l⟩ := s.exists_pure u (fun p => (p.1.2 ^ k)⁻¹) (fun p => by have := pos p; dsimp; positivity) fun p => (List.ofFn (g p k · • p.1.1)).prod
    obtain ⟨N, _, _, _, -, ρ, -, -, smul, norm, on⟩ := field t pure
    have q p : ‖t.ρ (List.ofFn (g p k · • p.1.1)).prod‖ = ‖t.ρ p.1.1‖ ^ k := by
      rw [← norm, ← norm, map_list_prod, List.map_ofFn, norm_prod_of_disjoint (d p k) fun i => by simpa only [Function.comp, smul] using on_smul (on (o p)) _]
      simp [smul]
    refine ⟨t, pure, fun p m => (lt_of_pow_lt_pow_left₀ k (pos p).le ((inv_mul_lt_one₀ (pow_pos (pos p) k)).1 ?_)).le⟩
    refine lt_of_le_of_lt (le_trans ?_ (l.trans (Finset.sum_le_sum fun p _ => ?_))) small
    · rw [← q]; exact Finset.single_le_sum (f := fun p : T => (p.1.2 ^ k)⁻¹ * ‖t.ρ (List.ofFn (g p k · • p.1.1)).prod‖)
        (fun p _ => mul_nonneg (by have := pos p; positivity) (op_nonneg _)) m
    · have := pos p; rw [div_pow, div_eq_inv_mul, map_list_prod, List.map_ofFn]; gcongr; exact le p k
  choose v pure le using fin
  obtain ⟨t, lim⟩ := FlatModuleStage.exists_limit (.of atTop) v
  obtain ⟨N, _, _, _, i, ρ, flat, const, smul, norm, -⟩ := field t (t.pure_of_tendsto lim pure)
  refine ⟨N, _, ‹_›, ‹_›, i, ρ, flat, const, smul, fun w m => ?_, fun b S r p o h => le_of_forall_gt_imp_ge_of_dense fun r' l => ?_⟩
  · obtain ⟨C, -, h⟩ := t.good countable_empty (by simp)
    convert h (α := Unit) C.top C.bot w m using 3
    rw [norm, excess_bot₂, ← Op.rk_range]; congr 1; ext; simp [← t.graph, Op.mem_turn_graph, GaussianFoundations.Laurent.exists_unit_fun, GaussianFoundations.Laurent.unit_fun_eq, P]
  rw [norm, t.norm_eq]
  refine le_of_tendsto ((((FlatModuleStage.continuous_comap ..).tendsto t).comp lim).const_sub 1) (Ultrafilter.of_le _ ?_)
  filter_upwards [eventually_ge_atTop {⟨(b, r'), S, r, p, l, o, h⟩}] with u m
  simpa only [FlatModuleStage.norm_eq, Function.comp] using le u _ (Finset.singleton_subset_iff.1 m)

end Letters

end SteinbergForms.Descent
