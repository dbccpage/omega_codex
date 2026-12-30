import Gln.GaussianModel.FormsAsCovers.RankModules.Galois.Descent
import Gln.GaussianModel.FormsAsCovers.RankModules.WildModules.GradingRelation
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.SmallHeights.AlgebraicElements
import Gln.GaussianModel.Foundations.LargeExtensions.Roots.DirectImage
import Gln.GaussianModel.RankTwo.Arithmetic.Closure.ClosedFields

noncomputable section

namespace FormsAsCovers.Summit.Closed

open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples FormsAsCovers.Labels Filter Topology
open GaussianFoundations.Galois (SitedFieldEmbedding PartialFieldEmb SubField Action IsClosure GalExt)
open GaussianFoundations.Nullstellensatz (SeparablyClosed)

variable {k L A Ω : Lin} [Tensor k] [Complete k] [Products k] [Tensor L] [Complete L] [Products L] [Tensor A] [Complete A] [Products A]
  [Tensor Ω] [Complete Ω] [Products Ω] {ι : Type} [Finite ι]

structure Direct (i : SitedFieldEmbedding L Ω) where
  U : Set Site
  countable : U.Countable
  W : Lin
  [ranked : Ranked W]
  inc : Emb W Ω
  av : Emb W L
  fix {ι : Type} [Finite ι] {X : L.Sub ι} : On Uᶜ X → ∃ Y, inc Y = i X ∧ av Y = X
  lies {ι : Type} [Finite ι] {Y : W.Sub ι} {T} : On T (inc Y) → On (T ∪ U) (av Y)

attribute [instance] Direct.ranked

structure Means (e : SitedFieldEmbedding k L) (j : SitedFieldEmbedding A Ω) {i : SitedFieldEmbedding L Ω} (𝓕 : Filter (Direct i)) : Prop where
  neBot : 𝓕.NeBot
  dom {ι : Type} [Finite ι] (X : Ω.Sub ι) : ∀ᶠ φ in 𝓕, ∃ Y, φ.inc Y = X
  far {S : Set Site} : S.Countable → ∀ᶠ φ in 𝓕, Disjoint S φ.U
  rational : ∀ᶠ φ in 𝓕, ∀ ⦃ι : Type⦄ [Finite ι] ⦃Y : φ.W.Sub ι⦄, j.range (φ.inc Y) → e.range (φ.av Y)

section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] {e : SitedFieldEmbedding k L} {j : SitedFieldEmbedding A Ω} {i : SitedFieldEmbedding L Ω}
  (τ : Action G A) (ρ : Action G Ω) (faithful : τ.Faithful) (rich : τ.fixed.Rich) (fixed : ρ.fixed = i.range)
  (act : ∀ {ι : Type} [Finite ι] g (X : A.Sub ι), j (τ g X) = ρ g (j X)) (meet : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, j.range (i X) → e.range X)
include faithful rich fixed act meet

theorem exists_direct (X : Ω.Sub ι) {S : Set Site} (c : S.Countable) : ∃ φ : Direct i, (∃ Y, φ.inc Y = X) ∧ Disjoint S φ.U ∧
    ∀ ⦃ι : Type⦄ [Finite ι] ⦃Y : φ.W.Sub ι⦄, j.range (φ.inc Y) → e.range (φ.av Y) := by
  obtain ⟨F, H, _, _, _, _, _, _, π, ρ', mem, le, cont, onto, f, fix, eq⟩ := ρ.exists_small X
  obtain ⟨X, rfl⟩ := F.exists_incl mem
  obtain ⟨R, cR, oX⟩ := exists_on X
  let B := F.preimage j
  let m := (j.comp B.incl).codRestrict F fun _ _ => B.incl_mem
  have incl {ι : Type} [Finite ι] (Y : B.lin.Sub ι) : F.incl (m Y) = j (B.incl Y) := SitedFieldEmbedding.incl_codRestrict (j.comp B.incl) (fun _ _ => B.incl_mem) Y
  have range {ι : Type} [Finite ι] {Y : F.lin.Sub ι} : j.range (F.incl Y) → m.range Y := fun ⟨Z, _, e⟩ => by
    obtain ⟨Z, rfl⟩ := B.exists_incl (show F (j Z) from (congrArg (F ·) e).mpr (F.incl_mem Y))
    exact ⟨Z, trivial, F.incl.eq_iff.1 ((incl Z).trans e)⟩
  obtain ⟨τ', same⟩ := ρ'.exists_induced m (onto.forall.2 fun g _ _ Y => range (by rw [eq, incl, ← act]; exact j.range_self _))
  have low {ι : Type} [Finite ι] g (Y : B.lin.Sub ι) : B.incl (τ' (π g) Y) = τ g (B.incl Y) := j.eq_iff.1 (by rw [← incl, same, eq, incl, act])
  have fix' : τ'.fixed = τ.fixed.preimage B.incl := by ext; simp [onto.forall, ← low]
  have sub : τ.fixedBy π.ker ≤ B := fun _ _ Y y => 
    (ρ.fixedBy_fixing (fun g h => faithful g fun _ _ X => j.eq_iff.1 ((act g X).trans (h _ _))) (fixed ▸ Products.out.rich.image i) le).le <| ρ.fixedBy_apply.2 fun g m => by
    rw [← act, τ.fixedBy_apply.1 y g (f _ fun _ _ Z => F.incl.eq_iff.1 ((eq ..).trans (m (F.incl_mem Z))))]
  borelize H
  obtain ⟨v, U, normal, cU, far, o⟩ := τ'.exists_normal_on (onto.forall.2 fun g h =>
    (τ.fixing_fixedBy faithful (H := π.ker) (isClosed_singleton.preimage cont)).le fun _ _ Y y => by obtain ⟨Y, rfl⟩ := B.exists_incl (sub y); rw [← low, h])
    (fix' ▸ rich.preimage (by rw [B.range_incl]; exact fun _ _ _ h => sub (τ.fixedBy_apply.2 fun g _ => τ.fixed_apply.1 h g))) (c.union cR)
  replace normal : ρ'.Normal (v.image m.toEmb) := fun g V h => (same ..).symm.trans (congrArg (m ·) (normal g V h))
  replace o := o.emb m
  let P : Class F.lin := On Uᶜ
  let av := Roots.image ρ' o
  choose φ spec using fun (ι : Type) [Finite ι] (Y : P.lin.Sub ι) =>
    i.range_apply.1 (fixed.le (show ρ.fixed (F.incl (av (P.incl Y))) from fix.le (normal.fixed_integral o (P.incl_mem Y))))
  refine ⟨⟨U, cU, P.lin, F.incl.toEmb.comp P.emb, ⟨.mk' (φ _) (fun Y Z => i.eq_iff.1 ?_) (fun f Y => i.eq_iff.1 ?_) fun f Y => i.eq_iff.1 ?_, fun Y => ?_⟩,
    fun {_ _ Y} y => ?_, fun {_ _ Y T} y => ?_⟩, ⟨P.toLin X (On.compl oX (far.mono_left Set.subset_union_right).symm), rfl⟩,
    far.mono_left Set.subset_union_left, fun _ _ Y y => meet ?_⟩
  · rw [Hom.map_inf, spec, spec, spec, Hom.map_inf, av.map_inf (P.incl_mem _) (P.incl_mem _), Hom.map_inf]
  · rw [Hom.map_map, spec, spec, Hom.map_map, av.map_map _ (P.incl_mem _), Hom.map_map]
  · rw [Hom.map_comap, spec, spec, Hom.map_comap, av.map_comap _ (P.incl_mem _), Hom.map_comap]
  · exact (i.rk_eq (φ _ Y)).symm.trans (by rw [spec, Emb.rk_eq, av.rk_eq (P.incl_mem _)]; rfl)
  · obtain ⟨Z, z⟩ := F.exists_incl (le (fixed.ge (i.range_self Y)))
    have oZ : On Uᶜ Z := F.incl.on_iff.1 (z ▸ i.on y)
    have inv := ρ'.fixed_apply.1 (fix.ge (show ρ.fixed (F.incl Z) from z ▸ fixed.ge (i.range_self Y)))
    obtain ⟨W, w⟩ : ∃ W, P.incl W = Z := ⟨P.toLin Z oZ, rfl⟩
    refine ⟨W, (congrArg (F.incl ·) w).trans z, i.eq_iff.1 ((spec _ W).trans (.trans (congrArg _ ?_) z))⟩
    rw [w]
    exact (Roots.hasImage ρ' o oZ).unique (Galois.Label.hasIntegral_const fun V => (On.indep_compl (o V) oZ).symm) (by simp [inv])
  · exact i.on_iff.1 ((congrArg (On _ ·) (spec _ Y)).mpr (F.incl.on ((Roots.hasImage ρ' o (P.incl_mem Y)).mem (On.closed _) (fun V => On.inr (o V))
      fun g => (ρ' g).on (On.inl (F.incl.on_iff.1 y)))))
  · obtain ⟨Z, z⟩ := m.range_apply.1 (range y)
    obtain ⟨W, w⟩ := m.range_apply.1 ((Roots.hasImage ρ' o (P.incl_mem Y)).mem m.range.closed (fun V => m.range_self _) fun g =>
      m.range_apply.2 ⟨_, (same g Z).trans (congrArg _ z)⟩)
    exact j.range_apply.2 ⟨_, (incl W).symm.trans ((congrArg (F.incl ·) w).trans (spec _ Y).symm)⟩

theorem exists_means_of : ∃ 𝓕 : Filter (Direct i), Means e j 𝓕 := by
  let p {ι : Type} [Finite ι] (X : Ω.Sub ι) (S) (φ : Direct i) := (∃ Y, φ.inc Y = X) ∧ Disjoint S φ.U ∧
    ∀ ⦃ι : Type⦄ [Finite ι] ⦃Y : φ.W.Sub ι⦄, j.range (φ.inc Y) → e.range (φ.av Y)
  let 𝓕 : Filter (Direct i) := ⟨{t | ∃ (ι : Type) (_ : Finite ι) (X : Ω.Sub ι) (S : Set Site), S.Countable ∧ ∀ φ, p X S φ → φ ∈ t}, ⟨Unit, inferInstance, ⊥, ∅, by simp⟩,
    fun ⟨ι, _, X, S, c, h⟩ l => ⟨ι, ‹_›, X, S, c, fun φ m => l (h φ m)⟩,
    by
      rintro _ _ ⟨_, _, X, S, c, h⟩ ⟨_, _, X', S', c', h'⟩
      refine ⟨_, inferInstance, X.prod X', _, c.union c', ?_⟩
      rintro φ ⟨⟨Y, y⟩, d, r⟩
      exact ⟨h φ ⟨⟨Y.map .fst, by simp [y]⟩, d.mono_left Set.subset_union_left, r⟩, h' φ ⟨⟨Y.map .snd, by simp [y]⟩, d.mono_left Set.subset_union_right, r⟩⟩⟩
  refine ⟨𝓕, forall_mem_nonempty_iff_neBot.1 ?_,
    fun X => ⟨_, _, X, ∅, by simp, fun _ h => h.1⟩, fun c => ⟨Unit, inferInstance, ⊥, _, c, fun _ h => h.2.1⟩, Unit, inferInstance, ⊥, ∅, by simp, fun _ h => h.2.2⟩
  rintro _ ⟨_, _, X, _, c, h⟩
  exact (exists_direct τ ρ faithful rich fixed act meet X c).imp h

end

theorem hasProducts_range {V : Lin} [Tensor V] [Complete V] (u : SitedFieldEmbedding L V) : HasProducts u.range := by
  refine ⟨Products.out.packings.image u, fun g R ι _ Y c f m => ?_⟩
  choose X e using fun n => u.range_apply.1 (m n)
  obtain ⟨Θ, -, o, p, h⟩ := (Products.out (L := L)).swaps g R X c f fun _ => trivial
  exact ⟨u Θ, u.range_self _, u.on o, p.hom u.toHom, fun n => by rw [← e, ← u.map_perm, ← h, Galois.map_turn]⟩

theorem exists_means {e : SitedFieldEmbedding k L} (alg : AlgClosedIn e.range ⊤) : ∃ (A Ω : Lin) (_ : Tensor A) (_ : Complete A) (_ : Products A) (_ : Tensor Ω) (_ : Complete Ω)
    (_ : Products Ω) (a : SitedFieldEmbedding k A) (j : SitedFieldEmbedding A Ω) (i : SitedFieldEmbedding L Ω) (𝓕 : Filter (Direct i)), SeparablyClosed A ∧ j.comp a = i.comp e ∧ Means e j 𝓕 := by
  obtain ⟨V, _, _, u, N, cl⟩ := Galois.exists_closure (Products.out.rich.image e)
  have r := (Products.out.rich.image e).image u
  have low : e.range.image u ≤ u.range := (SubField.gc u).monotone_l le_top
  have big := cl.1.enlarge r low
  obtain ⟨G, _, _, _, _, _, ⟨E⟩⟩ := id big
  let M := u.range ⊔ N
  let a := (u.comp e).codRestrict N fun _ _ X => cl.1.le ⟨_, e.range_self X, rfl⟩
  let j : SitedFieldEmbedding N.lin M.lin := SubField.inclusion le_sup_right
  let i := u.codRestrict M fun _ _ X => SubField.sup_left (u.range_self X)
  have ea {ι : Type} [Finite ι] (X : k.Sub ι) : N.incl (a X) = u (e X) := SitedFieldEmbedding.incl_codRestrict (u.comp e) (fun _ _ X => cl.1.le ⟨_, e.range_self X, rfl⟩) X
  have ej {ι : Type} [Finite ι] (X : N.lin.Sub ι) : M.incl (j X) = N.incl X := SubField.incl_inclusion ..
  have ei {ι : Type} [Finite ι] (X : L.Sub ι) : M.incl (i X) = u X := SitedFieldEmbedding.incl_codRestrict u (fun _ _ X => SubField.sup_left (u.range_self X)) X
  have square : j.comp a = i.comp e := SitedFieldEmbedding.ext fun _ _ X => M.incl.eq_iff.1 (by simp only [SitedFieldEmbedding.comp_apply, ej, ea, ei])
  have fixed : E.action.fixed = i.range := E.fixed_action.trans <| SubField.ext fun _ _ X =>
    u.range_apply.trans (.trans (exists_congr fun Y => by rw [← ei]; exact M.incl.eq_iff) i.range_apply.symm)
  have meet {ι : Type} [Finite ι] {X : L.Sub ι} (m : j.range (i X)) : e.range X := by
    obtain ⟨Y, y⟩ := j.range_apply.1 m
    exact alg trivial ⟨V, _, ‹_›, u, N, cl.1, by rw [← ei, ← y, ej]; exact N.incl_mem Y⟩
  obtain ⟨τ, act⟩ := E.action.exists_induced j fun g _ _ X => by
    obtain ⟨Y, y⟩ := N.exists_incl <| cl.1.mem_closed r (E g) (cl.self r) (r.1.mono cl.1.le)
      (fun _ _ _ x => ⟨E.le (low x), ((E.fixed_iff.1 (low x)).2 g).symm ▸ cl.1.le x⟩) (SubField.sup_right (N.incl_mem X)) (N.incl_mem X)
    exact j.range_apply.2 ⟨Y, M.incl.eq_iff.1 (by rw [ej, y, ← ej]; exact (E.incl_action ..).symm)⟩
  have small : τ.fixed = a.range := SubField.ext fun _ _ X => by
    rw [Action.fixed_apply, ← forall_congr' fun g => j.eq_iff]
    simp only [act, ← Action.fixed_apply, fixed, SitedFieldEmbedding.range_apply]
    refine ⟨fun ⟨Y, y⟩ => ?_, fun ⟨Y, y⟩ => ⟨e Y, y ▸ congr($square.symm Y)⟩⟩
    obtain ⟨Z, rfl⟩ := e.range_apply.1 (meet (y ▸ j.range_self X))
    exact ⟨Z, j.eq_iff.1 (.trans congr($square Z) y)⟩
  have := ((show HasProducts (e.range.image u) by rw [SitedFieldEmbedding.range, SubField.image_image]; exact hasProducts_range _).of_galois cl.1 cl.1.le le_rfl).lin
  have := ((hasProducts_range u).of_galois big big.le le_rfl).lin
  obtain ⟨𝓕, means⟩ := exists_means_of τ E.action (fun g h => E.faithful g fun _ _ _ => (E g).ext_sup (.refl _) (fun _ x => (E.fixed_iff.1 x).2 g) fun X x => by
    obtain ⟨X, rfl⟩ := N.exists_incl x
    rw [← ej, ← E.incl_action, ← act, h]; rfl) (small ▸ Products.out.rich.image a) fixed act meet
  exact ⟨_, _, _, inferInstance, ‹Products N.lin›, _, inferInstance, this, a, j, i, 𝓕, Maass.Remote.separablyClosed (Maass.Remote.isClosure_lin cl r), square, means⟩

namespace Direct

variable {i : SitedFieldEmbedding L Ω} (φ : Direct i) {b : Op L} {θ : (Op Ω)ˣ} {T : Set Site}

theorem exists_op {a : Op Ω} {Y} (e : φ.inc Y = a.graph) : ∃ x : Op φ.W, x.graph = Y ∧ x.map φ.inc.toHom = a :=
  (Op.exists_graph.2 ⟨φ.inc.eq_iff.1 (by simp [e]), φ.inc.eq_iff.1 (by simp [e])⟩).imp fun _ h => ⟨h, Op.graph_inj.1 (by simp [h, e])⟩

theorem fix_op (l : Lies φ.Uᶜ b) : ∃ x : Op φ.W, x.map φ.inc.toHom = up i b ∧ x.map φ.av.toHom = b := by
  obtain ⟨Y, p, q⟩ := φ.fix (Op.lies_iff.1 l)
  obtain ⟨x, rfl, e⟩ := φ.exists_op (p.trans (graph_ofFEmb ..).symm)
  exact ⟨x, e, Op.graph_inj.1 (by simpa using q)⟩

theorem rk_img (l : Lies φ.Uᶜ b) (X) : rk (img b (φ.av X)) = rk (img (up i b) (φ.inc X)) := by
  obtain ⟨x, p, q⟩ := φ.fix_op l
  rw [← p, ← q, img_map, img_map, Emb.rk_eq, Emb.rk_eq]

theorem keeps (l : Lies φ.Uᶜ b) {X} (h : Keeps (up i b) (φ.inc X)) : Keeps b (φ.av X) := by
  obtain ⟨x, p, q⟩ := φ.fix_op l
  rw [← p, Keeps, img_map, Emb.le_iff] at h
  rwa [← q, Keeps, img_map, Emb.le_iff]

theorem turn_of_off (l : Lies T θ.1) {X : Ω.Sub ι} (o : On Tᶜ X) : Op.turnEmb θ.isUnit X = X :=
  have p := Op.isPacking_graph.2 θ.isUnit
  (Maass.turnEmb_apply p).symm.trans (Maass.turnEmb_of_indep p (On.indep_compl (Op.lies_iff.1 l) o).symm)

abbrev twist (c : T.Countable) (l : Lies T θ.1) : Direct i where
  U := φ.U ∪ T
  countable := φ.countable.union c
  W := φ.W
  inc := (Op.turnEmb θ.isUnit).comp φ.inc
  av := φ.av
  fix o := (φ.fix (On.mono o (by grind))).imp fun _ => .imp_left fun e => (congrArg (Op.turnEmb θ.isUnit ·) e).trans (turn_of_off l (i.on (On.mono o (by grind))))
  lies {_ _ Y S} o := by
    have e : φ.inc Y = kept θ.1.graph (Op.turnEmb θ.isUnit (φ.inc Y)) := by ext; simp [Op.apply_mem_turn θ.isUnit]
    have a : On (S ∪ T) θ.1.graph := On.inr (Op.lies_iff.1 l)
    have b : On (S ∪ T) (Op.turnEmb θ.isUnit (φ.inc Y)) := On.inl o
    exact On.mono (φ.lies (T := S ∪ T) (by rw [e, kept]; exact Class.map _ (Class.inf _ (Class.inter _ fun _ => Class.comap _ a) (Class.comap _ b)))) (by grind)

end Direct

namespace Means

variable {e : SitedFieldEmbedding k L} {a : SitedFieldEmbedding k A} {j : SitedFieldEmbedding A Ω} {i : SitedFieldEmbedding L Ω} {𝓕 : Filter (Direct i)} (h : Means e j 𝓕) (square : j.comp a = i.comp e) {κ : Type}
  {M : Kron k κ}
include square

theorem _root_.FormsAsCovers.Summit.Closed.up_square (x : Op k) : up j (up a x) = up i (up e x) := Op.graph_inj.1 (by simpa using congr($square x.graph))

include h

theorem ring {x} (m : x ∈ (M.extend a).ring) : ∀ᶠ φ in 𝓕, ∃ y : Op φ.W, ∃ b ∈ M.ring, y.map φ.inc.toHom = up j x ∧ y.map φ.av.toHom = up e b := by
  change ∀ᶠ φ in 𝓕, ∃ y : Op φ.W, ∃ b ∈ M.ring, Op.mapHom φ.inc.toHom y = _ ∧ Op.mapHom φ.av.toHom y = _
  induction m using Subring.closure_induction with
  | mem x m =>
    obtain ⟨b, m, rfl⟩ | l := m
    · obtain ⟨S, c, l⟩ := exists_lies b
      exact (h.far c).mono fun φ d => (φ.fix_op ((up e).lies_iff.2 (l.mono d.subset_compl_right))).imp fun _ h => ⟨b, m, up_square square b ▸ h⟩
    filter_upwards [h.dom (up j x).graph, h.far M.countable, h.rational] with φ ⟨Y, eq⟩ d r
    obtain ⟨y, rfl, q⟩ := φ.exists_op eq
    obtain ⟨b, p⟩ := (range_graph_iff e (y := y.map φ.av.toHom)).1 (by rw [Op.graph_map]; exact r (by rw [eq, graph_ofFEmb]; exact j.range_self _))
    refine ⟨y, b, M.mem_of_lies ((up e).lies_iff.1 (Op.lies_iff.2 ?_)), q, p.symm⟩
    rw [p, Op.graph_map]
    exact On.mono (φ.lies (eq ▸ Op.lies_iff.1 ((up j).lies_iff.2 l))) (Set.union_subset le_rfl d.subset_compl_left)
  | zero => exact .of_forall fun _ => ⟨0, 0, zero_mem _, by simp only [map_zero, and_self]⟩
  | one => exact .of_forall fun _ => ⟨1, 1, one_mem _, by simp only [_root_.map_one, and_self]⟩
  | add _ _ _ _ p q => exact (p.and q).mono fun _ ⟨⟨y, b, m, p⟩, y', b', m', q⟩ => ⟨y + y', _, add_mem m m', by simp only [map_add, p, q, and_self]⟩
  | neg _ _ p => exact p.mono fun _ ⟨y, b, m, p⟩ => ⟨-y, _, neg_mem m, by simp only [map_neg, p, and_self]⟩
  | mul _ _ _ _ p q => exact (p.and q).mono fun _ ⟨⟨y, b, m, p⟩, y', b', m', q⟩ => ⟨y * y', _, mul_mem m m', by simp only [_root_.map_mul, p, q, and_self]⟩

theorem built {c X} : Built (M.extend a).ring c X → ∀ᶠ φ in 𝓕, ∃ Y Z, φ.inc Y = j X ∧ φ.av Y = e Z ∧ Built M.ring c Z := by
  rintro ⟨x, m, rfl⟩
  induction c generalizing x with
  | zero => exact .of_forall fun _ => ⟨⊤, ⊤, by simp [formula], by simp, .top (zero_mem _) (one_mem _)⟩
  | succ c ih =>
    filter_upwards [eventually_all.2 fun l => h.ring square (m [] l), eventually_all.2 fun l => ih (fun w => x (l :: w)) fun _ => m _] with φ p q
    choose y b mem p p' using p
    choose Y Z q q' built using q
    refine ⟨img (y 0) (Y 0) ⊔ img (y 1) (Y 1 ⊓ pre (y 2) (Y 2)), _, ?_, ?_, .step (mem 0) (mem 1) (mem 2) (built 0) (built 1) (built 2)⟩
    · simp only [formula, Hom.map_sup, ← img_map, Hom.map_inf, ← pre_map, p, q]; rfl
    · simp only [Hom.map_sup, ← img_map, Hom.map_inf, ← pre_map, p', q']; rfl

end Means

end FormsAsCovers.Summit.Closed
