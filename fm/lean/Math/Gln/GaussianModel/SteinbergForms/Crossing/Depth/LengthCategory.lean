import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Length
import Gln.GaussianModel.Ramanujan.LengthCategory.Basic

noncomputable section

namespace SteinbergForms.Subquot
open GaussianFoundations Lin.Sub CategoryTheory Limits

class Measured (L : Lin) where
  fin {ι : Type} [Finite ι] : L.Sub ι → L.Sub ι → Prop
  gap {ι : Type} [Finite ι] : L.Sub ι → L.Sub ι → ℝ
  fin_refl {ι : Type} [Finite ι] (X : L.Sub ι) : fin X X
  fin_mono {ι : Type} [Finite ι] {X Y X' Y' : L.Sub ι} : fin X Y → X' ≤ X → Y ≤ Y' → fin X' Y'
  fin_prod {ι κ : Type} [Finite ι] [Finite κ] {X Y : L.Sub ι} {X' Y' : L.Sub κ} : fin X Y → fin X' Y' → fin (X.prod X') (Y.prod Y')
  fin_sigma {α : Type} [Finite α] {ι : α → Type} [∀ a, Finite (ι a)] {X Y : ∀ a, L.Sub (ι a)} : (∀ a, fin (X a) (Y a)) → fin (.sigma X) (.sigma Y)
  gap_nonneg {ι : Type} [Finite ι] (X Y : L.Sub ι) : 0 ≤ gap X Y
  gap_sup {ι : Type} [Finite ι] (X Y : L.Sub ι) : gap (X ⊔ Y) Y = gap X Y
  le_of_gap {ι : Type} [Finite ι] {X Y : L.Sub ι} : fin X Y → gap X Y = 0 → X ≤ Y
  gap_add {ι : Type} [Finite ι] {X Y Z : L.Sub ι} : Z ≤ Y → Y ≤ X → fin X Z → gap X Y + gap Y Z = gap X Z
  gap_relImage {ι κ : Type} [Finite ι] [Finite κ] (R : L.Sub (ι ⊕ κ)) {X Y} : fin X Y → gap (R.relImage X) (R.relImage Y) ≤ gap X Y
  gap_relPreimage {ι κ : Type} [Finite ι] [Finite κ] (R : L.Sub (ι ⊕ κ)) {X Y} : fin X Y → gap (R.relPreimage X) (R.relPreimage Y) ≤ gap X Y

open Measured

instance {L : Lin} [Ranked L] : Measured L where
  fin _ _ := True
  gap := exc
  fin_refl _ := trivial
  fin_mono _ _ _ := trivial
  fin_prod _ _ := trivial
  fin_sigma _ := trivial
  gap_nonneg _ _ := exc_nonneg ..
  gap_sup _ _ := by simp [exc]
  le_of_gap _ := excess_eq_zero₂.1
  gap_add a b _ := by simp [exc, a, b, a.trans b]
  gap_relImage _ _ _ _ := (excess_map_le₃ ..).trans ((excess_inf_right_le ..).trans (excess_comap_le₄ ..))
  gap_relPreimage _ _ _ _ := (excess_map_le₃ ..).trans ((excess_inf_right_le ..).trans (excess_comap_le₄ ..))

open RankTwoForms ValuedField in
instance {K : Lin} [Tensor K] [ValuedField K] : Measured (Data.lin K) where
  fin := Within
  gap := len
  fin_refl := .refl
  fin_mono := .mono
  fin_prod := .prod
  fin_sigma := .sigma
  gap_nonneg := len_nonneg
  gap_sup := len_sup
  le_of_gap w h := le_of_len w h.le
  gap_add := len_add
  gap_relImage R _ _ w := len_relImage_le R _ _ w
  gap_relPreimage R _ _ w := len_relPreimage_le R _ _ w

variable {L : Lin} {ι : Type} [Finite ι]

@[simp] theorem gap_eq_excess [Ranked L] (X Y : L.Sub ι) : gap X Y = exc X Y := rfl
@[simp] theorem gap_eq_len [Tensor L] [RankTwoForms.ValuedField L] (X Y : L.Mod ι) : gap X Y = RankTwoForms.ValuedField.len X Y := rfl

variable [Measured L]

structure Shape where
  I : Type
  [finite : Finite I]

attribute [instance low] Shape.finite

variable (L) in
structure Obj where
  shape : Shape
  (bot top : L.Sub shape.I)
  le : bot ≤ top
  fin : fin top bot

structure Arrow (E F : Obj L) where
  graph : L.Sub (E.shape.I ⊕ F.shape.I)
  total {x} : x ∈ E.top → ∃ y, graph.Rel x y
  mem {x y} : graph.Rel x y → x ∈ E.top ∧ y ∈ F.top
  null {x y} : x ∈ E.bot → (graph.Rel x y ↔ y ∈ F.bot)

variable {E F G : Obj L}

theorem Arrow.congr (f : Arrow E F) {x y y'} (h : f.graph.Rel x y) : f.graph.Rel x y' ↔ y - y' ∈ F.bot := by
  rw [← f.null (zero_mem _)]; exact ⟨fun k => by simpa using h.sub k, fun k => by simpa using h.sub k⟩

theorem Arrow.ext {f g : Arrow E F} (h : ∀ x ∈ E.top, ∃ y, f.graph.Rel x y ∧ g.graph.Rel x y) : f = g := by
  suffices f.graph = g.graph by cases f; cases g; congr
  refine rel_ext fun x y => ?_
  by_cases m : x ∈ E.top
  · obtain ⟨z, a, b⟩ := h x m; rw [f.congr a, g.congr b]
  · exact iff_of_false (m ∘ And.left ∘ f.mem) (m ∘ And.left ∘ g.mem)

theorem Arrow.eq_of_le {f g : Arrow E F} (h : ∀ x y, g.graph.Rel x y → f.graph.Rel x y) : f = g :=
  ext fun x m => (g.total m).imp fun y k => ⟨h x y k, k⟩

theorem exists_arrow (R : L.Sub (E.shape.I ⊕ F.shape.I)) {r : _ → _ → Prop} (e : ∀ {x y}, R.Rel x y ↔ r x y) (total : ∀ x ∈ E.top, ∃ y ∈ F.top, r x y)
    (null : ∀ x ∈ E.bot, ∀ y, r x y → y ∈ F.bot) : ∃ f : Arrow E F, ∀ x ∈ E.top, ∀ y, r x y → f.graph.Rel x y := by
  simp only [← e] at total null ⊢
  obtain ⟨Q, q⟩ : ∃ Q : L.Sub (E.shape.I ⊕ F.shape.I), ∀ {x y}, Q.Rel x y ↔ x ∈ E.top ∧ ∃ v, R.Rel x v ∧ v - y ∈ F.bot :=
    ⟨E.top.comap .fst ⊓ (F.bot.comap (.fst - .snd)).relComp R, by simp only [rel_inf, rel_comap_fst, rel_relComp]; simp [Lin.Sub.Rel]⟩
  refine ⟨⟨Q, fun m => (total _ m).imp fun y h => q.2 ⟨m, y, h.2, by simp⟩, fun h => ?_, fun m => q.trans ⟨fun ⟨_, v, h, k⟩ => ?_, fun k => ?_⟩⟩,
    fun x m y h => q.2 ⟨m, y, h, by simp⟩⟩
  · obtain ⟨m, v, h, k⟩ := q.1 h
    obtain ⟨u, a, b⟩ := total _ m
    exact ⟨m, by simpa using sub_mem a (F.le (add_mem (null _ (by simp) _ (b.sub h)) k))⟩
  · simpa using sub_mem (null _ m _ h) k
  · exact ⟨E.le m, (total _ (E.le m)).imp fun v h => ⟨h.2, sub_mem (null _ m _ h.2) k⟩⟩

variable (E F) in
def Maps (φ : L.Map E.shape.I F.shape.I) : Prop := (∀ x ∈ E.top, φ x ∈ F.top) ∧ ∀ x ∈ E.bot, φ x ∈ F.bot

theorem Maps.exists_arrow {φ} (h : Maps E F φ) : ∃ f : Arrow E F, ∀ x ∈ E.top, f.graph.Rel x (φ x) :=
  (Subquot.exists_arrow φ.graph Lin.Map.rel_graph (fun _ m => ⟨_, h.1 _ m, rfl⟩) fun _ m _ e => e ▸ h.2 _ m).imp fun _ h x m => h x m _ rfl

theorem maps_one (E : Obj L) : Maps E E 1 := ⟨fun _ => id, fun _ => id⟩

def Arrow.id (E : Obj L) : Arrow E E := (maps_one E).exists_arrow.choose

theorem Arrow.id_rel {x} (m : x ∈ E.top) : (id E).graph.Rel x x := (maps_one E).exists_arrow.choose_spec x m

instance : Category.{0} (Obj L) where
  Hom := Arrow
  id := .id
  comp f g := ⟨g.graph.relComp f.graph, fun m => (f.total m).elim fun y h => (g.total (f.mem h).2).imp fun _ k => rel_relComp.2 ⟨y, h, k⟩,
    fun h => let ⟨_, h, k⟩ := rel_relComp.1 h; ⟨(f.mem h).1, (g.mem k).2⟩, fun m => rel_relComp.trans
      ⟨fun ⟨_, h, k⟩ => (g.null ((f.null m).1 h)).1 k, fun k => ⟨0, (f.null m).2 (zero_mem _), (g.null (zero_mem _)).2 k⟩⟩⟩
  id_comp f := Arrow.eq_of_le fun x _ h => rel_relComp.2 ⟨x, Arrow.id_rel (f.mem h).1, h⟩
  comp_id f := Arrow.eq_of_le fun _ y h => rel_relComp.2 ⟨y, h, Arrow.id_rel (f.mem h).2⟩
  assoc _ _ _ := by simp only [relComp_assoc]

variable {f g : E ⟶ F} {x : E.shape.I → L.M} {y y' : F.shape.I → L.M}

theorem comp_rel {g : F ⟶ G} {z} (h : f.graph.Rel x y) (k : g.graph.Rel y z) : (f ≫ g).graph.Rel x z := rel_relComp.2 ⟨y, h, k⟩

theorem exists_path (f : E ⟶ F) (g : F ⟶ G) (m : x ∈ E.top) : ∃ z y, f.graph.Rel x y ∧ g.graph.Rel y z := ((f ≫ g).total m).imp fun _ => rel_relComp.1

theorem exists_pair (f : E ⟶ F) (g : E ⟶ G) : ∃ R : L.Sub (E.shape.I ⊕ F.shape.I ⊕ G.shape.I),
    ∀ {x z}, R.Rel x z ↔ (f.graph.Rel x fun i => z (.inl i)) ∧ g.graph.Rel x fun i => z (.inr i) :=
  ⟨f.graph.comap (.prod 1 .fst) ⊓ g.graph.comap (.prod 1 .snd), by simp⟩

theorem exists_sub (f g : E ⟶ F) : ∃ h : E ⟶ F, ∀ x y y', f.graph.Rel x y → g.graph.Rel x y' → h.graph.Rel x (y - y') := by
  obtain ⟨R, e⟩ := exists_pair f g
  have d {x z} : ((relOfMat (.fst - .snd)).relComp R).Rel x z ↔ ∃ y y', f.graph.Rel x y ∧ g.graph.Rel x y' ∧ y - y' = z := by
    simp only [rel_relComp, e, rel_relOfMat]
    exact ⟨fun ⟨v, h, k⟩ => ⟨_, _, h.1, h.2, by simpa using k⟩, fun ⟨y, y', a, b, c⟩ => ⟨Sum.elim y y', ⟨a, b⟩, by simpa using c⟩⟩
  refine (exists_arrow _ d (fun x m => ?_) fun x m _ ⟨_, _, a, b, c⟩ => c ▸ sub_mem ((f.null m).1 a) ((g.null m).1 b)).imp
    fun _ h x y y' a b => h x (f.mem a).1 _ ⟨y, y', a, b, rfl⟩
  obtain ⟨⟨y, a⟩, y', b⟩ := And.intro (f.total m) (g.total m)
  exact ⟨_, sub_mem (f.mem a).2 (g.mem b).2, y, y', a, b, rfl⟩

instance : Zero (E ⟶ F) := ⟨E.top.prod F.bot, fun m => ⟨0, by simpa⟩, fun h => (rel_prod.1 h).imp_right (F.le ·), fun m => by simp [E.le m]⟩
instance : Neg (E ⟶ F) := ⟨fun f => (exists_sub 0 f).choose⟩
instance : Add (E ⟶ F) := ⟨fun f g => (exists_sub f (-g)).choose⟩

theorem zero_rel (m : x ∈ E.top) : (0 : E ⟶ F).graph.Rel x 0 := rel_prod.2 ⟨m, zero_mem _⟩
theorem neg_rel (h : f.graph.Rel x y) : (-f).graph.Rel x (-y) := zero_sub y ▸ (exists_sub 0 f).choose_spec _ _ _ (zero_rel (f.mem h).1) h
theorem add_rel (h : f.graph.Rel x y) (k : g.graph.Rel x y') : (f + g).graph.Rel x (y + y') :=
  sub_neg_eq_add y y' ▸ (exists_sub f (-g)).choose_spec _ _ _ h (neg_rel k)

instance : AddGroup (E ⟶ F) := .ofLeftAxioms
  (fun f g h => Arrow.ext fun _ m => let ⟨x, a⟩ := f.total m; let ⟨y, b⟩ := g.total m; let ⟨z, c⟩ := h.total m
    ⟨_, add_rel (add_rel a b) c, add_assoc x y z ▸ add_rel a (add_rel b c)⟩)
  (fun f => Arrow.eq_of_le fun _ _ a => by simpa using add_rel (zero_rel (f.mem a).1) a)
  fun f => Arrow.ext fun _ m => (f.total m).elim fun _ a => ⟨0, by simpa using add_rel (neg_rel a) a, zero_rel m⟩

instance : Preadditive (Obj L) where
  homGroup _ _ := ⟨fun f g => Arrow.ext fun _ m => let ⟨x, a⟩ := f.total m; let ⟨y, b⟩ := g.total m; ⟨_, add_rel a b, add_comm x y ▸ add_rel b a⟩⟩
  add_comp _ _ _ f g h := Arrow.ext fun _ m => let ⟨_, _, a, a'⟩ := exists_path f h m; let ⟨_, _, b, b'⟩ := exists_path g h m
    ⟨_, comp_rel (add_rel a b) (a'.add b'), add_rel (comp_rel a a') (comp_rel b b')⟩
  comp_add _ _ _ f g h := Arrow.ext fun _ m => let ⟨_, _, a, b⟩ := exists_path f g m; let ⟨_, c⟩ := h.total (f.mem a).2
    ⟨_, comp_rel a (add_rel b c), add_rel (comp_rel a b) (comp_rel a c)⟩

open Classical in
variable (E F) in
def ofMap (φ : L.Map E.shape.I F.shape.I) : E ⟶ F := if h : Maps E F φ then h.exists_arrow.choose else 0

theorem Maps.rel {φ} (h : Maps E F φ) (m : x ∈ E.top) : (ofMap E F φ).graph.Rel x (φ x) := by
  rw [show ofMap E F φ = _ from dite_eq_left h]; exact h.exists_arrow.choose_spec x m

def ker (f : E ⟶ F) : L.Sub E.shape.I := f.graph.relPreimage ⊥
def range (f : E ⟶ F) : L.Sub F.shape.I := f.graph.map .snd

theorem mem_ker : x ∈ ker f ↔ f.graph.Rel x 0 := by simp [ker]
theorem mem_range : y ∈ range f ↔ ∃ x, f.graph.Rel x y := mem_map_snd
theorem ker_iff (h : f.graph.Rel x y) : x ∈ ker f ↔ y ∈ F.bot := by rw [mem_ker, f.congr h, sub_zero]

theorem le_ker (f : E ⟶ F) : E.bot ≤ ker f := fun _ m => mem_ker.2 ((f.null m).2 (zero_mem _))
theorem ker_le (f : E ⟶ F) : ker f ≤ E.top := fun _ m => (f.mem (mem_ker.1 m)).1
theorem le_range (f : E ⟶ F) : F.bot ≤ range f := fun _ m => mem_range.2 ⟨0, (f.null (zero_mem _)).2 m⟩
theorem range_le (f : E ⟶ F) : range f ≤ F.top := fun _ m => (f.mem (mem_range.1 m).choose_spec).2

theorem comp_eq_zero {g : F ⟶ G} : f ≫ g = 0 ↔ range f ≤ ker g := by
  refine ⟨fun e y m => ?_, fun l => Arrow.ext fun x m => ⟨0, (f.total m).elim fun y h => comp_rel h (mem_ker.1 (l (mem_range.2 ⟨x, h⟩))), zero_rel m⟩⟩
  obtain ⟨⟨x, h⟩, z, k⟩ := And.intro (mem_range.1 m) (g.total (range_le f m))
  exact (ker_iff k).2 (rel_prod.1 (show (0 : E ⟶ G).graph.Rel x z from e ▸ comp_rel h k)).2

theorem exists_lift {k : G ⟶ F} (i : ker k ≤ G.bot) (l : range f ≤ range k) : ∃ u, u ≫ k = f := by
  have e {x y} (h : f.graph.Rel x y) := mem_range.1 (l (mem_range.2 ⟨x, h⟩))
  exact (exists_arrow (k.graph.relSymm.relComp f.graph) (r := fun x z => ∃ y, f.graph.Rel x y ∧ k.graph.Rel z y) (by simp)
    (fun x m => (f.total m).elim fun y h => (e h).imp fun _ a => ⟨(k.mem a).1, y, h, a⟩)
    fun x m z ⟨y, a, b⟩ => i ((ker_iff b).2 ((f.null m).1 a))).imp fun u h =>
      Arrow.eq_of_le fun x y a => (e a).elim fun z b => comp_rel (h x (f.mem a).1 z ⟨y, a, b⟩) b

theorem exists_desc {q : E ⟶ G} (i : G.top ≤ range q) (l : ker q ≤ ker f) : ∃ u, q ≫ u = f :=
  (exists_arrow (f.graph.relComp q.graph.relSymm) (r := fun z y => ∃ x, q.graph.Rel x z ∧ f.graph.Rel x y) (by simp)
    (fun _ m => (mem_range.1 (i m)).elim fun x h => (f.total (q.mem h).1).imp fun _ a => ⟨(f.mem a).2, x, h, a⟩)
    fun _ m _ ⟨_, a, b⟩ => (ker_iff b).1 (l ((ker_iff a).2 m))).imp fun _ h =>
      Arrow.eq_of_le fun x y a => (q.total (f.mem a).1).elim fun z b => comp_rel b (h z (q.mem b).2 y ⟨x, b, a⟩)

theorem Maps.ker_eq {φ} (h : Maps E F φ) : ker (ofMap E F φ) = E.top ⊓ φ.preimage F.bot := SetLike.ext fun x => by
  rw [mem_inf, Lin.Map.mem_preimage]
  exact ⟨fun m => ⟨ker_le _ m, (ker_iff (h.rel (ker_le _ m))).1 m⟩, fun m => (ker_iff (h.rel m.1)).2 m.2⟩

theorem Maps.range_eq {φ} (h : Maps E F φ) : range (ofMap E F φ) = φ.image E.top ⊔ F.bot := by
  refine le_antisymm (fun y m => ?_) (sup_le (fun y m => ?_) (le_range _))
  · obtain ⟨x, r⟩ := mem_range.1 m
    have m := (Arrow.mem _ r).1
    rw [← sub_sub_cancel (φ x) y]
    exact sub_mem (SetLike.le_def.1 le_sup_left (Lin.Map.mem_image.2 ⟨x, m, rfl⟩)) (SetLike.le_def.1 le_sup_right ((Arrow.congr _ (h.rel m)).1 r))
  · obtain ⟨x, n, rfl⟩ := Lin.Map.mem_image.1 m
    exact mem_range.2 ⟨x, h.rel n⟩

theorem exists_sub_of_le {X} (a : E.bot ≤ X) (b : X ≤ E.top) : ∃ (K : Obj L) (k : K ⟶ E), ker k ≤ K.bot ∧ range k = X :=
  have h : Maps ⟨_, _, _, a, fin_mono E.fin b le_rfl⟩ E 1 := ⟨b, fun _ => id⟩
  ⟨_, _, h.ker_eq.trans_le (by simp), h.range_eq.trans (by simpa)⟩

theorem exists_quot_of_le {X} (a : E.bot ≤ X) (b : X ≤ E.top) : ∃ (Q : Obj L) (q : E ⟶ Q), Q.top ≤ range q ∧ ker q = X :=
  have h : Maps E ⟨_, _, _, b, fin_mono E.fin le_rfl a⟩ 1 := ⟨fun _ => id, a⟩
  ⟨_, _, le_of_le_of_eq (by simp) h.range_eq.symm, h.ker_eq.trans (by simpa)⟩

theorem eq_zero_iff : f = 0 ↔ range f ≤ F.bot :=
  ⟨fun e _ m => (mem_range.1 (e ▸ m)).elim fun _ h => (rel_prod.1 h).2,
    fun l => (Arrow.eq_of_le fun x _ h => rel_prod.2 ⟨(f.mem h).1, l (mem_range.2 ⟨x, h⟩)⟩).symm⟩

theorem eq_zero_iff' : f = 0 ↔ E.top ≤ ker f :=
  ⟨fun e _ m => mem_ker.2 (e ▸ zero_rel m), fun l => Arrow.ext fun _ m => ⟨0, mem_ker.1 (l m), zero_rel m⟩⟩

theorem mono_iff : Mono f ↔ ker f ≤ E.bot := by
  refine ⟨fun _ => ?_, fun l => Preadditive.mono_of_cancel_zero _ fun _ h => eq_zero_iff.2 ((comp_eq_zero.1 h).trans l)⟩
  obtain ⟨K, k, -, e⟩ := exists_sub_of_le (le_ker f) (ker_le f)
  exact e ▸ eq_zero_iff.1 (zero_of_comp_mono f (comp_eq_zero.2 e.le))

theorem epi_iff : Epi f ↔ F.top ≤ range f := by
  refine ⟨fun _ => ?_, fun l => Preadditive.epi_of_cancel_zero _ fun _ h => eq_zero_iff'.2 (l.trans (comp_eq_zero.1 h))⟩
  obtain ⟨Q, q, -, e⟩ := exists_quot_of_le (le_range f) (range_le f)
  exact e ▸ eq_zero_iff'.1 (zero_of_epi_comp f (comp_eq_zero.2 e.ge))

def isKernel {g : F ⟶ G} [Mono f] (e : range f = ker g) : IsLimit (KernelFork.ofι f (comp_eq_zero.2 e.le)) :=
  KernelFork.IsLimit.ofι' _ _ fun _ h => Classical.indefiniteDescription _ (exists_lift (mono_iff.1 ‹_›) (e ▸ comp_eq_zero.1 h))

def isCokernel {g : F ⟶ G} [Epi g] (e : range f = ker g) : IsColimit (CokernelCofork.ofπ g (comp_eq_zero.2 e.le)) :=
  CokernelCofork.IsColimit.ofπ' _ _ fun _ h => Classical.indefiniteDescription _ (exists_desc (epi_iff.1 ‹_›) (e ▸ comp_eq_zero.1 h))

instance : HasZeroObject (Obj L) := ⟨⟨⟨Unit⟩, ⊥, ⊥, le_rfl, fin_refl _⟩, (IsZero.iff_id_eq_zero _).2 (eq_zero_iff.2 (range_le _))⟩

instance : HasLimit (pair E F) := by
  let S : Obj L := ⟨⟨E.shape.I ⊕ F.shape.I⟩, E.bot.prod F.bot, E.top.prod F.top, fun _ m => mem_prod.2 ((mem_prod.1 m).imp (E.le ·) (F.le ·)), fin_prod E.fin F.fin⟩
  obtain ⟨p : S ⟶ E, hp⟩ := Maps.exists_arrow (E := S) (F := E) (φ := (Lin.Map.ofMat .fst).copy (fun z i => z (.inl i)) (by simp))
    ⟨fun _ m => (mem_prod.1 m).1, fun _ m => (mem_prod.1 m).1⟩
  obtain ⟨q : S ⟶ F, hq⟩ := Maps.exists_arrow (E := S) (F := F) (φ := (Lin.Map.ofMat .snd).copy (fun z i => z (.inr i)) (by simp))
    ⟨fun _ m => (mem_prod.1 m).2, fun _ m => (mem_prod.1 m).2⟩
  have lift {G : Obj L} (f : G ⟶ E) (g : G ⟶ F) : ∃ u : G ⟶ S, u ≫ p = f ∧ u ≫ q = g := by
    have top {x y z} (a : f.graph.Rel x y) (b : g.graph.Rel x z) : Sum.elim y z ∈ S.top := mem_prod.2 ⟨(f.mem a).2, (g.mem b).2⟩
    obtain ⟨R, e⟩ := exists_pair f g
    obtain ⟨u, h⟩ := exists_arrow (E := G) (F := S) R e (fun x m => let ⟨_, a⟩ := f.total m; let ⟨_, b⟩ := g.total m; ⟨_, top a b, a, b⟩)
      fun x m z h => mem_prod.2 (h.imp (f.null m).1 (g.null m).1)
    exact ⟨u, Arrow.eq_of_le fun x y a => (g.total (f.mem a).1).elim fun z b => comp_rel (h x (f.mem a).1 (Sum.elim y z) ⟨a, b⟩) (hp _ (top a b)),
      Arrow.eq_of_le fun x z b => (f.total (g.mem b).1).elim fun y a => comp_rel (h x (f.mem a).1 (Sum.elim y z) ⟨a, b⟩) (hq _ (top a b))⟩
  have uniq {G : Obj L} (u : G ⟶ S) (a : u ≫ p = 0) (b : u ≫ q = 0) : u = 0 := eq_zero_iff.2 fun z m =>
    mem_prod.2 ⟨(ker_iff (hp z (range_le u m))).1 (comp_eq_zero.1 a m), (ker_iff (hq z (range_le u m))).1 (comp_eq_zero.1 b m)⟩
  choose u a b using @lift
  exact ⟨_, BinaryFan.IsLimit.mk (BinaryFan.mk (P := S) p q) u a b fun f g v h k => sub_eq_zero.1 (uniq _
    ((Preadditive.sub_comp ..).trans (sub_eq_zero.2 (h.trans (a f g).symm))) ((Preadditive.sub_comp ..).trans (sub_eq_zero.2 (k.trans (b f g).symm))))⟩

instance : Abelian (Obj L) where
  has_finite_products := have := hasBinaryProducts_of_hasLimit_pair (Obj L); hasFiniteProducts_of_has_binary_and_terminal
  has_kernels := ⟨fun f => let ⟨_, _, i, e⟩ := exists_sub_of_le (le_ker f) (ker_le f); have := mono_iff.2 i; ⟨_, isKernel e⟩⟩
  has_cokernels := ⟨fun f => let ⟨_, _, i, e⟩ := exists_quot_of_le (le_range f) (range_le f); have := epi_iff.2 i; ⟨_, isCokernel e.symm⟩⟩
  normalMonoOfMono f _ := let ⟨_, _, _, e⟩ := exists_quot_of_le (le_range f) (range_le f); ⟨_, _, _, isKernel e.symm⟩
  normalEpiOfEpi f _ := let ⟨_, _, _, e⟩ := exists_sub_of_le (le_ker f) (ker_le f); ⟨_, _, _, isCokernel e⟩

theorem gap_ker (f : E ⟶ F) : gap E.top (ker f) = gap (range f) F.bot := by
  refine le_antisymm (le_of_eq_of_le ?_ (gap_relPreimage f.graph (fin_mono F.fin (range_le f) le_rfl)))
    (le_of_eq_of_le ?_ (gap_relImage f.graph (fin_mono E.fin le_rfl (le_ker f)))) <;> congr 1 <;> ext x
  · rw [mem_relPreimage]; exact ⟨fun m => (f.total m).imp fun _ h => ⟨mem_range.2 ⟨_, h⟩, h⟩, fun ⟨_, _, h⟩ => (f.mem h).1⟩
  · exact .trans ⟨fun m => ⟨0, zero_mem _, mem_ker.1 m⟩, fun ⟨_, m, h⟩ => (ker_iff h).2 m⟩ mem_relPreimage.symm
  · exact mem_range.trans (.trans (exists_congr fun _ => ⟨fun h => ⟨(f.mem h).1, h⟩, And.right⟩) mem_relImage.symm)
  · rw [mem_relImage]; exact ⟨fun m => ⟨0, zero_mem _, (f.null (zero_mem _)).2 m⟩, fun ⟨_, m, h⟩ => (ker_iff h).1 m⟩

open RamanujanBound

instance : Length (Obj L) where
  len E := gap E.top E.bot
  len_nonneg _ := gap_nonneg ..
  len_add S s := by
    have a := gap_ker S.f
    have b := gap_ker S.g
    obtain ⟨_, k, -, e⟩ := exists_sub_of_le (le_ker S.g) (ker_le _)
    obtain ⟨_, q, -, d⟩ := exists_quot_of_le (le_range S.f) (range_le _)
    have := comp_eq_zero.1 (s.exact.comp_eq_zero (comp_eq_zero.2 e.le) (comp_eq_zero.2 d.ge))
    rw [(mono_iff.1 s.mono_f).antisymm (le_ker _), (comp_eq_zero.1 S.zero).antisymm (by rwa [e, d] at this)] at a
    rw [← (epi_iff.1 s.epi_g).antisymm (range_le _)] at b
    linarith [gap_add (le_ker S.g) (ker_le _) S.X₂.fin]
  isZero_of_len {E} h := (IsZero.iff_id_eq_zero _).2 (eq_zero_iff.2 ((range_le _).trans (le_of_gap E.fin h)))

theorem len_eq (E : Obj L) : len E = gap E.top E.bot := rfl

theorem rank_eq (f : E ⟶ F) : rank f = gap (range f) F.bot := by
  obtain ⟨X, k, i, e⟩ := exists_sub_of_le (le_range f) (range_le _)
  obtain ⟨Q, q, s, d⟩ := exists_quot_of_le (le_range f) (range_le _)
  have := epi_iff.2 s
  have c := len_congr ((cokernelIsCokernel f).coconePointUniqueUpToIso (isCokernel d.symm))
  have b := gap_ker q
  rw [d, ← s.antisymm (range_le _)] at b
  change len (cokernel f) = gap Q.top Q.bot at c
  linarith [len_cokernel f, len_eq F, gap_add (le_range f) (range_le f) F.fin]

theorem Maps.rank {φ} (h : Maps E F φ) : rank (ofMap E F φ) = gap (φ.image E.top) F.bot := by rw [rank_eq, h.range_eq, gap_sup]

theorem shortExact {g : F ⟶ G} (a : ker f ≤ E.bot) (b : range f = ker g) (c : G.top ≤ range g) : ∃ w, (ShortComplex.mk f g w).ShortExact :=
  have := mono_iff.2 a
  ⟨comp_eq_zero.2 b.le, .mk' (ShortComplex.exact_of_f_is_kernel _ (isKernel b)) this (epi_iff.2 c)⟩

end SteinbergForms.Subquot
