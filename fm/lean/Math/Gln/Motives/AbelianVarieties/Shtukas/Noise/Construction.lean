import Gln.Motives.AbelianVarieties.Shtukas.Noise.Defs
import Gln.Motives.AbelianVarieties.Shtukas.State.Basic
import Gln.Motives.AbelianVarieties.Shtukas.Basic.Size
open scoped FiniteCoverTheory.Flags

set_option linter.unusedSectionVars false

noncomputable section
namespace ShtukaTheory.CompatibleMorphismClassesNoise
open Filter Function Fibre
open QuotientAddGroup (mk')

variable {I : Index} {S : I → System} (φ : Fibre I S)
  {X X' X'' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, AddCommGroup (X'' i)]

structure Obj where
  X : I → Type
  [group : ∀ i, AddCommGroup (X i)]
  Y : ∀ i, (S i).Flag (X i)
  st : φ.State Y
  D : ∀ i, AddSubgroup (X i)

attribute [instance] Obj.group

instance (K : Obj φ) (i : I) : Finite (K.X i) := K.st.finite i

def δ (Y : ∀ i, (S i).Flag (X i)) (D : ∀ i, AddSubgroup (X i)) : ℝ :=
  φ.rk Y (fun i => .id (X i)) - φ.rk Y fun i => mk' (D i)

variable {φ} [StateTheory]

section
variable {Y : ∀ i, (S i).Flag (X i)} {Y' : ∀ i, (S i).Flag (X' i)} {Y'' : ∀ i, (S i).Flag (X'' i)}
  {D B : ∀ i, AddSubgroup (X i)} (h : φ.State Y) (h' : φ.State Y') (h'' : φ.State Y'')
include h

theorem δ_eq (f : ∀ i, X i →+ X' i) (e : ∀ i x, x ∈ D i ↔ f i x = 0) :
    δ φ Y D = φ.rk Y (fun i => .id (X i)) - φ.rk Y f := by
  unfold δ; congr 1
  apply le_antisymm <;> exact h.rk_mono (.of_forall fun i x => by simp [e])

theorem δ_mono (le : ∀ᶠ i in I.𝒰, D i ≤ B i) : δ φ Y D ≤ δ φ Y B :=
  sub_le_sub_left (h.rk_mono (by simpa using le)) _

theorem δ_bot : δ φ Y (fun _ => ⊥) = 0 := by rw [δ_eq h (fun _ => .id _) (by simp), sub_self]

theorem δ_nonneg : 0 ≤ δ φ Y D := δ_bot h ▸ δ_mono h (.of_forall fun _ => bot_le)

theorem rk_zero : φ.rk Y (fun i => (0 : X i →+ X i)) = 0 := by
  have a := h.rk_prodMap h (fun i => (0 : X i →+ X i)) fun i => (0 : X i →+ X i)
  have b := ((h.oplus h).rk_mono (g := fun i => (0 : X i →+ X i).prodMap (0 : X i →+ X i))
    (.of_forall fun _ _ _ => rfl)).trans ((h.mor_fst h).rk_le (h.oplus h) h fun i => (0 : X i →+ X i))
  linarith [h.rk_nonneg fun i => (0 : X i →+ X i)]

include h'

theorem δ_prod {P : ∀ i, AddSubgroup (X i × X' i)} (D : ∀ i, AddSubgroup (X i)) (D' : ∀ i, AddSubgroup (X' i))
    (e : ∀ i x, x ∈ P i ↔ x.1 ∈ D i ∧ x.2 ∈ D' i) :
    δ φ (fun i => (S i).oplus (Y i) (Y' i)) P = δ φ Y D + δ φ Y' D' := by
  rw [δ_eq (h.oplus h') (fun i => (mk' (D i)).prodMap (mk' (D' i))) (by simp [e]), h.rk_prodMap h']
  have : φ.rk (fun i => (S i).oplus (Y i) (Y' i)) (fun i => .id (X i × X' i)) = _ :=
    h.rk_prodMap h' (fun i => .id (X i)) fun i => .id (X' i)
  rw [this, δ, δ]; ring

include h''

theorem mor_prod {f g} (m : φ.Mor Y'' Y f) (m' : φ.Mor Y'' Y' g) :
    φ.Mor Y'' (fun i => (S i).oplus (Y i) (Y' i)) fun i => (f i).prod (g i) :=
  have := h.finite; have := h'.finite; have := h''.finite
  (((h.mor_inl h').comp m h'' h (h.oplus h')).add ((h.mor_inr h').comp m' h'' h' (h.oplus h'))).ext (by simp)

theorem mor_coprod {f g} (m : φ.Mor Y Y'' f) (m' : φ.Mor Y' Y'' g) :
    φ.Mor (fun i => (S i).oplus (Y i) (Y' i)) Y'' fun i => (f i).coprod (g i) :=
  have := h.finite; have := h'.finite; have := h''.finite
  ((m.comp (h.mor_fst h') (h.oplus h') h h'').add (m'.comp (h.mor_snd h') (h.oplus h') h' h'')).ext (by simp)

omit h'' in
theorem frobenius {f} (m : φ.Mor Y Y' f) {B D' : ∀ i, AddSubgroup (X' i)} (le : ∀ i, B i ≤ D' i)
    (maps : ∀ᶠ i in I.𝒰, ∀ x ∈ D i, f i x ∈ D' i) :
    δ φ Y D + δ φ Y' B ≤ δ φ Y (fun i => D i ⊓ (B i).comap (f i)) + δ φ Y' D' := by
  have s := h.oplus h'
  rw [δ_eq h (D := fun i => D i ⊓ _) (fun i => (mk' (D i)).prod ((mk' (B i)).comp (f i))) (by simp)]
  have a := h.rk_triangle h' (fun i => (mk' (D i)).prod ((mk' (B i)).comp (f i))) (fun i => .prod 0 (mk' (B i)))
    fun i => mk' (D' i)
  have b := (mor_prod h h' s (h.mor_fst h') (mor_coprod h h' h' m h'.self)).rk_le s s fun i => (mk' (D i)).prodMap (mk' (B i))
  rw [h.rk_prodMap h'] at b
  have := a.trans <| le_trans (s.rk_mono <| maps.mono fun i maps x z => ?_) b
  · unfold δ; linarith
  have z1 : mk' (D i) x.1 = 0 := congr($z.1)
  have z2 : mk' (B i) (f i x.1 + x.2) = 0 := congr($z.2)
  refine Prod.ext (Prod.ext (by simpa using z1) z2) ((QuotientAddGroup.eq_zero_iff _).2 ?_)
  exact (add_mem_cancel_left (maps _ ((QuotientAddGroup.eq_zero_iff _).1 z1))).1 (le i ((QuotientAddGroup.eq_zero_iff _).1 z2))

end

namespace Obj
variable (K K' K'' : Obj φ)

abbrev prod : Obj φ := ⟨fun i => K.X i × K'.X i, _, K.st.oplus K'.st, fun i => (K.D i).prod (K'.D i)⟩

abbrev cut (g : ∀ i, K.X i →+ X i) : Obj φ := ⟨K.X, K.Y, K.st, fun i => K.D i ⊓ (g i).ker⟩

abbrev pull (f : ∀ i, K.X i →+ X i) (g : ∀ i, K'.X i →+ X i) : Obj φ := (K.prod K').cut fun i => (f i).coprod (-g i)

def size : ℝ := δ φ K.Y K.D

def rank (g : ∀ i, K.X i →+ X i) : ℝ := K.size - (K.cut g).size

structure Arr (f : ∀ i, K.X i →+ K'.X i) : Prop where
  mor : φ.Mor K.Y K'.Y f
  maps : ∀ᶠ i in I.𝒰, ∀ x ∈ K.D i, f i x ∈ K'.D i

structure Cover (f : ∀ i, K.X i →+ K'.X i) : Prop extends K.Arr K' f where
  full : K'.size ≤ K.rank f

variable {K K' K''} {f : ∀ i, K.X i →+ K'.X i} {g : ∀ i, K'.X i →+ K''.X i}

theorem Arr.comp (b : K'.Arr K'' g) (a : K.Arr K' f) : K.Arr K'' fun i => (g i).comp (f i) :=
  ⟨b.mor.comp a.mor K.st K'.st K''.st, (a.maps.and b.maps).mono fun _ h x hx => h.2 _ (h.1 x hx)⟩

theorem Arr.rank_le (a : K.Arr K' f) {h : ∀ i, K.X i →+ X i} {h' : ∀ i, K'.X i →+ X' i}
    (e : ∀ᶠ i in I.𝒰, ∀ x ∈ K.D i, h' i (f i x) = 0 → h i x = 0) : K.rank h ≤ K'.rank h' := by
  have := frobenius K.st K'.st a.mor (B := (K'.cut h').D) (fun _ => inf_le_left) a.maps
  have m : δ φ K.Y (fun i => K.D i ⊓ ((K'.cut h').D i).comap (f i)) ≤ δ φ K.Y (K.cut h).D :=
    δ_mono K.st (e.mono fun i e x hx => ⟨hx.1, e x hx.1 hx.2.2⟩)
  simp only [rank, size] at *; linarith

theorem Arr.rank_le_size (a : K.Arr K' f) : K.rank f ≤ K'.size :=
  (a.rank_le (h' := fun _ => .id _) (.of_forall fun _ _ _ z => z)).trans (sub_le_self _ (δ_nonneg K'.st))

theorem Cover.le_rank (c : K.Cover K' f) (h : ∀ i, K'.X i →+ X i) : K'.rank h ≤ K.rank fun i => (h i).comp (f i) := by
  have a := Arr.rank_le_size (K := K.cut fun i => (h i).comp (f i)) (K' := K'.cut h)
    ⟨c.mor, c.maps.mono fun _ m x hx => ⟨m x hx.1, hx.2⟩⟩
  have b : ((K.cut fun i => (h i).comp (f i)).cut f).size ≤ (K.cut f).size :=
    δ_mono K.st (.of_forall fun _ _ hx => ⟨hx.1.1, hx.2⟩)
  have := c.full
  unfold rank at *; linarith

theorem Cover.comp (b : K'.Cover K'' g) (a : K.Cover K' f) : K.Cover K'' fun i => (g i).comp (f i) :=
  ⟨b.toArr.comp a.toArr, b.full.trans (a.le_rank g)⟩

variable (K K')

theorem size_prod : (K.prod K').size = K.size + K'.size := δ_prod K.st K'.st _ _ fun _ _ => Iff.rfl

theorem cover_fst : (K.prod K').Cover K fun _ => .fst _ _ := by
  refine ⟨⟨K.st.mor_fst K'.st, .of_forall fun _ _ h => h.1⟩, ?_⟩
  have : ((K.prod K').cut fun _ => .fst _ _).size = _ := δ_prod K.st K'.st (fun _ => ⊥) K'.D (by aesop (add simp AddSubgroup.mem_prod))
  rw [rank, this, size_prod, δ_bot K.st]; simp [size]

theorem cover_snd : (K.prod K').Cover K' fun _ => .snd _ _ := by
  refine ⟨⟨K.st.mor_snd K'.st, .of_forall fun _ _ h => h.2⟩, ?_⟩
  have : ((K.prod K').cut fun _ => .snd _ _).size = _ := δ_prod K.st K'.st K.D (fun _ => ⊥) (by aesop (add simp AddSubgroup.mem_prod))
  rw [rank, this, size_prod, δ_bot K'.st]; simp [size]

variable {K K'} {h : ∀ i, K.X i →+ X i} {h' : ∀ i, K'.X i →+ X i}

theorem cover_pull (le : (K.prod K').rank (fun i => (h i).coprod (-h' i)) ≤ K'.rank h') :
    (K.pull K' h h').Cover K fun _ => .fst _ _ := by
  refine ⟨⟨K.st.mor_fst K'.st, .of_forall fun _ _ h => h.1.1⟩, ?_⟩
  have : ((K.pull K' h h').cut fun _ => .fst _ _).size = δ φ K.Y (fun _ => ⊥) + (K'.cut h').size :=
    δ_prod K.st K'.st _ _ (by aesop (add simp AddSubgroup.mem_prod))
  rw [rank, rank, size_prod] at le
  rw [rank, this, δ_bot K.st]; linarith

theorem Cover.pull {c : ∀ i, K'.X i →+ K''.X i} {f : ∀ i, K.X i →+ K''.X i} (b : K'.Cover K'' c) (a : K.Arr K'' f) :
    (K.pull K' f c).Cover K fun _ => .fst _ _ :=
  cover_pull <| le_trans (Arr.rank_le_size ⟨mor_coprod K.st K'.st K''.st a.mor b.mor.neg,
    (a.maps.and b.maps).mono fun _ m _ hx => add_mem (m.1 _ hx.1) (neg_mem (m.2 _ hx.2))⟩) b.full

variable (φ) in
def zero : Obj φ := ⟨fun _ => Unit, _, state_zero (.const Unit), fun _ => ⊥⟩

end Obj

structure Step (K : Obj φ) where
  src : Obj φ
  c : ∀ i, src.X i →+ K.X i
  cover : src.Cover K c

inductive Path : Obj φ → Type 1
  | nil (K : Obj φ) : Path K
  | cons {K : Obj φ} (p : Path K) (s : Step K) : Path s.src

variable (φ) in
structure Node where
  K : Obj φ
  path : Path K

abbrev Node.step (p : Node φ) (s : Step p.K) : Node φ := ⟨s.src, p.path.cons s⟩

instance : Preorder (Node φ) where
  le := Relation.ReflTransGen fun p q => ∃ s, q = p.step s
  le_refl _ := .refl
  le_trans _ _ _ := .trans

theorem Node.le_step (p : Node φ) (s) : p ≤ p.step s := Relation.ReflTransGen.single ⟨s, rfl⟩

variable (φ) in
def generic : Filter (Node φ) where
  sets := {T | ∀ p, ∃ q ≥ p, ∀ r ≥ q, r ∈ T}
  univ_sets p := ⟨p, le_rfl, fun _ _ => trivial⟩
  sets_of_superset h le p := let ⟨q, l, h⟩ := h p; ⟨q, l, fun r k => le (h r k)⟩
  inter_sets h h' p := let ⟨q, l, h⟩ := h p; let ⟨q', l', h'⟩ := h' q
    ⟨q', le_trans l l', fun r k => ⟨h r (le_trans l' k), h' r k⟩⟩

instance : (generic φ).NeBot := forall_mem_nonempty_iff_neBot.1 fun _ h =>
  let ⟨q, _, h⟩ := h ⟨_, .nil (.zero φ)⟩; ⟨q, h q le_rfl⟩

def Compat (y : ∀ (p : Node φ) i, p.K.X i →+ X i) : Prop :=
  ∀ᶠ p in generic φ, ∀ s, y (p.step s) = fun i => (y p i).comp (s.c i)

open Classical in
def choose (Q : ∀ p : Node φ, (∀ i, p.K.X i →+ X i) → Prop) : ∀ {K : Obj φ}, Path K → ∀ i, K.X i →+ X i
  | _, .nil _ => 0
  | _, .cons p s => if Q ⟨_, p.cons s⟩ fun i => (choose Q p i).comp (s.c i) then fun i => (choose Q p i).comp (s.c i)
    else Classical.epsilon (Q ⟨_, p.cons s⟩)

theorem witness (Q : ∀ p : Node φ, (∀ i, p.K.X i →+ X i) → Prop)
    (up : ∀ᶠ p in generic φ, ∀ s y, Q p y → Q (p.step s) fun i => (y i).comp (s.c i))
    (ex : ∀ᶠ p in generic φ, ∃ s y, Q (p.step s) y) : ∃ y, Compat y ∧ ∀ᶠ p in generic φ, Q p (y p) := by
  have keep (p : Node φ) (s) (h : Q (p.step s) fun i => (choose Q p.path i).comp (s.c i)) :
      choose Q (p.step s).path = fun i => (choose Q p.path i).comp (s.c i) := by
    rw [choose]; split_ifs <;> rfl
  suffices ∀ᶠ p in generic φ, Q p (choose Q p.path) from
    ⟨fun p => choose Q p.path, (this.and up).mono fun p h s => keep p s (h.2 s _ h.1), this⟩
  intro p
  obtain ⟨q, l, h⟩ := (up.and ex) p
  obtain ⟨s, e⟩ := (h q le_rfl).2
  refine ⟨q.step s, le_trans l (q.le_step s), fun r k => ?_⟩
  induction k with
  | refl =>
    change Q (q.step s) (choose Q (q.path.cons s))
    rw [choose]; split_ifs with c
    exacts [c, Classical.epsilon_spec e]
  | tail k n ih =>
    obtain ⟨s', rfl⟩ := n
    have := (h _ (le_trans (q.le_step s) k)).1 s' _ ih
    rwa [← keep _ _ this] at this

variable (φ X) in
abbrev Sec := ∀ (p : Node φ) i, p.K.X i → X i

def Mostly (P : ∀ (p : Node φ) i, p.K.X i → Prop) : Prop := ∀ᶠ p in generic φ, ∀ᶠ i in I.𝒰, ∀ a ∈ p.K.D i, P p i a

section
variable {P Q : ∀ (p : Node φ) i, p.K.X i → Prop}

theorem Mostly.of (h : ∀ᶠ i in I.𝒰, ∀ p a, P p i a) : Mostly P := .of_forall fun p => h.mono fun _ h a _ => h p a

theorem Mostly.both (h : Mostly P) (k : Mostly Q) : Mostly fun p i a => P p i a ∧ Q p i a :=
  (Eventually.and h k).mono fun _ h => (h.1.and h.2).mono fun _ h a m => ⟨h.1 a m, h.2 a m⟩

theorem Mostly.imp (h : Mostly P) (k : ∀ p i a, P p i a → Q p i a) : Mostly Q :=
  Eventually.mono h fun p h => h.mono fun i h a m => k p i a (h a m)

end

variable (φ X) in
def nulls : AddSubgroup (Sec φ X) where
  carrier := {x | Mostly fun p i a => x p i a = 0}
  zero_mem' := .of (.of_forall fun _ _ _ => rfl)
  add_mem' a b := (a.both b).imp fun _ _ _ h => by simp [h]
  neg_mem' a := a.imp fun _ _ _ h => by simp [h]

variable (φ X) in
def SectionsModNull : Type 1 := Sec φ X ⧸ nulls φ X

instance : AddCommGroup (SectionsModNull φ X) := inferInstanceAs (AddCommGroup (Sec φ X ⧸ nulls φ X))

def cls : Sec φ X →+ SectionsModNull φ X := mk' _

theorem cls_surjective : Surjective (cls : Sec φ X → _) := QuotientAddGroup.mk'_surjective _

theorem cls_eq_zero {x : Sec φ X} : cls x = 0 ↔ Mostly fun p i a => x p i a = 0 := QuotientAddGroup.eq_zero_iff x

theorem cls_eq {x y : Sec φ X} : cls x = cls y ↔ Mostly fun p i a => x p i a = y p i a := by
  rw [← sub_eq_zero, ← map_sub, cls_eq_zero]; simp only [Pi.sub_apply, sub_eq_zero]

def ap (f : ∀ i, X i →+ X' i) : SectionsModNull φ X →+ SectionsModNull φ X' :=
  QuotientAddGroup.map _ _ (.mk' (fun (x : Sec φ X) p i a => f i (x p i a)) fun _ _ => by ext; simp)
    fun _ h => Mostly.imp h fun _ i _ z => (congrArg (f i) z).trans (map_zero _)

theorem ap_cls (f : ∀ i, X i →+ X' i) (x : Sec φ X) : ap f (cls x) = cls fun p i a => f i (x p i a) := rfl

theorem ap_ap (g : ∀ i, X' i →+ X'' i) (f : ∀ i, X i →+ X' i) (x : SectionsModNull φ X) :
    ap g (ap f x) = ap (fun i => (g i).comp (f i)) x := by obtain ⟨x, rfl⟩ := cls_surjective x; rfl

@[simp] theorem ap_id (x : SectionsModNull φ X) : ap (fun _ => .id _) x = x := by obtain ⟨x, rfl⟩ := cls_surjective x; rfl

theorem ap_diff (f : ∀ i, X i →+ X'' i) (g : ∀ i, X' i →+ X'' i) (z : SectionsModNull φ fun i => X i × X' i) :
    ap (fun i => (f i).coprod (-g i)) z = ap f (ap (fun _ => .fst _ _) z) - ap g (ap (fun _ => .snd _ _) z) := by
  obtain ⟨x, rfl⟩ := cls_surjective z; rw [sub_eq_add_neg]; rfl

theorem exists_pair (x : SectionsModNull φ X) (y : SectionsModNull φ X') :
    ∃ z : SectionsModNull φ fun i => X i × X' i, ap (fun _ => .fst _ _) z = x ∧ ap (fun _ => .snd _ _) z = y := by
  obtain ⟨x, rfl⟩ := cls_surjective x
  obtain ⟨y, rfl⟩ := cls_surjective y
  exact ⟨cls fun p i a => (x p i a, y p i a), rfl, rfl⟩

variable (φ) in
def morphismClassSubgroup (Y : ∀ i, (S i).Flag (X i)) : AddSubgroup (SectionsModNull φ X) where
  carrier := {x | ∃ y, Compat y ∧ (∀ᶠ p in generic φ, (∀ i, Finite (X i)) → φ.Mor p.K.Y Y (y p)) ∧
    cls (fun p i => y p i) = x}
  zero_mem' := ⟨0, .of_forall fun _ _ => rfl, .of_forall fun _ _ => Mor.zero, rfl⟩
  add_mem' := by
    rintro _ _ ⟨x, c, m, rfl⟩ ⟨y, c', m', rfl⟩
    exact ⟨x + y, (Eventually.and c c').mono fun p h s => by rw [Pi.add_apply, h.1, h.2]; rfl,
      (m.and m').mono fun _ h f => (h.1 f).add (h.2 f), rfl⟩
  neg_mem' := by
    rintro _ ⟨x, c, m, rfl⟩
    exact ⟨-x, Eventually.mono c fun p h s => by rw [Pi.neg_apply, h]; rfl, m.mono fun _ h f => (h f).neg, rfl⟩

section
variable {Y : ∀ i, (S i).Flag (X i)} {Y' : ∀ i, (S i).Flag (X' i)} (h : φ.State Y) (h' : φ.State Y')
include h h'

theorem ap_mem {f x} (m : φ.Mor Y Y' f) (hx : x ∈ morphismClassSubgroup φ Y) : ap f x ∈ morphismClassSubgroup φ Y' := by
  obtain ⟨y, c, k, rfl⟩ := hx
  exact ⟨fun p i => (f i).comp (y p i), Eventually.mono c fun p h s => by dsimp only; rw [h]; rfl,
    k.mono fun p k _ => m.comp (k h.finite) p.K.st h h', rfl⟩

theorem mem_oplus {z} : z ∈ morphismClassSubgroup φ (fun i => (S i).oplus (Y i) (Y' i)) ↔
    ap (fun _ => .fst _ _) z ∈ morphismClassSubgroup φ Y ∧ ap (fun _ => .snd _ _) z ∈ morphismClassSubgroup φ Y' := by
  have s := h.oplus h'
  refine ⟨fun k => ⟨ap_mem s h (h.mor_fst h') k, ap_mem s h' (h.mor_snd h') k⟩, fun k => ?_⟩
  convert add_mem (ap_mem h s (h.mor_inl h') k.1) (ap_mem h' s (h.mor_inr h') k.2) using 1
  obtain ⟨x, rfl⟩ := cls_surjective z
  simp only [ap_cls, ← map_add]
  congr 1; funext p i a; simp

end

namespace Obj
variable (K K' : Obj φ)

def pts : AddSubgroup (SectionsModNull φ K.X) := morphismClassSubgroup φ K.Y ⊓ (ap fun i => mk' (K.D i)).ker

abbrev img (h : ∀ i, K.X i →+ X i) : AddSubgroup (SectionsModNull φ X) := K.pts.map (ap h)

variable {K K'} {h : ∀ i, K.X i →+ X i} {h' : ∀ i, K'.X i →+ X i}

theorem cls_mem {x : Sec φ K.X} : cls x ∈ K.pts ↔ cls x ∈ morphismClassSubgroup φ K.Y ∧ Mostly fun p i a => x p i a ∈ K.D i := by
  simp [pts, ap_cls, cls_eq_zero]

theorem mem_pts {x} : x ∈ K.pts ↔ ∃ y, Compat y ∧ (∀ᶠ p in generic φ, p.K.Arr K (y p)) ∧ cls (fun p i => y p i) = x := by
  constructor
  · intro h
    obtain ⟨y, c, m, rfl⟩ := h.1
    exact ⟨y, c, (m.and (cls_mem.1 h).2).mono fun _ h => ⟨h.1 K.st.finite, h.2⟩, rfl⟩
  · rintro ⟨y, c, m, rfl⟩
    exact cls_mem.2 ⟨⟨y, c, m.mono fun _ h _ => h.1, rfl⟩, m.mono fun _ h => h.2⟩

theorem mem_cut {x} : x ∈ (K.cut h).pts ↔ x ∈ K.pts ∧ ap h x = 0 := by
  obtain ⟨x, rfl⟩ := cls_surjective x
  rw [cls_mem (K := K.cut h), cls_mem, ap_cls, cls_eq_zero, and_assoc]
  exact and_congr_right fun _ => ⟨fun h => ⟨h.imp fun _ _ _ => And.left, h.imp fun _ _ _ => And.right⟩, fun h => h.1.both h.2⟩

theorem mem_prod {z} : z ∈ (K.prod K').pts ↔ ap (fun _ => .fst _ _) z ∈ K.pts ∧ ap (fun _ => .snd _ _) z ∈ K'.pts := by
  obtain ⟨x, rfl⟩ := cls_surjective z
  rw [cls_mem (K := K.prod K'), mem_oplus K.st K'.st, ap_cls, ap_cls, cls_mem, cls_mem, and_and_and_comm]
  exact and_congr_right fun _ => ⟨fun h => ⟨h.imp fun _ _ _ => And.left, h.imp fun _ _ _ => And.right⟩, fun h => h.1.both h.2⟩

theorem img_diff : (K.prod K').img (fun i => (h i).coprod (-h' i)) = K.img h ⊔ K'.img h' := by
  ext z
  rw [AddSubgroup.mem_sup]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have := mem_prod.1 hx
    exact ⟨_, ⟨_, this.1, rfl⟩, _, neg_mem ⟨_, this.2, rfl⟩, by rw [ap_diff, sub_eq_add_neg]⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨z, a, b⟩ := exists_pair x (-y)
    exact ⟨z, mem_prod.2 ⟨a ▸ hx, b ▸ neg_mem hy⟩, by rw [ap_diff, a, b]; simp⟩

theorem Cover.surjOn {c} (b : K'.Cover K c) {x} (hx : x ∈ K.pts) : ∃ z ∈ K'.pts, ap c z = x := by
  obtain ⟨y, co, m, rfl⟩ := mem_pts.1 hx
  obtain ⟨z, cz, hz⟩ := witness (fun p z => p.K.Arr K' z ∧ ∀ᶠ i in I.𝒰, ∀ a ∈ p.K.D i, c i (z i a) = y p i a)
    (Eventually.mono co fun p e s z h => ⟨h.1.comp s.cover.toArr,
      (h.2.and s.cover.maps).mono fun i h a ha => by rw [e]; exact h.1 _ (h.2 a ha)⟩)
    ((m.and co).mono fun p ⟨a, e⟩ => ⟨⟨_, _, b.pull a⟩, fun _ => .snd _ _, ⟨p.K.st.mor_snd K'.st, .of_forall fun _ _ h => h.1.2⟩,
      .of_forall fun _ _ h => by rw [e]; exact (add_neg_eq_zero.1 h.2).symm⟩)
  exact ⟨_, mem_pts.2 ⟨z, cz, hz.mono fun _ => And.left, rfl⟩, cls_eq.2 (hz.mono fun _ => And.right)⟩

theorem rank_mono (le : K.img h ≤ K'.img h') : K.rank h ≤ K'.rank h' := by
  obtain ⟨y, c, hy⟩ := witness (fun p y => p.K.Cover K y) (.of_forall fun _ s _ h => h.comp s.cover)
    (.of_forall fun p => ⟨⟨_, _, p.K.cover_fst K⟩, _, p.K.cover_snd K⟩)
  obtain ⟨_, hz, e⟩ := le ⟨_, mem_pts.2 ⟨y, c, hy.mono fun _ => Cover.toArr, rfl⟩, rfl⟩
  obtain ⟨z, -, m, rfl⟩ := mem_pts.1 hz
  rw [ap_cls, ap_cls, cls_eq] at e
  obtain ⟨p, a, b, e⟩ := (hy.and (m.and e)).exists
  exact (a.le_rank h).trans (b.rank_le (e.mono fun _ e x hx => (e x hx).symm.trans))

theorem img_le (le : (K.prod K').rank (fun i => (h i).coprod (-h' i)) ≤ K'.rank h') : K.img h ≤ K'.img h' := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨z, hz, rfl⟩ := (cover_pull le).surjOn hx
  obtain ⟨a, b⟩ := mem_cut.1 hz
  exact ⟨_, (mem_prod.1 a).2, (sub_eq_zero.1 ((ap_diff ..).symm.trans b)).symm⟩

theorem map_img (f : ∀ i, X i →+ X' i) : (K.img h).map (ap f) = K.img fun i => (f i).comp (h i) := by
  rw [AddSubgroup.map_map]; congr 1; ext; exact ap_ap ..

theorem img_inf_ker (f : ∀ i, X i →+ X' i) : K.img h ⊓ (ap f).ker = (K.cut fun i => (f i).comp (h i)).img h := by
  ext z; constructor
  · rintro ⟨⟨x, hx, rfl⟩, k⟩; exact ⟨x, mem_cut.2 ⟨hx, (ap_ap ..).symm.trans k⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, (mem_cut.1 hx).1, rfl⟩, (ap_ap ..).trans (mem_cut.1 hx).2⟩

theorem img_inf_comap (f : ∀ i, X i →+ X' i) (g : ∀ i, K'.X i →+ X' i) : K.img h ⊓ (K'.img g).comap (ap f) =
    (K.pull K' (fun i => (f i).comp (h i)) g).img fun i => (h i).comp (.fst _ _) := by
  ext w; constructor
  · rintro ⟨⟨x, hx, rfl⟩, y, hy, e⟩
    obtain ⟨z, rfl, rfl⟩ := exists_pair x y
    exact ⟨z, mem_cut.2 ⟨mem_prod.2 ⟨hx, hy⟩, by rw [ap_diff, e, ap_ap f h, sub_self]⟩, (ap_ap ..).symm⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨a, b⟩ := mem_cut.1 hz
    rw [ap_diff, sub_eq_zero, ← ap_ap f h, ap_ap h] at b
    exact ⟨⟨_, (mem_prod.1 a).1, ap_ap ..⟩, _, (mem_prod.1 a).2, b.symm⟩

theorem img_inf : K.img h ⊓ K'.img h' = (K.pull K' h h').img fun i => (h i).comp (.fst _ _) := by
  refine .trans ?_ (img_inf_comap (h := h) (fun _ => .id _) h')
  congr 1; ext; simp

theorem img_zero : K.img (fun i => (0 : K.X i →+ X i)) = ⊥ :=
  le_bot_iff.1 fun _ ⟨x, _, e⟩ => by obtain ⟨x, rfl⟩ := cls_surjective x; exact e.symm

end Obj

open Obj

def Definable (A : AddSubgroup (SectionsModNull φ X)) : Prop := ∃ (K : Obj φ) (h : _), K.img h = A

def dimension (A : AddSubgroup (SectionsModNull φ X)) : ℝ := Classical.epsilon fun r => ∃ (K : Obj φ) (h : _), K.img h = A ∧ K.rank h = r

theorem dimension_img (K : Obj φ) (h : ∀ i, K.X i →+ X i) : dimension (K.img h) = K.rank h :=
  let ⟨_, _, e, r⟩ := Classical.epsilon_spec (p := fun r => ∃ (K' : Obj φ) (h' : _), K'.img h' = K.img h ∧ K'.rank h' = r)
    ⟨_, K, h, rfl, rfl⟩
  r.symm.trans ((rank_mono e.le).antisymm (rank_mono e.ge))

instance : HasDim (SectionsModNull φ X) where
  Def := Definable
  dim := dimension
  def_bot := ⟨.zero φ, _, img_zero⟩
  def_sup := by rintro _ _ ⟨K, h, rfl⟩ ⟨K', h', rfl⟩; exact ⟨_, _, img_diff⟩
  def_inf := by rintro _ _ ⟨K, h, rfl⟩ ⟨K', h', rfl⟩; exact ⟨_, _, img_inf.symm⟩
  dim_bot := by rw [← img_zero (K := .zero φ), dimension_img]; simp [rank, size]
  modular := by
    rintro _ _ ⟨K, h, rfl⟩ ⟨K', h', rfl⟩
    have : ((K.pull K' h h').cut fun i => (h i).comp (.fst _ _)).size = (K.cut h).size + (K'.cut h').size :=
      δ_prod K.st K'.st _ _ (by aesop (add simp AddSubgroup.mem_prod))
    rw [← img_diff, img_inf, dimension_img, dimension_img, dimension_img, dimension_img]
    unfold rank
    rw [this, size_prod]; ring
  dim_lt := by
    rintro _ _ ⟨K', h', rfl⟩ ⟨K, h, rfl⟩ lt
    rw [dimension_img, dimension_img]
    exact not_le.1 fun le => lt.not_ge (img_le ((rank_mono (img_diff.trans (sup_of_le_left lt.le)).le).trans le))

section
variable {Y : ∀ i, (S i).Flag (X i)} (h : φ.State Y)

abbrev whole : Obj φ := ⟨X, Y, h, fun _ => ⊤⟩

theorem pts_whole : (whole h).pts = morphismClassSubgroup φ Y := by
  ext x
  obtain ⟨x, rfl⟩ := cls_surjective x
  exact (cls_mem (K := whole h)).trans (and_iff_left (.of (.of_forall fun _ _ _ => trivial)))

theorem rank_whole (f : ∀ i, X i →+ X' i) : (whole h).rank f = φ.rk Y f := by
  rw [rank, size, size, δ_eq h (D := (whole h).D) (fun i => (0 : X i →+ X i)) (by simp), δ_eq h f (by simp), rk_zero h]; ring

end

variable (φ) in
def noises : Noises φ where
  E X _ := SectionsModNull φ X
  group _ _ := inferInstance
  hasDim _ _ := inferInstance
  hom := ap
  N := morphismClassSubgroup φ
  hom_id := ap_id
  hom_hom := ap_ap
  hom_add f g x := by obtain ⟨x, rfl⟩ := cls_surjective x; rfl
  hom_congr e := AddMonoidHom.ext <| cls_surjective.forall.2 fun _ => cls_eq.2 (.of (e.mono fun _ e _ _ => congr($e _)))
  exact {X _ _ _ _ _ f g} e := cls_surjective.forall.2 fun y z =>
    ⟨cls fun p i a => Classical.epsilon fun x => f i x = y p i a, cls_eq.2 <|
      ((cls_eq_zero.1 z).both (.of (e.mono fun i e p a => e (y p i a)))).imp fun _ _ _ h => Classical.epsilon_spec (h.2 h.1)⟩
  def_map f := by rintro _ ⟨K, h, rfl⟩; exact ⟨_, _, (map_img f).symm⟩
  def_comap f := by rintro _ _ ⟨K, h, rfl⟩ ⟨K', h', rfl⟩; exact ⟨_, _, (img_inf_comap f h').symm⟩
  dim_map f := by
    rintro _ ⟨K, h, rfl⟩
    change dimension _ + dimension _ = dimension _
    have : ((K.cut fun i => (f i).comp (h i)).cut h).size = (K.cut h).size := by
      unfold size; dsimp only; congr 1; aesop
    rw [map_img, img_inf_ker, dimension_img, dimension_img K, dimension_img (K.cut _)]
    unfold rank
    rw [this]; ring
  def_N h := show Definable _ from ⟨whole h, fun _ => .id _, by ext; simp [pts_whole h]⟩
  dim_N f h := by rw [← pts_whole h]; exact (dimension_img (whole h) f).trans (rank_whole h f)
  mor_iff f h h' := by
    refine ⟨fun m _ => ap_mem h h' m, fun k => (h.mor_iff_rk h' f).2 ?_⟩
    rw [← rank_whole (h.oplus h'), ← rank_whole h']
    refine rank_mono ?_
    rw [img, img, pts_whole, pts_whole]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨a, b⟩ := (mem_oplus h h').1 hz
    obtain ⟨z, rfl⟩ := cls_surjective z
    exact ⟨_, add_mem (k _ a) b, rfl⟩
  mem_oplus _ h h' := mem_oplus h h'

end CompatibleMorphismClassesNoise

theorem noisesExist [StateTheory] : NoisesExist := ⟨fun φ => ⟨CompatibleMorphismClassesNoise.noises φ⟩⟩

end ShtukaTheory
