import Gln.GaussianModel.Foundations.CurveSquare.Composition.SumsAndQuotients

noncomputable section
namespace GaussianFoundations.Rules.Compose
open Filter
variable {L : Lin}

attribute [scoped instance] Finset.hasSups
scoped instance : DecidableEq (L.Sub Unit) := Classical.decEq _

abbrev Family (L : Lin) := Finset (L.Sub Unit × L.Sub Unit)

variable {G H : Family L} {A B : L.Sub Unit} {f f' : L.Sub Unit → L.Sub Unit}

def meet (f g : L.Sub Unit → L.Sub Unit) (G : Family L) : L.Sub Unit := G.inf fun p => f p.1 ⊔ g p.2

def two (A B : L.Sub Unit) : Family L := {(A, ⊥)} ∪ {(⊥, B)}

@[simp] theorem meet_empty : meet f f' ∅ = ⊤ := rfl
@[simp] theorem meet_singleton : meet f f' {(A, B)} = f A ⊔ f' B := Finset.inf_singleton
@[simp] theorem meet_union : meet f f' (G ∪ H) = meet f f' G ⊓ meet f f' H := Finset.inf_union

theorem meet_sups : meet f f' (G ⊻ H) = G.inf fun p => H.inf fun q => f (p.1 ⊔ q.1) ⊔ f' (p.2 ⊔ q.2) := Finset.inf_image₂_left ..

variable [World L] {Z : Flow} {C : Square L Z} {S S' : Set Site} {x y : Factor C}

theorem finsetInf_sup {α : Type*} {s : Finset α} {X : α → L.Sub Unit} (i : ∀ a ∈ s, Indep (X a) A) : s.inf X ⊔ A = s.inf fun a => X a ⊔ A := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ h =>
    rw [Finset.forall_mem_cons] at i
    rw [Finset.inf_cons, Finset.inf_cons, ← h i.2, inf_sup i.1 ((Apart A).finsetInf i.2)]

theorem Core.val (h : Core C S B) : ∀ᶠ z in C.generic, C.dom z B ∧ Core C S (C.val z B) := by
  filter_upwards [C.eventually_dom h.1, C.on_val h.1 h.2.2] with z d o using ⟨d, Core.of_const (C.const_val d) o⟩

theorem Core.Γ (h : Core C S A) (x : Factor C) : Core C (S ∪ x.sites) (x.Γ A) :=
  Core.of_const (x.const_Γ A) (x.on_Γ Set.subset_union_right (On.inl h.2.2))

theorem Γ_sup_Γ (a : Core C S A) (b : Core C S B) (i : Indep A B) (dx : Disjoint S x.sites) (dy : Disjoint S y.sites) (d : Disjoint x.sites y.sites) :
    y.Γ (x.Γ A ⊔ B) = x.Γ A ⊔ y.Γ B :=
  y.Γ_sup_const (indep_Γ x i.symm (Core.off b dx).2).symm (Core.off b dy) (x.const_Γ A) (Core.off (Core.Γ a x) (dy.union_left d)).2

variable (C) in
def Good (S : Set Site) (G : Family L) : Prop := ∀ p ∈ G, Core C S p.1 ∧ Core C S p.2 ∧ Indep p.1 p.2

def frozen (z : C.Point) (G : Family L) : L.Sub Unit := meet id (fun B => C.val z B) G

@[simp] theorem frozen_singleton (z : C.Point) : frozen z {(A, B)} = A ⊔ C.val z B := meet_singleton
@[simp] theorem frozen_union (z : C.Point) : frozen z (G ∪ H) = frozen z G ⊓ frozen z H := meet_union
@[simp] theorem frozen_two (z : C.Point) : frozen z (two A B) = A ⊓ C.val z B := by rw [two, frozen_union]; simp

namespace Good

theorem left (h : Core C S A) : Good C S {(A, ⊥)} := by simpa [Good]
theorem right (h : Core C S B) : Good C S {(⊥, B)} := by simpa [Good]
theorem union (g : Good C S G) (h : Good C S H) : Good C S (G ∪ H) := Finset.forall_mem_union.2 ⟨g, h⟩
theorem two (a : Core C S A) (b : Core C S B) : Good C S (two A B) := (left a).union (right b)

theorem sups (g : Good C S G) (h : Good C S' H) (d : Disjoint S S') : Good C (S ∪ S') (G ⊻ H) :=
  Finset.forall_sups_iff.2 fun p m q n =>
    have ⟨a, b, i⟩ := g p m; have ⟨a', b', j⟩ := h q n
    ⟨Class.sup _ (Core.inl a _) (Core.inr a' _), Class.sup _ (Core.inl b _) (Core.inr b' _),
      (i.sup_right (Core.indep a b' d)).sup_left ((Core.indep a' b d.symm).sup_right j)⟩

variable (g : Good C S G)
include g

theorem core_left (x : Factor C) : Core C (S ∪ x.sites) (meet x.Γ id G) :=
  Class.finsetInf _ fun p m => Class.sup _ (Core.Γ (g p m).1 x) (Core.inl (g p m).2.1 _)

theorem core_right (y : Factor C) : Core C (S ∪ y.sites) (meet id y.Γ G) :=
  Class.finsetInf _ fun p m => Class.sup _ (Core.inl (g p m).1 _) (Core.Γ (g p m).2.1 y)

theorem Γ_left (dx : Disjoint S x.sites) (dy : Disjoint S y.sites) (d : Disjoint x.sites y.sites) : y.Γ (meet x.Γ id G) = meet x.Γ y.Γ G :=
  (y.Γ_finsetInf ..).trans <| Finset.inf_congr rfl fun p m => Γ_sup_Γ (g p m).1 (g p m).2.1 (g p m).2.2 dx dy d

theorem Γ_right (dx : Disjoint S x.sites) (dy : Disjoint S y.sites) (d : Disjoint x.sites y.sites) : x.Γ (meet id y.Γ G) = meet x.Γ y.Γ G :=
  (x.Γ_finsetInf ..).trans <| Finset.inf_congr rfl fun p m => by
    simpa only [sup_comm, id] using Γ_sup_Γ (g p m).2.1 (g p m).1 (g p m).2.2.symm dy dx d.symm

theorem eventually : ∀ᶠ z in C.generic, ∀ p ∈ G, C.dom z p.2 ∧ Core C S (p.1 ⊔ C.val z p.2) :=
  G.eventually_all.2 fun p m => (Core.val (g p m).2.1).mono fun _ h => ⟨h.1, Class.sup _ (g p m).1 h.2⟩

theorem core_frozen : ∀ᶠ z in C.generic, Core C S (frozen z G) := g.eventually.mono fun _ h => Class.finsetInf _ fun p m => (h p m).2

theorem val_left (d : Disjoint S x.sites) : ∀ᶠ z in C.generic, C.dom z (meet x.Γ id G) ∧ C.val z (meet x.Γ id G) = x.Γ (frozen z G) := by
  suffices k : ∀ p ∈ G, ∀ᶠ z in C.generic, C.dom z (x.Γ p.1 ⊔ p.2) ∧ C.val z (x.Γ p.1 ⊔ p.2) = x.Γ (p.1 ⊔ C.val z p.2) from
    (G.eventually_all.2 k).mono fun z h => ⟨Class.finsetInf _ fun p m => (h p m).1, ((C.val z).map_finsetInf fun p m => (h p m).1).trans <|
      (Finset.inf_congr rfl fun p m => (h p m).2).trans (x.Γ_finsetInf ..).symm⟩
  intro p m
  obtain ⟨a, b, T, t, t'⟩ := g p m
  filter_upwards [Core.val b, C.on_val b.1 t', Core.val (Core.Γ a x), C.val_const (x.const_Γ p.1)] with z h o k e
  refine ⟨Class.sup _ k.1 h.1, ?_⟩
  rw [(C.val z).map_sup k.1 h.1, e, sup_comm p.1, x.Γ_sup_const (On.indep_compl t o).symm (Core.off a d) (C.const_val h.1) (Core.off h.2 d).2, sup_comm]

theorem frozen_sups (h : Good C S' H) (d : Disjoint S S') : ∀ᶠ z in C.generic, frozen z (G ⊻ H) = frozen z G ⊔ frozen z H := by
  filter_upwards [g.eventually, h.eventually, h.core_frozen] with z g h k
  refine meet_sups.trans (.trans (Finset.inf_congr rfl fun p m => ?_) (finsetInf_sup fun p m => Core.indep (g p m).2 k d).symm)
  rw [sup_comm]
  refine .trans (Finset.inf_congr rfl fun q n => ?_) (finsetInf_sup fun q n => Core.indep (h q n).2 (g p m).2 d.symm).symm
  simp only [id, (C.val z).map_sup (g p m).1 (h q n).1]; ac_rfl

theorem le_iff {R} (b : Core C S B) (r : IsProfile R) (d : Disjoint S x.sites) :
    ∀ᶠ z in C.generic, meet x.Γ id G ≤ B ⊔ x.K R ↔ x.Γ (frozen z G) ≤ C.val z B ⊔ x.van (C.graph z R) := by
  filter_upwards [g.val_left d, Core.val b, x.val_K] with z h b k
  rw [← (C.val z).le_iff h.1 (Class.sup _ b.1 (k R r).1), h.2, (C.val z).map_sup b.1 (k R r).1, (k R r).2]

theorem len_iff [C.Wide] {R} (s : S.Countable) (b : Core C S B) (r : IsProfile R) :
    (∀ x : Factor C, Disjoint S x.sites → meet x.Γ id G ≤ B ⊔ x.K R) ↔ ∀ᶠ z in C.generic, C.len (C.graph z R) (frozen z G) (C.val z B) ≤ 0 := by
  refine ⟨fun h => ?_, fun h x d => ?_⟩
  · obtain ⟨x, t, d⟩ := exists_wider C s
    filter_upwards [g.core_frozen, Core.val b, eventually_countable_forall.2 fun n => g.le_iff b r (d n)] with z c b k
    exact len_nonpos t d c (C.const_val b.1) (Core.on b.2) tendsto_const_nhds fun n => by simp [excess_eq_zero₂.2 ((k n).1 (h _ (d n)))]
  · obtain ⟨z, h, c, k, b⟩ := (h.and <| g.core_frozen.and <| (g.le_iff b r d).and (Core.val b)).exists
    exact k.2 (by simpa using le_of_len x d c (C.const_val b.1) (Core.on b.2) h 0)

end Good
end GaussianFoundations.Rules.Compose
