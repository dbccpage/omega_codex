import Gln.GaussianModel.Foundations.Sites.Supports

noncomputable section
namespace RankTwoForms
open GaussianFoundations Lin.Sub Equiv Finset

class Moves (L : Lin) where
  act : Perm Site → Hom L L
  Supp : Set Site → Class L
  mono {ι : Type} [Finite ι] {S T} {X : L.Sub ι} : Supp S X → S ⊆ T → Supp T X
  fixed {ι : Type} [Finite ι] {S} {g : Perm Site} {X : L.Sub ι} : Supp S X → (∀ s ∈ S, g s = s) → act g X = X
  image {ι : Type} [Finite ι] {S} {X : L.Sub ι} : Supp S X → ∀ g : Perm Site, Supp (g '' S) (act g X)

variable {L L' : Lin} {α β : Type*} {ι : Type} [Finite ι] {S S' T U : Set Site} {g : α → Perm Site} {s u : Finset α} {a : α}

instance [Sited L] : Moves L := ⟨fun g => (perm g).toHom, On, On.mono, On.fixed, On.image⟩

@[simp] theorem Moves.act_eq_perm [Sited L] (g) (X : L.Sub ι) : Moves.act g X = perm g X := rfl

structure Spare (S T : Set Site) (g : α → Perm Site) : Prop extends Copies S T g where
  apart (a : α) : Disjoint T (g a '' T)
  fix_rest (a : α) : ∀ s ∉ T ∪ g a '' T, g a s = s

theorem Spare.of_disjoint (h : Spare S T g) (d : Disjoint S' T) (e : ∀ a, Disjoint S' (g a '' T)) : Spare S' T g :=
  ⟨⟨fun a s m => h.fix_rest a s (((d.union_right (e a))).notMem_of_mem_left m), d, h.pairwise⟩, h.apart, h.fix_rest⟩

theorem Spare.comp (h : Spare S T g) {e : β → α} (i : e.Injective) : Spare S T fun b => g (e b) :=
  ⟨h.toCopies.comp i, fun _ => h.apart _, fun _ => h.fix_rest _⟩

theorem exists_spare (α : Type*) [Countable α] (cS : S.Countable) (cT : T.Countable) (cU : U.Countable) (d : Disjoint S T) :
    ∃ g : α → Perm Site, Spare S T g ∧ ∀ a, Disjoint U (g a '' T) := by
  classical
  obtain ⟨g, c, e⟩ := exists_copies α cS cT (cT.union cU) d
  simp only [Set.disjoint_union_left] at e
  let f a s := if s ∈ T then g a s else if (g a).symm s ∈ T then (g a).symm s else s
  have i a : (f a).Involutive := fun s => by
    have (m : s ∈ T) : g a s ∉ T := (e a).1.notMem_of_mem_right ⟨s, m, rfl⟩
    by_cases m : s ∈ T <;> by_cases n : (g a).symm s ∈ T <;> simp [f, m, n, this]
  have im a : (i a).toPerm '' T = g a '' T := Set.image_congr fun s m => by simp [f, m]
  refine ⟨fun a => (i a).toPerm, .of_disjoint (S := ∅) ⟨⟨by simp, by simp, ?_⟩, ?_, ?_⟩ d ?_, ?_⟩ <;> simp only [im]
  exacts [c.pairwise, fun a => (e a).1, by simp +contextual [f, -Set.mem_image, Set.mem_image_equiv], c.shared, fun a => (e a).2]

open Moves
variable [Moves L] [Moves L'] {J J' Y Y' X : L.Sub ι}

def cut (g : α → Perm Site) (J : L.Sub ι) (s : Finset α) (Y : L.Sub ι) : L.Sub ι := Y ⊓ s.inf fun a => act (g a) J

theorem cut_eq {L : Lin} [Sited L] (g : α → Perm Site) (J : L.Sub ι) (s Y) : cut g J s Y = Y ⊓ s.inf fun a => perm (g a) J := rfl

theorem le_cut_iff : X ≤ cut g J s Y ↔ X ≤ Y ∧ ∀ a ∈ s, X ≤ act (g a) J := by simp [cut]

@[simp] theorem mem_cut {x} : x ∈ cut g J s Y ↔ x ∈ Y ∧ ∀ a ∈ s, x ∈ act (g a) J := by simp [cut]

@[simp] theorem cut_le : cut g J s Y ≤ Y := inf_le_left

theorem cut_le_act (m : a ∈ s) : cut g J s Y ≤ act (g a) J := (le_cut_iff.1 le_rfl).2 a m

@[gcongr] theorem cut_mono (j : J ≤ J') (i : u ⊆ s) (y : Y ≤ Y') : cut g J s Y ≤ cut g J' u Y' :=
  le_cut_iff.2 ⟨cut_le.trans y, fun _ m => (cut_le_act (i m)).trans ((act _).mono j)⟩

@[simp] theorem cut_empty : cut g J ∅ Y = Y := by simp [cut]

@[simp] theorem cut_top : cut g ⊤ s Y = Y := by simp [cut, Lax.map_top]

theorem cut_insert [DecidableEq α] : cut g J (insert a s) Y = cut g J s Y ⊓ act (g a) J := by simp only [cut, inf_insert]; ac_rfl

theorem cut_succ {g : ℕ → Perm Site} {n} : cut g J (range (n + 1)) Y = cut g J (range n) Y ⊓ act (g n) J := by rw [range_add_one, cut_insert]

theorem cut_union [DecidableEq α] : cut g J (s ∪ u) Y = cut g J s (cut g J u Y) := by simp only [cut, inf_union]; ac_rfl

theorem cut_comm {g' : β → Perm Site} {u} : cut g J s (cut g' J' u Y) = cut g' J' u (cut g J s Y) := inf_right_comm ..

theorem cut_inf : cut g J s (Y ⊓ X) = cut g J s Y ⊓ X := inf_right_comm ..

theorem cut_map (e : β ↪ α) (u) : cut g J (u.map e) Y = cut (fun b => g (e b)) J u Y := by simp [cut, Function.comp_def]

theorem cut_inf_cut_le [DecidableEq α] {J₁ J₂ : L.Sub ι} (h₁ : J₁ ≤ J) (h₂ : J₂ ≤ J) : cut g J₁ s Y ⊓ cut g J₂ u Y' ≤ cut g J (s ∪ u) (Y ⊓ Y') := by
  grw [h₁, h₂]; simp only [cut, inf_union]; exact (inf_inf_inf_comm ..).le

theorem _root_.GaussianFoundations.Class.cut (C : Class L) (y : C Y) (j : ∀ a ∈ s, C (act (g a) J)) : C (RankTwoForms.cut g J s Y) := C.inf y (C.finsetInf j)

theorem _root_.GaussianFoundations.Lax.cut_le (φ : Lax L L') (e : ∀ a, φ (act (g a) J) = act (g a) (φ J)) : φ (cut g J s Y) ≤ cut g (φ J) s (φ Y) :=
  le_cut_iff.2 ⟨φ.mono RankTwoForms.cut_le, fun a m => e a ▸ φ.mono (cut_le_act m)⟩

theorem _root_.GaussianFoundations.Hom.map_cut (φ : Hom L L') (e : ∀ a, φ (act (g a) J) = act (g a) (φ J)) : φ (cut g J s Y) = cut g (φ J) s (φ Y) := by simp [cut, e]

theorem supp_cut (h : Copies S T g) (j : Supp (S ∪ T) J) (y : Supp U Y) (i : S ⊆ U) (k : ∀ a ∈ s, g a '' T ⊆ U) : Supp U (cut g J s Y) :=
  Class.cut _ y fun a m => mono (image j (g a)) (by rw [Set.image_union, Site.image_of_fix (h.fix a)]; exact Set.union_subset i (k a m))

namespace Spare
variable (h : Spare S T g) (j : Supp (S ∪ T) J)
include h j

theorem act_cut (y : act (g a) Y = Y) (m : a ∉ s) : act (g a) (cut g J s Y) = cut g J s Y := by
  simp only [cut, Hom.map_inf, Hom.map_finsetInf, y]
  refine congrArg _ (inf_congr rfl fun b n => fixed (image j (g b)) fun x => ?_)
  rw [Set.image_union, Site.image_of_fix (h.fix b)]
  rintro (i | i)
  exacts [h.fix a x i, h.fix_rest a x (((h.apart b).union_left (h.pairwise (ne_of_mem_of_not_mem n m).symm)).notMem_of_mem_right i)]

theorem cut_insert [DecidableEq α] (y : Supp S Y) (m : a ∉ s) : cut g J (insert a s) Y = act (g a) (cut g J s Y ⊓ J) := by
  rw [Hom.map_inf, h.act_cut j (fixed y (h.fix a)) m, RankTwoForms.cut_insert]

theorem exchange (j' : Supp (S ∪ T) J') (y : Supp S Y) {φ : L.Sub ι → ℝ} {η : ℝ} (inv : ∀ a X, φ (act (g a) X) = φ X)
    (le : ∀ u v : Finset α, Disjoint u v → #u + #v + 1 = #s → φ (cut g J u (cut g J' v Y) ⊓ J) ≤ φ (cut g J u (cut g J' v Y) ⊓ J') + η) :
    φ (cut g J s Y) ≤ φ (cut g J' s Y) + #s * η := by
  classical
  suffices ∀ u v, Disjoint u v → u ∪ v = s → φ (cut g J u (cut g J' v Y)) ≤ φ (cut g J' s Y) + #u * η by simpa using this s ∅
  intro u
  induction u using Finset.induction with
  | empty => simp
  | insert a u m ih =>
    intro v d e
    obtain ⟨n, d⟩ := disjoint_insert_left.1 d
    have f := h.act_cut j (h.act_cut j' (fixed y (h.fix a)) n) m
    have p := le u v d (by rw [← e, card_union_of_disjoint ‹_›, card_insert_of_notMem m]; ring)
    have q := ih (insert a v) (by simp [m, d]) (by simpa using e)
    rw [← inv a, ← inv a (_ ⊓ J'), Hom.map_inf, Hom.map_inf, f] at p
    rw [RankTwoForms.cut_insert, cut_inf] at q
    rw [RankTwoForms.cut_insert, card_insert_of_notMem m]; push_cast; linarith

end Spare
end RankTwoForms
