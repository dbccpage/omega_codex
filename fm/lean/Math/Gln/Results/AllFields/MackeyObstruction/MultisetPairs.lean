import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.UnionInter

set_option autoImplicit false

open Multiset
open scoped Classical

noncomputable section
namespace SectionsAndComplements.Close.Gu.Order
variable {α β γ δ : Type}

theorem countP_map_map (f : α → γ) (g : β → δ) (A : Multiset α) (B : Multiset β) {p : γ × δ → Prop} {q : α × β → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ a b, p (f a, g b) ↔ q (a, b)) : (A.map f ×ˢ B.map g).countP p = (A ×ˢ B).countP q := by
  have : A.map f ×ˢ B.map g = (A ×ˢ B).map (Prod.map f g) := by
    show Multiset.bind _ _ = (Multiset.bind _ _).map _
    simp only [bind_map, map_bind, map_map, Function.comp_def, Prod.map]
  rw [this, countP_map, countP_eq_card_filter]
  exact congrArg card (filter_congr fun x _ => h x.1 x.2)

def pairs (A B : Multiset α) : ℕ := (A ×ˢ B).countP fun p => p.1 = p.2

variable {A B X Z : Multiset α}

theorem pairs_cons (a : α) (A B : Multiset α) : pairs (a ::ₘ A) (a ::ₘ B) = 1 + A.count a + B.count a + pairs A B := by
  rw [pairs, cons_product, product_cons, countP_add, countP_add, countP_map, countP_map, ← count_eq_card_filter_eq, count_cons_self, show A.filter _ = _ from filter_eq' A a, card_replicate, ← pairs]
  omega

theorem pairs_eq_zero : pairs A B = 0 ↔ Disjoint A B := by
  simp only [pairs, countP_eq_zero, disjoint_iff_ne, Prod.forall, mem_product]
  exact ⟨fun h a x b y => h a b ⟨x, y⟩, fun h a b x => h a x.1 b x.2⟩

theorem pairs_eq_one : pairs A A = 1 ↔ A.card = 1 := by
  obtain rfl | ⟨a, m⟩ := A.empty_or_exists_mem
  · rfl
  obtain ⟨A, rfl⟩ := exists_cons_of_mem m
  rw [pairs_cons, card_cons, Nat.add_eq_right, card_eq_zero]
  exact ⟨fun h => disjoint_self.1 (pairs_eq_zero.1 (by omega)), by rintro rfl; rfl⟩

variable [CommSemigroup (Multiset α)]

structure Duality (d : α → α) (o : α) : Prop where
  invol (a) : d (d a) = a
  one : d o = o
  dual (A B : Multiset α) : (A * B).map d = A.map d * B.map d
  count (A B : Multiset α) : (A * B).count o = pairs A (B.map d)

namespace Duality
variable {d : α → α} {o : α} (D : Duality d o)
include D

theorem twice (A : Multiset α) : (A.map d).map d = A := by simp only [map_map, Function.comp_def, D.invol, map_id']

theorem pairs_eq (A B : Multiset α) : pairs A B = (A * B.map d).count o := by rw [D.count, D.twice]

theorem adjunction (A B C : Multiset α) : pairs (A * B) C = pairs A (C * B.map d) := by
  rw [D.pairs_eq, D.pairs_eq, D.dual, D.twice, mul_assoc, mul_comm B]

theorem adjoint (h : A ≠ 0) : ∃! X, o ::ₘ X = A * A.map d := by
  obtain ⟨X, e⟩ := exists_cons_of_mem (count_ne_zero.1 (D.pairs_eq A A ▸ mt (disjoint_self.1 ∘ pairs_eq_zero.1) h))
  exact ⟨X, e.symm, fun _ y => (cons_inj_right o).1 (y.trans e)⟩

variable (x : o ::ₘ X = A * A.map d) (z : o ::ₘ Z = B * B.map d)

include z in
theorem count_adjoint : (X * Z).count o = pairs X Z := by
  have := congrArg (map d) z
  rw [map_cons, D.one, D.dual, D.twice, mul_comm, ← z, cons_inj_right] at this
  rw [D.count, this]

include x z
theorem square : pairs (A * B) (A * B) + 1 = pairs A A + pairs B B + pairs X Z ∧ 0 < pairs A A ∧ 0 < pairs B B := by
  have : pairs (A * B) (A * B) = pairs (o ::ₘ X) (o ::ₘ Z) := by
    rw [x, z, D.pairs_eq, D.pairs_eq, D.dual, D.dual, D.twice, mul_mul_mul_comm, mul_comm B]
  rw [this, pairs_cons, D.pairs_eq A, D.pairs_eq B, ← x, ← z, count_cons_self, count_cons_self]
  omega

end Duality
end SectionsAndComplements.Close.Gu.Order
