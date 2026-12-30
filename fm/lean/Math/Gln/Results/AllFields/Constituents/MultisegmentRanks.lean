import Mathlib

set_option autoImplicit false

open Multiset
open scoped Classical

namespace SectionsAndComplements.Close.Gs.Ranks
variable {α : Type} (On : α → Prop) (lo hi : α → ℤ) {M M' : Multiset α}

noncomputable def rk (M : Multiset α) (p q : ℤ) : ℕ := M.countP fun c => On c ∧ lo c ≤ p ∧ q ≤ hi c
noncomputable def box (M : Multiset α) (a i j k : ℤ) : ℕ := M.countP fun c => On c ∧ a < lo c ∧ lo c ≤ i ∧ j ≤ hi c ∧ hi c < k

theorem rk_box (M : Multiset α) {a i j k : ℤ} (h : a ≤ i) (h' : j ≤ k) :
    rk On lo hi M i j + rk On lo hi M a k = rk On lo hi M a j + rk On lo hi M i k + box On lo hi M a i j k := by
  induction M using Multiset.induction_on with
  | empty => simp [rk, box]
  | cons c M ih =>
    simp only [rk, box, countP_cons] at ih ⊢
    by_cases o : On c
    · simp only [o, true_and]; split_ifs <;> omega
    · simp only [o, false_and, ite_false]; omega

theorem pair (le : ∀ p q, p ≤ q → rk On lo hi M p q ≤ rk On lo hi M' p q) (eq : ∀ p, rk On lo hi M p p = rk On lo hi M' p p)
    (ne : ∃ p q, p ≤ q ∧ rk On lo hi M p q < rk On lo hi M' p q) :
    ∃ s ∈ M, ∃ t ∈ M, On s ∧ On t ∧ lo s < lo t ∧ lo t ≤ hi s + 1 ∧ hi s < hi t ∧
      ∀ i j, lo s ≤ i → i < lo t → hi s < j → j ≤ hi t → rk On lo hi M i j < rk On lo hi M' i j := by
  have pos {p q} (h : rk On lo hi M p q < rk On lo hi M' p q) := countP_pos.1 (Nat.zero_lt_of_lt h)
  obtain ⟨B, hB⟩ := (M'.finite_toSet.image lo).bddBelow
  obtain ⟨C, hC⟩ := (M'.finite_toSet.image hi).bddAbove
  obtain ⟨a, ha, amin⟩ := Int.exists_least_of_bdd ⟨B, fun p ⟨q, _, h⟩ => let ⟨c, m, _, l, _⟩ := pos h; (hB ⟨c, m, rfl⟩).trans l⟩ ne
  obtain ⟨k, ⟨ak, hk⟩, kmax⟩ := Int.exists_greatest_of_bdd ⟨C, fun q ⟨_, h⟩ => let ⟨c, m, _, _, l⟩ := pos h; l.trans (hC ⟨c, m, rfl⟩)⟩ ha
  have z (q) (h : a ≤ q) : rk On lo hi M (a - 1) q = rk On lo hi M' (a - 1) q :=
    (le _ _ (by omega)).antisymm (not_lt.1 fun l => by have := amin _ ⟨q, by omega, l⟩; omega)
  have zk : rk On lo hi M a (k + 1) = rk On lo hi M' a (k + 1) :=
    (le _ _ (by omega)).antisymm (not_lt.1 fun l => by have := kmax _ ⟨by omega, l⟩; omega)
  have row (j) (h : a ≤ j) (h' : j ≤ k) (e : box On lo hi M (a - 1) a j k = 0) : rk On lo hi M a j < rk On lo hi M' a j := by
    have := rk_box On lo hi M (by omega : a - 1 ≤ a) h'
    have := rk_box On lo hi M' (by omega : a - 1 ≤ a) h'
    have := z j h
    have := z k ak
    omega
  obtain ⟨b, ⟨s, ms, os, ls, rfl, ab, bk⟩, bmax⟩ := Int.exists_greatest_of_bdd (P := fun b => ∃ s ∈ M, On s ∧ lo s = a ∧ hi s = b ∧ a ≤ b ∧ b < k)
    ⟨k, fun b ⟨_, _, _, _, _, _, h⟩ => h.le⟩ (by
      obtain ⟨s, m, o, h⟩ := countP_pos.1 (Nat.pos_of_ne_zero fun e => (row a le_rfl ak e).ne (eq a))
      exact ⟨_, s, m, o, by omega, rfl, by omega⟩)
  have key (i j) (h1 : a ≤ i) (h2 : hi s < j) (h3 : j ≤ k) (h4 : i ≤ j) (n : ∀ t ∈ M, On t → a < lo t → hi s < hi t → hi t ≤ k → i < lo t) :
      rk On lo hi M i j < rk On lo hi M' i j := by
    have := row j (by omega) h3 (countP_eq_zero.2 fun t m ⟨o, h⟩ => by have := bmax _ ⟨t, m, o, by omega, rfl, by omega⟩; omega)
    have := rk_box On lo hi M h1 (by omega : j ≤ k + 1)
    have := rk_box On lo hi M' h1 (by omega : j ≤ k + 1)
    have : box On lo hi M a i j (k + 1) = 0 := countP_eq_zero.2 fun t m ⟨o, h⟩ => by have := n t m o; omega
    have := le i (k + 1) (by omega)
    omega
  obtain ⟨c, ⟨t, mt, ot, rfl, ac, cb, be, ek⟩, cmin⟩ := Int.exists_least_of_bdd
    (P := fun c => ∃ t ∈ M, On t ∧ lo t = c ∧ a < c ∧ c ≤ hi s + 1 ∧ hi s < hi t ∧ hi t ≤ k) ⟨a, fun b ⟨_, _, _, _, h, _⟩ => h.le⟩
    (by_contra fun n => (key (hi s + 1) _ (by omega) (by omega) (by omega) le_rfl fun t m o h1 h2 h3 =>
      not_le.1 fun h => n ⟨_, t, m, o, rfl, h1, h, h2, h3⟩).ne (eq _))
  refine ⟨s, ms, t, mt, os, ot, by omega, cb, be, fun i j h1 h2 h3 h4 => key i j (by omega) h3 (by omega) (by omega) fun u m o k1 k2 k3 => not_le.1 fun h => ?_⟩
  have := cmin _ ⟨u, m, o, rfl, k1, by omega, k2, k3⟩
  omega

end SectionsAndComplements.Close.Gs.Ranks
