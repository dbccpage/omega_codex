import Mathlib

open Real Finset

namespace FontaineMazurTheory.Traces.Growth

structure AreRanks {X : Type} (Good : ℕ → Prop) (n s : ℝ) (rank : X → ℝ → ℝ → ℝ)
    (rankMod : X → ℕ → ℝ → ℝ → ℝ) : Prop where
  nonneg : 0 ≤ s
  anti : ∀ x {i i' j j'}, 0 ≤ i → i ≤ i' → i' ≤ j → j ≤ j' → j' ≤ n → rank x i j' ≤ rank x i' j + s
  rankMod_le : ∀ x q i j, ∃ x', rankMod x q i j ≤ rank x' i j
  exchange : ∀ x q {i i' j j'}, 0 ≤ i → i ≤ i' → i' ≤ j → j ≤ j' → j' ≤ n →
    rankMod x q i j + rankMod x q i' j' ≤ rankMod x q i j' + rankMod x q i' j + s
  general : ∀ x {i j}, 0 ≤ i → i ≤ j → j ≤ n → ∃ exceptions : Finset ℕ, #exceptions ≤ exp (j - i + s) ∧
    ∀ q, Good q → q ∉ exceptions → rank x i j ≤ rankMod x q i j + s

namespace AreRanks

variable {X : Type} {Good : ℕ → Prop} {n s η u : ℝ} {rank : X → ℝ → ℝ → ℝ}
  {rankMod : X → ℕ → ℝ → ℝ → ℝ} (h : AreRanks Good n s rank rankMod)
include h

theorem persists {x : X} {i j m : ℝ} (hη : 0 ≤ η) (hm : 0 ≤ m) (hi : 0 ≤ i) (hj : j ≤ n)
    (long : u ≤ rank x i j) (cells : ∀ x i, 0 ≤ i → i + m ≤ n → rank x i (i + m) ≤ u + η) {M : ℕ}
    (one : 1 ≤ M) (le : i + M * m ≤ j) : ∃ exceptions : Finset ℕ, #exceptions ≤ M * exp (2 * m + s) ∧
      ∀ q, Good q → q ∉ exceptions → u - M * (η + 3 * s) ≤ rankMod x q i (i + M * m) := by
  induction M, one using Nat.le_induction with
  | base =>
    simp only [Nat.cast_one, one_mul] at le ⊢
    obtain ⟨e, card, he⟩ := h.general x hi (by linarith) (le.trans hj)
    refine ⟨e, card.trans (exp_le_exp.2 (by linarith)), fun q good out => ?_⟩
    linarith [he q good out, h.anti x hi le_rfl (by linarith) le hj, h.nonneg]
  | succ M one ih =>
    push_cast at le ⊢
    have ge : i ≤ i + M * m - m := by nlinarith [(Nat.one_le_cast (α := ℝ)).2 one]
    obtain ⟨e, card, he⟩ := ih (by linarith)
    obtain ⟨e', card', he'⟩ := h.general x (hi.trans ge) (by linarith) (le.trans hj)
    refine ⟨e ∪ e', ?_, fun q good out => ?_⟩
    · grw [card_union_le, Nat.cast_add, card, card']
      exact le_of_eq (by ring_nf)
    rw [notMem_union] at out
    obtain ⟨x', hx'⟩ := h.rankMod_le x q (i + M * m - m) (i + M * m)
    have cell := cells x' _ (hi.trans ge) (by linarith)
    rw [sub_add_cancel] at cell
    linarith [he q good out.1, he' q good out.2, h.anti x hi ge (by linarith) le hj,
      h.exchange x q (j := i + M * m) hi ge (by linarith) (by linarith) (le.trans hj)]

theorem exists_persists {M T : ℕ} {x₀ : X} (hn : 0 ≤ n) (hη : 0 ≤ η) (one : 1 ≤ M)
    (start : u ≤ rank x₀ 0 n) (top : ∀ x i, 0 ≤ i → i ≤ n → rank x i i + s < u + T * η) :
    ∃ (x : X) (i m : ℝ) (exceptions : Finset ℕ), n / M ^ T ≤ m ∧ 0 ≤ i ∧ i + M * m ≤ n ∧
      #exceptions ≤ M * exp (2 * m + s) ∧
      ∀ q, Good q → q ∉ exceptions → u - M * (η + 3 * s) ≤ rankMod x q i (i + M * m) := by
  let Large (t : ℕ) := ∃ x i, 0 ≤ i ∧ i + n / M ^ t ≤ n ∧ u + t * η ≤ rank x i (i + n / M ^ t)
  have last : ¬Large T := fun ⟨x, i, hi, hj, le⟩ => by
    have : i ≤ i + n / M ^ T := le_add_of_nonneg_right (by positivity)
    linarith [top x i hi (this.trans hj), h.anti x hi le_rfl le_rfl this hj]
  obtain ⟨t, lt, ⟨x, i, hi, hj, long⟩, next⟩ : ∃ t < T, Large t ∧ ¬Large (t + 1) := by
    clear top
    induction T with
    | zero => exact (last ⟨x₀, 0, by simpa⟩).elim
    | succ T ih =>
      by_cases large : Large T
      · exact ⟨T, T.lt_succ_self, large, last⟩
      · exact (ih large).imp fun t ht => ⟨by omega, ht.2⟩
  have eq : n / M ^ t = M * (n / M ^ (t + 1)) := by rw [pow_succ]; field_simp
  rw [eq] at hj long
  obtain ⟨e, card, he⟩ := h.persists (m := n / M ^ (t + 1)) hη (by positivity) hi hj long
    (fun x i hi hj => le_of_not_ge fun ge => next ⟨x, i, hi, hj, by push_cast; linarith⟩) one le_rfl
  refine ⟨x, i, _, e, ?_, hi, hj, card, fun q good out => le_trans ?_ (he q good out)⟩
  · exact div_le_div_of_nonneg_left hn (by positivity) (pow_le_pow_right₀ (mod_cast one) lt)
  · linarith [mul_nonneg t.cast_nonneg hη]

end AreRanks

end FontaineMazurTheory.Traces.Growth
