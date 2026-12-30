import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Polytope.Statement
section

open scoped Classical
open Finset
open PadicHodge.TriangularMinors

namespace PhiModuleTheory.P
namespace PolytopeVertices
variable {n N : ℕ}

noncomputable def cardBelowAmongLast (n a k : ℕ) : ℕ := (univ.filter fun l : Fin n => l.val < a ∧ n ≤ l.val + k).card

theorem hcnt_eq_min_add_sub (a k : ℕ) (hk : k ≤ n) : cardBelowAmongLast n a k = min a n + k - n := by
  have h : (univ.filter fun l : Fin n => l.val < a ∧ n ≤ l.val + k).map Fin.valEmbedding =
      Ico (n - k) (min a n) := by
    ext m
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico, lt_min_iff]
    constructor
    · rintro ⟨l, ⟨h1, h2⟩, rfl⟩
      exact ⟨by omega, h1, l.2⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨m, h3⟩, ⟨h2, by simp only; omega⟩, rfl⟩
  rw [cardBelowAmongLast, ← card_map Fin.valEmbedding, h, Nat.card_Ico]
  omega

theorem row_card (a : ℕ) (u : Equiv.Perm (Fin n)) :
    (univ.filter fun l => (u⁻¹ l).val < a).card = min a n := by
  have h3 : cardBelowAmongLast n a n = cn fun l : Fin n => l.val < a := by
    unfold cardBelowAmongLast cn
    congr 1
    ext l
    simp
  rw [card_filter_eq_predCard (fun l => (u⁻¹ l).val < a), predCard_comp_perm u⁻¹ (fun l : Fin n => l.val < a), ← h3,
    hcnt_eq_min_add_sub a n le_rfl]
  omega

theorem low_bound (a : ℕ) (u : Equiv.Perm (Fin n)) (I : Finset (Fin n)) :
    cardBelowAmongLast n a I.card ≤ (I.filter fun l => (u⁻¹ l).val < a).card := by
  have hI : I.card ≤ n := by simpa using card_le_univ I
  rw [hcnt_eq_min_add_sub a _ hI]
  have h1 := card_union_add_card_inter (univ.filter fun l => (u⁻¹ l).val < a) I
  have h2 : ((univ.filter fun l => (u⁻¹ l).val < a) ∪ I).card ≤ n :=
    (card_le_univ _).trans_eq (Fintype.card_fin n)
  have h3 : (univ.filter fun l => (u⁻¹ l).val < a) ∩ I = I.filter fun l => (u⁻¹ l).val < a := by
    ext l; simp [and_comm]
  rw [h3, row_card] at h1
  omega

theorem up_bound (a : ℕ) (u : Equiv.Perm (Fin n)) (R : Finset (Fin n))
    (h : (∃ i ∈ R, (u⁻¹ i).val < a) → ∀ k, k ∉ R → (u⁻¹ k).val < a) :
    (R.filter fun l => (u⁻¹ l).val < a).card ≤ cardBelowAmongLast n a R.card := by
  have hI : R.card ≤ n := by simpa using card_le_univ R
  by_cases c : ∃ i ∈ R, (u⁻¹ i).val < a
  · rw [hcnt_eq_min_add_sub a _ hI]
    have h1 := card_union_add_card_inter (univ.filter fun l => (u⁻¹ l).val < a) R
    have h2 : (univ.filter fun l => (u⁻¹ l).val < a) ∪ R = univ := by
      ext l
      simp only [mem_univ, iff_true]
      by_cases d : l ∈ R
      · exact mem_union_right _ d
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h c l d⟩)
    have h3 : (univ.filter fun l => (u⁻¹ l).val < a) ∩ R = R.filter fun l => (u⁻¹ l).val < a := by
      ext l; simp [and_comm]
    rw [h2, h3, row_card] at h1
    simp only [card_univ, Fintype.card_fin] at h1
    omega
  · have : (R.filter fun l => (u⁻¹ l).val < a) = ∅ := by
      ext l
      simp only [mem_filter, notMem_empty, iff_false]
      exact fun d => c ⟨l, d.1, d.2⟩
    rw [this]
    simp

variable (act : Fin N → Prop) (a : Fin N → ℕ)

theorem sum_columnCount_eq (w : Fin N → Equiv.Perm (Fin n)) (I : Finset (Fin n)) :
    ∑ l ∈ I, cT act a w l =
      ∑ t, if act t then (I.filter fun l => ((w t)⁻¹ l).val < a t).card else 0 := by
  have : ∀ l, cT act a w l = ∑ t, if act t ∧ ((w t)⁻¹ l).val < a t then 1 else 0 := fun l => by
    rw [cT, cn, card_filter]
    exact sum_congr rfl fun t _ => by split_ifs <;> rfl
  simp only [this]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  by_cases c : act t
  · rw [if_pos c, card_filter]
    exact sum_congr rfl fun l _ => by simp [c]
  · rw [if_neg c]
    exact sum_eq_zero fun l _ => by simp [c]

noncomputable def gNum (k : ℕ) : ℕ := ∑ t, if act t then cardBelowAmongLast n (a t) k else 0

theorem gSum_eq (k : ℕ) :
    gSum (fun l : Fin n => (cT act a (fun _ => 1) l : ℤ)) k = (gNum (n := n) act a k : ℤ) := by
  have h := sum_columnCount_eq act a (fun _ => (1 : Equiv.Perm (Fin n))) (univ.filter fun l : Fin n => n ≤ l.val + k)
  unfold gSum gNum
  rw [← Nat.cast_sum]
  congr 1
  have h2 : ∀ t, (filter (fun l => (((1 : Equiv.Perm (Fin n)))⁻¹ l).val < a t)
      (univ.filter fun l : Fin n => n ≤ l.val + k)).card = cardBelowAmongLast n (a t) k := fun t => by
    unfold cardBelowAmongLast
    rw [filter_filter]
    congr 1
    ext l
    simp [and_comm]
  simp only [h2] at h
  rw [← h]

theorem total (w : Fin N → Equiv.Perm (Fin n)) :
    ∑ l, cT act a w l = ∑ l : Fin n, cT act a (fun _ => 1) l := by
  rw [sum_columnCount_eq, sum_columnCount_eq]
  refine sum_congr rfl fun t _ => ?_
  split_ifs
  · exact (row_card _ (w t)).trans (row_card _ 1).symm
  · rfl

noncomputable def intColumnSums (w : Fin N → Equiv.Perm (Fin n)) : Fin n → ℤ := fun l => (cT act a w l : ℤ)

theorem sum_col (w : Fin N → Equiv.Perm (Fin n)) (I : Finset (Fin n)) :
    ∑ l ∈ I, intColumnSums act a w l = ((∑ l ∈ I, cT act a w l : ℕ) : ℤ) := by
  simp [intColumnSums]

theorem inPolytope_intColumnSums (w : Fin N → Equiv.Perm (Fin n)) :
    InP (intColumnSums act a (fun _ => 1)) (intColumnSums act a w) := by
  refine ⟨?_, fun I => ?_⟩
  · rw [sum_col, sum_col, total]
  · have : gSum (intColumnSums act a (fun _ => (1 : Equiv.Perm (Fin n)))) I.card = (gNum (n := n) act a I.card : ℤ) :=
      gSum_eq act a I.card
    rw [this, sum_col, sum_columnCount_eq]
    refine Int.ofNat_le.2 (sum_le_sum fun t _ => ?_)
    split_ifs
    · exact low_bound _ _ _
    · exact le_rfl

def swapColumnsInRow (w : Fin N → Equiv.Perm (Fin n)) (t : Fin N) (x y : Fin n) : Fin N → Equiv.Perm (Fin n) :=
  Function.update w t (Equiv.swap x y * w t)

def inRow (w : Fin N → Equiv.Perm (Fin n)) (t : Fin N) (l : Fin n) : Prop :=
  act t ∧ ((w t)⁻¹ l).val < a t

theorem inRow_same (w : Fin N → Equiv.Perm (Fin n)) (t x y l) :
    inRow act a (swapColumnsInRow w t x y) t l ↔ inRow act a w t (Equiv.swap x y l) := by
  simp [inRow, swapColumnsInRow]

theorem inRow_ne (w : Fin N → Equiv.Perm (Fin n)) {t s : Fin N} (h : s ≠ t) (x y l) :
    inRow act a (swapColumnsInRow w t x y) s l ↔ inRow act a w s l := by
  simp [inRow, swapColumnsInRow, Function.update_of_ne h]

theorem cn_eq_add_one_of_remove {α : Type} [Fintype α] {B B' : α → Prop} (t : α) (h1 : B t) (h2 : ¬ B' t)
    (h : ∀ s, s ≠ t → (B s ↔ B' s)) : cn B = cn B' + 1 := by
  have e : univ.filter B = insert t (univ.filter B') := by
    ext s
    by_cases c : s = t
    · subst c; simp [h1]
    · simp [c, h s c]
  unfold cn
  rw [e, card_insert_of_notMem (by simp [h2])]

theorem intColumnSums_swapColumnsInRow (w : Fin N → Equiv.Perm (Fin n)) (t : Fin N) (x y : Fin n) (hxy : x ≠ y)
    (h1 : inRow act a w t x) (h2 : ¬ inRow act a w t y) :
    intColumnSums act a (swapColumnsInRow w t x y) = intColumnSums act a w + root y x := by
  funext l
  simp only [intColumnSums, Pi.add_apply, root, Pi.sub_apply, Pi.single_apply]
  rcases eq_or_ne l x with rfl | cx
  · have e : cT act a w l = cT act a (swapColumnsInRow w t l y) l + 1 :=
      cn_eq_add_one_of_remove (B := fun s => inRow act a w s l) (B' := fun s => inRow act a (swapColumnsInRow w t l y) s l) t h1
        (fun c => h2 (by simpa using (inRow_same act a w t l y l).1 c))
        fun s hs => (inRow_ne act a w hs l y l).symm
    rw [if_neg hxy, if_pos rfl]
    omega
  rcases eq_or_ne l y with rfl | cy
  · have e : cT act a (swapColumnsInRow w t x l) l = cT act a w l + 1 :=
      cn_eq_add_one_of_remove (B := fun s => inRow act a (swapColumnsInRow w t x l) s l) (B' := fun s => inRow act a w s l) t
        ((inRow_same act a w t x l l).2 (by simpa using h1)) h2
        fun s hs => inRow_ne act a w hs x l l
    rw [if_pos rfl, if_neg cx]
    omega
  · have e : cT act a (swapColumnsInRow w t x y) l = cT act a w l :=
      cn_congr_of_iff (B := fun s => inRow act a (swapColumnsInRow w t x y) s l) (B' := fun s => inRow act a w s l) fun s => by
        by_cases c : s = t
        · subst c
          rw [inRow_same, Equiv.swap_apply_of_ne_of_ne cx cy]
        · exact inRow_ne act a w c x y l
    rw [if_neg cy, if_neg cx, e]
    simp

def reach (w : Fin N → Equiv.Perm (Fin n)) (y : Fin n) : ℕ → Fin n → Prop
  | 0, i => i = y
  | d + 1, i => ∃ t j, inRow act a w t i ∧ ¬ inRow act a w t j ∧ reach w y d j

theorem keep (w : Fin N → Equiv.Perm (Fin n)) (t : Fin N) (x j y : Fin n) (d : ℕ) :
    ∀ i, (∀ e ≤ d, ¬ reach act a w y e x) → inRow act a w t x → reach act a w y d i →
      reach act a (swapColumnsInRow w t x j) y d i := by
  induction d with
  | zero => intro i _ _ h; exact h
  | succ d ih =>
    rintro i hx hr ⟨s, k, h1, h2, h3⟩
    have hs : s ≠ t := by
      rintro rfl
      exact hx (d + 1) le_rfl ⟨s, k, hr, h2, h3⟩
    exact ⟨s, k, (inRow_ne act a w hs _ _ _).2 h1, fun c => h2 ((inRow_ne act a w hs _ _ _).1 c),
      ih k (fun e he => hx e (by omega)) hr h3⟩

theorem reach_tr (y : Fin n) (d : ℕ) : ∀ (w : Fin N → Equiv.Perm (Fin n)) x, reach act a w y d x →
    ∃ w', intColumnSums act a w' = intColumnSums act a w + root y x := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro w x h
  have ex : ∃ e, reach act a w y e x := ⟨d, h⟩
  obtain ⟨e, he, hm, hle⟩ : ∃ e, reach act a w y e x ∧ (∀ e' < e, ¬ reach act a w y e' x) ∧ e ≤ d :=
    ⟨Nat.find ex, Nat.find_spec ex, fun _ c => Nat.find_min ex c, Nat.find_min' ex h⟩
  cases e with
  | zero =>
    have : x = y := he
    subst this
    exact ⟨w, by simp [root]⟩
  | succ e =>
    obtain ⟨t, j, h1, h2, h3⟩ := he
    have ne : x ≠ j := fun c => h2 (c ▸ h1)
    have r1 := keep act a w t x j y e j (fun e' he' => hm e' (by omega)) h1 h3
    obtain ⟨w', hw⟩ := ih e (by omega) _ j r1
    refine ⟨w', ?_⟩
    rw [hw, intColumnSums_swapColumnsInRow act a w t x j ne h1 h2]
    funext l
    simp only [root, Pi.add_apply, Pi.sub_apply]
    ring

theorem transfer (w : Fin N → Equiv.Perm (Fin n)) (x y : Fin n)
    (h : InP (intColumnSums act a (fun _ => 1)) (intColumnSums act a w + root y x)) :
    ∃ w', intColumnSums act a w' = intColumnSums act a w + root y x := by
  by_cases c : ∃ d, reach act a w y d x
  · obtain ⟨d, hd⟩ := c
    exact reach_tr act a y d w x hd
  exfalso
  obtain ⟨R, hR⟩ : ∃ R : Finset (Fin n), R = univ.filter fun i => ¬ ∃ d, reach act a w y d i := ⟨_, rfl⟩
  have hx : x ∈ R := by rw [hR]; simpa using c
  have hy : y ∉ R := by
    rw [hR, mem_filter]
    exact fun c' => c'.2 ⟨0, rfl⟩
  have key : ∀ t, act t → (∃ i ∈ R, ((w t)⁻¹ i).val < a t) → ∀ k, k ∉ R → ((w t)⁻¹ k).val < a t := by
    rintro t ht ⟨i, hi, hr⟩ k hk
    by_contra c'
    rw [hR, mem_filter] at hk
    have hk' : ∃ d, reach act a w y d k := by
      by_contra c2
      exact hk ⟨mem_univ _, c2⟩
    obtain ⟨d, hd⟩ := hk'
    rw [hR, mem_filter] at hi
    exact hi.2 ⟨d + 1, t, k, ⟨ht, hr⟩, fun c2 => c' c2.2, hd⟩
  have h1 := h.2 R
  have h2 : ∑ l ∈ R, cT act a w l ≤ gNum (n := n) act a R.card := by
    rw [sum_columnCount_eq]
    refine sum_le_sum fun t _ => ?_
    split_ifs with ht
    · exact up_bound _ _ _ (key t ht)
    · exact le_rfl
  have h3 : gSum (intColumnSums act a (fun _ => (1 : Equiv.Perm (Fin n)))) R.card = (gNum (n := n) act a R.card : ℤ) :=
    gSum_eq act a R.card
  have h4 : ∑ l ∈ R, (intColumnSums act a w + root y x) l = ∑ l ∈ R, intColumnSums act a w l - 1 := by
    simp [root, sum_add_distrib, sum_sub_distrib, Pi.single_apply, hx, hy]
    ring
  rw [h3, h4, sum_col] at h1
  omega

theorem inPolytope_add_of_add_nsmul {Λ r d : Fin n → ℤ} (k : ℕ) (hk : 1 ≤ k) (h0 : InP Λ r)
    (h1 : InP Λ (r + (k : ℤ) • d)) (hd : ∑ l, d l = 0) : InP Λ (r + d) := by
  refine ⟨?_, fun I => ?_⟩
  · simp [sum_add_distrib, hd, h0.1]
  · have a1 := h0.2 I
    have a2 := h1.2 I
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum] at a2 ⊢
    by_cases hB : 0 ≤ ∑ l ∈ I, d l
    · linarith
    · have : (k : ℤ) ≥ 1 := by exact_mod_cast hk
      nlinarith

theorem multi (x y : Fin n) (k : ℕ) : ∀ w : Fin N → Equiv.Perm (Fin n),
    InP (intColumnSums act a (fun _ => 1)) (intColumnSums act a w + (k : ℤ) • root y x) →
    ∃ w', intColumnSums act a w' = intColumnSums act a w + (k : ℤ) • root y x := by
  induction k with
  | zero => intro w _; exact ⟨w, by simp⟩
  | succ k ih =>
    intro w h
    have hd : ∑ l, root y x l = 0 := by simp [root, sum_sub_distrib]
    obtain ⟨w1, h1⟩ := transfer act a w x y (inPolytope_add_of_add_nsmul (k + 1) (by omega) (inPolytope_intColumnSums act a w) h hd)
    have e : intColumnSums act a w + root y x + (k : ℤ) • root y x = intColumnSums act a w + ((k + 1 : ℕ) : ℤ) • root y x := by
      funext l
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    obtain ⟨w2, h2⟩ := ih w1 (by rw [h1, e]; exact h)
    exact ⟨w2, by rw [h2, h1, e]⟩

end PolytopeVertices
end PhiModuleTheory.P
end
section

open scoped Classical
open Finset
open PadicHodge.TriangularMinors

namespace PhiModuleTheory.P
namespace RowFlipRearrangement
open PolytopeVertices
variable {n N : ℕ}

def swapColumnsOnRows (T : Finset (Fin N)) (x y : Fin n) (v : Fin N → Equiv.Perm (Fin n)) (t : Fin N) :
    Equiv.Perm (Fin n) := if t ∈ T then Equiv.swap x y * v t else v t

variable (act : Fin N → Prop) (a : Fin N → ℕ)

theorem inRow_swapColumnsOnRows_of_mem {T : Finset (Fin N)} {t : Fin N} (ht : t ∈ T) (x y l)
    (v : Fin N → Equiv.Perm (Fin n)) :
    inRow act a (swapColumnsOnRows T x y v) t l ↔ inRow act a v t (Equiv.swap x y l) := by
  simp [inRow, swapColumnsOnRows, ht]

theorem inRow_swapColumnsOnRows_of_notMem {T : Finset (Fin N)} {t : Fin N} (ht : t ∉ T) (x y l)
    (v : Fin N → Equiv.Perm (Fin n)) :
    inRow act a (swapColumnsOnRows T x y v) t l ↔ inRow act a v t l := by
  simp [inRow, swapColumnsOnRows, ht]

noncomputable def rowsSeparating (v : Fin N → Equiv.Perm (Fin n)) (x y : Fin n) : Finset (Fin N) :=
  univ.filter fun t => ¬ (inRow act a v t x ↔ inRow act a v t y)

theorem mem_lr (v : Fin N → Equiv.Perm (Fin n)) (x y : Fin n) (t : Fin N) :
    t ∈ rowsSeparating act a v x y ↔ ¬ (inRow act a v t x ↔ inRow act a v t y) := by
  simp [rowsSeparating]

noncomputable def swapColumnsToMatch (v : Fin N → Equiv.Perm (Fin n)) (x y : Fin n) (M : Finset (Fin N)) :
    Fin N → Equiv.Perm (Fin n) :=
  swapColumnsOnRows ((rowsSeparating act a v x y).filter fun t => ¬ (inRow act a v t y ↔ t ∈ M)) x y v

theorem inRow_swapColumnsToMatch_of_ne (v : Fin N → Equiv.Perm (Fin n)) (x y : Fin n) (M : Finset (Fin N)) (t l)
    (h1 : l ≠ x) (h2 : l ≠ y) : inRow act a (swapColumnsToMatch act a v x y M) t l ↔ inRow act a v t l := by
  unfold swapColumnsToMatch
  by_cases c : t ∈ (rowsSeparating act a v x y).filter fun t => ¬ (inRow act a v t y ↔ t ∈ M)
  · rw [inRow_swapColumnsOnRows_of_mem act a c, Equiv.swap_apply_of_ne_of_ne h1 h2]
  · rw [inRow_swapColumnsOnRows_of_notMem act a c]

theorem inRow_swapColumnsToMatch_of_notMem (v : Fin N → Equiv.Perm (Fin n)) (x y : Fin n) (M : Finset (Fin N)) {t : Fin N}
    (ht : t ∉ rowsSeparating act a v x y) (l) : inRow act a (swapColumnsToMatch act a v x y M) t l ↔ inRow act a v t l := by
  unfold swapColumnsToMatch
  rw [inRow_swapColumnsOnRows_of_notMem act a (fun c => ht (mem_filter.1 c).1)]

theorem inRow_swapColumnsToMatch_of_mem (v : Fin N → Equiv.Perm (Fin n)) (x y : Fin n) (M : Finset (Fin N)) {t : Fin N}
    (ht : t ∈ rowsSeparating act a v x y) :
    (inRow act a (swapColumnsToMatch act a v x y M) t y ↔ t ∈ M) ∧ (inRow act a (swapColumnsToMatch act a v x y M) t x ↔ t ∉ M) := by
  have h0 := (mem_lr act a v x y t).1 ht
  unfold swapColumnsToMatch
  by_cases c : inRow act a v t y ↔ t ∈ M
  · have c' : t ∉ (rowsSeparating act a v x y).filter fun t => ¬ (inRow act a v t y ↔ t ∈ M) :=
      fun d => (mem_filter.1 d).2 c
    rw [inRow_swapColumnsOnRows_of_notMem act a c', inRow_swapColumnsOnRows_of_notMem act a c']
    tauto
  · have c' : t ∈ (rowsSeparating act a v x y).filter fun t => ¬ (inRow act a v t y ↔ t ∈ M) :=
      mem_filter.2 ⟨ht, c⟩
    rw [inRow_swapColumnsOnRows_of_mem act a c', inRow_swapColumnsOnRows_of_mem act a c', Equiv.swap_apply_left, Equiv.swap_apply_right]
    tauto

theorem cnt_y (v : Fin N → Equiv.Perm (Fin n)) (x y : Fin n) (M : Finset (Fin N))
    (hM : M ⊆ rowsSeparating act a v x y) (W : Fin N → Prop) :
    cn (fun t => W t ∧ inRow act a (swapColumnsToMatch act a v x y M) t y) =
      cn (fun t => W t ∧ inRow act a v t x ∧ inRow act a v t y) + cn fun t => W t ∧ t ∈ M := by
  rw [spl (fun t => t ∈ rowsSeparating act a v x y) (fun t => W t ∧ inRow act a (swapColumnsToMatch act a v x y M) t y), add_comm]
  congr 1
  · refine cn_congr_of_iff fun t => ?_
    by_cases ht : t ∈ rowsSeparating act a v x y
    · have := (mem_lr act a v x y t).1 ht
      tauto
    · have h1 := inRow_swapColumnsToMatch_of_notMem act a v x y M ht y
      have := (mem_lr act a v x y t).not.1 ht
      tauto
  · refine cn_congr_of_iff fun t => ?_
    by_cases ht : t ∈ rowsSeparating act a v x y
    · have := (inRow_swapColumnsToMatch_of_mem act a v x y M ht).1
      tauto
    · have : t ∉ M := fun c => ht (hM c)
      tauto

theorem cnt_x (v : Fin N → Equiv.Perm (Fin n)) (x y : Fin n) (M : Finset (Fin N))
    (W : Fin N → Prop) :
    cn (fun t => W t ∧ inRow act a (swapColumnsToMatch act a v x y M) t x) =
      cn (fun t => W t ∧ inRow act a v t x ∧ inRow act a v t y) +
        cn fun t => W t ∧ t ∈ rowsSeparating act a v x y \ M := by
  rw [spl (fun t => t ∈ rowsSeparating act a v x y) (fun t => W t ∧ inRow act a (swapColumnsToMatch act a v x y M) t x), add_comm]
  congr 1
  · refine cn_congr_of_iff fun t => ?_
    by_cases ht : t ∈ rowsSeparating act a v x y
    · have := (mem_lr act a v x y t).1 ht
      tauto
    · have h1 := inRow_swapColumnsToMatch_of_notMem act a v x y M ht x
      have := (mem_lr act a v x y t).not.1 ht
      tauto
  · refine cn_congr_of_iff fun t => ?_
    rw [mem_sdiff]
    by_cases ht : t ∈ rowsSeparating act a v x y
    · have := (inRow_swapColumnsToMatch_of_mem act a v x y M ht).2
      tauto
    · tauto

theorem tr_and {P : Prop} : True ∧ P ↔ P := ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

theorem countTrue_mem_eq_card {α : Type} [Fintype α] (M : Finset α) : cn (fun t => t ∈ M) = M.card := by
  unfold cn
  congr 1
  ext t
  simp

noncomputable def both (v : Fin N → Equiv.Perm (Fin n)) (x y : Fin n) : ℕ :=
  cn fun t => inRow act a v t x ∧ inRow act a v t y

theorem exists_rearrangement_count (v : Fin N → Equiv.Perm (Fin n)) (x y : Fin n) (W : Fin N → Prop) [DecidablePred W] (m k : ℕ)
    (hW : ((rowsSeparating act a v x y).filter W).card = k) (h1 : k ≤ m) (h2 : m ≤ (rowsSeparating act a v x y).card) :
    ∃ w', (∀ l, l ≠ x → l ≠ y → cT act a w' l = cT act a v l) ∧
      cT act a w' y = both act a v x y + m ∧
      cT act a w' x + m = both act a v x y + (rowsSeparating act a v x y).card ∧
      cn (fun t => W t ∧ inRow act a w' t x) + k = cn fun t => W t ∧ inRow act a w' t y := by
  obtain ⟨M, hF, hM, hc⟩ := exists_subsuperset_card_eq (filter_subset W (rowsSeparating act a v x y))
    (hW.le.trans h1) h2
  have eb : cn (fun t : Fin N => True ∧ inRow act a v t x ∧ inRow act a v t y) = both act a v x y :=
    cn_congr_of_iff fun t => tr_and
  refine ⟨swapColumnsToMatch act a v x y M, fun l c1 c2 => cn_congr_of_iff fun t => inRow_swapColumnsToMatch_of_ne act a v x y M t l c1 c2,
    ?_, ?_, ?_⟩
  · have e1 := cnt_y act a v x y M hM fun _ => True
    have e2 : cn (fun t : Fin N => True ∧ t ∈ M) = m := by
      rw [← hc, ← countTrue_mem_eq_card]
      exact cn_congr_of_iff fun t => tr_and
    have e3 : cT act a (swapColumnsToMatch act a v x y M) y =
        cn fun t : Fin N => True ∧ inRow act a (swapColumnsToMatch act a v x y M) t y :=
      cn_congr_of_iff fun t => tr_and.symm
    rw [e3, e1, eb, e2]
  · have e1 := cnt_x act a v x y M fun _ => True
    have e2 : cn (fun t : Fin N => True ∧ t ∈ rowsSeparating act a v x y \ M) = (rowsSeparating act a v x y \ M).card := by
      rw [← countTrue_mem_eq_card]
      exact cn_congr_of_iff fun t => tr_and
    have e3 : cT act a (swapColumnsToMatch act a v x y M) x =
        cn fun t : Fin N => True ∧ inRow act a (swapColumnsToMatch act a v x y M) t x :=
      cn_congr_of_iff fun t => tr_and.symm
    have e4 := card_sdiff_add_card_eq_card hM
    rw [e3, e1, eb, e2]
    omega
  · have e1 := cnt_y act a v x y M hM W
    have e2 := cnt_x act a v x y M W
    have e3 : cn (fun t => W t ∧ t ∈ M) = k := by
      rw [← hW, ← countTrue_mem_eq_card]
      refine cn_congr_of_iff fun t => ?_
      rw [mem_filter]
      exact ⟨fun c => ⟨hM c.2, c.1⟩, fun c => ⟨c.2, hF (mem_filter.2 c)⟩⟩
    have e4 : cn (fun t => W t ∧ t ∈ rowsSeparating act a v x y \ M) = 0 := by
      have z : cn (fun _ : Fin N => False) = 0 := by simp [cn]
      have := predCard_mono (B := fun t => W t ∧ t ∈ rowsSeparating act a v x y \ M) (B' := fun _ : Fin N => False)
        fun t c' => (mem_sdiff.1 c'.2).2 (hF (mem_filter.2 ⟨(mem_sdiff.1 c'.2).1, c'.1⟩))
      omega
    rw [e1, e2, e3, e4]
    omega

theorem dec_y (v : Fin N → Equiv.Perm (Fin n)) (x y : Fin n) :
    cT act a v y = both act a v x y + cn fun t => ¬ inRow act a v t x ∧ inRow act a v t y :=
  spl (fun t => inRow act a v t x) fun t => inRow act a v t y

theorem dec_x (v : Fin N → Equiv.Perm (Fin n)) (x y : Fin n) :
    cT act a v x = both act a v x y + cn fun t => ¬ inRow act a v t y ∧ inRow act a v t x := by
  have h := spl (fun t => inRow act a v t y) fun t => inRow act a v t x
  have e : cn (fun t => inRow act a v t y ∧ inRow act a v t x) = both act a v x y :=
    cn_congr_of_iff fun t => and_comm
  rw [e] at h
  exact h

theorem dec_l (v : Fin N → Equiv.Perm (Fin n)) (x y : Fin n) :
    (rowsSeparating act a v x y).card = cn (fun t => ¬ inRow act a v t x ∧ inRow act a v t y) +
      cn fun t => ¬ inRow act a v t y ∧ inRow act a v t x := by
  unfold rowsSeparating
  rw [card_filter_eq_predCard, spl fun t => inRow act a v t x, add_comm]
  congr 1
  · exact cn_congr_of_iff fun t => by tauto
  · exact cn_congr_of_iff fun t => by tauto

theorem exists_columnCount_eq_both_add (k : ℕ) (w : Fin N → Equiv.Perm (Fin n)) (x y : Fin n) (hxy : x ≠ y)
    (h : InP (intColumnSums act a fun _ => 1) (intColumnSums act a w + (k : ℤ) • root x y)) :
    ∃ v m, (∀ l, l ≠ x → l ≠ y → cT act a v l = cT act a w l) ∧ k ≤ m ∧
      m ≤ (rowsSeparating act a v x y).card ∧ cT act a w y = both act a v x y + m ∧
      cT act a w x + m = both act a v x y + (rowsSeparating act a v x y).card := by
  have wy := dec_y act a w x y
  have wx := dec_x act a w x y
  have wl := dec_l act a w x y
  by_cases hm : k ≤ cn fun t => ¬ inRow act a w t x ∧ inRow act a w t y
  · exact ⟨w, _, fun _ _ _ => rfl, hm, by omega, wy, by omega⟩
  obtain ⟨B, hB⟩ := multi act a y x k w h
  have ev : ∀ l, (cT act a B l : ℤ) = cT act a w l + (k : ℤ) * root x y l := fun l => by
    simpa [intColumnSums] using congrFun hB l
  have bx : (cT act a B x : ℤ) = cT act a w x + k := by
    rw [ev]
    simp [root, hxy]
  have bY : (cT act a B y : ℤ) = cT act a w y - k := by
    rw [ev]
    simp [root, hxy.symm]
    ring
  have Bx := dec_x act a B x y
  have By := dec_y act a B x y
  have Bl := dec_l act a B x y
  refine ⟨B, (cn fun t => ¬ inRow act a B t x ∧ inRow act a B t y) + k, fun l c1 c2 => ?_,
    by omega, by omega, by omega, by omega⟩
  have := ev l
  simp only [root, Pi.sub_apply, Pi.single_apply, if_neg c1, if_neg c2, sub_zero, mul_zero, add_zero] at this
  exact_mod_cast this

theorem discrete_intermediate_value (f : ℕ → ℕ) (k : ℕ) (h0 : f 0 ≤ k) (hs : ∀ q, f (q + 1) ≤ f q + 1) (N : ℕ) (hN : k ≤ f N) :
    ∃ q, q ≤ N ∧ f q = k := by
  induction N with
  | zero => exact ⟨0, le_rfl, by omega⟩
  | succ N ih =>
    by_cases c : k ≤ f N
    · obtain ⟨q, h1, h2⟩ := ih c
      exact ⟨q, by omega, h2⟩
    · exact ⟨N + 1, le_rfl, by have := hs N; omega⟩

theorem card_filter_le_card_filter_add_one (L : Finset (Fin N)) (W W' : Fin N → Prop) [DecidablePred W] [DecidablePred W']
    (q : ℕ) (h : ∀ t, W' t → W t ∨ t.val = q) :
    (L.filter W').card ≤ (L.filter W).card + 1 := by
  have e : L.filter W' ⊆ L.filter W ∪ univ.filter fun t : Fin N => t.val = q := fun t ht => by
    obtain ⟨h1, h2⟩ := mem_filter.1 ht
    rcases h t h2 with c | c
    · exact mem_union_left _ (mem_filter.2 ⟨h1, c⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, c⟩)
  have h1 : (univ.filter fun t : Fin N => t.val = q).card ≤ 1 :=
    card_le_one.2 fun a ha b hb => Fin.ext ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)
  exact (card_le_card e).trans ((card_union_le _ _).trans (by omega))

def tail (n k : ℕ) : Finset (Fin n) := univ.filter fun l => n ≤ l.val + k

theorem mem_tail (l : Fin n) (k : ℕ) : l ∈ tail n k ↔ n ≤ l.val + k := by
  simp [tail]

theorem tail_card (k : ℕ) (hk : k ≤ n) : (tail n k).card = k := by
  have h := hcnt_eq_min_add_sub (n := n) n k hk
  have e : tail n k = univ.filter fun l : Fin n => l.val < n ∧ n ≤ l.val + k := by
    ext l
    simp [tail]
  rw [cardBelowAmongLast, ← e] at h
  rw [h]
  simp

theorem ne_ex {J L : Finset (Fin n)} (hc : J.card = L.card) (hne : J ≠ L) :
    (∃ p ∈ J, p ∉ L) ∧ ∃ b ∈ L, b ∉ J := by
  constructor
  · by_contra c
    push Not at c
    exact hne (eq_of_subset_of_card_le (fun p hp => c p hp) hc.ge)
  · by_contra c
    push Not at c
    exact hne (eq_of_subset_of_card_le (fun p hp => c p hp) hc.le).symm

theorem sum_lt (Λ : Fin n → ℤ) (hΛ : StrictAnti Λ) (J : Finset (Fin n)) (hne : J ≠ tail n J.card) :
    ∑ l ∈ tail n J.card, Λ l < ∑ l ∈ J, Λ l := by
  have hk : J.card ≤ n := (card_le_univ J).trans_eq (Fintype.card_fin n)
  have hc := tail_card J.card hk
  obtain ⟨⟨p, hp, hp'⟩, ⟨b, hb, hb'⟩⟩ := ne_ex hc.symm hne
  have hk1 : 0 < J.card := card_pos.2 ⟨p, hp⟩
  have hbn := b.2
  obtain ⟨T, hT⟩ : ∃ T : Fin n, T.val = n - J.card := ⟨⟨n - J.card, by omega⟩, rfl⟩
  have s1 := sum_inter_add_sum_sdiff J (tail n J.card) Λ
  have s2 := sum_inter_add_sum_sdiff (tail n J.card) J Λ
  rw [inter_comm] at s2
  have cc := card_sdiff_comm hc.symm
  have u1 : ∑ l ∈ tail n J.card \ J, Λ l ≤ (tail n J.card \ J).card • Λ T :=
    sum_le_card_nsmul _ _ _ fun i hi => hΛ.antitone (Fin.le_def.2 (by
      have := (mem_tail i _).1 (mem_sdiff.1 hi).1
      omega))
  have u2 : (J \ tail n J.card).card • (Λ T + 1) ≤ ∑ l ∈ J \ tail n J.card, Λ l :=
    card_nsmul_le_sum _ _ _ fun i hi => Int.add_one_le_iff.2 (hΛ (Fin.lt_def.2 (by
      have := (mem_tail i _).not.1 (mem_sdiff.1 hi).2
      omega)))
  have pos : 0 < (J \ tail n J.card).card := card_pos.2 ⟨p, mem_sdiff.2 ⟨hp, hp'⟩⟩
  rw [nsmul_eq_mul] at u1 u2
  rw [← cc] at u1
  rw [mul_add, mul_one] at u2
  have pos' : (0 : ℤ) < ((J \ tail n J.card).card : ℤ) := by exact_mod_cast pos
  linarith

end RowFlipRearrangement

open PolytopeVertices RowFlipRearrangement

theorem letters : LettersLemma := by
  intro n N k act a w x y hxy h
  obtain ⟨v, m, hv, h1, h2, e1, e2⟩ := exists_columnCount_eq_both_add act a k w x y hxy h
  have fin : ∀ (W : Fin N → Prop) [DecidablePred W], ((rowsSeparating act a v x y).filter W).card = k → ∃ w', cT act a w' = cT act a w ∧
      cn (fun t => W t ∧ inRow act a w' t x) + k = cn fun t => W t ∧ inRow act a w' t y := fun W _ hW => by
    obtain ⟨w', f1, f2, f3, f4⟩ := exists_rearrangement_count act a v x y W m k hW h1 h2
    refine ⟨w', funext fun l => ?_, f4⟩
    by_cases c1 : l = x
    · rw [c1]
      omega
    by_cases c2 : l = y
    · rw [c2]
      omega
    rw [f1 l c1 c2, hv l c1 c2]
  constructor
  · obtain ⟨q, hq, hf⟩ := discrete_intermediate_value (fun q => ((rowsSeparating act a v x y).filter fun t : Fin N => 0 ≤ t.val ∧ t.val < q).card)
      k (by simp) (fun q => card_filter_le_card_filter_add_one _ (fun t : Fin N => 0 ≤ t.val ∧ t.val < q)
        (fun t : Fin N => 0 ≤ t.val ∧ t.val < q + 1) q fun t c => by omega) N
      (h1.trans (h2.trans (card_le_card fun t ht => mem_filter.2 ⟨ht, Nat.zero_le _, t.2⟩)))
    obtain ⟨w', g1, g2⟩ := fin (fun t : Fin N => 0 ≤ t.val ∧ t.val < q) hf
    exact ⟨w', q, hq, g1, g2⟩
  · obtain ⟨q, hq, hf⟩ := discrete_intermediate_value (fun q => ((rowsSeparating act a v x y).filter fun t : Fin N => N - q ≤ t.val ∧ t.val < N).card)
      k (by
        have : ((rowsSeparating act a v x y).filter fun t : Fin N => N - 0 ≤ t.val ∧ t.val < N) = ∅ := by
          refine eq_empty_of_forall_notMem fun t c => ?_
          have := (mem_filter.1 c).2
          omega
        simp only [this, card_empty]
        omega)
      (fun q => card_filter_le_card_filter_add_one _ (fun t : Fin N => N - q ≤ t.val ∧ t.val < N)
        (fun t : Fin N => N - (q + 1) ≤ t.val ∧ t.val < N) (N - (q + 1)) fun t c => by omega) N
      (h1.trans (h2.trans (card_le_card fun t ht => mem_filter.2 ⟨ht, by omega, t.2⟩)))
    obtain ⟨w', g1, g2⟩ := fin (fun t : Fin N => N - q ≤ t.val ∧ t.val < N) hf
    exact ⟨w', N - q, by omega, g1, g2⟩

theorem vert : Vert := by
  intro n Λ w hΛ
  have sJ : ∀ I : Finset (Fin n), ∑ l ∈ I, Λ (w⁻¹ l) =
      ∑ l ∈ I.map (w⁻¹ : Equiv.Perm (Fin n)).toEmbedding, Λ l := fun I => (sum_map I (w⁻¹ : Equiv.Perm (Fin n)).toEmbedding Λ).symm
  have cJ : ∀ I : Finset (Fin n), (I.map (w⁻¹ : Equiv.Perm (Fin n)).toEmbedding).card = I.card :=
    fun I => card_map _
  have gT : ∀ k, gSum Λ k = ∑ l ∈ tail n k, Λ l := fun k => rfl
  have slt : ∀ I : Finset (Fin n), I.map (w⁻¹ : Equiv.Perm (Fin n)).toEmbedding ≠ tail n I.card →
      ∑ l ∈ tail n I.card, Λ l < ∑ l ∈ I.map (w⁻¹ : Equiv.Perm (Fin n)).toEmbedding, Λ l := fun I c => by
    have := sum_lt Λ hΛ (I.map (w⁻¹ : Equiv.Perm (Fin n)).toEmbedding) (by rw [cJ]; exact c)
    rwa [cJ] at this
  refine ⟨⟨Equiv.sum_comp (w⁻¹ : Equiv.Perm (Fin n)) Λ, fun I => ?_⟩, fun I => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [sJ, gT]
    by_cases c : I.map (w⁻¹ : Equiv.Perm (Fin n)).toEmbedding = tail n I.card
    · exact le_of_eq (by rw [c])
    · exact (slt I c).le
  · have c : I.map (w⁻¹ : Equiv.Perm (Fin n)).toEmbedding = tail n I.card := by
      by_contra c
      have h' : ∑ l ∈ I, Λ (w⁻¹ l) = gSum Λ I.card := h
      rw [sJ, gT] at h'
      exact (slt I c).ne' h'
    intro i hi j hj
    have mi : w⁻¹ i ∈ tail n I.card := c ▸ mem_map_of_mem (w⁻¹ : Equiv.Perm (Fin n)).toEmbedding hi
    have mj : w⁻¹ j ∉ tail n I.card := fun d => by
      rw [← c] at d
      obtain ⟨i', hi', e⟩ := mem_map.1 d
      have e' : w⁻¹ i' = w⁻¹ j := e
      exact hj ((w⁻¹ : Equiv.Perm (Fin n)).injective e' ▸ hi')
    rw [mem_tail] at mi
    rw [mem_tail] at mj
    exact hΛ (Fin.lt_def.2 (by omega))
  · have c : I.map (w⁻¹ : Equiv.Perm (Fin n)).toEmbedding = tail n I.card := by
      by_contra c
      have hk : I.card ≤ n := (card_le_univ I).trans_eq (Fintype.card_fin n)
      obtain ⟨⟨p, hp, hp'⟩, ⟨b, hb, hb'⟩⟩ := ne_ex (by rw [cJ, tail_card _ hk]) c
      obtain ⟨i, hi, e⟩ := mem_map.1 hp
      have e' : w⁻¹ i = p := e
      have hj : w b ∉ I := fun d => hb' (mem_map.2 ⟨w b, d, by
        show w⁻¹ (w b) = b
        simp⟩)
      have h' : Λ (w⁻¹ i) < Λ (w⁻¹ (w b)) := h i hi _ hj
      have e2 : w⁻¹ (w b) = b := by simp
      rw [e2, e'] at h'
      have l0 : b < p := lt_of_not_ge fun c => absurd (hΛ.antitone c) (not_le.2 h')
      have l1 := Fin.lt_def.1 l0
      rw [mem_tail] at hp' hb
      omega
    show ∑ l ∈ I, Λ (w⁻¹ l) = gSum Λ I.card
    rw [sJ, gT, c]

end PhiModuleTheory.P
end
