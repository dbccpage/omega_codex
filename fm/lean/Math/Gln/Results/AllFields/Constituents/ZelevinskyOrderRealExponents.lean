import Gln.Results.AllFields.Constituents.MultisegmentRanks

set_option autoImplicit false

open Multiset
open scoped Classical

noncomputable section
namespace SectionsAndComplements.Close.Gs.Ranks
abbrev Seg (β : Type) := (β × ℕ) × ℝ
variable {β : Type} {a : β} {y : ℝ} {p q : ℤ} {j k : ℕ} {c : Seg β} {φ φ' u t : Multiset (Seg β)}

def pts (j : ℕ) (c : Seg β) : Multiset (Seg β) := (range (c.1.2 + 1 - j)).map fun i : ℕ => ((c.1.1, 0), c.2 + (c.1.2 : ℝ) / 2 - i)
def sg (a : β) (y : ℝ) (k : ℕ) : Seg β := ((a, k), y - k / 2)
def LiesOnSegment (a : β) (y : ℝ) (c : Seg β) : Prop := ∃ (q : ℤ) (k : ℕ), c = sg a (y + q) k
def hi (y : ℝ) (c : Seg β) : ℤ := ⌊c.2 + c.1.2 / 2 - y⌋
def lo (y : ℝ) (c : Seg β) : ℤ := hi y c - c.1.2
abbrev R (a : β) (y : ℝ) := rk (LiesOnSegment a y) (lo y) (hi y)
def Prc (c d : Seg β) : Prop := c.1.1 = d.1.1 ∧ ∃ m : ℕ, 1 ≤ m ∧ m ≤ c.1.2 + 1 ∧ d.2 - d.1.2 / 2 = c.2 - c.1.2 / 2 + m ∧ c.1.2 < m + d.1.2
def Stp (φ φ' : Multiset (Seg β)) : Prop := ∃ c d u t, Prc c d ∧ (∀ a ∈ u, ∀ b ∈ u, ¬ Prc a b) ∧
  u.bind (pts 0) = (c ::ₘ d ::ₘ 0).bind (pts 0) ∧ φ = c ::ₘ d ::ₘ 0 + t ∧ φ' = u + t

theorem upperEnd_segment : hi y (sg a (y + q) k) = q := by simp [hi, sg]
theorem lowerEnd_segment : lo y (sg a (y + q) k) = q - k := by rw [lo, upperEnd_segment]; rfl
theorem on_self (c : Seg β) : c = sg c.1.1 (c.2 + c.1.2 / 2 + (0 : ℤ)) c.1.2 := by simp [sg]

theorem precedes_sg : Prc (sg a (y + p) j) (sg a (y + q) k) ↔ p - j < q - k ∧ q - k ≤ p + 1 ∧ p < q := by
  have e (m : ℕ) : y + q - k / 2 - k / 2 = y + p - j / 2 - j / 2 + m ↔ q - k = p - j + m := by
    rw [← Int.cast_inj (α := ℝ)]; push_cast; constructor <;> intro h <;> linarith
  simp only [Prc, sg, true_and, e]
  exact ⟨fun ⟨m, h⟩ => by omega, fun h => ⟨(q - k - (p - j)).toNat, by omega⟩⟩

theorem mem_pts {z : Seg β} : z ∈ pts j (sg a (y + p) k) ↔ ∃ q : ℤ, z = sg a (y + q) 0 ∧ p - k ≤ q - j ∧ q ≤ p := by
  simp only [pts, sg, mem_map, mem_range]
  refine ⟨fun ⟨i, h, e⟩ => ⟨p - i, e ▸ Prod.ext rfl (by push_cast; ring), by omega⟩, fun ⟨q, e, h⟩ => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, q = p - i := ⟨(p - q).toNat, by omega⟩
  exact ⟨i, by omega, e ▸ Prod.ext rfl (by push_cast; ring)⟩

theorem segment_mem_points_iff : sg a (y + q) 0 ∈ pts j c ↔ LiesOnSegment a y c ∧ lo y c ≤ q - j ∧ q ≤ hi y c := by
  constructor
  · intro h
    have o : LiesOnSegment a y c := by
      obtain ⟨i, -, e⟩ := mem_map.1 h
      simp only [sg, Prod.mk.injEq, and_true] at e
      exact ⟨q + i, c.1.2, Prod.ext (Prod.ext e.1 rfl) (by have := e.2; simp only [sg]; push_cast at this ⊢; linarith)⟩
    refine ⟨o, ?_⟩
    obtain ⟨p, k, rfl⟩ := o
    obtain ⟨q', e, h⟩ := mem_pts.1 h
    obtain rfl : q = q' := by simpa [sg] using e
    rwa [lowerEnd_segment, upperEnd_segment]
  · rintro ⟨⟨p, k, rfl⟩, h⟩
    rw [lowerEnd_segment, upperEnd_segment] at h
    exact mem_pts.2 ⟨q, rfl, h⟩

theorem count_cut (a : β) (y : ℝ) (q : ℤ) (j : ℕ) (φ : Multiset (Seg β)) : count (sg a (y + q) 0) (φ.bind (pts j)) = R a y φ (q - j) q := by
  induction φ using Multiset.induction_on with
  | empty => simp [rk]
  | cons c φ ih =>
    have n : (pts j c).Nodup := (nodup_range _).map fun i i' e => by simpa using e
    rw [cons_bind, count_add, ih, count_eq_of_nodup n, add_comm]
    simp only [rk, countP_cons, segment_mem_points_iff]

theorem R_le (h : ∀ j, φ.bind (pts j) ≤ φ'.bind (pts j)) (p q : ℤ) (l : p ≤ q) : R a y φ p q ≤ R a y φ' p q := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, p = q - j := ⟨(q - p).toNat, by omega⟩
  rw [← count_cut, ← count_cut]
  exact count_le_of_le _ (h j)

theorem cut_inj (h : ∀ j, φ.bind (pts j) = φ'.bind (pts j)) : φ = φ' := by
  ext c
  obtain ⟨a, y, q, k, rfl⟩ : ∃ a y, ∃ q : ℤ, ∃ k, c = sg a (y + q) k := ⟨_, _, _, _, on_self c⟩
  have e (p q l) : R a y φ p q = R a y φ' p q := (R_le (fun j => (h j).le) p q l).antisymm (R_le (fun j => (h j).ge) p q l)
  have b (φ) : count (sg a (y + q) k) φ = box (LiesOnSegment a y) (lo y) (hi y) φ (q - k - 1) (q - k) q (q + 1) := by
    refine countP_congr rfl fun c _ => propext ⟨?_, ?_⟩
    · rintro rfl
      rw [lowerEnd_segment, upperEnd_segment]
      exact ⟨⟨_, _, rfl⟩, by omega⟩
    · rintro ⟨⟨p, l, rfl⟩, h⟩
      rw [lowerEnd_segment, upperEnd_segment] at h
      rw [show p = q by omega, show l = k by omega]
  have := rk_box (LiesOnSegment a y) (lo y) (hi y) φ (by omega : q - k - 1 ≤ q - k) (by omega : q ≤ q + 1)
  have := rk_box (LiesOnSegment a y) (lo y) (hi y) φ' (by omega : q - k - 1 ≤ q - k) (by omega : q ≤ q + 1)
  have := e (q - k) q (by omega)
  have := e (q - k - 1) q (by omega)
  have := e (q - k) (q + 1) (by omega)
  have := e (q - k - 1) (q + 1) (by omega)
  rw [b, b]
  simp only [R] at *
  omega

theorem R_add : R a y (u + t) p q = R a y u p q + R a y t p q := countP_add ..
theorem R_cons {b : ℤ} : R a y (sg a (y + b) k ::ₘ u) p q = R a y u p q + if b - k ≤ p ∧ q ≤ b then 1 else 0 := by
  simp only [rk, countP_cons, lowerEnd_segment, upperEnd_segment, show LiesOnSegment a y (sg a (y + b) k) from ⟨_, _, rfl⟩, true_and]
theorem R_zero : R a y 0 p q = 0 := rfl

theorem cut_le (o : ∀ c ∈ u, LiesOnSegment a y c) (h : t.bind (pts j) ≤ φ.bind (pts j)) (r : ∀ q : ℤ, R a y (u + t) (q - j) q ≤ R a y φ (q - j) q) :
    (u + t).bind (pts j) ≤ φ.bind (pts j) := le_iff_count.2 fun z => by
  by_cases m : z ∈ u.bind (pts j)
  · obtain ⟨c, mc, m⟩ := mem_bind.1 m
    obtain ⟨p, k, rfl⟩ := o c mc
    obtain ⟨q, rfl, -⟩ := mem_pts.1 m
    rw [count_cut, count_cut]
    exact r q
  · rw [add_bind, count_add, count_eq_zero.2 m, zero_add]
    exact count_le_of_le _ h

theorem union_inter {b e : ℤ} {l : ℕ} (h : b - k < e - l ∧ e - l ≤ b + 1 ∧ b < e) : ∃ u, (∀ c ∈ u, LiesOnSegment a y c) ∧ (∀ a ∈ u, ∀ b ∈ u, ¬ Prc a b) ∧
    ∀ p q, p ≤ q → R a y u p q = R a y (sg a (y + b) k ::ₘ sg a (y + e) l ::ₘ 0) p q + if b - k ≤ p ∧ p < e - l ∧ b < q ∧ q ≤ e then 1 else 0 := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, e - K = b - k := ⟨(e - b + k).toNat, by omega⟩
  by_cases n : e - l ≤ b
  · obtain ⟨L, hL⟩ : ∃ L : ℕ, b - L = e - l := ⟨(b - e + l).toNat, by omega⟩
    refine ⟨sg a (y + e) K ::ₘ sg a (y + b) L ::ₘ 0, ?_, ?_, fun p q h => ?_⟩
    · simp only [mem_cons, notMem_zero, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨⟨_, _, rfl⟩, _, _, rfl⟩
    · simp only [mem_cons, notMem_zero, or_false, forall_eq_or_imp, forall_eq, precedes_sg]
      omega
    · simp only [R_cons, R_zero]
      split_ifs <;> omega
  · refine ⟨sg a (y + e) K ::ₘ 0, ?_, ?_, fun p q h => ?_⟩
    · simp only [mem_cons, notMem_zero, or_false, forall_eq]
      exact ⟨_, _, rfl⟩
    · simp only [mem_cons, notMem_zero, or_false, forall_eq, precedes_sg]
      omega
    · simp only [R_cons, R_zero]
      split_ifs <;> omega

theorem step (e0 : φ.bind (pts 0) = φ'.bind (pts 0)) (le : ∀ j, φ.bind (pts j) ≤ φ'.bind (pts j)) (ne : φ ≠ φ') :
    ∃ ψ, Stp φ ψ ∧ (∀ j, φ.bind (pts j) ≤ ψ.bind (pts j)) ∧ (∀ j, ψ.bind (pts j) ≤ φ'.bind (pts j)) ∧ φ ≠ ψ := by
  obtain ⟨j, hj⟩ := not_forall.1 (mt cut_inj ne)
  obtain ⟨z, hz⟩ := not_forall.1 (mt (fun h => (le j).antisymm (le_iff_count.2 h)) hj)
  rw [not_le] at hz
  obtain ⟨c, -, m⟩ := mem_bind.1 (count_pos.1 (Nat.zero_lt_of_lt hz))
  obtain ⟨a, y, q, rfl⟩ : ∃ a y, ∃ q : ℤ, z = sg a (y + q) 0 := let ⟨q, e, _⟩ := mem_pts.1 (on_self c ▸ m :); ⟨_, _, q, e⟩
  rw [count_cut, count_cut] at hz
  obtain ⟨_, ms, _, mt, ⟨b, k, rfl⟩, ⟨e, l, rfl⟩, h1, h2, h3, h⟩ := pair (LiesOnSegment a y) (lo y) (hi y) (R_le le)
    (fun p => by have := count_cut a y p 0 φ; rw [e0, count_cut] at this; simpa using this.symm) ⟨_, _, by omega, hz⟩
  obtain ⟨φ, rfl⟩ := exists_cons_of_mem ms
  obtain ⟨t, rfl⟩ := exists_cons_of_mem ((mem_cons.1 mt).resolve_left fun e => h3.ne' (congrArg _ e))
  simp only [lowerEnd_segment, upperEnd_segment] at h1 h2 h3 h
  obtain ⟨u, o, unl, r⟩ := union_inter (a := a) (y := y) ⟨h1, h2, h3⟩
  have E : sg a (y + b) k ::ₘ sg a (y + e) l ::ₘ t = sg a (y + b) k ::ₘ sg a (y + e) l ::ₘ 0 + t := by simp
  rw [E] at e0 le h ⊢
  have tl (v : Multiset (Seg β)) (j) : t.bind (pts j) ≤ (v + t).bind (pts j) := add_bind v t _ ▸ le_add_self
  have up (j) : (sg a (y + b) k ::ₘ sg a (y + e) l ::ₘ 0 + t).bind (pts j) ≤ (u + t).bind (pts j) := cut_le (a := a) (y := y) (by
      simp only [mem_cons, notMem_zero, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨⟨_, _, rfl⟩, _, _, rfl⟩) (tl _ j) fun q => by rw [R_add, R_add, r _ _ (by omega)]; omega
  have dn (j) : (u + t).bind (pts j) ≤ φ'.bind (pts j) := cut_le o ((tl _ j).trans (le j)) fun q => by
    rw [R_add, r _ _ (by omega), add_right_comm, ← R_add]
    split_ifs with i
    · exact h _ _ i.1 i.2.1 i.2.2.1 i.2.2.2
    · exact R_le le _ _ (by omega)
  refine ⟨u + t, ⟨_, _, u, t, precedes_sg.2 ⟨h1, h2, h3⟩, unl, ?_, rfl, rfl⟩, up, dn, fun E => ?_⟩
  · have := ((dn 0).trans e0.ge).antisymm (up 0)
    rwa [add_bind, add_bind, add_left_inj] at this
  · have := r (b - k) e (by omega)
    rw [add_right_cancel E, ite_eq_left (by omega)] at this
    omega

theorem chain (e0 : φ.bind (pts 0) = φ'.bind (pts 0)) (le : ∀ j, φ.bind (pts j) ≤ φ'.bind (pts j)) : Relation.ReflTransGen Stp φ φ' := by
  obtain ⟨N, hN⟩ := (φ'.finite_toSet.image fun c => c.1.2 + 1).bddAbove
  have z (j) (h : N ≤ j) : φ'.bind (pts j) = 0 := eq_zero_of_forall_notMem fun z m => by
    obtain ⟨c, mc, m⟩ := mem_bind.1 m
    obtain ⟨i, m, -⟩ := mem_map.1 m
    have : c.1.2 + 1 ≤ N := hN ⟨c, mc, rfl⟩
    have := mem_range.1 m
    omega
  induction hn : ∑ j ∈ Finset.range N, ((φ'.bind (pts j)).card - (φ.bind (pts j)).card) using Nat.strong_induction_on generalizing φ with
  | _ n ih =>
    by_cases ne : φ = φ'
    · exact ne ▸ .refl
    obtain ⟨ψ, s, up, dn, ne⟩ := step e0 le ne
    obtain ⟨j, hj⟩ := not_forall.1 (mt cut_inj ne)
    have l := card_lt_card ((up j).lt_of_ne hj)
    have l' := card_le_card (dn j)
    refine .head s (ih _ (hn ▸ Finset.sum_lt_sum (fun j _ => Nat.sub_le_sub_left (card_le_card (up j)) _) ⟨j, Finset.mem_range.2 (not_le.1 fun h => ?_), by omega⟩)
      ((dn 0).antisymm (e0.ge.trans (up 0))) dn rfl)
    rw [z j h, card_zero] at l'
    omega

end SectionsAndComplements.Close.Gs.Ranks
