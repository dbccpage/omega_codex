import Gln.GaussianModel.RationalPoints.Construction.Transport.LineSectionValues

noncomputable section
namespace GaussianFoundations.Points.Construction.Transport
open Finset LineBundle
variable {k : Type} [Field k] [Ground k] [Uncountable k] {c u q s : M k} {m m' : ℤ} {i j : Fin 3} {a b n : ℕ}

variable (k) in
def seed : M k := Classical.epsilon (· ∉ tors k)

theorem smul_seed (h : m • seed k ∈ tors k) : m = 0 := by
  by_contra n
  exact notMem_poles h ⟨1, m, one_ne_zero, n, one_smul ..⟩

variable (k) in
def mark (i : Fin 3) : ℕ ↪ M k := ⟨fun n => (6 * n + 2 * i + 1 : ℤ) • seed k, fun a b e => by
  have := smul_seed (k := k) (m := (6 * a + 2 * i + 1) - (6 * b + 2 * i + 1)) (by rw [sub_smul, sub_eq_zero.2 e]; exact zero_mem _)
  omega⟩

theorem mark_eq : mark k i n = (6 * n + 2 * i + 1 : ℤ) • seed k := rfl

variable (k) in
def marks (i : Fin 3) (n : ℕ) : Finset (M k) := (range n).map (mark k i)

@[simp] theorem card_marks : #(marks k i n) = n := by simp [marks]
@[simp] theorem marks_zero : marks k i 0 = ∅ := rfl
theorem marks_succ [DecidableEq (M k)] : marks k i (n + 1) = insert (mark k i n) (marks k i n) := by simp [marks, range_add_one]
theorem marks_mono : Monotone (marks k i) := fun _ _ l => by simpa [marks]
theorem exists_mark (h : q ∈ marks k i n) : ∃ a, mark k i a = q := (mem_map.1 h).imp fun _ h => h.2

theorem mem_poles_of_mark (h : c ∈ tors k) (e : mark k i a = c + m • s) : m ≠ 0 ∧ s ∈ poles k := by
  have ne : m ≠ 0 := by rintro rfl; have := smul_seed (k := k) (show mark k i a ∈ _ by simpa [e]); omega
  obtain ⟨n, p, z⟩ := mem_tors.1 h
  exact ⟨ne, n * m, n * (6 * a + 2 * i + 1), by positivity, by positivity, by
    rw [mul_smul, mul_smul]; exact Eq.symm ((congrArg ((n : ℤ) • ·) e).trans (by simp [z]))⟩

theorem marks_subset : ↑(marks k i n) ⊆ poles k := fun _ h =>
  let ⟨_, e⟩ := exists_mark h; (mem_poles_of_mark (m := 1) (zero_mem _) (e.trans (by simp))).2

theorem mark_add_ne (h : u ∈ tors k ∨ ∃ l n, u ∈ marks k l n) (m : q ∈ marks k j n) : mark k i a + u + q ≠ 0 := fun e => by
  obtain ⟨b, rfl⟩ := exists_mark m
  rcases h with h | ⟨l, _, h⟩
  · rw [add_right_comm, add_eq_zero_iff_eq_neg, mark_eq, mark_eq, ← add_smul] at e
    have := smul_seed (e ▸ neg_mem h); omega
  · obtain ⟨d, rfl⟩ := exists_mark h
    simp only [mark_eq, ← add_smul] at e
    have := smul_seed (k := k) (e.symm ▸ zero_mem _); omega

theorem eq_of_marks (h : c ∈ tors k) (h' : u ∈ tors k) (l : |m| ≤ 2) (l' : |m'| ≤ 2) (e : c + m • s ∈ marks k i a) (e' : u + m' • s ∈ marks k j b) : i = j := by
  obtain ⟨a, e⟩ := exists_mark e
  obtain ⟨b, e'⟩ := exists_mark e'
  have := smul_seed (k := k) (m := m' * (6 * a + 2 * i + 1) - m * (6 * b + 2 * j + 1)) (by
    rw [sub_smul, mul_smul, mul_smul, ← mark_eq, ← mark_eq, e, e']; convert sub_mem (zsmul_mem h m') (zsmul_mem h' m) using 1; module)
  have ne := (mem_poles_of_mark h e).1
  clear e e'
  obtain ⟨_, _⟩ := abs_le.1 l
  obtain ⟨_, _⟩ := abs_le.1 l'
  interval_cases m <;> interval_cases m' <;> omega

variable [CharZero k]

theorem exists_vanishes (h : c ∈ tors k) (m : ℤ) {Q : Finset (M k)} (p : ↑Q ⊆ poles k) :
    ∃ S, Vanishes (pull (fun s : M k => c + m • s) (by fun_prop) (ofDiv (divOf Q))) S ∧ ∀ s, s ∈ S ↔ c + m • s ∈ Q := by
  obtain ⟨S, card, e⟩ : ∃ S : Finset (M k), #S = m ^ 2 * #Q ∧ ∀ s, s ∈ S ↔ c + m • s ∈ Q := by
    rcases eq_or_ne m 0 with rfl | ne
    · exact ⟨∅, by simp, by simpa using fun n => notMem_poles h (p n)⟩
    have : NeZero m.natAbs := ⟨by simpa⟩
    have := Fintype.ofFinite (torsion k m.natAbs)
    have ker {s} : s ∈ torsion k m.natAbs ↔ m • s = 0 := mem_torsion.trans natAbs_nsmul_eq_zero
    choose f e using zsmul_surjective (k := k) ne
    have val (q) (l : torsion k m.natAbs) : c + m • (f (q - c) + l) = q := by simp [e, ker.1 l.2]
    refine ⟨(Q ×ˢ (univ : Finset (torsion k m.natAbs))).map ⟨fun p => f (p.1 - c) + p.2, fun p q (e : _ + _ = _ + _) => ?_⟩, ?_, fun s => ⟨fun n => ?_, fun n => ?_⟩⟩
    · have : p.1 = q.1 := by rw [← val p.1 p.2, e, val]
      exact Prod.ext this (by simpa [this] using e)
    · rw [card_map, card_product, card_univ, Fintype.card_eq_nat_card, card_torsion]; simp [mul_comm]
    · obtain ⟨p, o, rfl⟩ := mem_map.1 n; exact (val p.1 p.2).symm ▸ (mem_product.1 o).1
    · exact mem_map.2 ⟨(c + m • s, ⟨s - f (c + m • s - c), ker.2 (by simp [smul_sub, e])⟩), by simpa, add_sub_cancel ..⟩
  refine ⟨S, ⟨mem_cast (comp_mem (vanishes_ofDiv Q).mem fun s : M k => c + m • s) rfl fun s => ?_, ?_⟩, e⟩
  · by_cases n : c + m • s ∈ Q <;> simp [theta, e, n]
  · rw [deg_pull _ c m (by simp [Int.cast_smul_eq_zsmul])]; simp [card, sq]

theorem exists_crossings {c : Fin 3 → M k} {m : Fin 3 → ℤ} (h : ∀ i, c i ∈ tors k) (l : ∀ i, |m i| ≤ 2) (n : Fin 3 → ℕ) :
    ∃ S, Vanishes (∏ i, pull (fun s : M k => c i + m i • s) (by fun_prop) (ofDiv (divOf (marks k i (n i))))) S ∧ ↑S ⊆ poles k ∧
      ∀ s ∈ S, ∃ i, c i + m i • s ∈ marks k i (n i) := by
  choose S v e using fun i => exists_vanishes (h i) (m i) (marks_subset (i := i) (n := n i))
  have d {i j} (n : i ≠ j) : Disjoint (S i) (S j) := disjoint_left.2 fun s a b => n (eq_of_marks (h i) (h j) (l i) (l j) ((e i s).1 a) ((e j s).1 b))
  rw [Fin.prod_univ_three]
  refine ⟨_, ((v 0).mul (v 1) (d (by simp))).mul (v 2) (by simp [d]), and_iff_right_of_imp (fun o s m => ?_) |>.2 fun s m => ?_⟩
  · obtain ⟨i, m⟩ := o s m
    exact (exists_mark m).elim fun _ e => (mem_poles_of_mark (h i) e).2
  · simp only [mem_disjUnion, e] at m; rcases m with (m | m) | m <;> exact ⟨_, m⟩

end GaussianFoundations.Points.Construction.Transport
