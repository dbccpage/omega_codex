import BookedPhase.LowerBound

/-!
# Target B, Round 10: a certified minimum. Two disjoint CCZs need k = 2

TASK: represent Q(x) = 2(x0x1x2 + x3x4x5) mod 4 pointwise by a CQ certificate.
CLASS: all CQ certificates. COST: number of booked forms.
`twoCCZ_upper` (k = 2 exists), `twoCCZ_lower` (none with k ≤ 1), `twoCCZ_min`.
-/

namespace BookedPhase.MinTwoCCZ
open BookedPhase.Kernel BookedPhase.AQEval BookedPhase.Clifford BookedPhase.AffineBook BookedPhase.LowerBound

def Q (y : List Bool) : Nat :=
  2 * (bn (getB y 0) * (bn (getB y 1) * bn (getB y 2))) +
  2 * (bn (getB y 3) * (bn (getB y 4) * bn (getB y 5)))

def upperCQ : CQ := ⟨⟨0, [], [], []⟩, [unitF 0, unitF 3], [(0, unitF 1, unitF 2), (1, unitF 4, unitF 5)]⟩

theorem twoCCZ_upper_k : upperCQ.book.length = 2 := rfl

theorem twoCCZ_upper : ∀ y, Q y % 4 = cqPhase upperCQ y % 4 := by
  intro y
  simp only [Q, cqPhase, upperCQ, pval, linVal, quadVal, cubicVal, List.foldr, wire,
    List.getD_cons_zero, List.getD_cons_succ, fval_unit]
  omega

def witTable : List (List Bool × List Bool × List Bool × List Bool) := [
  ([false, false, false, false, false, false], [true, false, false, false, false, false], [false, true, false, false, false, false], [false, false, true, false, false, false]),
  ([true, false, false, false, false, false], [false, false, false, true, false, false], [false, false, false, false, true, false], [false, false, false, false, false, true]),
  ([false, true, false, false, false, false], [false, false, false, true, false, false], [false, false, false, false, true, false], [false, false, false, false, false, true]),
  ([true, true, false, false, false, false], [false, false, false, true, false, false], [false, false, false, false, true, false], [false, false, false, false, false, true]),
  ([false, false, true, false, false, false], [false, false, false, true, false, false], [false, false, false, false, true, false], [false, false, false, false, false, true]),
  ([true, false, true, false, false, false], [false, false, false, true, false, false], [false, false, false, false, true, false], [false, false, false, false, false, true]),
  ([false, true, true, false, false, false], [false, false, false, true, false, false], [false, false, false, false, true, false], [false, false, false, false, false, true]),
  ([true, true, true, false, false, false], [false, false, false, true, false, false], [false, false, false, false, true, false], [false, false, false, false, false, true]),
  ([false, false, false, true, false, false], [true, false, false, false, false, false], [false, true, false, false, false, false], [false, false, true, false, false, false]),
  ([true, false, false, true, false, false], [false, true, false, false, false, false], [false, false, true, false, false, false], [true, false, false, true, false, false]),
  ([false, true, false, true, false, false], [true, false, false, false, false, false], [false, false, true, false, false, false], [false, true, false, true, false, false]),
  ([true, true, false, true, false, false], [true, true, false, false, false, false], [false, false, true, false, false, false], [true, false, false, true, false, false]),
  ([false, false, true, true, false, false], [true, false, false, false, false, false], [false, true, false, false, false, false], [false, false, true, true, false, false]),
  ([true, false, true, true, false, false], [false, true, false, false, false, false], [true, false, true, false, false, false], [true, false, false, true, false, false]),
  ([false, true, true, true, false, false], [true, false, false, false, false, false], [false, true, true, false, false, false], [false, true, false, true, false, false]),
  ([true, true, true, true, false, false], [true, true, false, false, false, false], [true, false, true, false, false, false], [true, false, false, true, false, false]),
  ([false, false, false, false, true, false], [true, false, false, false, false, false], [false, true, false, false, false, false], [false, false, true, false, false, false]),
  ([true, false, false, false, true, false], [false, true, false, false, false, false], [false, false, true, false, false, false], [true, false, false, false, true, false]),
  ([false, true, false, false, true, false], [true, false, false, false, false, false], [false, false, true, false, false, false], [false, true, false, false, true, false]),
  ([true, true, false, false, true, false], [true, true, false, false, false, false], [false, false, true, false, false, false], [true, false, false, false, true, false]),
  ([false, false, true, false, true, false], [true, false, false, false, false, false], [false, true, false, false, false, false], [false, false, true, false, true, false]),
  ([true, false, true, false, true, false], [false, true, false, false, false, false], [true, false, true, false, false, false], [true, false, false, false, true, false]),
  ([false, true, true, false, true, false], [true, false, false, false, false, false], [false, true, true, false, false, false], [false, true, false, false, true, false]),
  ([true, true, true, false, true, false], [true, true, false, false, false, false], [true, false, true, false, false, false], [true, false, false, false, true, false]),
  ([false, false, false, true, true, false], [true, false, false, false, false, false], [false, true, false, false, false, false], [false, false, true, false, false, false]),
  ([true, false, false, true, true, false], [false, true, false, false, false, false], [false, false, true, false, false, false], [true, false, false, true, false, false]),
  ([false, true, false, true, true, false], [true, false, false, false, false, false], [false, false, true, false, false, false], [false, true, false, true, false, false]),
  ([true, true, false, true, true, false], [true, true, false, false, false, false], [false, false, true, false, false, false], [true, false, false, true, false, false]),
  ([false, false, true, true, true, false], [true, false, false, false, false, false], [false, true, false, false, false, false], [false, false, true, true, false, false]),
  ([true, false, true, true, true, false], [false, true, false, false, false, false], [true, false, true, false, false, false], [true, false, false, true, false, false]),
  ([false, true, true, true, true, false], [true, false, false, false, false, false], [false, true, true, false, false, false], [false, true, false, true, false, false]),
  ([true, true, true, true, true, false], [true, true, false, false, false, false], [true, false, true, false, false, false], [true, false, false, true, false, false]),
  ([false, false, false, false, false, true], [true, false, false, false, false, false], [false, true, false, false, false, false], [false, false, true, false, false, false]),
  ([true, false, false, false, false, true], [false, true, false, false, false, false], [false, false, true, false, false, false], [true, false, false, false, false, true]),
  ([false, true, false, false, false, true], [true, false, false, false, false, false], [false, false, true, false, false, false], [false, true, false, false, false, true]),
  ([true, true, false, false, false, true], [true, true, false, false, false, false], [false, false, true, false, false, false], [true, false, false, false, false, true]),
  ([false, false, true, false, false, true], [true, false, false, false, false, false], [false, true, false, false, false, false], [false, false, true, false, false, true]),
  ([true, false, true, false, false, true], [false, true, false, false, false, false], [true, false, true, false, false, false], [true, false, false, false, false, true]),
  ([false, true, true, false, false, true], [true, false, false, false, false, false], [false, true, true, false, false, false], [false, true, false, false, false, true]),
  ([true, true, true, false, false, true], [true, true, false, false, false, false], [true, false, true, false, false, false], [true, false, false, false, false, true]),
  ([false, false, false, true, false, true], [true, false, false, false, false, false], [false, true, false, false, false, false], [false, false, true, false, false, false]),
  ([true, false, false, true, false, true], [false, true, false, false, false, false], [false, false, true, false, false, false], [true, false, false, true, false, false]),
  ([false, true, false, true, false, true], [true, false, false, false, false, false], [false, false, true, false, false, false], [false, true, false, true, false, false]),
  ([true, true, false, true, false, true], [true, true, false, false, false, false], [false, false, true, false, false, false], [true, false, false, true, false, false]),
  ([false, false, true, true, false, true], [true, false, false, false, false, false], [false, true, false, false, false, false], [false, false, true, true, false, false]),
  ([true, false, true, true, false, true], [false, true, false, false, false, false], [true, false, true, false, false, false], [true, false, false, true, false, false]),
  ([false, true, true, true, false, true], [true, false, false, false, false, false], [false, true, true, false, false, false], [false, true, false, true, false, false]),
  ([true, true, true, true, false, true], [true, true, false, false, false, false], [true, false, true, false, false, false], [true, false, false, true, false, false]),
  ([false, false, false, false, true, true], [true, false, false, false, false, false], [false, true, false, false, false, false], [false, false, true, false, false, false]),
  ([true, false, false, false, true, true], [false, true, false, false, false, false], [false, false, true, false, false, false], [true, false, false, false, true, false]),
  ([false, true, false, false, true, true], [true, false, false, false, false, false], [false, false, true, false, false, false], [false, true, false, false, true, false]),
  ([true, true, false, false, true, true], [true, true, false, false, false, false], [false, false, true, false, false, false], [true, false, false, false, true, false]),
  ([false, false, true, false, true, true], [true, false, false, false, false, false], [false, true, false, false, false, false], [false, false, true, false, true, false]),
  ([true, false, true, false, true, true], [false, true, false, false, false, false], [true, false, true, false, false, false], [true, false, false, false, true, false]),
  ([false, true, true, false, true, true], [true, false, false, false, false, false], [false, true, true, false, false, false], [false, true, false, false, true, false]),
  ([true, true, true, false, true, true], [true, true, false, false, false, false], [true, false, true, false, false, false], [true, false, false, false, true, false]),
  ([false, false, false, true, true, true], [true, false, false, false, false, false], [false, true, false, false, false, false], [false, false, true, false, false, false]),
  ([true, false, false, true, true, true], [false, true, false, false, false, false], [false, false, true, false, false, false], [true, false, false, true, false, false]),
  ([false, true, false, true, true, true], [true, false, false, false, false, false], [false, false, true, false, false, false], [false, true, false, true, false, false]),
  ([true, true, false, true, true, true], [true, true, false, false, false, false], [false, false, true, false, false, false], [true, false, false, true, false, false]),
  ([false, false, true, true, true, true], [true, false, false, false, false, false], [false, true, false, false, false, false], [false, false, true, true, false, false]),
  ([true, false, true, true, true, true], [false, true, false, false, false, false], [true, false, true, false, false, false], [true, false, false, true, false, false]),
  ([false, true, true, true, true, true], [true, false, false, false, false, false], [false, true, true, false, false, false], [false, true, false, true, false, false]),
  ([true, true, true, true, true, true], [true, true, false, false, false, false], [true, false, true, false, false, false], [true, false, false, true, false, false])
]

def zero6 : List Bool := [false, false, false, false, false, false]

def checkRow (r : List Bool × List Bool × List Bool × List Bool) : Bool :=
  let w := r.1; let a := r.2.1; let b := r.2.2.1; let c := r.2.2.2
  !dot w a && !dot w b && !dot w c && a.length == 6 && b.length == 6 && c.length == 6 &&
    !(D3 Q zero6 a b c % 4 == 0)

def wit (w : List Bool) : List Bool × List Bool × List Bool :=
  ((witTable.find? (fun r => r.1 == w)).map (fun r => r.2)).getD (zero6, zero6, zero6)

theorem table_ok : ∀ w, w ∈ allVecs 6 → checkRow (w, wit w) = true := by decide

theorem dot_replicate (n : Nat) (a : List Bool) : dot (List.replicate n false) a = false := by
  induction n generalizing a with
  | zero => cases a <;> rfl
  | succ n ih =>
    cases a with
    | nil => rfl
    | cons b as => show xor (false && b) (dot (List.replicate n false) as) = false; rw [ih]; rfl

theorem dot_cons_right (c : List Bool) (b : Bool) (as : List Bool) :
    dot c (b :: as) = xor (getB c 0 && b) (dot c.tail as) := by
  cases c with
  | nil => cases as <;> rfl
  | cons x xs => rfl

theorem getB_tail (c : List Bool) (i : Nat) : getB c.tail i = getB c (i + 1) := by
  cases c <;> simp [getB]

theorem dot_ext : ∀ (a c d : List Bool), (∀ i, i < a.length → getB c i = getB d i) →
    dot c a = dot d a
  | [], c, d, _ => by cases c <;> cases d <;> rfl
  | b :: as, c, d, h => by
    rw [dot_cons_right, dot_cons_right, h 0 (by simp),
      dot_ext as c.tail d.tail (fun i hi => by
        rw [getB_tail, getB_tail]; exact h (i + 1) (by simp; omega))]

theorem mem_allVecs_of_length : ∀ (n : Nat) (v : List Bool), v.length = n → v ∈ allVecs n
  | 0, [], _ => by simp [allVecs]
  | n + 1, b :: v, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [allVecs, List.mem_append, List.mem_map]
    cases b
    · exact Or.inl ⟨v, mem_allVecs_of_length n v h, rfl⟩
    · exact Or.inr ⟨v, mem_allVecs_of_length n v h, rfl⟩

def norm6 (c : List Bool) : List Bool := (c ++ List.replicate 6 false).take 6

theorem norm6_mem (c : List Bool) : norm6 c ∈ allVecs 6 :=
  mem_allVecs_of_length 6 _ (by simp [norm6])

theorem getB_norm6 (c : List Bool) (i : Nat) (hi : i < 6) : getB (norm6 c) i = getB c i := by
  unfold getB norm6
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]
  by_cases h : i < c.length
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right (by omega), List.getElem?_replicate,
      List.getElem?_eq_none (by omega)]
    split <;> simp

theorem dot_norm6 (c a : List Bool) (ha : a.length = 6) : dot c a = dot (norm6 c) a :=
  dot_ext a c (norm6 c) (fun i hi => (getB_norm6 c i (by omega)).symm)

theorem twoCCZ_lower (C : CQ) (hk : C.book.length ≤ 1) :
    ¬ (∀ y, Q y % 4 = cqPhase C y % 4) := by
  intro hrep
  let w := norm6 (match C.book with | [] => [] | l :: _ => l.coef)
  have hrow := table_ok w (norm6_mem _)
  simp only [checkRow, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hrow
  obtain ⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, la⟩, lb⟩, lc⟩, hnd⟩ := hrow
  have fx : ∀ d : List Bool, d.length = 6 → dot w d = false → fixes C.book d = true := by
    intro d hd hw
    match hbook : C.book, hk with
    | [], _ => rfl
    | [l], _ =>
      simp only [w, hbook] at hw
      simp only [fixes, List.all_cons, List.all_nil, Bool.and_true, Bool.not_eq_true']
      rw [dot_norm6 l.coef d hd]; exact hw
  have hdiv := lower_bound Q C hrep zero6 (wit w).1 (wit w).2.1 (wit w).2.2
    (fx _ la ha) (fx _ lb hb) (fx _ lc hc)
  have h0 : D3 Q zero6 (wit w).1 (wit w).2.1 (wit w).2.2 % 4 = 0 := Int.emod_eq_zero_of_dvd hdiv
  rw [h0] at hnd
  exact absurd hnd (by decide)

/-- CERTIFIED MINIMUM: in this comparison class the least k is 2. -/
theorem twoCCZ_min :
    (∃ C : CQ, C.book.length = 2 ∧ ∀ y, Q y % 4 = cqPhase C y % 4) ∧
    (∀ C : CQ, C.book.length ≤ 1 → ¬ (∀ y, Q y % 4 = cqPhase C y % 4)) :=
  ⟨⟨upperCQ, rfl, twoCCZ_upper⟩, twoCCZ_lower⟩

end BookedPhase.MinTwoCCZ
