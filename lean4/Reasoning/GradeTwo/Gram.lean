import WitnessedDifference.ConstructiveRationalHost

namespace Reasoning.GradeTwo.Gram
open Lean.Grind WitnessedDifference.FiniteHermitianization
open WitnessedDifference.ConstructiveRationalHost

/-- Finite rational row space. The same vector type represents an edge cochain
and an individual row of the face matrix. Only the displayed Euclidean laws enter. -/
structure Geometry (V : Type u) where
  zero : V
  combine : V → Q → V → V  -- x + c*y
  dot : V → V → Q
  symmetric : ∀ a b, dot a b = dot b a
  zero_left : ∀ b, dot zero b = 0
  linear : ∀ a c b y, dot (combine a c b) y = dot a y + c * dot b y
  definite : ∀ a b, dot (combine a (-1) b) (combine a (-1) b) = 0 → a = b

inductive Span {V} (E : Geometry V) (rows : List V) : V → Prop where
  | zero : Span E rows E.zero
  | row {a} : a ∈ rows → Span E rows a
  | combine {a b} : Span E rows a → (c : Q) → Span E rows b → Span E rows (E.combine a c b)

private theorem extendSpan {V} {E : Geometry V} {rows : List V} {a x : V} (h : Span E rows x) :
    Span E (a::rows) x := by
  induction h with
  | zero => exact .zero
  | row mem => exact .row (List.mem_cons_of_mem _ mem)
  | combine _ c _ ih ik => exact .combine ih c ik

private theorem matchSpan {V} {E : Geometry V} {rows : List V} {x y}
    (agrees : ∀ a ∈ rows, E.dot a x = E.dot a y) {v} (h : Span E rows v) :
    E.dot v x = E.dot v y := by
  induction h with
  | zero => simp only [E.zero_left]
  | row mem => exact agrees _ mem
  | combine _ _ _ h k => simp only [E.linear, h, k]

private theorem rightLinear {V} (E : Geometry V) (x a c b) :
    E.dot x (E.combine a c b) = E.dot x a + c * E.dot x b := by
  rw [E.symmetric x, E.linear, E.symmetric a x, E.symmetric b x]

/-- For every edge cochain, a linear combination of the face rows has the
same face evaluations. Its coefficients give a solution using the transpose block of B. -/
theorem gram_feasible {V} (E : Geometry V) (rows : List V) (y : V) :
    ∃ s, Span E rows s ∧ ∀ r ∈ rows, E.dot r s = E.dot r y := by
  induction rows generalizing y with
  | nil => exact ⟨_, .zero, by simp⟩
  | cons a rows ih =>
    obtain ⟨s, hs, sy⟩ := ih y
    obtain ⟨t, ht, ta⟩ := ih a
    let u := E.combine a (-1) t
    have orth (r) (hr : r ∈ rows) : E.dot r u = 0 := by
      dsimp [u]; rw [rightLinear, ta r hr]; rat_ring
    by_cases hzero : E.dot u u = 0
    · have eq := E.definite a t hzero
      exact ⟨s, extendSpan hs, by
        intro r hr
        rcases List.mem_cons.mp hr with h | h
        · subst r; rw [eq]; exact matchSpan sy ht
        · exact sy r h⟩
    · have nt : E.dot a u ≠ 0 := by
        intro bad
        have tu : E.dot t u = 0 := by
          dsimp [u]; rw [rightLinear, matchSpan ta ht]; rat_ring
        apply hzero
        change E.dot (E.combine a (-1) t) u = 0
        rw [E.linear, bad, tu]; decide +kernel
      let c := (E.dot a y - E.dot a s) / E.dot a u
      refine ⟨E.combine s c u, .combine (extendSpan hs) c
        (.combine (.row (by simp)) (-1) (extendSpan ht)), ?_⟩
      intro r hr
      rw [rightLinear]
      rcases List.mem_cons.mp hr with h | h
      · subst r; dsimp [c]; rw [Q.div_mul_cancel nt]; rat_ring
      · rw [orth r h, sy r h]; rat_ring

def dot : {n : Nat} → (Fin n → Q) → (Fin n → Q) → Q
  | 0, _, _ => 0
  | n+1, v, w => v 0 * w 0 + dot (n:=n) (fun i => v i.succ) (fun i => w i.succ)

private theorem symmetric_dot {n} (a b : Fin n → Q) : dot a b = dot b a := by
  induction n with
  | zero => rfl
  | succ _ ih => simp only [dot, ih (fun i => a i.succ) (fun i => b i.succ)]; rat_ring

private theorem linear_dot {n} (a b v : Fin n → Q) (c : Q) :
    dot (fun i => a i + c*b i) v = dot a v + c*dot b v := by
  induction n with
  | zero => simp only [dot]; rat_ring
  | succ _ ih =>
    simp only [dot]
    rw [ih (fun i => a i.succ) (fun i => b i.succ) (fun i => v i.succ)]
    rat_ring

private theorem norm_nonnegative {n} (a : Fin n → Q) : 0 ≤ dot a a := by
  induction n with
  | zero => change (0 : Q) ≤ 0; decide +kernel
  | succ _ ih =>
    have ht := ih (fun i => a i.succ)
    have hh := rat_square_nonnegative (a 0)
    exact Q.add_nonneg hh ht

private theorem definite_dot {n} (a : Fin n → Q) (h : dot a a = 0) :
    ∀ i, a i = 0 := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ _ ih =>
    simp only [dot] at h
    have ht := norm_nonnegative (fun i => a i.succ)
    have hh := rat_square_nonnegative (a 0)
    have tail : dot (fun i => a i.succ) (fun i => a i.succ) = 0 := le_antisymm (by
      have hh' := Lean.Grind.OrderedAdd.add_le_left hh (dot (fun i => a i.succ) (fun i => a i.succ))
      simpa only [Q.zero_add,h] using hh') ht
    have sq := h
    rw [tail, Q.add_zero] at sq
    have head := (Q.mul_eq_zero.mp sq).elim id id
    exact Fin.cases head (ih _ tail)

def rationalRows (n : Nat) : Geometry (Fin n → Q) where
  zero := fun _ => 0
  combine a c b i := a i + c * b i
  dot := dot
  symmetric := symmetric_dot
  zero_left b := by
    induction n with
    | zero => rfl
    | succ _ ih => simp only [dot]; rw [ih]; rat_ring
  linear a c b y := linear_dot a b y c
  definite a b h := by
    funext i
    have eq := definite_dot _ h i
    change a i + (-1)*b i = 0 at eq
    rw [Q.neg_mul,Q.one_mul] at eq
    exact AddCommGroup.sub_eq_zero_iff.mp (by simpa only [Q.sub_eq_add_neg] using eq)

theorem rational_gram_feasible {n} (rows : List (Fin n → Q)) (y : Fin n → Q) :
    ∃ s, Span (rationalRows n) rows s ∧ ∀ r ∈ rows, dot r s = dot r y :=
  gram_feasible (rationalRows n) rows y

/-- Homogeneous solutions translate the particular solution. -/
theorem solution_translate {C A : Type} [IntModule C] [IntModule A] (D : C → A)
    (lin : ∀ x y, D (x-y) = D x - D y) {g g₀ : C} {b : A} (hg : D g₀ = b) :
    D g = b ↔ D (g-g₀) = 0 := by rw [lin,hg,AddCommGroup.sub_eq_iff,AddCommMonoid.zero_add]

end Reasoning.GradeTwo.Gram
