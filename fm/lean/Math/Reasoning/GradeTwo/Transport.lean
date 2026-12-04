import ProjectionObstruction.Curvature.CurvedDerivation

namespace Reasoning.GradeTwo.Transport
open Lean.Grind ProjectionObstruction.Curvature

theorem odd_to_even {A : Type u} [AddCommGroup A] (d p : A → A)
    (negMap : ∀ x, d (-x) = -d x) (anti : ∀ x, d (p x) = -p (d x))
    {a} (odd : p a = -a) : p (d a) = d a := by
  have h := anti a
  rw [odd, negMap] at h
  simpa only [AddCommGroup.neg_neg] using congrArg Neg.neg h.symm

theorem zero_at_endpoints {A : Type u} [Semiring A] (g l h r x : A)
    (left : l*g = 1) (right : h*r = 1) : g*x*h = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have eq := congrArg (fun a => l*a*r) hx
    change l * (g*x*h) * r = l * 0 * r at eq
    rw [← Semiring.mul_assoc l, ← Semiring.mul_assoc l, left, Semiring.one_mul,
      Semiring.mul_assoc, right, Semiring.mul_one, Semiring.mul_zero, Semiring.zero_mul] at eq
    exact eq
  · rintro rfl
    rw [Semiring.mul_zero, Semiring.zero_mul]

abbrev FaceTuple (A : Type u) := Fin 4 → A → A

def boundary {A : Type u} [Add A] [Sub A] (T : QuadRestrictionOpCore A)
    (t : Operator1CochainCore A) : FaceTuple A :=
  fun j => match j with
    | 0 => T.delta1_DCB t
    | 1 => T.delta1_DCA t
    | 2 => T.delta1_DBA t
    | 3 => T.delta1_CBA t

def curvature {A : Type u} [Sub A] (T : QuadRestrictionOpCore A) : FaceTuple A :=
  fun j => match j with
    | 0 => T.curvatureDCB
    | 1 => T.curvatureDCA
    | 2 => T.curvatureDBA
    | 3 => T.curvatureCBA

theorem related_zero {A : Type u} [AddCommGroup A] (T : QuadRestrictionOpCore A)
    (allowed : Operator1CochainCore A → Prop) :
    (∃ t, allowed t ∧ ∀ j x, curvature T j x - 0 = boundary T t j x) ↔
    (∃ t, allowed t ∧ ∀ j x, curvature T j x = boundary T t j x) := by
  simp only [AddCommGroup.sub_eq_add_neg, AddCommGroup.neg_zero, AddCommMonoid.add_zero]

def Valid {P : Type u} (lt : P → P → Prop) (x z : P) (n : Nat) (l : List P) :=
  l.length = n ∧ (x :: l ++ [z]).Pairwise lt

def extend {P A : Type} {lt : P → P → Prop} {x z : P} {n}
    [DecidablePred (Valid lt x z n)] (zero : A)
    (f : Subtype (Valid lt x z n) → A) (l : List P) : A :=
  if h : Valid lt x z n l then f ⟨l,h⟩ else zero

theorem restriction_after_extension {P A : Type} {lt : P → P → Prop} {x z : P} {n}
    [DecidablePred (Valid lt x z n)] (zero : A) (f : Subtype (Valid lt x z n) → A) :
    (fun l : Subtype (Valid lt x z n) => extend zero f l.val) = f := by
  funext l
  simp [extend, l.property]

theorem subchain_strict {P : Type u} {lt : P → P → Prop} {x z : P} {l t : List P}
    (strict : (x :: l ++ [z]).Pairwise lt) (sub : t.Sublist l) :
    (x :: t ++ [z]).Pairwise lt :=
  strict.sublist ((sub.append_right [z]).cons_cons x)

theorem flat_iff_composable {A : Type u} [AddCommGroup A] (T : QuadRestrictionOpCore A) :
    (∀ x, T.curvatureCBA x = 0) ↔ (∀ x, T.rBA (T.rCB x) = T.rCA x) := by
  simp only [QuadRestrictionOpCore.curvatureCBA, AddCommGroup.sub_eq_iff, AddCommMonoid.zero_add]

private theorem cancel_faces {A : Type u} [AddCommGroup A] (a b c d e f g h : A) :
    a-b+c-(d-e+f)+(b-e+g)-(c-f+h)-(a-d-(h-g)) = 0 := by
  calc
    _ = (a + -a) + (b + -b) + (c + -c) + (d + -d) + (e + -e) + (f + -f) + (g + -g) + (h + -h) := by
      simp only [AddCommGroup.sub_eq_add_neg, AddCommGroup.neg_add, AddCommGroup.neg_neg,
        AddCommMonoid.add_assoc, AddCommMonoid.add_comm, AddCommMonoid.add_left_comm]
    _ = 0 := by simp only [AddCommGroup.add_neg_cancel, AddCommMonoid.add_zero]

theorem residual_zero {A : Type u} [AddCommGroup A] (T : QuadRestrictionOpCore A)
    (t : Operator1CochainCore A) (addBA : ∀ x y, T.rBA (x+y) = T.rBA x + T.rBA y)
    (subBA : ∀ x y, T.rBA (x-y) = T.rBA x - T.rBA y)
    (subT : ∀ x y, t.tBA (x-y) = t.tBA x - t.tBA y) (x : A) :
    T.delta2_delta1 t x - T.commutatorKT t x = 0 := by
  simp only [QuadRestrictionOpCore.delta2_delta1, QuadRestrictionOpCore.delta2,
    QuadRestrictionOpCore.delta1_DCB, QuadRestrictionOpCore.delta1_DCA,
    QuadRestrictionOpCore.delta1_DBA, QuadRestrictionOpCore.delta1_CBA,
    QuadRestrictionOpCore.commutatorKT, QuadRestrictionOpCore.curvatureDCB,
    QuadRestrictionOpCore.curvatureCBA, addBA, subBA, subT]
  apply cancel_faces

/-- Numerators in the common denominator 2 of the rational projection. -/
def twiceProjection (i j : Fin 3) : Int :=
  if i.val < 2 ∧ j.val < 2 then 1 else if i = 2 ∧ j = 2 then 2 else 0

theorem normalized_projection :
    (∀ i j, 0 ≤ twiceProjection i j) ∧
    (∀ j, twiceProjection 0 j + twiceProjection 1 j + twiceProjection 2 j = 2) ∧
    twiceProjection 0 2 = 0 := by decide

def corner {P : Type u} [DecidableEq P] {F : P → Type v} [(i : P) → Zero (F i)]
    (x : P) (s : (i : P) → F i) (i : P) : F i := if i = x then s i else 0

theorem corner_idempotent {P : Type u} [DecidableEq P] {F : P → Type v}
    [(i : P) → Zero (F i)] (x : P) (s : (i : P) → F i) :
    corner x (corner x s) = corner x s := by
  funext i
  by_cases h : i = x <;> simp [corner,h]

theorem corner_orthogonal {P : Type u} [DecidableEq P] {F : P → Type v}
    [(i : P) → Zero (F i)] {x z : P} (hne : x ≠ z) (s : (i : P) → F i) :
    corner x (corner z s) = fun i => 0 := by
  funext i
  by_cases h : i = x
  · subst i; simp [corner,hne]
  · simp [corner,h]

theorem horizontal_mixed {R : Type u} [Ring R] (f g a b : R) :
    (g+b)*(f+a)-g*f = g*a+b*f+b*a := by
  rw [Semiring.right_distrib, Semiring.left_distrib, Semiring.left_distrib]
  apply AddCommGroup.sub_eq_iff.mpr
  simp only [Semiring.add_assoc, Semiring.add_comm, AddCommMonoid.add_left_comm]

end Reasoning.GradeTwo.Transport
