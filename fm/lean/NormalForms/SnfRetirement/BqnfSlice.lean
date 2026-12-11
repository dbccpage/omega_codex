/-
Boundary-quotient slice retired from the pinned source Atlas module.
Integer cochains on oriented arrows. Lean core only. No Mathlib.
-/
namespace SnfRetirement.BqnfSlice

structure Arrow (V : Type) where
  src : V
  tgt : V

def d0 {V : Type} (α : V → Int) (e : Arrow V) : Int :=
  α e.tgt - α e.src

def residual {V : Type} (α : V → Int) (ω : Arrow V → Int) (e : Arrow V) : Int :=
  ω e - d0 α e

/-- A supplied potential with ω = d0 α leaves a zero repair residual on every arrow. -/
theorem residual_zero_of_exact {V : Type} (α : V → Int) (e : Arrow V) :
    residual α (d0 α) e = 0 := by
  unfold residual
  exact Int.sub_self (d0 α e)

inductive V3 where
  | a
  | b
  | c
  deriving DecidableEq

def circulation (ω : Arrow V3 → Int) : Int :=
  ω ⟨.a, .b⟩ + ω ⟨.b, .c⟩ + ω ⟨.c, .a⟩

theorem circulation_of_coboundary (α : V3 → Int) : circulation (d0 α) = 0 := by
  unfold circulation d0
  dsimp
  omega

/-- A 3-cycle whose circulation is nonzero admits no potential with ω = d0 α on every arrow. -/
theorem nonzero_circulation_rules_out_potential
    (ω : Arrow V3 → Int) (h : circulation ω ≠ 0) (α : V3 → Int) :
    ¬ (∀ e : Arrow V3, residual α ω e = 0) := by
  intro hall
  have arrow_eq : ∀ e : Arrow V3, ω e = d0 α e := by
    intro e
    have hres : ω e - d0 α e = 0 := by
      unfold residual at hall
      exact hall e
    exact (Int.sub_eq_zero).mp hres
  have hcirc : circulation ω = circulation (d0 α) := by
    unfold circulation
    rw [arrow_eq ⟨.a, .b⟩, arrow_eq ⟨.b, .c⟩, arrow_eq ⟨.c, .a⟩]
  rw [circulation_of_coboundary] at hcirc
  exact h hcirc

structure Tri (V : Type) where
  a01 : Arrow V
  a12 : Arrow V
  a20 : Arrow V

def d1 {V : Type} (ω : Arrow V → Int) (t : Tri V) : Int :=
  ω t.a01 + ω t.a12 + ω t.a20

/-- Where a face is declared as a closed oriented boundary, d1 composed with d0 is zero. -/
theorem d1_d0_of_declared_face {V : Type} (α : V → Int) (t : Tri V)
    (h01 : t.a01.tgt = t.a12.src) (h12 : t.a12.tgt = t.a20.src)
    (h20 : t.a20.tgt = t.a01.src) : d1 (d0 α) t = 0 := by
  unfold d1 d0
  rw [h01, h12, h20]
  omega

abbrev Row := String × Int

def groupSum : List Row → String → Int
  | [], _ => 0
  | (g, amount) :: rest, region =>
      (if g = region then amount else 0) + groupSum rest region

theorem groupSum_append (xs ys : List Row) (region : String) :
    groupSum (xs ++ ys) region = groupSum xs region + groupSum ys region := by
  induction xs with
  | nil =>
      change groupSum ys region = 0 + groupSum ys region
      exact (Int.zero_add _).symm
  | cons head tail ih =>
      cases head with
      | mk g amount =>
          simp only [List.cons_append, groupSum, ih]
          exact (Int.add_assoc _ _ _).symm

/-- Appending one integer row agrees with recomputing that group's sum from the resulting list.
This statement does not mention d1 or d0. -/
theorem insert_agrees_with_recomputed_group_sum
    (rows : List Row) (region : String) (amount : Int) :
    groupSum (rows ++ [(region, amount)]) region = groupSum rows region + amount := by
  rw [groupSum_append]
  simp [groupSum]

/-- The same chained face and potential allow two lists with unequal group sums. -/
theorem d1_d0_does_not_determine_group_sum
    (α : V3 → Int) (t : Tri V3)
    (h01 : t.a01.tgt = t.a12.src) (h12 : t.a12.tgt = t.a20.src)
    (h20 : t.a20.tgt = t.a01.src) :
    d1 (d0 α) t = 0 ∧
      groupSum [("North", 0)] "North" ≠ groupSum [("North", 1)] "North" := by
  refine ⟨d1_d0_of_declared_face α t h01 h12 h20, ?_⟩
  unfold groupSum
  decide

end SnfRetirement.BqnfSlice
