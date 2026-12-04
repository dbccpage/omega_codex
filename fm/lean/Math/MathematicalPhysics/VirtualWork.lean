/-!
# Finite virtual work and optimal continuation

The core checks use types, propositional logic, lists, and integers. Integer
addition and multiplication are terms of the work and cost models.
-/

namespace HamiltonNoether

universe u v w

def Null {X : Type u} {R : Type v} (D : X → X → R) (Z : R → Prop)
    (x y : X) : Prop := Z (D x y)

def Apart {X : Type u} {R : Type v} (D : X → X → R) (Z : R → Prop)
    (x y : X) : Prop := ¬ Null D Z x y

def AllNull {X : Type u} {R : Type v} {V : Type w}
    (D : X → X → R) (Z : R → Prop) (allowed : V → Prop)
    (base : X) (alternative : V → X) : Prop :=
  ∀ v, allowed v → Null D Z base (alternative v)

theorem apart_irrefl {X : Type u} {R : Type v} {D : X → X → R} {Z : R → Prop}
    (diagonal : ∀ x, Null D Z x x) (x : X) : ¬ Apart D Z x x :=
  fun nonzero => nonzero (diagonal x)

theorem witnessed_apart_has_distinct_endpoints
    {X : Type u} {R : Type v} {D : X → X → R} {Z : R → Prop}
    (diagonal : ∀ x, Null D Z x x) {x y : X} (w : Apart D Z x y) : x ≠ y :=
  fun same => w (same ▸ diagonal x)

theorem fiber_collision_precludes_readback
    {X : Type u} {R : Type v} {A : Type w} (report : X → R) (answer : X → A)
    {x y : X} (same : report x = report y) (separated : answer x ≠ answer y) :
    ¬ ∃ decode : R → A, ∀ z, decode (report z) = answer z := by
  rintro ⟨decode, correct⟩
  exact separated ((correct x).symm.trans ((congrArg decode same).trans (correct y)))

def signedDifference (x y : Int) : Int := y - x

def zeroReport (r : Int) : Bool := decide (r = 0)

theorem zero_bit_cannot_read_signed_difference :
    ¬ ∃ decode : Bool → Int, ∀ y : Int,
      decode (zeroReport (signedDifference 0 y)) = signedDifference 0 y :=
  fiber_collision_precludes_readback (fun y => zeroReport (signedDifference 0 y))
    (signedDifference 0) (x := (1 : Int)) (y := (-1 : Int)) (by decide) (by decide)

theorem cocycle_gives_anchored_coordinates {X : Type u}
    (D : X → X → Int) (join : ∀ x y z, D x z = D x y + D y z)
    (origin x y : X) : D x y = D origin y - D origin x := by
  have h := join origin x y
  omega

def work : List Int → List Int → Int
  | r :: rs, v :: vs => r * v + work rs vs
  | _, _ => 0

private theorem work_on_zero_variation (rs : List Int) :
    work rs (List.replicate rs.length 0) = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [List.replicate_succ, work, ih]

/-- The directions are all integer coordinate lists of the same length. -/
def Stationary (rs : List Int) : Prop :=
  ∀ vs : List Int, vs.length = rs.length → work rs vs = 0

theorem stationary_iff_all_residuals_zero (rs : List Int) :
    Stationary rs ↔ ∀ r ∈ rs, r = 0 := by
  induction rs with
  | nil => simp [Stationary, work]
  | cons r rs ih =>
    constructor
    · intro h s mem
      rcases List.mem_cons.mp mem with equal | later
      · subst s
        simpa [work, work_on_zero_variation] using
          h (1 :: List.replicate rs.length 0) (by simp)
      · apply (ih.mp ?_) s later
        intro vs len
        simpa [work] using h (0 :: vs) (by simp [len])
    · intro h vs len
      have head : r = 0 := h r (List.mem_cons_self)
      have tail : Stationary rs := ih.mpr (fun s mem => h s (List.mem_cons_of_mem _ mem))
      cases vs with
      | nil => simp at len
      | cons v vs => simpa [work, head] using tail vs (by simpa using len)

theorem virtual_null_iff_all_residuals_zero (rs : List Int) :
    AllNull signedDifference (· = 0) (fun vs : List Int => vs.length = rs.length)
      0 (work rs) ↔ ∀ r ∈ rs, r = 0 := by
  simpa [AllNull, Null, signedDifference, Stationary] using
    stationary_iff_all_residuals_zero rs

theorem restricted_variation_misses_residual :
    (∀ v : Int, work [1, 0] [0, v] = 0) ∧ ¬ Stationary [1, 0] := by
  constructor
  · intro v
    simp [work]
  · intro h
    exact (by decide : (1 : Int) ≠ 0)
      ((stationary_iff_all_residuals_zero [1, 0]).mp h 1 (by simp))

/-- One node of a two-edge discrete action. The incoming momentum is the
second endpoint slope of the left edge. The outgoing momentum is minus
the first endpoint slope of the right edge. -/
theorem two_edge_momentum_match (incoming outgoing : Int) :
    (∀ v : Int, incoming * v + (-outgoing) * v = 0) ↔ incoming = outgoing := by
  constructor
  · intro h
    have one := h 1
    simp at one
    omega
  · rintro rfl v
    rw [Int.neg_mul]
    omega

def twoEdgeKineticAction (a q b : Int) : Int := (q - a)^2 + (b - q)^2

theorem kinetic_action_change (a q b shift : Int) :
    twoEdgeKineticAction a (q + shift) b - twoEdgeKineticAction a q b =
      (2 * (q - a) - 2 * (b - q)) * shift + 2 * shift^2 := by
  unfold twoEdgeKineticAction
  grind

theorem finite_change_can_detect_a_stationary_variation :
    (∀ v : Int, (2 * (0 - 0) - 2 * (0 - 0)) * v = 0) ∧
      ¬ Null signedDifference (· = 0) (twoEdgeKineticAction 0 0 0)
        (twoEdgeKineticAction 0 1 0) := by
  exact ⟨fun _ => Int.zero_mul _, by
    change (2 : Int) ≠ 0
    decide⟩

/-- An attained least cost among choices satisfying the stated terms. -/
def Best {X : Type u} (allowed : X → Prop) (cost : X → Int) (value : Int) : Prop :=
  (∃ x, allowed x ∧ cost x = value) ∧ ∀ x, allowed x → value ≤ cost x

/-- Bellman composition for one more edge. Each inner optimum is attained on
eligible predecessors and the outer search has an attained optimum. -/
theorem best_append {Q : Type u} {Hist : Q → Type v}
    (eligible : Q → Prop) (ok : (q : Q) → Hist q → Prop)
    (cost : (q : Q) → Hist q → Int) (prior edge : Q → Int) (value : Int)
    (inner : ∀ q, eligible q → Best (ok q) (cost q) (prior q))
    (outer : Best eligible (fun q => prior q + edge q) value) :
    Best (fun h : Sigma Hist => eligible h.1 ∧ ok h.1 h.2)
      (fun h => cost h.1 h.2 + edge h.1) value := by
  constructor
  · obtain ⟨q, hq, hv⟩ := outer.1
    obtain ⟨h, hok, hc⟩ := (inner q hq).1
    exact ⟨⟨q, h⟩, ⟨hq, hok⟩, (congrArg (· + edge q) hc).trans hv⟩
  · rintro ⟨q, h⟩ ⟨hq, hok⟩
    have lowerOuter := outer.2 q hq
    have lowerInner := (inner q hq).2 h hok
    change value ≤ cost q h + edge q
    change value ≤ prior q + edge q at lowerOuter
    omega

#print axioms apart_irrefl
#print axioms witnessed_apart_has_distinct_endpoints
#print axioms fiber_collision_precludes_readback
#print axioms zero_bit_cannot_read_signed_difference
#print axioms cocycle_gives_anchored_coordinates
#print axioms stationary_iff_all_residuals_zero
#print axioms virtual_null_iff_all_residuals_zero
#print axioms restricted_variation_misses_residual
#print axioms two_edge_momentum_match
#print axioms kinetic_action_change
#print axioms finite_change_can_detect_a_stationary_variation
#print axioms best_append

end HamiltonNoether
