import Init.Data.Rat.Lemmas

namespace CochainExactness

/-- Alternating deletion of one vertex, starting with a positive sign. -/
def coboundary {V : Type} (cochain : List V → Rat) : List V → Rat
  | [] => 0
  | v :: rest => cochain rest - coboundary (fun face => cochain (v :: face)) rest

theorem coboundary_sub {V : Type} (f g : List V → Rat) (simplex : List V) :
    coboundary (fun face => f face - g face) simplex =
      coboundary f simplex - coboundary g simplex := by
  induction simplex generalizing f g with
  | nil => simp [coboundary]; grind
  | cons v rest ih =>
    simp only [coboundary]
    rw [ih]
    grind

theorem coboundary_squared {V : Type} (cochain : List V → Rat) (simplex : List V) :
    coboundary (coboundary cochain) simplex = 0 := by
  induction simplex generalizing cochain with
  | nil => rfl
  | cons v rest ih =>
    change coboundary cochain rest - coboundary
      (fun face => cochain face - coboundary (fun tail => cochain (v :: tail)) face) rest = 0
    rw [coboundary_sub, ih]
    grind

theorem nonzero_face_obstructs {V : Type} (cochain : List V → Rat) (simplex : List V)
    (nonzero : coboundary cochain simplex ≠ 0) :
    ¬ ∃ potential : List V → Rat, cochain = coboundary potential := by
  rintro ⟨potential, rfl⟩
  exact nonzero (coboundary_squared potential simplex)

def walkValue {V : Type} (edge : V → V → Rat) (start : V) : List V → Rat
  | [] => 0
  | next :: tail => edge start next + walkValue edge next tail

def Walk {V : Type} (permitted : V → V → Prop) (start : V) : List V → Prop
  | [] => True
  | next :: tail => permitted start next ∧ Walk permitted next tail

theorem exact_walk_value {V : Type} (edge : V → V → Rat) (potential : V → Rat)
    (permitted : V → V → Prop) (start : V) (tail : List V)
    (valid : Walk permitted start tail)
    (exactOnEdges : ∀ u v, permitted u v → edge u v = potential v - potential u) :
    walkValue edge start tail = potential (tail.getLastD start) - potential start := by
  induction tail generalizing start with
  | nil => simp [walkValue]; grind
  | cons v rest ih =>
    rw [walkValue, exactOnEdges _ _ valid.1, ih v valid.2]
    simp only [List.getLastD_cons]
    grind

theorem nonzero_closed_walk_obstructs {V : Type} (edge : V → V → Rat)
    (permitted : V → V → Prop) (start : V) (tail : List V)
    (valid : Walk permitted start tail) (closed : tail.getLastD start = start)
    (nonzero : walkValue edge start tail ≠ 0) :
    ¬ ∃ potential : V → Rat, ∀ u v, permitted u v → edge u v = potential v - potential u := by
  rintro ⟨p, agrees⟩
  have total := exact_walk_value edge p permitted start tail valid agrees
  rw [closed] at total
  apply nonzero
  grind

def edgeValue (u v : Fin 6) : Rat :=
  if u = 3 ∧ v = 4 then 1 else 0

def CycleEdge (u v : Fin 6) : Prop :=
  (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 5) ∨ (u = 3 ∧ v = 5)

def ExampleEdge (u v : Fin 6) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨ CycleEdge u v

def edgeCochain : List (Fin 6) → Rat
  | [u, v] => edgeValue u v
  | _ => 0

theorem closed_nonexact_example :
    coboundary edgeCochain [0, 1, 2] = 0 ∧
    ¬ ∃ potential : Fin 6 → Rat, ∀ u v, ExampleEdge u v →
      edgeValue u v = potential v - potential u := by
  constructor
  · simp [coboundary, edgeCochain, edgeValue]; grind
  · rintro ⟨p, agrees⟩
    have cycleAgrees u v (h : CycleEdge u v) := agrees u v (Or.inr (Or.inr (Or.inr h)))
    have edge34 := cycleAgrees 3 4 (Or.inl ⟨rfl, rfl⟩)
    have edge45 := cycleAgrees 4 5 (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have edge35 := cycleAgrees 3 5 (Or.inr (Or.inr ⟨rfl, rfl⟩))
    simp [edgeValue] at edge34 edge45 edge35
    grind

#print axioms coboundary_sub
#print axioms coboundary_squared
#print axioms nonzero_face_obstructs
#print axioms exact_walk_value
#print axioms nonzero_closed_walk_obstructs
#print axioms closed_nonexact_example

/-- Assemble each oriented face from its delivered time. -/
def deliveredCochain {V : Type} (value : Nat → List V → Rat)
    (schedule : List V → Nat) (face : List V) : Rat :=
  value (schedule face) face

theorem delivered_defect_difference {V : Type} (value : Nat → List V → Rat)
    (schedule : List V → Nat) (live : Nat) (simplex : List V) :
    coboundary (deliveredCochain value schedule) simplex - coboundary (value live) simplex =
      coboundary (fun face => deliveredCochain value schedule face - value live face) simplex :=
  (coboundary_sub (deliveredCochain value schedule) (value live) simplex).symm

theorem closed_reference_defect_iff {V : Type} (reference delivered : List V → Rat)
    (simplex : List V) (closed : coboundary reference simplex = 0) :
    coboundary delivered simplex ≠ 0 ↔
      coboundary (fun face => delivered face - reference face) simplex ≠ 0 := by
  rw [coboundary_sub, closed]
  grind

theorem triangle_face_difference (ref01 ref02 ref12 new01 new02 new12 : Rat) :
    (new12 - new02 + new01) - (ref12 - ref02 + ref01) =
      (new12 - ref12) - (new02 - ref02) + (new01 - ref01) := by
  grind

theorem isolated_triangle_mismatch (ref01 ref02 ref12 new01 : Rat)
    (closed : ref12 - ref02 + ref01 = 0) (changed : new01 ≠ ref01) :
    ref12 - ref02 + new01 ≠ 0 := by
  grind

/-- Positive latency, a held timestamp, and timestamp inversion can all
    deliver an identical cochain when the source is stationary. -/
theorem stationary_delivery {V : Type} (value : List V → Rat) (schedule : List V → Nat)
    (simplex : List V) :
    coboundary (deliveredCochain (fun _ => value) schedule) simplex =
      coboundary value simplex := rfl

def delayedTriangleValue (time : Nat) : List (Fin 3) → Rat
  | [a, _] => if a = 0 then (time : Rat) else 0
  | _ => 0

def triangleDeliveryTime (face : List (Fin 3)) : Nat :=
  if face = [0, 1] ∨ face = [0, 2] then 0 else 1

theorem delayed_triangle_cancels :
    let received := deliveredCochain delayedTriangleValue triangleDeliveryTime
    (received [0, 1] ≠ delayedTriangleValue 1 [0, 1]) ∧
    (received [0, 2] ≠ delayedTriangleValue 1 [0, 2]) ∧
    coboundary (delayedTriangleValue 1) [0, 1, 2] = 0 ∧
    coboundary received [0, 1, 2] = 0 := by
  simp [deliveredCochain, delayedTriangleValue, triangleDeliveryTime, coboundary]
  grind

#print axioms delivered_defect_difference
#print axioms closed_reference_defect_iff
#print axioms triangle_face_difference
#print axioms isolated_triangle_mismatch
#print axioms stationary_delivery
#print axioms delayed_triangle_cancels

def ClosedOn {V : Type} (cochain : List V → Rat) (cells : List (List V)) : Prop :=
  ∀ cell ∈ cells, coboundary cochain cell = 0

theorem closed_on_restriction {V : Type} (cochain : List V → Rat)
    (before after : List (List V)) (closed : ClosedOn cochain before)
    (subset : ∀ cell ∈ after, cell ∈ before) : ClosedOn cochain after :=
  fun cell member => closed cell (subset cell member)

theorem exact_on_every_cell_list {V : Type} (potential : List V → Rat)
    (cells : List (List V)) : ClosedOn (coboundary potential) cells :=
  fun cell _ => coboundary_squared potential cell

theorem rewiring_closure_iff {V : Type} (before after : List (List V))
    (old current : List V → Rat) (closed : ClosedOn old before) :
    ClosedOn current after ↔
      (∀ cell ∈ after, cell ∈ before →
        coboundary (fun face => current face - old face) cell = 0) ∧
      (∀ cell ∈ after, cell ∉ before → coboundary current cell = 0) := by
  classical
  constructor
  · intro good
    refine ⟨?_, fun cell new _ => good cell new⟩
    intro cell new retained
    rw [coboundary_sub, good cell new, closed cell retained]
    grind
  · rintro ⟨retained, added⟩ cell new
    by_cases h : cell ∈ before
    · have zero := retained cell new h
      rw [coboundary_sub, closed cell h] at zero
      grind
    · exact added cell new h

theorem rewiring_fixed_cochain_iff {V : Type} (before after : List (List V))
    (cochain : List V → Rat) (closed : ClosedOn cochain before) :
    ClosedOn cochain after ↔
      ∀ cell ∈ after, cell ∉ before → coboundary cochain cell = 0 := by
  constructor
  · exact fun good cell member _ => good cell member
  · intro added
    refine (rewiring_closure_iff before after cochain cochain closed).mpr ⟨?_, added⟩
    intro cell _ _
    rw [coboundary_sub]
    grind

def rewiringEdge : List (Fin 4) → Rat
  | [u, v] => if u = 1 ∧ v = 3 then 1 else 0
  | _ => 0

theorem rewiring_can_expose_or_preserve :
    ClosedOn rewiringEdge [[0, 1, 2]] ∧
    ClosedOn rewiringEdge [[0, 1, 2], [0, 2, 3]] ∧
    ¬ ClosedOn rewiringEdge [[0, 1, 2], [0, 1, 3]] := by
  have old : coboundary rewiringEdge [0, 1, 2] = 0 := by
    simp [coboundary, rewiringEdge]
    grind
  have good : coboundary rewiringEdge [0, 2, 3] = 0 := by
    simp [coboundary, rewiringEdge]
    grind
  have bad : coboundary rewiringEdge [0, 1, 3] = 1 := by
    simp [coboundary, rewiringEdge]
    grind
  refine ⟨?_, ?_, ?_⟩
  · simpa [ClosedOn] using old
  · intro cell mem
    simp at mem
    rcases mem with rfl | rfl
    · exact old
    · exact good
  · intro closed
    have zero := closed [0, 1, 3] (by simp)
    rw [bad] at zero
    grind

#print axioms closed_on_restriction
#print axioms exact_on_every_cell_list
#print axioms rewiring_closure_iff
#print axioms rewiring_fixed_cochain_iff
#print axioms rewiring_can_expose_or_preserve

end CochainExactness
