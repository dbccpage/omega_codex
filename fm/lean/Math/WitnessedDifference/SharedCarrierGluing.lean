import WitnessedDifference.FourIntervalGluing

namespace WitnessedDifference.SharedCarrierGluing

open RepairMassBridge
open CycleL1Minimum (sumOver_congr)

def Meets (a b : MinimumInterval) : Prop :=
  ∃ x, a.Contains x ∧ b.Contains x

/-- Either the family imposes no bound, or the greatest lower endpoint
    belongs to every interval. Reflexive pairs require nonempty members. -/
theorem common_interval_witness (xs : List MinimumInterval)
    (pairs : ∀ a ∈ xs, ∀ b ∈ xs, Meets a b) :
    (∀ a ∈ xs, ∀ z, a.Contains z) ∨
      (∃ lo hi, MinimumInterval.closed lo hi ∈ xs ∧ ∀ a ∈ xs, a.Contains lo) := by
  induction xs with
  | nil => exact Or.inl (by simp)
  | cons a xs ih =>
    have tail := ih (fun b hb c hc =>
      pairs b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc))
    cases a with
    | all =>
      rcases tail with hall | ⟨lo, hi, hmember, hcontains⟩
      · left
        intro b hb z
        rcases List.mem_cons.mp hb with rfl | h
        · trivial
        · exact hall b h z
      · right
        refine ⟨lo, hi, List.mem_cons_of_mem _ hmember, ?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl | h
        · trivial
        · exact hcontains b h
    | closed l h =>
      have head : MinimumInterval.closed l h ∈ MinimumInterval.closed l h :: xs := by simp
      obtain ⟨z, hz, _⟩ := pairs _ head _ head
      have valid : l ≤ h := Int.le_trans hz.1 hz.2
      right
      rcases tail with hall | ⟨lo, hi, hmember, hcontains⟩
      · refine ⟨l, h, head, ?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ⟨Int.le_refl _, valid⟩
        · exact hall b hb l
      · have old : MinimumInterval.closed lo hi ∈ MinimumInterval.closed l h :: xs :=
          List.mem_cons_of_mem _ hmember
        rcases Int.le_total l lo with lower | lower
        · obtain ⟨z, hzOld, hzNew⟩ := pairs _ old _ head
          refine ⟨lo, hi, old, ?_⟩
          intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact ⟨lower, Int.le_trans hzOld.1 hzNew.2⟩
          · exact hcontains b hb
        · refine ⟨l, h, head, ?_⟩
          intro b hb
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact ⟨Int.le_refl _, valid⟩
          · cases b with
            | all => trivial
            | closed bLo bHi =>
              obtain ⟨z, hzNew, hzOther⟩ := pairs _ head _ hb
              exact ⟨Int.le_trans (hcontains _ hb').1 lower,
                Int.le_trans hzNew.1 hzOther.2⟩

theorem finite_interval_helly (xs : List MinimumInterval) :
    (∃ z, ∀ a ∈ xs, a.Contains z) ↔
      (∀ a ∈ xs, ∀ b ∈ xs, Meets a b) := by
  constructor
  · rintro ⟨z, hz⟩ a ha b hb
    exact ⟨z, hz a ha, hz b hb⟩
  · intro pairs
    rcases common_interval_witness xs pairs with hall | ⟨lo, _, _, hw⟩
    · exact ⟨0, fun a ha => hall a ha 0⟩
    · exact ⟨lo, hw⟩

def arc (c : SplitCycle) (out : Bool) : Arc :=
  if out then c.there else c.back

/-- The root and overlap are shared. Each strict interior carries its
    own chart and direction, so the carrier contains no further identifications. -/
inductive Vertex {n : Nat} (charts : Fin n → SplitCycle) where
  | root
  | overlap
  | interior (i : Fin n) (out : Bool)
      (k : {k : Nat // 0 < k ∧ k < (arc (charts i) out).size})

def startVertex {n : Nat} {charts : Fin n → SplitCycle} (out : Bool) : Vertex charts :=
  if out then .root else .overlap

def finishVertex {n : Nat} {charts : Fin n → SplitCycle} (out : Bool) : Vertex charts :=
  if out then .overlap else .root

def position {n : Nat} (charts : Fin n → SplitCycle) (i : Fin n) (out : Bool)
    (k : Nat) : Vertex charts :=
  if hk : 0 < k ∧ k < (arc (charts i) out).size then
    .interior i out ⟨k, hk⟩
  else if k = 0 then startVertex out else finishVertex out

def startValue (out : Bool) (z : Int) : Int := if out then 0 else z
def finishValue (out : Bool) (z : Int) : Int := if out then z else 0

def assemble {n : Nat} {charts : Fin n → SplitCycle} (z : Int) : Vertex charts → Int
  | .root => 0
  | .overlap => z
  | .interior i out k =>
    (arc (charts i) out).potential (startValue out z) (finishValue out z) k.val

theorem assembled_at_position {n : Nat} (charts : Fin n → SplitCycle) (z : Int)
    (i : Fin n) (out : Bool) (k : Nat) (hk : k ≤ (arc (charts i) out).size) :
    assemble z (position charts i out k) =
      (arc (charts i) out).potential (startValue out z) (finishValue out z) k := by
  unfold position
  split
  · rfl
  · rename_i outside
    have ends := arc_boundary_attained (arc (charts i) out) (startValue out z) (finishValue out z)
    split
    · next hzero =>
        subst k
        rw [ends.1]
        cases out <;> rfl
    · next hnonzero =>
        have heq : k = (arc (charts i) out).size := Nat.le_antisymm hk
          (Nat.le_of_not_gt (fun hlt => outside ⟨Nat.pos_of_ne_zero hnonzero, hlt⟩))
        rw [heq, ends.2.1]
        cases out <;> rfl

def carrierCost {n : Nat} (charts : Fin n → SplitCycle) (i : Fin n)
    (p : Vertex charts → Int) : Int :=
  (charts i).cost (fun k => p (position charts i true k))
    (fun k => p (position charts i false k))

theorem assembled_cost {n : Nat} (charts : Fin n → SplitCycle)
    (z : Int) (i : Fin n) : carrierCost charts i (assemble z) = (charts i).boundaryCost z := by
  have one (out : Bool) :
      (arc (charts i) out).cost (fun k => assemble z (position charts i out k)) =
        (arc (charts i) out).boundaryCost (finishValue out z - startValue out z) := by
    rw [← (arc_boundary_attained (arc (charts i) out) (startValue out z) (finishValue out z)).2.2]
    unfold Arc.cost
    apply sumOver_congr
    intro e he
    have h := List.mem_range.mp he
    simp only [assembled_at_position charts z i out e (Nat.le_of_lt h),
      assembled_at_position charts z i out (e+1) h]
  unfold carrierCost SplitCycle.cost SplitCycle.boundaryCost
  have there := one true
  have back := one false
  simp [arc, startValue, finishValue] at there back
  rw [there, back]

theorem carrier_minimum_implies_contains {n : Nat} (charts : Fin n → SplitCycle)
    (p : Vertex charts → Int) (root : p .root = 0) (i : Fin n)
    (minimal : carrierCost charts i p = (charts i).minimum) :
    (charts i).interval.Contains (p .overlap) := by
  let c := charts i
  have ht : 0 < c.there.size := Nat.zero_lt_of_lt c.there.light.isLt
  have hb : 0 < c.back.size := Nat.zero_lt_of_lt c.back.light.isLt
  have boundary : c.boundary (p .overlap)
      (fun k => p (position charts i true k)) (fun k => p (position charts i false k)) := by
    unfold SplitCycle.boundary
    simp [position, arc, startVertex, finishVertex, c, Nat.ne_of_gt ht, Nat.ne_of_gt hb, root]
  apply (split_minimum_interval c _).mp
  have lo := split_minimum_lower c (p .overlap)
  have hi := (split_boundary_minimum c (p .overlap)).1 _ _ boundary
  change c.cost _ _ = c.minimum at minimal
  omega

theorem shared_carrier_joint_attainment {n : Nat} (charts : Fin n → SplitCycle) :
    (∃ p : Vertex charts → Int, p .root = 0 ∧
      ∀ i, carrierCost charts i p = (charts i).minimum) ↔
      (∀ i j, JointAttainment (charts i) (charts j)) := by
  constructor
  · rintro ⟨p, hp, all⟩ i j
    apply (joint_attainment_iff_intersection _ _).mpr
    apply (interval_witness_exact _ _).mpr
    exact ⟨p .overlap, carrier_minimum_implies_contains charts p hp i (all i),
      carrier_minimum_implies_contains charts p hp j (all j)⟩
  · intro pairs
    let xs := List.ofFn (fun i => (charts i).interval)
    have contains (i : Fin n) : (charts i).interval ∈ xs :=
      List.mem_ofFn.mpr ⟨i, rfl⟩
    have h : ∀ a ∈ xs, ∀ b ∈ xs, Meets a b := by
      intro a ha b hb
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
      exact (interval_witness_exact _ _).mp
        ((joint_attainment_iff_intersection _ _).mp (pairs i j))
    obtain ⟨z, hz⟩ := (finite_interval_helly xs).mpr h
    refine ⟨assemble z, rfl, fun i => ?_⟩
    exact (assembled_cost charts z i).trans ((split_minimum_interval _ _).mpr (hz _ (contains i)))

open Obstruction (qabs)
open CycleL1Minimum (qabs_add_le qabs_nonneg)

/-- Two unit-price triangles have overlap minimum zero, but they require
    different labels on a further shared vertex. -/
def zeroTriangle (z w : Int) : Int := qabs (-w) + qabs (w - z) + qabs z
def shiftedTriangle (z w : Int) : Int := qabs (1 - w) + qabs (w - z - 1) + qabs z

theorem third_shared_vertex_positive_gap :
    zeroTriangle 0 0 = 0 ∧ shiftedTriangle 0 1 = 0 ∧
    (∀ z w, 2 ≤ zeroTriangle z w + shiftedTriangle z w) ∧
    zeroTriangle 0 0 + shiftedTriangle 0 0 = 2 := by
  refine ⟨by decide, by decide, ?_, by decide⟩
  intro z w
  have first := qabs_add_le w (1 - w)
  have second := qabs_add_le (w - z) (-(w - z - 1))
  have nonneg := qabs_nonneg z
  have flip (x : Int) : qabs (-x) = qabs x := by
    unfold qabs
    split <;> split <;> omega
  rw [show w + (1 - w) = 1 by omega] at first
  rw [show w - z + -(w - z - 1) = 1 by omega, flip] at second
  rw [zeroTriangle, shiftedTriangle, flip]
  have unit : qabs 1 = 1 := rfl
  omega

#print axioms common_interval_witness
#print axioms finite_interval_helly
#print axioms assembled_at_position
#print axioms assembled_cost
#print axioms carrier_minimum_implies_contains
#print axioms shared_carrier_joint_attainment
#print axioms third_shared_vertex_positive_gap

end WitnessedDifference.SharedCarrierGluing
