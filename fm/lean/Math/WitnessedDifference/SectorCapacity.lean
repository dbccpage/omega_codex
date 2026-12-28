import Aleph.«1.2.0.0.68.StagingRecovery»
import WitnessedDifference.CycleRepairWeightBlocks

namespace WitnessedDifference.SectorCapacity
open OmegaCodex.Core OmegaCodex.Recovery

def axis {n : Nat} (i : Fin n) : Staging (Fin n) :=
  fun j => if j = i then 1 else 0

def flip {n : Nat} (i : Fin n) (u : Staging (Fin n)) : Staging (Fin n) :=
  fun j => if j = i then -u j else u j

def IndependentSigns {n : Nat} (cap : Staging (Fin n) → Int) : Prop :=
  ∀ i u, cap (flip i u) = cap u

def diagonal {n : Nat} (d : Fin n → Int) (u : Staging (Fin n)) : Int :=
  (List.ofFn fun i => d i * (u i * u i)).sum

private def dropFirst {n : Nat} (u : Staging (Fin n)) : Staging (Fin (n+1)) :=
  Fin.cases 0 u

private def tailOf {n : Nat} (u : Staging (Fin (n+1))) : Staging (Fin n) := fun i => u i.succ

private theorem first_split {n : Nat} {cap : Staging (Fin (n+1)) → Int}
    (law : CapacityConservation cap) (signs : IndependentSigns cap) (u : Staging (Fin (n+1))) :
    cap u = cap (dropFirst (tailOf u)) + u 0 * (u 0 * cap (axis 0)) := by
  let tail := dropFirst (tailOf u)
  let head := vsmul (u 0) (axis (0 : Fin (n+1)))
  have sum : vadd tail head = u := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [vadd, tail, dropFirst, head, vsmul, axis]
    · simp [vadd, tail, dropFirst, head, vsmul, axis, tailOf, Fin.succ_ne_zero]
  have diff : vsub tail head = flip 0 u := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [vsub, tail, dropFirst, head, vsmul, axis, flip]
    · simp [vsub, tail, dropFirst, head, vsmul, axis, flip, tailOf, Fin.succ_ne_zero]
  have both := law tail head
  rw [sum, diff, signs] at both
  have split : cap u = cap tail + cap head := by omega
  have scaled := cap_smul_sq law (u 0) (axis (0 : Fin (n+1)))
  change 4 * cap head = u 0 * (u 0 * (4 * cap (axis 0))) at scaled
  have reordered : u 0 * (u 0 * (4 * cap (axis 0))) = 4 * (u 0 * (u 0 * cap (axis 0))) := by
    ac_rfl
  rw [reordered] at scaled
  have headValue : cap head = u 0 * (u 0 * cap (axis 0)) := by omega
  rw [split, headValue]

theorem sector_calibration_determines_capacity {n : Nat} (cap : Staging (Fin n) → Int)
    (law : CapacityConservation cap) (signs : IndependentSigns cap) (u : Staging (Fin n)) :
    cap u = diagonal (fun i => cap (axis i)) u := by
  induction n with
  | zero =>
    have zero : u = vzero := by funext i; exact Fin.elim0 i
    rw [zero, cap_vzero law]
    rfl
  | succ n ih =>
    let rest := cap ∘ dropFirst
    have add (a b : Staging (Fin n)) : dropFirst (vadd a b) = vadd (dropFirst a) (dropFirst b) := by
      funext j
      refine Fin.cases ?_ (fun i => ?_) j <;> simp [dropFirst, vadd]
    have sub (a b : Staging (Fin n)) : dropFirst (vsub a b) = vsub (dropFirst a) (dropFirst b) := by
      funext j
      refine Fin.cases ?_ (fun i => ?_) j <;> simp [dropFirst, vsub]
    have restLaw : CapacityConservation rest := by
      intro a b
      simpa only [rest, Function.comp_apply, add, sub] using law (dropFirst a) (dropFirst b)
    have restSigns : IndependentSigns rest := by
      intro i a
      have lifted : dropFirst (flip i a) = flip i.succ (dropFirst a) := by
        funext j
        refine Fin.cases ?_ (fun k => ?_) j <;> simp [dropFirst, flip]
      simpa only [rest, Function.comp_apply, lifted] using signs i.succ (dropFirst a)
    have liftedAxis (i : Fin n) : dropFirst (axis i) = axis i.succ := by
      funext j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp [dropFirst, axis, Ne.symm (Fin.succ_ne_zero i)]
      · simp [dropFirst, axis]
    rw [first_split law signs u]
    change rest (tailOf u) + _ = _
    rw [ih rest restLaw restSigns]
    simp only [diagonal, List.ofFn_succ, List.sum_cons, rest, Function.comp_apply, liftedAxis, tailOf]
    ac_rfl

theorem diagonal_respects_signs {n : Nat} (d : Fin n → Int) : IndependentSigns (diagonal d) := by
  intro i u
  unfold diagonal
  congr 2
  funext j
  by_cases h : j = i <;> simp [flip, h, Int.neg_mul, Int.mul_neg]

theorem diagonal_conserves_capacity {n : Nat} (d : Fin n → Int) :
    CapacityConservation (diagonal d) := by
  intro u v
  induction n with
  | zero => rfl
  | succ n ih =>
    have rest := ih (fun i => d i.succ) (tailOf u) (tailOf v)
    simp only [diagonal, List.ofFn_succ, List.sum_cons, vadd, vsub, tailOf] at rest ⊢
    have head (a b w : Int) :
        w * ((a+b)*(a+b)) + w * ((a-b)*(a-b)) = 2 * (w*(a*a) + w*(b*b)) := by
      simp only [show (2 : Int) = 1 + 1 by decide, Int.mul_add, Int.add_mul, Int.one_mul]
      int_ring
    have h := head (u 0) (v 0) (d 0)
    omega

theorem finite_sign_invariant_capacity_iff_diagonal {n : Nat} (cap : Staging (Fin n) → Int) :
    (CapacityConservation cap ∧ IndependentSigns cap) ↔
      ∀ u, cap u = diagonal (fun i => cap (axis i)) u := by
  constructor
  · rintro ⟨law, signs⟩
    exact sector_calibration_determines_capacity cap law signs
  · intro formula
    have same : cap = diagonal (fun i => cap (axis i)) := funext formula
    have diagonalLaws := And.intro
      (diagonal_conserves_capacity (fun i => cap (axis i)))
      (diagonal_respects_signs (fun i => cap (axis i)))
    rw [← same] at diagonalLaws
    exact diagonalLaws

def weightedDot {n : Nat} (d : Fin n → Int) (u v : Staging (Fin n)) : Int :=
  (List.ofFn fun i => d i * (u i * v i)).sum

theorem polarized_capacity_is_weighted_dot {n : Nat} (cap : Staging (Fin n) → Int)
    (law : CapacityConservation cap) (signs : IndependentSigns cap) (u v : Staging (Fin n)) :
    pol cap u v = 4 * weightedDot (fun i => cap (axis i)) u v := by
  have formula := sector_calibration_determines_capacity cap law signs
  unfold pol
  rw [formula (vadd u v), formula (vsub u v)]
  generalize (fun i => cap (axis i)) = d
  clear formula signs law cap
  induction n with
  | zero => rfl
  | succ n ih =>
    have rest := ih (tailOf u) (tailOf v) (fun i => d i.succ)
    simp only [diagonal, weightedDot, List.ofFn_succ, List.sum_cons, vadd, vsub, tailOf] at rest ⊢
    have head (a b w : Int) :
        w * ((a+b)*(a+b)) - w * ((a-b)*(a-b)) = 4 * (w*(a*b)) := by
      simp only [show (4 : Int) = 1 + 1 + 1 + 1 by decide, Int.add_mul, Int.one_mul]
      int_ring
    have h := head (u 0) (v 0) (d 0)
    omega

open CycleRepairWeightBlocks (Sector totalCost commonPotential simultaneous_minimum)

private def cycle (charge : Int) : Sector where
  size := 2
  claims e := if e = 0 then charge else 0
  price _ := 1
  light := ⟨0, by decide⟩
  lightest _ := Nat.le_refl 1

def repairCost (u : Staging (Fin 2)) : Int :=
  totalCost (cycle ∘ u) (commonPotential (cycle ∘ u))

theorem repair_cost_is_minimum (u : Staging (Fin 2)) :
    ∀ p, repairCost u ≤ totalCost (cycle ∘ u) p := by
  intro p
  unfold repairCost
  rw [(simultaneous_minimum (cycle ∘ u)).2]
  exact (simultaneous_minimum (cycle ∘ u)).1 p

theorem repair_cost_squared_fails_capacity_conservation :
    ¬ CapacityConservation (fun u => repairCost u * repairCost u) := by
  intro law
  have h := law (axis 0) (axis 1)
  have a : repairCost (axis 0) = 1 := by decide +kernel
  have b : repairCost (axis 1) = 1 := by decide +kernel
  have plus : repairCost (vadd (axis 0) (axis 1)) = 2 := by decide +kernel
  have minus : repairCost (vsub (axis 0) (axis 1)) = 2 := by decide +kernel
  dsimp only at h
  rw [a, b, plus, minus] at h
  omega

#print axioms sector_calibration_determines_capacity
#print axioms diagonal_respects_signs
#print axioms diagonal_conserves_capacity
#print axioms finite_sign_invariant_capacity_iff_diagonal
#print axioms polarized_capacity_is_weighted_dot
#print axioms repair_cost_is_minimum
#print axioms repair_cost_squared_fails_capacity_conservation
end WitnessedDifference.SectorCapacity
