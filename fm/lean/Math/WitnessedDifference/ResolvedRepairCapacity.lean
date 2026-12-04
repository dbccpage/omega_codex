import WitnessedDifference.SectorCapacity
import WitnessedDifference.SignedCycleWeightBlocks

namespace WitnessedDifference.ResolvedRepairCapacity
open OmegaCodex.Core OmegaCodex.Recovery
open CycleRepairWeightBlocks
open SectorCapacity
open SignedCycleWeightBlocks (cycleCharge cycleCharges magnitude_recovers_cycle_weights)

def scaleClaims (sector : Sector) (k : Int) : Sector :=
  { sector with claims := fun e => k * sector.claims e }

private theorem scaled_charge (sector : Sector) (k : Int) :
    cycleCharge (scaleClaims sector k) = k * cycleCharge sector := by
  unfold cycleCharge scaleClaims CycleL1Minimum.hol
  rw [CycleL1Minimum.sumOver_const_mul, Int.mul_left_comm]

/-- Measure every local minimum at the common attaining potential, then square and sum. -/
def resolvedCapacity {n : Nat} (sectors : Fin n → Sector) : Int :=
  (List.ofFn fun i =>
    let cost := localCost (sectors i) (restrict (commonPotential sectors) i)
    cost * cost).sum

private theorem resolved_eq_charge_squares {n : Nat} (sectors : Fin n → Sector) :
    resolvedCapacity sectors = (cycleCharges sectors |>.map fun c => c * c).sum := by
  unfold resolvedCapacity
  simp only [common_potential_attains_each]
  have pointwise (i : Fin n) : weight (sectors i) = (cycleCharge (sectors i)).natAbs := by
    have same := magnitude_recovers_cycle_weights sectors
    simpa only [cycleCharges, weights, List.map_ofFn, List.getElem?_ofFn, i.isLt,
      dite_true, Function.comp_apply, Option.some.injEq] using
      (congrArg (fun list : List Nat => list[i.val]?) same).symm
  simp only [cycleCharges, List.map_ofFn]
  congr 2
  funext i
  simp only [Function.comp_apply, pointwise, Int.natAbs_mul_self']

theorem resolved_capacity_is_diagonal {n : Nat} (sectors : Fin n → Sector) (u : Staging (Fin n)) :
    resolvedCapacity (fun i => scaleClaims (sectors i) (u i)) =
      diagonal (fun i => cycleCharge (sectors i) * cycleCharge (sectors i)) u := by
  rw [resolved_eq_charge_squares]
  simp only [cycleCharges, List.map_ofFn, diagonal]
  congr 2
  funext i
  simp only [Function.comp_apply, scaled_charge]
  ac_rfl

theorem resolved_capacity_conserves {n : Nat} (sectors : Fin n → Sector) :
    CapacityConservation (fun u => resolvedCapacity (fun i => scaleClaims (sectors i) (u i))) ∧
      IndependentSigns (fun u => resolvedCapacity (fun i => scaleClaims (sectors i) (u i))) := by
  have formula := funext (resolved_capacity_is_diagonal sectors)
  rw [formula]
  exact ⟨diagonal_conserves_capacity _, diagonal_respects_signs _⟩

theorem resolved_pairing_is_dot_of_signed_charges {n : Nat} (sectors : Fin n → Sector)
    (u v : Staging (Fin n)) :
    pol (fun w => resolvedCapacity (fun i => scaleClaims (sectors i) (w i))) u v =
      4 * weightedDot (fun _ => 1)
        (fun i => u i * cycleCharge (sectors i)) (fun i => v i * cycleCharge (sectors i)) := by
  have formula := funext (resolved_capacity_is_diagonal sectors)
  rw [formula]
  rw [polarized_capacity_is_weighted_dot _ (diagonal_conserves_capacity _) (diagonal_respects_signs _)]
  congr 1
  unfold weightedDot
  congr 2
  funext i
  have axisValue {n : Nat} (d : Fin n → Int) (i : Fin n) : diagonal d (axis i) = d i := by
    induction n with
    | zero => exact Fin.elim0 i
    | succ n ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · have zeros (m : Nat) : (List.ofFn fun _ : Fin m => (0 : Int)).sum = 0 := by
          induction m with
          | zero => rfl
          | succ m ih => simp [List.ofFn_succ, ih]
        simp [diagonal, List.ofFn_succ, axis, Fin.succ_ne_zero, zeros]
      · have tailValue := ih (fun k => d k.succ) j
        simpa [diagonal, List.ofFn_succ, List.sum_cons, axis, Ne.symm (Fin.succ_ne_zero j)] using tailValue
  dsimp only
  rw [axisValue, Int.one_mul]
  ac_rfl

theorem capacity_factoring_through_shared_root_total_is_zero
    (cap : Staging (Fin 2) → Int) (law : CapacityConservation cap)
    (decode : Int → Int) (factors : ∀ u, cap u = decode (repairCost u)) :
    ∀ u, cap u = 0 := by
  let first := axis (0 : Fin 2)
  let second := axis (1 : Fin 2)
  have oneA : repairCost first = 1 := by decide +kernel
  have oneB : repairCost second = 1 := by decide +kernel
  have twoA : repairCost (vsmul 2 first) = 2 := by decide +kernel
  have plus : repairCost (vadd first second) = 2 := by decide +kernel
  have minus : repairCost (vsub first second) = 2 := by decide +kernel
  have comparison := law first second
  rw [factors (vadd first second), factors (vsub first second), factors first, factors second,
    plus, minus, oneA, oneB] at comparison
  have doubled : cap (vsmul 2 first) = 4 * cap first := by
    have h := cap_smul_sq law 2 first
    omega
  rw [factors (vsmul 2 first), factors first, twoA, oneA] at doubled
  have firstZero : cap first = 0 := by rw [factors first, oneA]; omega
  have allAxis (t : Int) : cap (vsmul t first) = 0 := by
    have h := cap_smul_sq law t first
    rw [firstZero, Int.mul_zero, Int.mul_zero, Int.mul_zero] at h
    omega
  intro u
  have axisTotal (k : Int) (nonnegative : 0 ≤ k) : repairCost (vsmul k first) = k := by
    unfold repairCost
    rw [(simultaneous_minimum _).2]
    change (((1 * (Obstruction.qabs (k * 1 + (0 + 0))).toNat +
      (1 * (Obstruction.qabs (k * 0 + (0 + 0))).toNat + 0) : Nat) : Int)) = k
    simp [Obstruction.qabs, Int.not_lt.mpr nonnegative, Int.toNat_of_nonneg nonnegative]
  have nonnegative : 0 ≤ repairCost u := by
    unfold repairCost
    rw [(simultaneous_minimum _).2]
    exact Int.natCast_nonneg _
  have zero := allAxis (repairCost u)
  rw [factors (vsmul (repairCost u) first), axisTotal _ nonnegative] at zero
  exact (factors u).trans zero

private def unitCycle : Sector where
  size := 2
  claims e := if e = 0 then 1 else 0
  price _ := 1
  light := ⟨0, by decide⟩
  lightest _ := Nat.le_refl 1

theorem resolved_capacity_distinguishes_equal_totals :
    let axisStage := vsmul 2 (axis (0 : Fin 2))
    let splitStage := vadd (axis (0 : Fin 2)) (axis 1)
    repairCost axisStage = repairCost splitStage ∧
      resolvedCapacity (fun i => scaleClaims unitCycle (axisStage i)) = 4 ∧
      resolvedCapacity (fun i => scaleClaims unitCycle (splitStage i)) = 2 := by
  decide +kernel

#print axioms resolved_capacity_is_diagonal
#print axioms resolved_capacity_conserves
#print axioms resolved_pairing_is_dot_of_signed_charges
#print axioms capacity_factoring_through_shared_root_total_is_zero
#print axioms resolved_capacity_distinguishes_equal_totals
end WitnessedDifference.ResolvedRepairCapacity
