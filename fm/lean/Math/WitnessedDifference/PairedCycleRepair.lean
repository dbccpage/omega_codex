import WitnessedDifference.ResolvedRepairCapacity

namespace WitnessedDifference.PairedCycleRepair
open CycleRepairWeightBlocks
open CycleL1Minimum (hol)
open Obstruction (sumOver)
open SignedCycleWeightBlocks (cycleCharge)
open ResolvedRepairCapacity (resolvedCapacity scaleClaims)
open OmegaCodex.Core OmegaCodex.Recovery

private def edgeClaims (s : Sector) : List Int := (List.range s.size).map s.claims

private theorem sum_map {E : Type} (es : List E) (f : E → Int) :
    (es.map f).sum = sumOver es f := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [List.map_cons, List.sum_cons, Obstruction.sumOver_cons, ih]

private def pairClaims (a b : Sector) : List Int :=
  (edgeClaims a).flatMap fun x => (edgeClaims b).map fun y => x * y

private theorem claims_nonempty (s : Sector) : edgeClaims s ≠ [] := by
  intro empty
  have size := congrArg List.length empty
  simp [edgeClaims] at size
  have positive := s.light.isLt
  omega

private theorem pair_nonempty (a b : Sector) : pairClaims a b ≠ [] := by
  intro empty
  have rows := List.flatMap_eq_nil_iff.mp empty
  cases ha : edgeClaims a with
  | nil => exact claims_nonempty a ha
  | cons x xs =>
    have gone := rows x (by simp [ha])
    exact claims_nonempty b (List.map_eq_nil_iff.mp gone)

/-- Put one edge for each ordered edge pair into a cycle. Use the product of
    the two lightest prices uniformly on the new cycle. -/
def pairCycle (a b : Sector) : Sector where
  size := (pairClaims a b).length
  claims e := (pairClaims a b).getD e 0
  price _ := a.price a.light.val * b.price b.light.val
  light := ⟨0, List.length_pos_iff.mpr (pair_nonempty a b)⟩
  lightest _ := Nat.le_refl _

private theorem row_sum (x : Int) (ys : List Int) :
    (ys.map fun y => x * y).sum = x * ys.sum := by
  induction ys with
  | nil => simp
  | cons y ys ih => simp [ih, Int.mul_add]

private theorem cell_sum (xs ys : List Int) :
    (xs.flatMap fun x => ys.map fun y => x * y).sum = xs.sum * ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.sum_append, row_sum, ih, Int.add_mul]

private theorem read_cells (cs : List Int) :
    (List.range cs.length).map (fun e => cs.getD e 0) = cs := by
  apply List.ext_getElem (by simp)
  intro i _ inBounds
  rw [List.getElem_map, List.getElem_range]
  simp [List.getD, List.getElem?_eq_getElem inBounds]

theorem paired_circulation_is_product (a b : Sector) :
    hol (pairCycle a b).size (pairCycle a b).claims = hol a.size a.claims * hol b.size b.claims := by
  simp only [hol, ← sum_map]
  change ((List.range (pairClaims a b).length).map (fun e => (pairClaims a b).getD e 0)).sum = _
  rw [read_cells]
  unfold pairClaims
  rw [cell_sum]
  rfl

theorem paired_charge_is_product (a b : Sector) :
    cycleCharge (pairCycle a b) = cycleCharge a * cycleCharge b := by
  unfold cycleCharge
  rw [paired_circulation_is_product]
  change ((a.price a.light.val * b.price b.light.val : Nat) : Int) *
    (hol a.size a.claims * hol b.size b.claims) = _
  rw [Int.natCast_mul]
  ac_rfl

private theorem weight_is_charge_magnitude (s : Sector) : weight s = (cycleCharge s).natAbs := by
  have equality := SignedCycleWeightBlocks.magnitude_recovers_cycle_weights (fun _ : Fin 1 => s)
  simpa only [SignedCycleWeightBlocks.cycleCharges, weights, List.ofFn_succ, List.ofFn_zero,
    List.map_cons, List.map_nil, Function.comp_apply, List.cons.injEq, and_true] using equality.symm

theorem paired_weight_is_product (a b : Sector) :
    weight (pairCycle a b) = weight a * weight b := by
  simp only [weight_is_charge_magnitude, paired_charge_is_product, Int.natAbs_mul]

def matched {n : Nat} (left right : Fin n → Sector) : Fin n → Sector :=
  fun i => pairCycle (left i) (right i)

def matchedCost {n : Nat} (left right : Fin n → Sector) : Int :=
  totalCost (matched left right) (commonPotential (matched left right))

theorem matched_minimum_is_sum_of_products {n : Nat} (left right : Fin n → Sector) :
    (∀ p, matchedCost left right ≤ totalCost (matched left right) p) ∧
      matchedCost left right =
        (List.ofFn fun i => (weight (left i) : Int) * (weight (right i) : Int)).sum := by
  have minimum := simultaneous_minimum (matched left right)
  constructor
  · intro p
    unfold matchedCost
    rw [minimum.2]
    exact minimum.1 p
  · unfold matchedCost totalCost
    simp only [common_potential_attains_each]
    simp only [matched, paired_weight_is_product, Int.natCast_mul]

theorem self_matched_minimum_is_capacity {n : Nat} (sectors : Fin n → Sector) :
    matchedCost sectors sectors = resolvedCapacity sectors := by
  rw [(matched_minimum_is_sum_of_products sectors sectors).2]
  simp only [resolvedCapacity, common_potential_attains_each]

theorem polarized_capacity_is_difference_of_attained_minima
    {n : Nat} (sectors : Fin n → Sector) (u v : Staging (Fin n)) :
    let plus := fun i => scaleClaims (sectors i) (vadd u v i)
    let minus := fun i => scaleClaims (sectors i) (vsub u v i)
    matchedCost plus plus - matchedCost minus minus =
      4 * SectorCapacity.weightedDot (fun _ => 1)
        (fun i => u i * cycleCharge (sectors i)) (fun i => v i * cycleCharge (sectors i)) := by
  dsimp only
  simp only [self_matched_minimum_is_capacity]
  exact ResolvedRepairCapacity.resolved_pairing_is_dot_of_signed_charges sectors u v

private def alignmentFixture (i : Fin 2) : Sector where
  size := 2
  claims e := if e = 0 then 1 else if i = 0 then 1 else -1
  price _ := 1
  light := ⟨0, by decide⟩
  lightest _ := Nat.le_refl 1

theorem matching_changes_the_minimum :
    matchedCost alignmentFixture alignmentFixture = 4 ∧
      matchedCost alignmentFixture (fun i => alignmentFixture (if i = 0 then 1 else 0)) = 0 := by
  decide +kernel

#print axioms paired_circulation_is_product
#print axioms paired_charge_is_product
#print axioms paired_weight_is_product
#print axioms matched_minimum_is_sum_of_products
#print axioms self_matched_minimum_is_capacity
#print axioms polarized_capacity_is_difference_of_attained_minima
#print axioms matching_changes_the_minimum
end WitnessedDifference.PairedCycleRepair
