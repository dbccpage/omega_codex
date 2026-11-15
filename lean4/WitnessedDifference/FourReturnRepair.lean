import WitnessedDifference.PairedCycleRepair
import WitnessedDifference.GaussianIntQuantumReadout

namespace WitnessedDifference.FourReturnRepair
open OmegaCodex.Core OmegaCodex.Recovery
open CycleRepairWeightBlocks (Sector)
open ResolvedRepairCapacity (resolvedCapacity scaleClaims resolved_capacity_conserves)
open PairedCycleRepair (matchedCost self_matched_minimum_is_capacity)
open SignedCycleWeightBlocks (cycleCharge)
open GaussianIntQuantumReadout (GaussianInt gaussian_ext gi gconj gmul)

structure ReturnRow (A : Type) where
  first : A
  second : A
  third : A
  fourth : A

def turn {A : Type} (r : ReturnRow A) : ReturnRow A :=
  ⟨r.fourth, r.first, r.second, r.third⟩

def reverseOrder {A : Type} (r : ReturnRow A) : ReturnRow A :=
  ⟨r.first, r.fourth, r.third, r.second⟩

def total {S : Type} (r : ReturnRow (Staging S)) : Staging S :=
  vadd (vadd r.first r.third) (vadd r.second r.fourth)

def alternating {S : Type} (r : ReturnRow (Staging S)) : Staging S :=
  vsub (vadd r.first r.third) (vadd r.second r.fourth)

def oddFirst {S : Type} (r : ReturnRow (Staging S)) : Staging S := vsub r.first r.third
def oddSecond {S : Type} (r : ReturnRow (Staging S)) : Staging S := vsub r.second r.fourth

theorem four_returns_cancel {A : Type} (r : ReturnRow A) :
    turn (turn (turn (turn r))) = r := by
  cases r
  rfl

theorem relative_return_is_quarter_turn {S : Type} (r : ReturnRow (Staging S)) :
    oddFirst (turn r) = vneg (oddSecond r) ∧ oddSecond (turn r) = oddFirst r := by
  refine ⟨?_, rfl⟩
  funext i
  change r.fourth i - r.second i = -(r.second i - r.fourth i)
  omega

theorem half_turn_fixed_iff_odd_zero {S : Type} (r : ReturnRow (Staging S)) :
    turn (turn r) = r ↔ oddFirst r = vzero ∧ oddSecond r = vzero := by
  cases r with
  | mk a b c d =>
    change ReturnRow.mk c d a b = ReturnRow.mk a b c d ↔ vsub a c = vzero ∧ vsub b d = vzero
    constructor
    · intro fixed
      have ac := congrArg ReturnRow.first fixed
      have bd := congrArg ReturnRow.second fixed
      change c = a at ac
      change d = b at bd
      subst c
      subst d
      constructor <;> funext i <;> simp [vsub, vzero]
    · rintro ⟨ac, bd⟩
      have sameA : a = c := by
        funext i
        have h := congrFun ac i
        change a i - c i = 0 at h
        omega
      have sameB : b = d := by
        funext i
        have h := congrFun bd i
        change b i - d i = 0 at h
        omega
      subst c
      subst d
      rfl

theorem four_return_parseval {S : Type} {cap : Staging S → Int}
    (law : CapacityConservation cap) (r : ReturnRow (Staging S)) :
    4 * (cap r.first + cap r.second + cap r.third + cap r.fourth) =
      cap (total r) + cap (alternating r) + 2 * (cap (oddFirst r) + cap (oddSecond r)) := by
  have ac := law r.first r.third
  have bd := law r.second r.fourth
  have sums := law (vadd r.first r.third) (vadd r.second r.fourth)
  unfold total alternating oddFirst oddSecond
  omega

theorem odd_return_capacity_is_invariant {S : Type} {cap : Staging S → Int}
    (law : CapacityConservation cap) (r : ReturnRow (Staging S)) :
    cap (oddFirst (turn r)) + cap (oddSecond (turn r)) =
      cap (oddFirst r) + cap (oddSecond r) := by
  rw [(relative_return_is_quarter_turn r).1, (relative_return_is_quarter_turn r).2, cap_vneg law]
  exact Int.add_comm _ _

def pairedReadout {n : Nat} (sectors : Fin n → Sector) (u : Staging (Fin n)) : Int :=
  let scaled := fun i => scaleClaims (sectors i) (u i)
  matchedCost scaled scaled

theorem paired_cycle_minima_obey_four_return_parseval {n : Nat} (sectors : Fin n → Sector)
    (r : ReturnRow (Staging (Fin n))) :
    let cap := pairedReadout sectors
    4 * (cap r.first + cap r.second + cap r.third + cap r.fourth) =
      cap (total r) + cap (alternating r) + 2 * (cap (oddFirst r) + cap (oddSecond r)) := by
  have readout : pairedReadout sectors =
      fun u => resolvedCapacity (fun i => scaleClaims (sectors i) (u i)) :=
    funext fun u => self_matched_minimum_is_capacity _
  dsimp only
  rw [readout]
  exact four_return_parseval (resolved_capacity_conserves sectors).1 r

def oddCharge {n : Nat} (sectors : Fin n → Sector) (r : ReturnRow (Staging (Fin n)))
    (i : Fin n) : GaussianInt :=
  ⟨oddFirst r i * cycleCharge (sectors i), oddSecond r i * cycleCharge (sectors i)⟩

theorem odd_charge_turn_is_multiplication_by_i {n : Nat} (sectors : Fin n → Sector)
    (r : ReturnRow (Staging (Fin n))) (i : Fin n) :
    oddCharge sectors (turn r) i = gmul gi (oddCharge sectors r i) := by
  unfold oddCharge
  rw [(relative_return_is_quarter_turn r).1, (relative_return_is_quarter_turn r).2]
  apply gaussian_ext <;> simp [gmul, gi, vneg, Int.neg_mul]

private theorem polarized_paired_readout {n : Nat} (sectors : Fin n → Sector)
    (u v : Staging (Fin n)) :
    pol (pairedReadout sectors) u v =
      4 * (List.ofFn fun i => (u i * cycleCharge (sectors i)) * (v i * cycleCharge (sectors i))).sum := by
  have value := PairedCycleRepair.polarized_capacity_is_difference_of_attained_minima sectors u v
  simpa only [pairedReadout, pol, SectorCapacity.weightedDot, Int.one_mul] using value

/-- The two components of the pairing, each read by polarizing the attained minima. -/
def oddPairing {n : Nat} (sectors : Fin n → Sector) (r s : ReturnRow (Staging (Fin n))) : GaussianInt :=
  let B := pol (pairedReadout sectors)
  ⟨B (oddFirst r) (oddFirst s) + B (oddSecond r) (oddSecond s),
    B (oddFirst r) (oddSecond s) - B (oddSecond r) (oddFirst s)⟩

private theorem sum_staging_add {n : Nat} (f g : Fin n → Int) :
    (List.ofFn fun i => f i + g i).sum = (List.ofFn f).sum + (List.ofFn g).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.ofFn_succ, List.sum_cons, ih]
    omega

private theorem sum_staging_sub {n : Nat} (f g : Fin n → Int) :
    (List.ofFn fun i => f i - g i).sum = (List.ofFn f).sum - (List.ofFn g).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.ofFn_succ, List.sum_cons, ih]
    omega

theorem odd_pairing_is_scaled_conjugate_dot {n : Nat} (sectors : Fin n → Sector)
    (r s : ReturnRow (Staging (Fin n))) :
    let entries := fun i => gmul (gconj (oddCharge sectors r i)) (oddCharge sectors s i)
    oddPairing sectors r s =
      ⟨4 * (List.ofFn fun i => (entries i).re).sum, 4 * (List.ofFn fun i => (entries i).im).sum⟩ := by
  apply gaussian_ext
  · simp only [oddPairing, polarized_paired_readout, gmul, gconj, oddCharge,
      Int.neg_mul, Int.sub_eq_add_neg, Int.neg_neg, sum_staging_add, Int.mul_add]
  · simp only [oddPairing, polarized_paired_readout, gmul, gconj, oddCharge,
      Int.neg_mul, ← Int.sub_eq_add_neg, sum_staging_sub, Int.mul_sub]

theorem reversal_conjugates_charge_and_preserves_odd_capacity {S : Type}
    {cap : Staging S → Int} (law : CapacityConservation cap) (r : ReturnRow (Staging S)) :
    oddFirst (reverseOrder r) = oddFirst r ∧
      oddSecond (reverseOrder r) = vneg (oddSecond r) ∧
      cap (oddFirst (reverseOrder r)) + cap (oddSecond (reverseOrder r)) =
        cap (oddFirst r) + cap (oddSecond r) := by
  have reverses : oddSecond (reverseOrder r) = vneg (oddSecond r) := by
    funext i
    change r.fourth i - r.second i = -(r.second i - r.fourth i)
    omega
  refine ⟨rfl, reverses, ?_⟩
  rw [reverses, cap_vneg law]
  rfl

theorem reversing_the_return_order_conjugates_odd_pairing {n : Nat}
    (sectors : Fin n → Sector) (r s : ReturnRow (Staging (Fin n))) :
    oddPairing sectors (reverseOrder r) (reverseOrder s) = gconj (oddPairing sectors r s) := by
  have h := (resolved_capacity_conserves sectors).1
  have rSecond := (reversal_conjugates_charge_and_preserves_odd_capacity h r).2.1
  have sSecond := (reversal_conjugates_charge_and_preserves_odd_capacity h s).2.1
  have rFirst : oddFirst (reverseOrder r) = oddFirst r := rfl
  have sFirst : oddFirst (reverseOrder s) = oddFirst s := rfl
  have readout : pairedReadout sectors = fun u => resolvedCapacity
      (fun i => scaleClaims (sectors i) (u i)) :=
    funext fun u => self_matched_minimum_is_capacity _
  have law : CapacityConservation (pairedReadout sectors) := readout.symm ▸ h
  have negRight (u v : Staging (Fin n)) :
      pol (pairedReadout sectors) u (vneg v) = -pol (pairedReadout sectors) u v := by
    rw [pol_symm law u (vneg v), pol_vneg_left law, pol_symm law v u]
  simp only [oddPairing, rFirst, rSecond, sFirst, sSecond, gconj, pol_vneg_left law, negRight,
    Int.neg_neg]
  apply gaussian_ext
  · rfl
  · dsimp only
    omega

private def witnessRow : ReturnRow (Staging (Fin 1)) := ⟨fun _ => 1, fun _ => 0, fun _ => -1, fun _ => 0⟩

theorem four_return_can_retain_an_odd_component :
    oddFirst witnessRow 0 = 2 ∧ oddSecond witnessRow 0 = 0 ∧
      oddFirst (turn witnessRow) 0 = 0 ∧ oddSecond (turn witnessRow) 0 = 2 ∧
      oddFirst (turn (turn witnessRow)) 0 = -2 := by
  decide +kernel

#print axioms four_returns_cancel
#print axioms relative_return_is_quarter_turn
#print axioms half_turn_fixed_iff_odd_zero
#print axioms four_return_parseval
#print axioms odd_return_capacity_is_invariant
#print axioms paired_cycle_minima_obey_four_return_parseval
#print axioms odd_charge_turn_is_multiplication_by_i
#print axioms odd_pairing_is_scaled_conjugate_dot
#print axioms reversal_conjugates_charge_and_preserves_odd_capacity
#print axioms reversing_the_return_order_conjugates_odd_pairing
#print axioms four_return_can_retain_an_odd_component
end WitnessedDifference.FourReturnRepair
