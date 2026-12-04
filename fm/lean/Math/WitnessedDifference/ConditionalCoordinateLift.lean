import WitnessedDifference.ConstructiveRationalHost
import WitnessedDifference.GaussianWeightWidth
import WitnessedDifference.SignedCycleWeightBlocks
import WitnessedDifference.ReturnPairingBridge

namespace WitnessedDifference.ConditionalCoordinateLift

open Lean.Grind

local instance {F : Type} [CommRing F] : Std.Associative (fun a b : F => a + b) :=
  ⟨Semiring.add_assoc⟩
local instance {F : Type} [CommRing F] : Std.Commutative (fun a b : F => a + b) :=
  ⟨Semiring.add_comm⟩
local instance {F : Type} [CommRing F] : Std.Associative (fun a b : F => a * b) :=
  ⟨Semiring.mul_assoc⟩
local instance {F : Type} [CommRing F] : Std.Commutative (fun a b : F => a * b) :=
  ⟨CommRing.mul_comm⟩

abbrev Coordinate (F : Type) := F × F

def addPair {F : Type} [Add F] (x y : Coordinate F) : Coordinate F :=
  (x.1 + y.1, x.2 + y.2)

def multiply {F : Type} [Add F] [Sub F] [Mul F] (x y : Coordinate F) : Coordinate F :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

def conjugate {F : Type} [Neg F] (x : Coordinate F) : Coordinate F :=
  (x.1, -x.2)

def squaredMass {F : Type} [Add F] [Mul F] (x : Coordinate F) : F :=
  x.1 * x.1 + x.2 * x.2

theorem multiplicative_mass {F : Type} [CommRing F] (x y : Coordinate F) :
    squaredMass (multiply x y) = squaredMass x * squaredMass y := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  simp only [squaredMass, multiply, Ring.sub_eq_add_neg, Semiring.left_distrib,
    Semiring.right_distrib, Ring.neg_mul, Ring.mul_neg, AddCommGroup.neg_add, AddCommGroup.neg_neg]
  have cancelTerms (s p q : F) : s + (-p + p) + (-q + q) = s := by
    rw [Ring.neg_add_cancel p, Ring.neg_add_cancel q, Semiring.add_zero, Semiring.add_zero]
  calc
    _ = (a * a) * (c * c) + (a * a) * (d * d) + (b * b) * (c * c) + (b * b) * (d * d) +
          (-((a * c) * (b * d)) + (a * c) * (b * d)) +
          (-((b * d) * (a * c)) + (b * d) * (a * c)) := by ac_nf <;> ac_rfl
    _ = (a * a) * (c * c) + (a * a) * (d * d) + (b * b) * (c * c) + (b * b) * (d * d) :=
      cancelTerms _ _ _
    _ = _ := by ac_rfl

theorem multiplication_associative {F : Type} [CommRing F] (x y z : Coordinate F) :
    multiply (multiply x y) z = multiply x (multiply y z) := by
  simp only [multiply, Ring.sub_eq_add_neg, Semiring.left_distrib, Semiring.right_distrib,
    Ring.neg_mul, Ring.mul_neg, AddCommGroup.neg_add]
  congr 1 <;> ac_nf <;>
    simp only [AddCommMonoid.add_left_comm, AddCommMonoid.add_comm, AddCommMonoid.add_assoc]

def coordinate {F : Type} [CommRing F] (root : F) (turn : Coordinate F) : Coordinate F :=
  multiply (root, 0) turn

theorem supplied_lift_has_weight {F : Type} [CommRing F]
    (root mass : F) (turn : Coordinate F)
    (root_eq : root * root = mass) (unit : squaredMass turn = 1) :
    squaredMass (coordinate root turn) = mass := by
  rw [coordinate, multiplicative_mass, unit]
  simpa only [squaredMass, Semiring.zero_mul, AddCommMonoid.add_zero, Semiring.mul_one]
    using root_eq

def sectorTotal {F I : Type} [CommRing F] (indices : List I) (w : I → F) : F :=
  (indices.map w).foldr (· + ·) 0

theorem normalized_readout {F I : Type} [Field F] (indices : List I) (w root : I → F)
    (turn : I → Coordinate F)
    (roots : ∀ i, root i * root i = w i / sectorTotal indices w)
    (units : ∀ i, squaredMass (turn i) = 1) :
    indices.map (fun i => squaredMass (coordinate (root i) (turn i))) =
      indices.map (fun i => w i / sectorTotal indices w) := by
  exact List.map_congr_left (fun i _ => supplied_lift_has_weight _ _ _ (roots i) (units i))

theorem normalized_raw_lift_readout {F I : Type} [Field F] (indices : List I) (w root : I → F)
    (turn : I → Coordinate F) (roots : ∀ i, root i * root i = w i)
    (units : ∀ i, squaredMass (turn i) = 1) :
    let readout := fun i => squaredMass (coordinate (root i) (turn i))
    indices.map (fun i => readout i / sectorTotal indices readout) =
      indices.map (fun i => w i / sectorTotal indices w) := by
  have equal : (fun i => squaredMass (coordinate (root i) (turn i))) = w :=
    funext (fun i => supplied_lift_has_weight _ _ _ (roots i) (units i))
  dsimp only
  rw [equal]
  exact List.map_congr_left (fun i _ =>
    congrArg (fun mass => mass / sectorTotal indices w)
      (supplied_lift_has_weight _ _ _ (roots i) (units i)))

private theorem scale_total {F I : Type} [Field F] (indices : List I) (w : I → F) (factor : F) :
    sectorTotal indices (fun i => w i * factor) = sectorTotal indices w * factor := by
  induction indices with
  | nil =>
    change (0 : F) = 0 * factor
    exact (Semiring.zero_mul _).symm
  | cons i tail ih =>
    change w i * factor + sectorTotal tail (fun j => w j * factor) =
      (w i + sectorTotal tail w) * factor
    rw [ih]
    exact (Semiring.right_distrib _ _ _).symm

theorem normalized_total {F I : Type} [Field F] (indices : List I) (w : I → F)
    (nonzero : sectorTotal indices w ≠ 0) :
    sectorTotal indices (fun i => w i / sectorTotal indices w) = 1 := by
  simp only [Field.div_eq_mul_inv]
  rw [scale_total]
  exact Field.mul_inv_cancel nonzero

def pairTotal {F I : Type} [CommRing F] (indices : List I)
    (left right : I → Coordinate F) : Coordinate F :=
  (indices.map (fun i => multiply (conjugate (left i)) (right i))).foldr addPair (0, 0)

private theorem pairTotal_permuted {F I : Type} [CommRing F] {xs ys : List I}
    (p : xs.Perm ys) (left right : I → Coordinate F) :
    pairTotal xs left right = pairTotal ys left right := by
  induction p with
  | nil => rfl
  | cons a _ ih =>
    simp only [pairTotal, List.map_cons, List.foldr_cons] at ih ⊢
    rw [ih]
  | swap a b ls =>
    simp only [pairTotal, List.map_cons, List.foldr_cons, addPair]
    congr 1 <;> ac_rfl
  | trans _ _ first second => exact first.trans second

theorem supplied_permutation_isometry {F I : Type} [CommRing F] (indices : List I)
    (step : I → I) (p : (indices.map step).Perm indices) (left right : I → Coordinate F) :
    pairTotal indices (left ∘ step) (right ∘ step) = pairTotal indices left right := by
  have h := pairTotal_permuted p left right
  simpa only [pairTotal, List.map_map, Function.comp_def] using h

theorem self_pair_is_total_squared_mass {F I : Type} [CommRing F]
    (indices : List I) (state : I → Coordinate F) :
    pairTotal indices state state = (sectorTotal indices (fun i => squaredMass (state i)), 0) := by
  induction indices with
  | nil => rfl
  | cons i tail ih =>
    change addPair (multiply (conjugate (state i)) (state i)) (pairTotal tail state state) =
      (squaredMass (state i) + sectorTotal tail (fun j => squaredMass (state j)), 0)
    rw [ih]
    simp only [addPair, multiply, conjugate, squaredMass, Ring.sub_eq_add_neg,
      Ring.neg_mul, AddCommGroup.neg_neg, AddCommMonoid.add_zero]
    congr 1
    rw [CommRing.mul_comm (state i).2 (state i).1, AddCommMonoid.add_comm]
    exact Ring.neg_add_cancel _

theorem pairing_conjugate_symmetric {F I : Type} [CommRing F]
    (indices : List I) (left right : I → Coordinate F) :
    pairTotal indices left right = conjugate (pairTotal indices right left) := by
  induction indices with
  | nil =>
    change (0, (0 : F)) = (0, -(0 : F))
    exact congrArg (fun x : F => ((0 : F), x)) (AddCommGroup.neg_zero (M := F)).symm
  | cons i tail ih =>
    change addPair (multiply (conjugate (left i)) (right i)) (pairTotal tail left right) =
      conjugate (addPair (multiply (conjugate (right i)) (left i)) (pairTotal tail right left))
    rw [ih]
    simp only [addPair, multiply, conjugate, Ring.sub_eq_add_neg, Ring.neg_mul,
      AddCommGroup.neg_add, AddCommGroup.neg_neg]
    congr 1 <;> ac_rfl

open WitnessedDifference.FiniteHermitianization in
theorem supplied_coordinate_agrees_with_refined_mass (total : Nat) (positive : 0 < total)
    (weight : Nat) (root : Q) (turn : Coordinate Q)
    (square : root * root = Q.mk ⟨weight, total, by omega⟩)
    (unit : squaredMass turn = 1) :
    squaredMass (coordinate root turn) =
      RationalWeightBlocks.squareMass (RationalWeightBlocks.block total positive weight) := by
  rw [RationalWeightBlocks.block_mass]
  exact supplied_lift_has_weight _ _ _ square unit

open WitnessedDifference.FiniteHermitianization
open WitnessedDifference.CycleRepairWeightBlocks
open WitnessedDifference.SignedCycleWeightBlocks

theorem joint_repair_normalized_readout {n : Nat} (sectors : Fin n → Sector)
    (positive : 0 < (weights sectors).sum) (root : Fin n → Q) (turn : Fin n → Coordinate Q)
    (roots : ∀ i, root i * root i = Q.mk ⟨weight (sectors i), (weights sectors).sum, by omega⟩)
    (units : ∀ i, squaredMass (turn i) = 1) :
    (cycleCharges sectors).map Int.natAbs = weights sectors ∧
    (∀ i, localCost (sectors i) (restrict (commonPotential sectors) i) = weight (sectors i)) ∧
    (∀ i, squaredMass (coordinate (root i) (turn i)) =
      RationalWeightBlocks.squareMass
        (RationalWeightBlocks.block (weights sectors).sum positive (weight (sectors i)))) :=
  ⟨magnitude_recovers_cycle_weights sectors, common_potential_attains_each sectors,
   fun i => supplied_coordinate_agrees_with_refined_mass _ positive _ _ _ (roots i) (units i)⟩

open FourReturnRepair (ReturnRow oddCharge)
open OmegaCodex.Core (Staging)

def encodeCharge (z : GaussianIntQuantumReadout.GaussianInt) : Coordinate Q :=
  (Q.ofInt z.re, Q.ofInt z.im)

theorem closed_return_uses_coordinate_quarter_turn {X : Type} {n : Nat}
    (sectors : Fin n → Sector) (step : X → X) (readout : X → Staging (Fin n))
    {x : X} (closes : ReturnOrbit.advance step 4 x = x) (i : Fin n) :
    encodeCharge (oddCharge sectors (ReturnPairingBridge.returnRow step readout (step x)) i) =
      multiply (0, 1) (encodeCharge (oddCharge sectors (ReturnPairingBridge.returnRow step readout x) i)) := by
  rw [ReturnPairingBridge.returnRow_advances_by_turn step readout x closes,
    FourReturnRepair.odd_charge_turn_is_multiplication_by_i]
  simp [encodeCharge, multiply, GaussianIntQuantumReadout.gmul, GaussianIntQuantumReadout.gi,
    Q.zero_mul, Q.one_mul, Q.sub_eq_add_neg, Q.zero_add]
  rfl

end WitnessedDifference.ConditionalCoordinateLift
