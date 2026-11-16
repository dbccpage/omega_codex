import WitnessedDifference.CycleRepairOverlap
import WitnessedDifference.SignedCycleWeightBlocks
import WitnessedDifference.MultiplicityNormalization

namespace WitnessedDifference.RepairMassBridge

open CycleL1Minimum
open Obstruction (qabs sumOver)
open CycleRepairWeightBlocks (Sector localCost weight weights commonPotential)
open SignedCycleWeightBlocks (cycleCharge)
open FiniteHermitianization (Q)

-- A supplied nonempty directed arc. Its last vertex has index size.
structure Arc where
  size : Nat
  claim : Nat → Int
  price : Nat → Nat
  light : Fin size
  lightest : ∀ e : Fin size, price light.val ≤ price e.val

def Arc.charge (a : Arc) : Int := hol a.size a.claim
def Arc.rate (a : Arc) : Int := a.price a.light.val

def Arc.cost (a : Arc) (p : Nat → Int) : Int :=
  sumOver (List.range a.size) (fun e => (a.price e : Int) * qabs (a.claim e - (p (e+1) - p e)))

def Arc.boundaryCost (a : Arc) (z : Int) : Int := a.rate * qabs (a.charge - z)

private def closedClaims (a : Arc) (z : Int) (e : Nat) : Int :=
  if e = a.size then -z else a.claim e

private def closedPrices (a : Arc) (e : Nat) : Int :=
  if e = a.size then a.rate else a.price e

private theorem closed_hol (a : Arc) (z : Int) :
    hol (a.size + 1) (closedClaims a z) = a.charge - z := by
  unfold hol Arc.charge
  rw [sumOver_range_succ]
  have interior : sumOver (List.range a.size) (closedClaims a z) =
      sumOver (List.range a.size) a.claim := by
    apply sumOver_congr
    intro e he
    simp [closedClaims, Nat.ne_of_lt (List.mem_range.mp he)]
  rw [interior]
  simp [closedClaims, Int.sub_eq_add_neg, hol]

private theorem closed_cost (a : Arc) (z : Int) (p : Nat → Int)
    (boundary : p a.size - p 0 = z) :
    cost (a.size+1) (closedPrices a) (closedClaims a z) p = a.cost p := by
  unfold cost Arc.cost
  rw [sumOver_range_succ]
  have integral :
      sumOver (List.range a.size)
          (fun e => closedPrices a e * qabs (closedClaims a z e - cobd (a.size+1) p e)) =
        sumOver (List.range a.size) (fun e => (a.price e : Int) * qabs (a.claim e - (p (e+1) - p e))) := by
    apply sumOver_congr
    intro e he
    have h : e < a.size := List.mem_range.mp he
    simp [closedClaims, closedPrices, Nat.ne_of_lt h, cobd,
      Nat.mod_eq_of_lt (show e+1 < a.size+1 by omega),
      Nat.mod_eq_of_lt (show e < a.size+1 by omega)]
  have last : cobd (a.size+1) p a.size = -z := by
    unfold cobd
    rw [Nat.mod_self, Nat.mod_eq_of_lt (show a.size < a.size+1 by omega)]
    omega
  rw [integral, last]
  simp [closedClaims, qabs]

/-- Every arc potential costs at least the price of its least expensive edge
    times the absolute endpoint defect. -/
theorem arc_boundary_lower (a : Arc) (p : Nat → Int) :
    a.boundaryCost (p a.size - p 0) ≤ a.cost p := by
  let z := p a.size - p 0
  have least (e : Nat) (he : e < a.size+1) : a.rate ≤ closedPrices a e := by
    unfold closedPrices
    split
    · exact Int.le_refl _
    · rename_i ne
      exact Int.ofNat_le.mpr (a.lightest ⟨e, by omega⟩)
  have bounded := cycle_lower_bound (a.size+1) (closedPrices a) (closedClaims a z) a.rate
    (Int.natCast_nonneg _) least p
  rwa [closed_hol, closed_cost a z p rfl] at bounded

/-- Keep the entire endpoint defect on one supplied least expensive real edge. -/
def Arc.potential (a : Arc) (start finish : Int) : Nat → Int :=
  fun e => start + concPot (a.size+1) (closedClaims a (finish-start)) a.light.val e

theorem arc_boundary_attained (a : Arc) (start finish : Int) :
    let p := a.potential start finish
    p 0 = start ∧ p a.size = finish ∧ a.cost p = a.boundaryCost (finish-start) := by
  let z := finish - start
  let q := concPot (a.size+1) (closedClaims a z) a.light.val
  have inside := a.light.isLt
  have q0 : q 0 = 0 := rfl
  have last := concPot_cobd (a.size+1) (closedClaims a z) a.light.val a.size
    (by omega) (by omega)
  have qEnd : q a.size - q 0 = z := by
    change cobd (a.size + 1) q a.size =
      closedClaims a z a.size - (if a.size = a.light.val then hol (a.size+1) (closedClaims a z) else 0) at last
    rw [if_neg (show a.size ≠ a.light.val by omega), Int.sub_zero] at last
    have claim : closedClaims a z a.size = -z := by simp [closedClaims]
    rw [claim] at last
    simp only [cobd, Nat.mod_self, Nat.mod_eq_of_lt (show a.size < a.size+1 by omega)] at last
    omega
  have compact : a.cost (fun e => start + q e) = a.cost q := by
    unfold Arc.cost
    apply sumOver_congr
    intro e _
    rw [show start + q (e+1) - (start + q e) = q (e+1) - q e by omega]
  have attained := cycle_attained (a.size+1) (closedPrices a) (closedClaims a z) a.light.val (by omega)
  change cost _ _ _ q = _ at attained
  rw [closed_cost a z q qEnd, closed_hol] at attained
  simp only [closedPrices, if_neg (Nat.ne_of_lt inside)] at attained
  change start + q 0 = start ∧ start + q a.size = finish ∧
    a.cost (fun e => start + q e) = a.boundaryCost z
  refine ⟨by omega, by omega, ?_⟩
  rw [compact]
  exact attained

-- Each cycle comes with the two nonempty arcs from root to overlap and back.
structure SplitCycle where
  there : Arc
  back : Arc

def SplitCycle.cost (c : SplitCycle) (p q : Nat → Int) : Int := c.there.cost p + c.back.cost q

def SplitCycle.boundaryCost (c : SplitCycle) (z : Int) : Int :=
  c.there.boundaryCost z + c.back.boundaryCost (-z)

def SplitCycle.minimum (c : SplitCycle) : Int :=
  min c.there.rate c.back.rate * qabs (c.there.charge + c.back.charge)

def SplitCycle.boundary (c : SplitCycle) (z : Int) (p q : Nat → Int) : Prop :=
  p 0 = 0 ∧ p c.there.size = z ∧ q 0 = z ∧ q c.back.size = 0

theorem split_boundary_minimum (c : SplitCycle) (z : Int) :
    (∀ p q, c.boundary z p q → c.boundaryCost z ≤ c.cost p q) ∧
    (∃ p q, c.boundary z p q ∧ c.cost p q = c.boundaryCost z) := by
  constructor
  · rintro p q ⟨p0, p1, q0, q1⟩
    have hp := arc_boundary_lower c.there p
    have hq := arc_boundary_lower c.back q
    rw [p0, p1, Int.sub_zero] at hp
    rw [q0, q1, Int.zero_sub] at hq
    exact Int.add_le_add hp hq
  · let p := c.there.potential 0 z
    let q := c.back.potential z 0
    have hp := arc_boundary_attained c.there 0 z
    have hq := arc_boundary_attained c.back z 0
    change p 0 = 0 ∧ p c.there.size = z ∧ c.there.cost p = _ at hp
    change q 0 = z ∧ q c.back.size = 0 ∧ c.back.cost q = _ at hq
    exact ⟨p, q, ⟨hp.1, hp.2.1, hq.1, hq.2.1⟩,
      by simp only [SplitCycle.cost, SplitCycle.boundaryCost, hp.2.2, hq.2.2, Int.sub_zero, Int.zero_sub]⟩


-- A zero-price arc in each direction leaves the overlap value unrestricted.
inductive MinimumInterval where
  | all
  | closed (low high : Int)

def MinimumInterval.Contains (i : MinimumInterval) (z : Int) : Prop :=
  match i with
  | .all => True
  | .closed low high => low ≤ z ∧ z ≤ high

def MinimumInterval.witness : MinimumInterval → MinimumInterval → Option Int
  | .all, .all => some 0
  | .closed low high, .all | .all, .closed low high =>
    if low ≤ high then some low else none
  | .closed l h, .closed l' h' =>
    let lower := max l l'
    if lower ≤ min h h' then some lower else none

def SplitCycle.interval (c : SplitCycle) : MinimumInterval :=
  let r := c.there.rate
  let s := c.back.rate
  let a := c.there.charge
  let b := -c.back.charge
  if r < s then .closed b b
  else if s < r then .closed a a
  else if r = 0 then .all
  else .closed (min a b) (max a b)

private theorem pair_lower {m n x y : Int} (nonnegative : 0 ≤ m) (ordered : m ≤ n) :
    m * qabs (x+y) ≤ m * qabs x + n * qabs y := by
  have triangle := Int.mul_le_mul_of_nonneg_left (qabs_add_le x y) nonnegative
  have right := Int.mul_le_mul_of_nonneg_right ordered (qabs_nonneg y)
  rw [Int.mul_add] at triangle
  omega

private theorem pair_strict {m n x y : Int} (nonnegative : 0 ≤ m) (ordered : m < n) :
    m * qabs x + n * qabs y = m * qabs (x+y) ↔ y = 0 := by
  constructor
  · intro equal
    by_cases equalZero : y = 0
    · exact equalZero
    have ne := equalZero
    have positive : 0 < qabs y := by
      have nonneg := qabs_nonneg y
      have nonzero : qabs y ≠ 0 := fun zero => ne (qabs_eq_zero _ zero)
      omega
    have right := Int.mul_lt_mul_of_pos_right ordered positive
    have triangle := Int.mul_le_mul_of_nonneg_left (qabs_add_le x y) nonnegative
    rw [Int.mul_add] at triangle
    omega
  · rintro rfl
    simp [qabs]

private theorem positive_pair {m x y : Int} (positive : 0 < m) :
    m * qabs x + m * qabs y = m * qabs (x+y) ↔ qabs x + qabs y = qabs (x+y) := by
  rw [← Int.mul_add]
  constructor
  · intro equal
    have triangle := qabs_add_le x y
    by_cases sums : qabs x + qabs y = qabs (x+y)
    · exact sums
    have strict : qabs (x+y) < qabs x + qabs y := by omega
    have contradiction := Int.mul_lt_mul_of_pos_left strict positive
    omega
  · intro equal
    rw [equal]

private theorem qabs_of_nonneg {x : Int} (h : 0 ≤ x) : qabs x = x := by
  unfold qabs
  exact if_neg (by omega)

private theorem qabs_of_nonpos {x : Int} (h : x ≤ 0) : qabs x = -x := by
  by_cases strict : x < 0
  · unfold qabs
    exact if_pos strict
  · have zero : x = 0 := by omega
    subst x
    rfl

private theorem qabs_flip (x : Int) : qabs (-x) = qabs x := by
  rcases Int.le_total 0 x with ge | le
  · rw [qabs_of_nonneg ge, qabs_of_nonpos (by omega), Int.neg_neg]
  · rw [qabs_of_nonpos le, qabs_of_nonneg (by omega)]

private theorem distance_ordered (a b z : Int) (ordered : a ≤ -b) :
    qabs (a-z) + qabs (b+z) = qabs ((a-z)+(b+z)) ↔ a ≤ z ∧ z ≤ -b := by
  rw [qabs_of_nonpos (show (a-z)+(b+z) ≤ 0 by omega)]
  by_cases below : z < a
  · rw [qabs_of_nonneg (show 0 ≤ a-z by omega), qabs_of_nonpos (show b+z ≤ 0 by omega)]
    constructor
    · intro impossible
      omega
    · rintro ⟨impossible,_⟩
      omega
  · by_cases above : -b < z
    · rw [qabs_of_nonpos (show a-z ≤ 0 by omega), qabs_of_nonneg (show 0 ≤ b+z by omega)]
      constructor
      · intro impossible
        omega
      · rintro ⟨_,impossible⟩
        omega
    · rw [qabs_of_nonpos (show a-z ≤ 0 by omega), qabs_of_nonpos (show b+z ≤ 0 by omega)]
      exact ⟨fun _ => ⟨by omega,by omega⟩, fun _ => by omega⟩

private theorem split_distance (a b z : Int) :
    qabs (a-z) + qabs (b+z) = qabs ((a-z)+(b+z)) ↔
      min a (-b) ≤ z ∧ z ≤ max a (-b) := by
  rcases Int.le_total a (-b) with le | ge
  · rw [Int.min_eq_left le, Int.max_eq_right le]
    exact distance_ordered a b z le
  · rw [Int.min_eq_right ge, Int.max_eq_left ge]
    have opposite := distance_ordered (-b) (-a) z (by omega)
    rw [Int.neg_neg, show -b-z = -(b+z) by omega, show -a+z = -(a-z) by omega,
      ← Int.neg_add, qabs_flip, qabs_flip, qabs_flip] at opposite
    rw [Int.add_comm (qabs (b+z)) (qabs (a-z)), Int.add_comm (b+z) (a-z)] at opposite
    exact opposite


theorem split_minimum_lower (c : SplitCycle) (z : Int) :
    c.minimum ≤ c.boundaryCost z := by
  let a := c.there.charge
  let b := c.back.charge
  let r := c.there.rate
  let s := c.back.rate
  have hr : 0 ≤ r := Int.natCast_nonneg _
  have hs : 0 ≤ s := Int.natCast_nonneg _
  change min r s * qabs (a+b) ≤ r * qabs (a-z) + s * qabs (b - -z)
  rw [show b - -z = b + z by omega]
  rcases Int.le_total r s with h | h
  · rw [Int.min_eq_left h, show a+b = (a-z)+(b+z) by omega]
    exact pair_lower hr h
  · rw [Int.min_eq_right h, show a+b = (b+z)+(a-z) by omega, Int.add_comm (r * qabs (a-z)) (s * qabs (b+z))]
    exact pair_lower hs h

theorem split_minimum_interval (c : SplitCycle) (z : Int) :
    c.boundaryCost z = c.minimum ↔ c.interval.Contains z := by
  let a := c.there.charge
  let b := c.back.charge
  let r := c.there.rate
  let s := c.back.rate
  have hr : 0 ≤ r := Int.natCast_nonneg _
  have hs : 0 ≤ s := Int.natCast_nonneg _
  change r * qabs (a-z) + s * qabs (b - -z) = min r s * qabs (a+b) ↔
    (if r < s then MinimumInterval.closed (-b) (-b)
     else if s < r then MinimumInterval.closed a a
     else if r = 0 then MinimumInterval.all
     else MinimumInterval.closed (min a (-b)) (max a (-b))).Contains z
  rw [show b - -z = b + z by omega]
  rcases Int.lt_trichotomy r s with cheap | prices | dear
  · rw [if_pos cheap, Int.min_eq_left (by omega : r ≤ s), show a+b = (a-z)+(b+z) by omega]
    rw [pair_strict hr cheap]
    simp only [MinimumInterval.Contains]
    exact ⟨fun e => ⟨by omega, by omega⟩, fun ⟨lo,hi⟩ => by omega⟩
  · have nlt : ¬ r < s := by omega
    have ngt : ¬ s < r := by omega
    rw [if_neg nlt, if_neg ngt, Int.min_eq_left (by omega : r ≤ s), ← prices]
    by_cases zero : r = 0
    · simp [zero, MinimumInterval.Contains]
    · rw [if_neg zero, show a+b = (a-z)+(b+z) by omega, positive_pair (by omega : 0 < r)]
      exact split_distance _ _ _
  · rw [if_neg (by omega : ¬ r < s), if_pos dear, Int.min_eq_right (by omega : s ≤ r),
      show a+b = (b+z)+(a-z) by omega, Int.add_comm]
    rw [pair_strict hs dear]
    simp only [MinimumInterval.Contains]
    exact ⟨fun e => ⟨by omega, by omega⟩, fun ⟨lo,hi⟩ => by omega⟩

theorem interval_witness_sound (a b : MinimumInterval) (z : Int) (h : a.witness b = some z) :
    a.Contains z ∧ b.Contains z := by
  cases a <;> cases b <;> simp only [MinimumInterval.witness, MinimumInterval.Contains] at h ⊢
  · exact ⟨trivial, trivial⟩
  · split at h
    · rename_i bound
      cases h
      exact ⟨trivial, Int.le_refl _, bound⟩
    · contradiction
  · split at h
    · rename_i bound
      cases h
      exact ⟨⟨Int.le_refl _, bound⟩, trivial⟩
    · contradiction
  · split at h
    · rename_i bound
      cases h
      exact ⟨⟨Int.le_max_left _ _, Int.le_trans bound (Int.min_le_left _ _)⟩,
        Int.le_max_right _ _, Int.le_trans bound (Int.min_le_right _ _)⟩
    · contradiction

theorem interval_witness_exact (a b : MinimumInterval) :
    (a.witness b).isSome = true ↔ ∃ z, a.Contains z ∧ b.Contains z := by
  constructor
  · cases h : a.witness b with
    | none => simp
    | some z => exact fun _ => ⟨z, interval_witness_sound a b z h⟩
  · rintro ⟨z, l, r⟩
    cases a <;> cases b <;> simp only [MinimumInterval.witness, MinimumInterval.Contains] at *
    · rfl
    · rw [if_pos (Int.le_trans r.1 r.2)]
      rfl
    · rw [if_pos (Int.le_trans l.1 l.2)]
      rfl
    · rw [if_pos (Int.le_trans (Int.max_le.mpr ⟨l.1,r.1⟩) (Int.le_min.mpr ⟨l.2,r.2⟩))]
      rfl


def JointAttainment (first second : SplitCycle) : Prop :=
  ∃ z p q p' q', first.boundary z p q ∧ second.boundary z p' q' ∧
    first.cost p q = first.minimum ∧ second.cost p' q' = second.minimum

theorem joint_attainment_iff_intersection (first second : SplitCycle) :
    JointAttainment first second ↔ (first.interval.witness second.interval).isSome = true := by
  rw [interval_witness_exact]
  constructor
  · rintro ⟨z, p, q, p', q', hf, hs, pf, ps⟩
    have bf := (split_boundary_minimum first z).1 p q hf
    have bs := (split_boundary_minimum second z).1 p' q' hs
    rw [pf] at bf
    rw [ps] at bs
    exact ⟨z, (split_minimum_interval first z).mp (Int.le_antisymm bf (split_minimum_lower first z)),
      (split_minimum_interval second z).mp (Int.le_antisymm bs (split_minimum_lower second z))⟩
  · rintro ⟨z, hf, hs⟩
    obtain ⟨p, q, hp, hq⟩ := (split_boundary_minimum first z).2
    obtain ⟨p', q', hp', hq'⟩ := (split_boundary_minimum second z).2
    exact ⟨z, p, q, p', q', hp, hp', hq.trans ((split_minimum_interval first z).mpr hf),
      hq'.trans ((split_minimum_interval second z).mpr hs)⟩


-- A directed cyclic chart may name vertices of any supplied carrier, including a quotient.
def chartPotential {V : Type} (chart : Nat → V) (potential : V → Int) : Nat → Int :=
  potential ∘ chart

def quotientChart {V : Type} (identifications : Setoid V) (chart : Nat → V) :
    Nat → Quotient identifications :=
  fun j => Quotient.mk _ (chart j)

theorem quotient_chart_gauge_preserves_circulation {V : Type} (size : Nat)
    (claims : Nat → Int) (identifications : Setoid V) (chart : Nat → V)
    (potential : Quotient identifications → Int) :
    hol size (fun e => claims e - cobd size
      (chartPotential (quotientChart identifications chart) potential) e) = hol size claims := by
  simp only [hol, sumOver_sub, cobd_sum_zero, Int.sub_zero]

/-- Pullback along any vertex map preserves the cost of the chosen potential.
    An equivalence is the particular case of a relabeling. -/
theorem chart_cost_transport {V W : Type} (map : V → W) (s : Sector)
    (chart : Nat → V) (potential : W → Int) :
    localCost s (chartPotential (map ∘ chart) potential) =
      localCost s (chartPotential chart (potential ∘ map)) := rfl

/-- The readouts survive a gauge shift by a potential pulled back from the glued
    chart. Joint realization of the separate minima still needs compatibility. -/
theorem chart_charge_and_minimum_transport {V W : Type} (map : V → W) (s : Sector)
    (chart : Nat → V) (potential : W → Int) :
    let shifted := CycleRepairWeightBlocks.shifted s (chartPotential (map ∘ chart) potential)
    cycleCharge shifted = cycleCharge s ∧ weight shifted = weight s := by
  simp only [cycleCharge, weight, CycleRepairWeightBlocks.shifted, hol, sumOver_sub,
    cobd_sum_zero, Int.sub_zero, and_self]

open MultiplicityNormalization (total normalize divided_total normalize_total)

private theorem total_append (xs ys : List Q) : total (xs ++ ys) = total xs + total ys := by
  induction xs with
  | nil => exact (Q.zero_add _).symm
  | cons x xs ih =>
    change x + total (xs ++ ys) = (x + total xs) + total ys
    rw [ih, Q.add_assoc]

theorem aggregate_disjoint_total (blocks : List (List Q)) :
    total (blocks.map total) = total blocks.flatten := by
  induction blocks with
  | nil => rfl
  | cons head tail ih =>
    change total head + total (tail.map total) = total (head ++ tail.flatten)
    rw [ih, total_append]

/-- The disjoint blocks partition the input positions. All positions are
    divided by the same total, which must be nonzero for sum-one normalization. -/
theorem aggregate_disjoint_normalization (blocks : List (List Q))
    (nonzero : total blocks.flatten ≠ 0) :
    normalize (blocks.map total) =
      (blocks.map fun block => total (block.map (· / total blocks.flatten))) ∧
      total (normalize (blocks.map total)) = 1 := by
  have same := aggregate_disjoint_total blocks
  constructor
  · simp only [normalize, same, divided_total]
    rw [List.map_map]
    rfl
  · exact normalize_total _ (by simpa only [same] using nonzero)

def fraction (count denominator : Nat) (positive : 0 < denominator) : Q :=
  Q.mk ⟨count, denominator, by omega⟩

private theorem fraction_add (a b denominator : Nat) (positive : 0 < denominator) :
    fraction a denominator positive + fraction b denominator positive =
      fraction (a+b) denominator positive := by
  unfold fraction
  rw [Q.mk_add]
  apply Quotient.sound
  change ((a : Int)*denominator + (b : Int)*denominator)*denominator =
    ((a : Int) + (b : Int)) * ((denominator : Int)*denominator)
  int_ring

theorem common_denominator_total (counts : List Nat) (denominator : Nat)
    (positive : 0 < denominator) :
    total (counts.map (fun n => fraction n denominator positive)) =
      fraction counts.sum denominator positive := by
  induction counts with
  | nil =>
    apply Quotient.sound
    exact (Int.zero_mul _).trans (Int.zero_mul _).symm
  | cons head tail ih =>
    change fraction head denominator positive +
      total (tail.map (fun n => fraction n denominator positive)) =
      fraction (head + tail.sum) denominator positive
    rw [ih, fraction_add]

theorem common_denominator_normalization (counts : List Nat) (denominator : Nat)
    (positive : 0 < denominator) (nonzero : 0 < counts.sum) :
    normalize (counts.map (fun n => fraction n denominator positive)) =
      counts.map (fun n => fraction n counts.sum nonzero) := by
  have hn : fraction counts.sum denominator positive ≠ 0 := by
    intro eq
    have asInt : (counts.sum : Int) = 0 := (Q.mk_eq_zero_iff _).mp eq
    exact (Nat.ne_of_gt nonzero) (Int.ofNat.inj asInt)
  simp only [normalize, common_denominator_total, List.map_map]
  congr 1
  funext entry
  apply (Q.div_eq_iff hn).mpr
  unfold fraction
  rw [Q.mk_mul]
  apply Quotient.sound
  change (entry : Int) * ((counts.sum : Int)*denominator) =
    ((entry : Int)*counts.sum) * denominator
  rw [Int.mul_assoc]

def countSector (count : Nat) : Sector where
  size := 2
  claims e := if e = 0 then count else 0
  price _ := 1
  light := ⟨1, by decide⟩
  lightest _ := Nat.le_refl _

theorem count_sector_exact (count : Nat) : weight (countSector count) = count := by
  simp only [weight, countSector, Nat.one_mul]
  have circulation : hol 2 (fun e => if e = 0 then (count : Int) else 0) = count := by
    simp [hol, show List.range 2 = [0,1] by decide, Obstruction.sumOver_cons, Obstruction.sumOver_nil]
  rw [circulation]
  have nonnegative : ¬ (count : Int) < 0 := by omega
  simp [qabs, nonnegative]

theorem shared_root_realizes_profile {n : Nat} (counts : Fin n → Nat) (denominator : Nat)
    (positive : 0 < denominator) (nonzero : 0 < (List.ofFn counts).sum) :
    let stock := fun i => countSector (counts i)
    let entries := List.ofFn counts
    let blocks := RationalWeightBlocks.lift entries nonzero
    weights stock = entries ∧
    CycleRepairWeightBlocks.totalCost stock (commonPotential stock) = (entries.sum : Int) ∧
    blocks.map RationalWeightBlocks.squareMass =
      normalize (entries.map (fun k => fraction k denominator positive)) ∧
    RationalWeightBlocks.squareMass blocks.flatten = 1 := by
  dsimp only
  let stock := fun i => countSector (counts i)
  let entries := List.ofFn counts
  have matching : weights stock = entries := by
    unfold weights entries
    congr 1
    funext i
    exact count_sector_exact (counts i)
  refine ⟨matching, ?_, ?_, RationalWeightBlocks.normalized _ nonzero⟩
  · change CycleRepairWeightBlocks.totalCost stock (commonPotential stock) = (entries.sum : Int)
    rw [← matching]
    exact (CycleRepairWeightBlocks.simultaneous_minimum stock).2
  · rw [common_denominator_normalization _ _ positive nonzero]
    simp only [RationalWeightBlocks.lift, List.map_map, Function.comp_def]
    congr 1
    funext k
    exact RationalWeightBlocks.block_mass _ nonzero k


private def glueEdges {A : Type} (split : Nat) (left right : Nat → A) (e : Nat) : A :=
  if e < split then left e else right (e-split)

private theorem sum_split (n m : Nat) (f : Nat → Int) :
    sumOver (List.range (n+m)) f =
      sumOver (List.range n) f + sumOver (List.range m) (fun e => f (n+e)) := by
  induction m with
  | zero => simp [Obstruction.sumOver_nil]
  | succ m ih =>
    rw [show n+(m+1) = (n+m)+1 by omega, sumOver_range_succ, sumOver_range_succ, ih]
    omega

private theorem glued_left {A : Type} (split : Nat) (p q : Nat → A) (e : Nat)
    (inside : e < split) : glueEdges split p q e = p e := by
  simp [glueEdges, inside]

private theorem glued_right {A : Type} (split : Nat) (p q : Nat → A) (e : Nat) :
    glueEdges split p q (split+e) = q e := by
  unfold glueEdges
  rw [if_neg (by omega : ¬ split+e < split), show split+e-split = e by omega]

def SplitCycle.cycleSize (c : SplitCycle) : Nat := c.there.size + c.back.size

def SplitCycle.cycleClaims (c : SplitCycle) : Nat → Int :=
  glueEdges c.there.size c.there.claim c.back.claim

def SplitCycle.cyclePrices (c : SplitCycle) : Nat → Nat :=
  glueEdges c.there.size c.there.price c.back.price

def SplitCycle.sector (c : SplitCycle) : Sector where
  size := c.cycleSize
  claims := c.cycleClaims
  price := c.cyclePrices
  light := if c.there.price c.there.light.val ≤ c.back.price c.back.light.val then
    ⟨c.there.light.val, by
      have bound := c.there.light.isLt
      unfold SplitCycle.cycleSize
      omega⟩
    else ⟨c.there.size+c.back.light.val, by
      have bound := c.back.light.isLt
      unfold SplitCycle.cycleSize
      omega⟩
  lightest e := by
    unfold SplitCycle.cyclePrices
    split
    · rename_i prices
      rw [glued_left _ _ _ _ c.there.light.isLt]
      if inside : e.val < c.there.size then
        rw [glued_left _ _ _ _ inside]
        exact c.there.lightest ⟨e.val, inside⟩
      else
        have h : e.val-c.there.size < c.back.size := by
          have bound := e.isLt
          unfold SplitCycle.cycleSize at bound
          omega
        have right : glueEdges c.there.size c.there.price c.back.price e.val =
            c.back.price (e.val-c.there.size) := by
          unfold glueEdges
          rw [if_neg inside]
        rw [right]
        exact Nat.le_trans prices (c.back.lightest ⟨_, h⟩)
    · rename_i prices
      rw [glued_right]
      if inside : e.val < c.there.size then
        rw [glued_left _ _ _ _ inside]
        exact Nat.le_trans (by omega) (c.there.lightest ⟨e.val, inside⟩)
      else
        have h : e.val-c.there.size < c.back.size := by
          have bound := e.isLt
          unfold SplitCycle.cycleSize at bound
          omega
        have right : glueEdges c.there.size c.there.price c.back.price e.val =
            c.back.price (e.val-c.there.size) := by
          unfold glueEdges
          rw [if_neg inside]
        rw [right]
        exact c.back.lightest ⟨_, h⟩

theorem split_circulation (c : SplitCycle) :
    hol c.sector.size c.sector.claims = c.there.charge + c.back.charge := by
  change sumOver (List.range (c.there.size+c.back.size)) c.cycleClaims = _
  rw [sum_split]
  unfold Arc.charge hol
  congr 1
  · apply sumOver_congr
    intro e he
    exact glued_left _ _ _ _ (List.mem_range.mp he)
  · apply sumOver_congr
    intro e _
    exact glued_right _ _ _ _

theorem split_sector_minimum (c : SplitCycle) :
    (weight c.sector : Int) = c.minimum := by
  unfold weight SplitCycle.minimum
  rw [split_circulation, Int.natCast_mul, Int.toNat_of_nonneg (qabs_nonneg _)]
  congr 1
  change (c.cyclePrices c.sector.light.val : Int) = min c.there.rate c.back.rate
  unfold SplitCycle.sector SplitCycle.cyclePrices Arc.rate
  dsimp only
  split
  · rename_i ordered
    rw [glued_left _ _ _ _ c.there.light.isLt, Int.min_eq_left (Int.ofNat_le.mpr ordered)]
  · rename_i reverse
    rw [glued_right, Int.min_eq_right (Int.ofNat_le.mpr (by omega))]

def SplitCycle.gluePotential (c : SplitCycle) (p q : Nat → Int) : Nat → Int :=
  glueEdges c.there.size p q

theorem split_sector_cost (c : SplitCycle) (z : Int) (p q : Nat → Int)
    (boundary : c.boundary z p q) :
    localCost c.sector (c.gluePotential p q) = c.cost p q := by
  obtain ⟨p0, pEnd, q0, qEnd⟩ := boundary
  have lPositive : 0 < c.there.size := Nat.zero_lt_of_lt c.there.light.isLt
  have rPositive : 0 < c.back.size := Nat.zero_lt_of_lt c.back.light.isLt
  let k := c.there.size+c.back.size
  change sumOver (List.range k) (fun e => (c.cyclePrices e : Int) *
    qabs (c.cycleClaims e - cobd k (c.gluePotential p q) e)) = _
  dsimp only [k]
  rw [sum_split]
  unfold SplitCycle.cost Arc.cost
  congr 1
  · apply sumOver_congr
    intro e he
    have h := List.mem_range.mp he
    have pred : e < k := by omega
    have succ : e+1 < k := by omega
    have next : c.gluePotential p q (e+1) = p (e+1) := by
      if inside : e+1 < c.there.size then
        exact glued_left _ _ _ _ inside
      else
        have last : e+1 = c.there.size := by omega
        rw [last, show c.there.size = c.there.size + 0 from rfl]
        change glueEdges c.there.size p q (c.there.size+0) = p c.there.size
        rw [glued_right, pEnd, q0]
    dsimp only [k] at pred succ
    simp only [SplitCycle.cyclePrices, SplitCycle.cycleClaims, glued_left _ _ _ _ h, cobd,
      Nat.mod_eq_of_lt pred, Nat.mod_eq_of_lt succ, next]
    rw [show c.gluePotential p q e = p e from glued_left _ _ _ _ h]
  · apply sumOver_congr
    intro e he
    have h := List.mem_range.mp he
    have pred : c.there.size+e < k := by omega
    have next : c.gluePotential p q ((c.there.size+e+1)%k) = q (e+1) := by
      if inside : e+1 < c.back.size then
        have succ : c.there.size+e+1 < k := by omega
        rw [Nat.mod_eq_of_lt succ, Nat.add_assoc]
        exact glued_right _ _ _ _
      else
        have last : c.there.size+e+1 = k := by omega
        rw [last, Nat.mod_self, show c.gluePotential p q 0 = p 0 from glued_left _ _ _ _ lPositive,
          p0, show e+1 = c.back.size by omega, qEnd]
    dsimp only [k] at pred next
    simp only [SplitCycle.cyclePrices, SplitCycle.cycleClaims, glued_right, cobd,
      Nat.mod_eq_of_lt pred, next]
    rw [show c.gluePotential p q (c.there.size+e) = q e from glued_right _ _ _ _]


private theorem split_from_sector_potential (c : SplitCycle) (u : Nat → Int) :
    ∃ p q, c.boundary (u c.there.size - u 0) p q ∧
      c.cost p q = localCost c.sector u := by
  let p := fun e => u e - u 0
  let q := fun e => if e < c.back.size then u (c.there.size+e) - u 0 else 0
  have backNonempty := Nat.zero_lt_of_lt c.back.light.isLt
  have boundary : c.boundary (u c.there.size-u 0) p q := by
    exact ⟨Int.sub_self _, rfl, by simp [q, backNonempty], by simp [q]⟩
  have edgeGlue (e : Nat) (inside : e < c.cycleSize) :
      c.gluePotential p q e = u e - u 0 := by
    by_cases first : e < c.there.size
    · exact glued_left _ _ _ _ first
    · have right : e-c.there.size < c.back.size := by
        unfold SplitCycle.cycleSize at inside
        omega
      unfold SplitCycle.gluePotential glueEdges q
      rw [if_neg first, if_pos right, show c.there.size+(e-c.there.size) = e by omega]
  have sizePositive : 0 < c.cycleSize := by
    unfold SplitCycle.cycleSize
    omega
  refine ⟨p, q, boundary, (split_sector_cost c _ p q boundary).symm.trans ?_⟩
  unfold localCost cost
  apply sumOver_congr
  intro e _
  have difference : cobd c.sector.size (c.gluePotential p q) e = cobd c.sector.size u e := by
    change cobd c.cycleSize (c.gluePotential p q) e = cobd c.cycleSize u e
    unfold cobd
    rw [edgeGlue _ (Nat.mod_lt _ sizePositive), edgeGlue _ (Nat.mod_lt _ sizePositive)]
    omega
  rw [difference]

/-- The cyclic charts share their root and the displayed overlap vertex. Other
    indexed positions remain separate. Equality on these two vertices is
    exactly the condition needed to glue the two local vertex potentials. -/
theorem sector_joint_attainment_iff_intersection (first second : SplitCycle) :
    (∃ u v : Nat → Int, u 0 = v 0 ∧
      u first.there.size = v second.there.size ∧
      localCost first.sector u = (weight first.sector : Int) ∧
      localCost second.sector v = (weight second.sector : Int)) ↔
      (first.interval.witness second.interval).isSome = true := by
  rw [← joint_attainment_iff_intersection]
  constructor
  · rintro ⟨u,v,root,overlap,fu,fv⟩
    obtain ⟨p,q,hp,costFirst⟩ := split_from_sector_potential first u
    obtain ⟨p',q',hp',costSecond⟩ := split_from_sector_potential second v
    rw [← root, ← overlap] at hp'
    exact ⟨_,p,q,p',q',hp,hp', costFirst.trans (fu.trans (split_sector_minimum first)),
      costSecond.trans (fv.trans (split_sector_minimum second))⟩
  · rintro ⟨z,p,q,p',q',hp,hp',costFirst,costSecond⟩
    have endpoints (c : SplitCycle) (f g : Nat → Int) (bd : c.boundary z f g) :
        c.gluePotential f g 0 = 0 ∧ c.gluePotential f g c.there.size = z := by
      unfold SplitCycle.gluePotential
      refine ⟨(glued_left _ _ _ _ (Nat.zero_lt_of_lt c.there.light.isLt)).trans bd.1, ?_⟩
      exact (glued_right c.there.size f g 0).trans bd.2.2.1
    obtain ⟨r1,z1⟩ := endpoints first p q hp
    obtain ⟨r2,z2⟩ := endpoints second p' q' hp'
    exact ⟨first.gluePotential p q, second.gluePotential p' q', r1.trans r2.symm,
      z1.trans z2.symm,
      (split_sector_cost first z p q hp).trans (costFirst.trans (split_sector_minimum first).symm),
      (split_sector_cost second z p' q' hp').trans (costSecond.trans (split_sector_minimum second).symm)⟩

private def disjointExampleCost (z : Int) : Int :=
  qabs (1-z) + qabs z + qabs (3-z) + qabs (z-2)

theorem reoptimized_pair_minimum :
    (∀ z, 4 ≤ disjointExampleCost z) ∧ disjointExampleCost 1 = 4 := by
  refine ⟨?_, by decide⟩
  intro z
  simp only [disjointExampleCost, qabs]
  split <;> split <;> split <;> split <;> omega

#print axioms arc_boundary_lower
#print axioms arc_boundary_attained
#print axioms split_boundary_minimum
#print axioms split_minimum_lower
#print axioms split_minimum_interval
#print axioms interval_witness_sound
#print axioms interval_witness_exact
#print axioms joint_attainment_iff_intersection
#print axioms quotient_chart_gauge_preserves_circulation
#print axioms chart_cost_transport
#print axioms chart_charge_and_minimum_transport
#print axioms aggregate_disjoint_total
#print axioms aggregate_disjoint_normalization
#print axioms common_denominator_total
#print axioms common_denominator_normalization
#print axioms count_sector_exact
#print axioms shared_root_realizes_profile
#print axioms split_circulation
#print axioms split_sector_minimum
#print axioms split_sector_cost
#print axioms sector_joint_attainment_iff_intersection
#print axioms reoptimized_pair_minimum

end WitnessedDifference.RepairMassBridge
