import WitnessedDifference.CountingCost
import WitnessedDifference.CountingFailure

/-!
# The Two Moves and Their Shadows: Reciprocity, Capacity Conservation, and Polar Uniqueness (Slices S7, S8)

Lean 4.33.0 core formalization (zero `placeholders`, zero `Classical.choice`) covering:
- **Slice S7:** Abstract `Comparison` structure over an integer-scaled module with nonnegativity and
  doubling law, `CapacityConservation`, `UpperCapacity`, `Reciprocity`, and `polar`, together with:
  - `upper_implies_law`: upper capacity inequality implies full capacity conservation.
  - `polar_additive`: capacity conservation implies bi-additivity of `polar` (Jordan–von Neumann step).
  - `polar_int_homogeneous`: integer homogeneity `polar (smul n u) v = n * polar u v`.
  - `law_implies_capacity_bound`: discrete integer Cauchy–Schwarz bound `polar u v * polar u v ≤ 16 * (N u * N v)`.
  - `law_implies_reciprocity`: capacity conservation implies symmetry of probe independence (`Reciprocity`).
- **Slice S8:** `polar_is_the_readout`: any symmetric additive pairing recovering `4 * N u` on the diagonal
  is uniquely equal to `polar u v`.
-/

namespace WitnessedDifference.TwoMoves

open WitnessedDifference.CountingFailure

/-- Abstract comparison data: presentations with sector-wise addition, negation, zero,
    integer scaling, and a nonnegative cost map satisfying reversal invariance and doubling. -/
structure Comparison where
  Carrier       : Type
  zero          : Carrier
  add           : Carrier → Carrier → Carrier
  neg           : Carrier → Carrier
  smul          : Int → Carrier → Carrier
  cost          : Carrier → Int
  add_assoc     : ∀ u v w, add (add u v) w = add u (add v w)
  add_comm      : ∀ u v, add u v = add v u
  zero_add      : ∀ u, add zero u = u
  add_zero      : ∀ u, add u zero = u
  add_neg       : ∀ u, add u (neg u) = zero
  neg_add       : ∀ u, add (neg u) u = zero
  neg_neg       : ∀ u, neg (neg u) = u
  neg_add_distr : ∀ u v, neg (add u v) = add (neg u) (neg v)
  smul_zero     : ∀ u, smul 0 u = zero
  smul_one      : ∀ u, smul 1 u = u
  smul_add      : ∀ (a b : Int) u, smul (a + b) u = add (smul a u) (smul b u)
  smul_neg_one  : ∀ u, smul (-1) u = neg u
  cost_zero     : cost zero = 0
  nonneg        : ∀ u, 0 ≤ cost u
  cost_neg      : ∀ u, cost (neg u) = cost u
  double        : ∀ u, cost (add u u) = 2 * cost u

namespace Comparison

variable (c : Comparison)

/-- Squared counting cost `N(u) = cost(u)²`. -/
def N (u : c.Carrier) : Int := c.cost u * c.cost u

/-- Difference of two presentations `u - v = u + (-v)`. -/
def sub (u v : c.Carrier) : c.Carrier := c.add u (c.neg v)

/-- Witness capacity conservation under re-presentation. -/
def CapacityConservation : Prop :=
  ∀ u v, c.N (c.add u v) + c.N (c.sub u v) = 2 * (c.N u + c.N v)

/-- The upper half of the capacity conservation law. -/
def UpperCapacity : Prop :=
  ∀ u v, c.N (c.add u v) + c.N (c.sub u v) ≤ 2 * (c.N u + c.N v)

/-- Presentation-observation reciprocity (symmetry of probe independence in squared cost). -/
def Reciprocity : Prop :=
  ∀ u v, (∀ p q : Int, 0 < q → q * q * c.N u ≤ c.N (c.add (c.smul q u) (c.smul p v)))
       → (∀ p q : Int, 0 < q → q * q * c.N v ≤ c.N (c.add (c.smul q v) (c.smul p u)))

/-- The polarised pairing, four times the derived inner description. -/
def polar (u v : c.Carrier) : Int := c.N (c.add u v) - c.N (c.sub u v)

private theorem N_nonneg (u : c.Carrier) : 0 ≤ c.N u :=
  int_sq_nonneg (c.cost u)

private theorem N_zero : c.N c.zero = 0 := by
  unfold N
  rw [c.cost_zero]
  decide

private theorem N_neg (u : c.Carrier) : c.N (c.neg u) = c.N u := by
  unfold N
  rw [c.cost_neg]

private theorem N_double (u : c.Carrier) : c.N (c.add u u) = 4 * c.N u := by
  unfold N
  rw [c.double u]
  have h : (2 * c.cost u) * (2 * c.cost u) = 4 * (c.cost u * c.cost u) := by
    rw [Int.mul_assoc]
    have h2 : c.cost u * (2 * c.cost u) = 2 * (c.cost u * c.cost u) := by
      rw [← Int.mul_assoc, Int.mul_comm (c.cost u) 2, Int.mul_assoc]
    rw [h2, ← Int.mul_assoc]
    rfl
  exact h

private theorem sub_self (u : c.Carrier) : c.sub u u = c.zero :=
  c.add_neg u

private theorem add_sub_add_sub (u v : c.Carrier) :
    c.add (c.add u v) (c.sub u v) = c.add u u := by
  unfold sub
  rw [c.add_assoc u v (c.add u (c.neg v))]
  rw [← c.add_assoc v u (c.neg v)]
  rw [c.add_comm v u]
  rw [c.add_assoc u v (c.neg v)]
  rw [c.add_neg v, c.add_zero]

private theorem sub_add_sub (u v : c.Carrier) :
    c.sub (c.add u v) (c.sub u v) = c.add v v := by
  unfold sub
  rw [c.neg_add_distr u (c.neg v), c.neg_neg v]
  rw [c.add_comm (c.neg u) v]
  rw [← c.add_assoc (c.add u v) v (c.neg u)]
  rw [c.add_assoc u v v]
  rw [c.add_assoc u (c.add v v) (c.neg u)]
  rw [c.add_comm (c.add v v) (c.neg u)]
  rw [← c.add_assoc u (c.neg u) (c.add v v)]
  rw [c.add_neg u, c.zero_add]

private theorem polar_symm (u v : c.Carrier) : c.polar u v = c.polar v u := by
  unfold polar sub
  rw [c.add_comm u v]
  have hneg : c.add v (c.neg u) = c.neg (c.add u (c.neg v)) := by
    rw [c.neg_add_distr u (c.neg v), c.neg_neg v, c.add_comm]
  rw [hneg, c.N_neg]

private theorem polar_diag (u : c.Carrier) : c.polar u u = 4 * c.N u := by
  unfold polar
  rw [c.N_double u, c.sub_self u, c.N_zero]
  omega

private theorem polar_zero_left (w : c.Carrier) : c.polar c.zero w = 0 := by
  unfold polar sub
  rw [c.zero_add, c.zero_add, c.N_neg]
  omega

private theorem polar_neg_left (u w : c.Carrier) : c.polar (c.neg u) w = - c.polar u w := by
  unfold polar sub
  have h1 : c.add (c.neg u) w = c.neg (c.add u (c.neg w)) := by
    rw [c.neg_add_distr u (c.neg w), c.neg_neg w]
  have h2 : c.add (c.neg u) (c.neg w) = c.neg (c.add u w) := by
    rw [c.neg_add_distr u w]
  rw [h1, h2, c.N_neg, c.N_neg]
  omega

end Comparison

open Comparison

/-! ## Slice S7 — The two moves and their consequences -/

/-- Upper capacity conservation implies full capacity conservation. -/
theorem upper_implies_law (c : Comparison) (h : c.UpperCapacity) : c.CapacityConservation := by
  intro u v
  have h1 := h u v
  have h2 := h (c.add u v) (c.sub u v)
  rw [c.add_sub_add_sub u v, c.sub_add_sub u v, c.N_double u, c.N_double v] at h2
  omega

private theorem add_sub_rearrange_pos (c : Comparison) (u v w : c.Carrier) :
    c.add (c.add u w) v = c.add (c.add u v) w := by
  rw [c.add_assoc u w v, c.add_comm w v, ← c.add_assoc u v w]

private theorem add_sub_rearrange_neg (c : Comparison) (u v w : c.Carrier) :
    c.sub (c.add u w) v = c.add (c.sub u v) w := by
  unfold Comparison.sub
  rw [c.add_assoc u w (c.neg v), c.add_comm w (c.neg v), ← c.add_assoc u (c.neg v) w]

private theorem polar_sum_diff (c : Comparison) (h : c.CapacityConservation)
    (u v w : c.Carrier) :
    c.polar (c.add u v) w + c.polar (c.sub u v) w = 2 * c.polar u w := by
  have hpos := h (c.add u w) v
  have hneg := h (c.sub u w) v
  rw [add_sub_rearrange_pos c u v w, add_sub_rearrange_neg c u v w] at hpos
  have hpos' : c.add (c.sub u w) v = c.sub (c.add u v) w := by
    unfold Comparison.sub
    rw [c.add_assoc u (c.neg w) v, c.add_comm (c.neg w) v, ← c.add_assoc u v (c.neg w)]
  have hneg' : c.sub (c.sub u w) v = c.sub (c.sub u v) w := by
    unfold Comparison.sub
    rw [c.add_assoc u (c.neg w) (c.neg v), c.add_comm (c.neg w) (c.neg v), ← c.add_assoc u (c.neg v) (c.neg w)]
  rw [hpos', hneg'] at hneg
  unfold Comparison.polar
  omega

/-- Capacity conservation implies additivity of the polarised pairing (Jordan–von Neumann step). -/
theorem polar_additive (c : Comparison) (h : c.CapacityConservation) :
    ∀ u v w, c.polar (c.add u v) w = c.polar u w + c.polar v w := by
  intro u v w
  have h1 := polar_sum_diff c h u v w
  have h2 := polar_sum_diff c h v u w
  have hcomm : c.add v u = c.add u v := c.add_comm v u
  have hsub_neg : c.sub v u = c.neg (c.sub u v) := by
    unfold Comparison.sub
    rw [c.neg_add_distr u (c.neg v), c.neg_neg v, c.add_comm]
  rw [hcomm, hsub_neg, c.polar_neg_left (c.sub u v) w] at h2
  omega

theorem polar_additive_right (c : Comparison) (h : c.CapacityConservation)
    (u v w : c.Carrier) :
    c.polar u (c.add v w) = c.polar u v + c.polar u w := by
  rw [c.polar_symm u (c.add v w), polar_additive c h v w u, c.polar_symm v u, c.polar_symm w u]

private theorem polar_nat_homogeneous (c : Comparison) (h : c.CapacityConservation)
    (u v : c.Carrier) :
    ∀ n : Nat, c.polar (c.smul (Int.ofNat n) u) v = Int.ofNat n * c.polar u v
  | 0 => by
    have h0 : Int.ofNat 0 = (0 : Int) := rfl
    rw [h0, c.smul_zero u, c.polar_zero_left v, Int.zero_mul]
  | n + 1 => by
    have ih := polar_nat_homogeneous c h u v n
    have hcast : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl
    rw [hcast, c.smul_add (Int.ofNat n) 1 u, c.smul_one u]
    rw [polar_additive c h (c.smul (Int.ofNat n) u) u v, ih]
    rw [Int.add_mul, Int.one_mul]

/-- Capacity conservation implies integer homogeneity of the polarised pairing. -/
theorem polar_int_homogeneous (c : Comparison) (h : c.CapacityConservation) :
    ∀ (n : Int) (u v : c.Carrier), c.polar (c.smul n u) v = n * c.polar u v := by
  intro n u v
  cases n with
  | ofNat k =>
    exact polar_nat_homogeneous c h u v k
  | negSucc k =>
    have hneg : Int.negSucc k = - Int.ofNat (k + 1) := rfl
    have hsum : Int.negSucc k + Int.ofNat (k + 1) = 0 := by omega
    have hadd := c.smul_add (Int.negSucc k) (Int.ofNat (k + 1)) u
    rw [hsum, c.smul_zero u] at hadd
    have hp := polar_additive c h (c.smul (Int.negSucc k) u) (c.smul (Int.ofNat (k + 1)) u) v
    rw [← hadd, c.polar_zero_left v] at hp
    have hnat := polar_nat_homogeneous c h u v (k + 1)
    rw [hnat] at hp
    have hmul : Int.negSucc k * c.polar u v = - (Int.ofNat (k + 1) * c.polar u v) := by
      rw [hneg, Int.neg_mul]
    omega

theorem polar_int_homogeneous_right (c : Comparison) (h : c.CapacityConservation)
    (n : Int) (u v : c.Carrier) :
    c.polar u (c.smul n v) = n * c.polar u v := by
  rw [c.polar_symm u (c.smul n v), polar_int_homogeneous c h n v u, c.polar_symm v u]

/-- Quadratic expansion of `4 * N(q • u + p • v)` via the polarised pairing. -/
theorem four_N_linear_comb (c : Comparison) (h : c.CapacityConservation)
    (u v : c.Carrier) (q p : Int) :
    4 * c.N (c.add (c.smul q u) (c.smul p v)) =
      q * (q * (4 * c.N u)) + 2 * (q * (p * c.polar u v)) + p * (p * (4 * c.N v)) := by
  have hd := c.polar_diag (c.add (c.smul q u) (c.smul p v))
  rw [polar_additive c h (c.smul q u) (c.smul p v)] at hd
  rw [polar_additive_right c h (c.smul q u) (c.smul q u) (c.smul p v)] at hd
  rw [polar_additive_right c h (c.smul p v) (c.smul q u) (c.smul p v)] at hd
  rw [polar_int_homogeneous c h q u (c.smul q u)] at hd
  rw [polar_int_homogeneous_right c h q u u] at hd
  rw [polar_int_homogeneous c h q u (c.smul p v)] at hd
  rw [polar_int_homogeneous_right c h p u v] at hd
  rw [polar_int_homogeneous c h p v (c.smul q u)] at hd
  rw [polar_int_homogeneous_right c h q v u] at hd
  rw [polar_int_homogeneous c h p v (c.smul p v)] at hd
  rw [polar_int_homogeneous_right c h p v v] at hd
  rw [c.polar_diag u, c.polar_diag v, c.polar_symm v u] at hd
  have hpq : p * (q * c.polar u v) = q * (p * c.polar u v) := by
    rw [← Int.mul_assoc, Int.mul_comm p q, Int.mul_assoc]
  rw [hpq] at hd
  omega

/-- Discrete integer Cauchy–Schwarz capacity bound: `polar(u, v)² ≤ 16 * N(u) * N(v)`. -/
theorem law_implies_capacity_bound (c : Comparison) (h : c.CapacityConservation) :
    ∀ u v, c.polar u v * c.polar u v ≤ 16 * (c.N u * c.N v) := by
  intro u v
  have hA : 0 ≤ c.N u := c.N_nonneg u
  have hB : 0 ≤ c.N v := c.N_nonneg v
  if hA0 : c.N u = 0 then
    have hnn := c.N_nonneg (c.add (c.smul (2 * c.N v + 1) u) (c.smul (- c.polar u v) v))
    have hexp := four_N_linear_comb c h u v (2 * c.N v + 1) (- c.polar u v)
    rw [hA0] at hexp ⊢
    have h1 : (- c.polar u v) * c.polar u v = - (c.polar u v * c.polar u v) :=
      Int.neg_mul (c.polar u v) (c.polar u v)
    have h2 : (- c.polar u v) * ((- c.polar u v) * (4 * c.N v)) = 4 * c.N v * (c.polar u v * c.polar u v) := by
      rw [Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg,
          ← Int.mul_assoc, Int.mul_comm (c.polar u v * c.polar u v) (4 * c.N v)]
    have h3 : (2 * c.N v + 1) * (- (c.polar u v * c.polar u v)) =
        - (2 * (c.N v * (c.polar u v * c.polar u v)) + c.polar u v * c.polar u v) := by
      rw [Int.mul_neg, Int.add_mul, Int.one_mul, Int.mul_assoc 2 (c.N v)]
    have h4 : 4 * c.N v * (c.polar u v * c.polar u v) = 4 * (c.N v * (c.polar u v * c.polar u v)) :=
      Int.mul_assoc 4 (c.N v) (c.polar u v * c.polar u v)
    rw [h1, h2, h3, h4] at hexp
    have hP2 : 0 ≤ c.polar u v * c.polar u v := int_sq_nonneg (c.polar u v)
    omega
  else
    have hApos : 0 < c.N u := by omega
    have hnn := c.N_nonneg (c.add (c.smul (c.polar u v) u) (c.smul (- (4 * c.N u)) v))
    have hexp := four_N_linear_comb c h u v (c.polar u v) (- (4 * c.N u))
    have h1 : c.polar u v * (c.polar u v * (4 * c.N u)) = 4 * (c.N u * (c.polar u v * c.polar u v)) := by
      rw [← Int.mul_assoc, Int.mul_comm (c.polar u v * c.polar u v) (4 * c.N u), Int.mul_assoc]
    have h2 : c.polar u v * ((- (4 * c.N u)) * c.polar u v) = - (4 * (c.N u * (c.polar u v * c.polar u v))) := by
      rw [Int.neg_mul, Int.mul_neg, ← Int.mul_assoc, Int.mul_comm (c.polar u v) (4 * c.N u),
          Int.mul_assoc 4 (c.N u) (c.polar u v),
          Int.mul_assoc 4 (c.N u * c.polar u v) (c.polar u v),
          Int.mul_assoc (c.N u) (c.polar u v) (c.polar u v)]
    have h3 : (- (4 * c.N u)) * ((- (4 * c.N u)) * (4 * c.N v)) = 4 * (c.N u * (16 * (c.N u * c.N v))) := by
      rw [Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg]
      have hd : (4 * c.N u) * (4 * c.N v) = 16 * (c.N u * c.N v) := by
        rw [← Int.mul_assoc, Int.mul_assoc 4 (c.N u) 4, Int.mul_comm (c.N u) 4, ← Int.mul_assoc 4 4 (c.N u),
            Int.mul_assoc (4 * 4) (c.N u) (c.N v)]
        rfl
      rw [hd, Int.mul_assoc 4 (c.N u)]
    rw [h1, h2, h3] at hexp
    have hfactor : 4 * (c.N u * (c.polar u v * c.polar u v)) + 2 * (- (4 * (c.N u * (c.polar u v * c.polar u v)))) +
        4 * (c.N u * (16 * (c.N u * c.N v))) =
        4 * c.N u * (16 * (c.N u * c.N v) - c.polar u v * c.polar u v) := by
      rw [Int.mul_assoc 4 (c.N u), Int.mul_sub]
      omega
    rw [hfactor] at hexp
    have h4A : 0 < 4 * c.N u := by omega
    if hle : c.polar u v * c.polar u v ≤ 16 * (c.N u * c.N v) then
      exact hle
    else
      exfalso
      have hpos : 0 < - (16 * (c.N u * c.N v) - c.polar u v * c.polar u v) := by omega
      have hm := Int.mul_pos h4A hpos
      rw [Int.mul_neg] at hm
      omega

/-- Capacity conservation implies presentation-observation reciprocity (`Reciprocity`). -/
theorem law_implies_reciprocity (c : Comparison) (h : c.CapacityConservation) : c.Reciprocity := by
  intro u v huv p q _hq
  let B := c.N v
  have hB : 0 ≤ B := c.N_nonneg v
  have hq0 : 0 < 2 * B + 1 := by omega
  have hpos := huv 1 (2 * B + 1) hq0
  have hneg := huv (-1) (2 * B + 1) hq0
  have hexp_pos := four_N_linear_comb c h u v (2 * B + 1) 1
  have hexp_neg := four_N_linear_comb c h u v (2 * B + 1) (-1)
  have h2 : 4 * ((2 * B + 1) * (2 * B + 1) * c.N u) = (2 * B + 1) * ((2 * B + 1) * (4 * c.N u)) := by
    rw [Int.mul_assoc (2 * B + 1) (2 * B + 1) (c.N u),
        ← Int.mul_assoc 4 (2 * B + 1), Int.mul_comm 4 (2 * B + 1), Int.mul_assoc (2 * B + 1) 4,
        ← Int.mul_assoc 4 (2 * B + 1) (c.N u), Int.mul_comm 4 (2 * B + 1), Int.mul_assoc (2 * B + 1) 4 (c.N u)]
  have hP0 : c.polar u v = 0 := by
    have hp1 : (2 * B + 1) * (1 * c.polar u v) = 2 * B * c.polar u v + c.polar u v := by
      rw [Int.one_mul, Int.add_mul, Int.one_mul]
    have hp2 : (2 * B + 1) * ((-1) * c.polar u v) = - (2 * B * c.polar u v + c.polar u v) := by
      have hm : (-1 : Int) * c.polar u v = - c.polar u v := by omega
      rw [hm, Int.mul_neg, Int.add_mul, Int.one_mul]
    have hb1 : (1 : Int) * (1 * (4 * B)) = 4 * B := by omega
    have hb2 : (-1 : Int) * ((-1) * (4 * B)) = 4 * B := by omega
    rw [hp1, hb1] at hexp_pos
    rw [hp2, hb2] at hexp_neg
    if hPpos : 1 ≤ c.polar u v then
      have hBP : 2 * B ≤ 2 * B * c.polar u v := by
        have h2B : 0 ≤ 2 * B := by omega
        have hm := Int.mul_le_mul_of_nonneg_left hPpos h2B
        rw [Int.mul_one] at hm
        exact hm
      omega
    else if hPneg : c.polar u v ≤ -1 then
      have hPpos' : 1 ≤ - c.polar u v := by omega
      have hBP : 2 * B ≤ 2 * B * (- c.polar u v) := by
        have h2B : 0 ≤ 2 * B := by omega
        have hm := Int.mul_le_mul_of_nonneg_left hPpos' h2B
        rw [Int.mul_one] at hm
        exact hm
      rw [Int.mul_neg] at hBP
      omega
    else
      omega
  have hPvu : c.polar v u = 0 := by
    rw [c.polar_symm v u]
    exact hP0
  have hexp_vu := four_N_linear_comb c h v u q p
  rw [hPvu] at hexp_vu
  have hnn_u : 0 ≤ p * (p * (4 * c.N u)) := by
    have h4u : 0 ≤ 4 * c.N u := by
      have hu := c.N_nonneg u
      omega
    have hp2 : 0 ≤ p * p := int_sq_nonneg p
    have hm := Int.mul_nonneg hp2 h4u
    rw [Int.mul_assoc] at hm
    exact hm
  have hqq : 4 * (q * q * c.N v) = q * (q * (4 * c.N v)) := by
    rw [Int.mul_assoc q q (c.N v), ← Int.mul_assoc 4 q, Int.mul_comm 4 q, Int.mul_assoc q 4,
        ← Int.mul_assoc 4 q (c.N v), Int.mul_comm 4 q, Int.mul_assoc q 4 (c.N v)]
  omega

/-! ## Slice S8 — Closing the loop: polar uniqueness -/

/-- Under the two moves, the polarised pairing is the unique symmetric additive readout
    agreeing with `4 * N(u)` on the diagonal. -/
theorem polar_is_the_readout (c : Comparison) :
    ∀ f : c.Carrier → c.Carrier → Int,
      (∀ u v w, f (c.add u v) w = f u w + f v w) →
      (∀ u, f u u = 4 * c.N u) →
      (∀ u v, f u v = f v u) →
      ∀ u v, f u v = c.polar u v := by
  intro f hadd hdiag hsym u v
  have hadd_r : ∀ w x y, f w (c.add x y) = f w x + f w y := by
    intro w x y
    rw [hsym w (c.add x y), hadd x y w, hsym x w, hsym y w]
  have hzero_l : ∀ w, f c.zero w = 0 := by
    intro w
    have h0 := hadd c.zero c.zero w
    rw [c.zero_add c.zero] at h0
    omega
  have hneg_l : ∀ x w, f (c.neg x) w = - f x w := by
    intro x w
    have hn := hadd x (c.neg x) w
    rw [c.add_neg x, hzero_l w] at hn
    omega
  have hneg_r : ∀ w x, f w (c.neg x) = - f w x := by
    intro w x
    rw [hsym w (c.neg x), hneg_l x w, hsym x w]
  have hd_pos := hdiag (c.add u v)
  rw [hadd u v (c.add u v), hadd_r u u v, hadd_r v u v, hsym v u] at hd_pos
  have hd_neg := hdiag (c.sub u v)
  unfold Comparison.sub at hd_neg
  rw [hadd u (c.neg v) (c.add u (c.neg v)), hadd_r u u (c.neg v), hadd_r (c.neg v) u (c.neg v)] at hd_neg
  rw [hneg_r u v, hneg_l v u, hneg_r (c.neg v) v, hneg_l v v, hsym v u] at hd_neg
  unfold Comparison.polar Comparison.sub
  omega

end WitnessedDifference.TwoMoves
