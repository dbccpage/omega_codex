import WitnessedDifference.CountingCost

/-!
# Counting Cost Failure Modes: Ceiling 4, One-Way Independence, and Capacity Violation (Slices S2, S3, S4)

Lean 4.33.0 core formalization (zero `placeholders`, zero `Classical.choice`) covering:
- **Slice S2:** Two-setting readout table (`tbl`) reaching four-probe score `16 / 4 = 4` with
  nonnegativity, normalisation, and no-signaling marginals, plus the `+4` two-sector counting defect.
- **Slice S3:** One-way probe independence (`independent_of_probe` vs. `independence_not_symmetric`).
- **Slice S4:** Quadratic capacity violation (`8 > 4`) by the ceiling-4 table vs. the capacity bound
  `readout_sq_le_eight` (`s * s ≤ 8` whenever `x * x + y * y ≤ 4`).
-/

namespace WitnessedDifference.CountingFailure

open WitnessedDifference.CountingCost

/-! ## Slice S2 — Counting account reaches the algebraic ceiling 4 -/

/-- The two-setting readout table, numerators over the declared denominator 4. -/
def tbl (x y a b : Bool) : Int := if (a != b) = (x && y) then 2 else 0

theorem tbl_nonneg : ∀ x y a b, 0 ≤ tbl x y a b := by decide

theorem tbl_normalised : ∀ x y,
    tbl x y false false + tbl x y false true
  + tbl x y true  false + tbl x y true  true = 4 := by decide

theorem marginal_first : ∀ x y a, tbl x y a false + tbl x y a true = 2 := by decide

theorem marginal_second : ∀ x y b, tbl x y false b + tbl x y true b = 2 := by decide

/-- Correlator numerators over denominator 4. -/
def corr (x y : Bool) : Int :=
    tbl x y false false - tbl x y false true - tbl x y true false + tbl x y true true

/-- Over the declared denominator 4, the four-probe readout total is `16 / 4 = 4`. -/
theorem readout_reaches_four :
    corr false false + corr false true + corr true false - corr true true = 16 := by decide

/-- Two-sector counting cost fails quadratic capacity conservation with defect `+4`. -/
theorem counting_defect_two_sector :
    cost (padd [1,0] [0,1]) * cost (padd [1,0] [0,1])
  + cost (padd [1,0] (pneg [0,1])) * cost (padd [1,0] (pneg [0,1]))
  - 2 * (cost [1,0] * cost [1,0] + cost [0,1] * cost [0,1]) = 4 := by decide

/-! ## Slice S3 — One-way probe independence -/

/-- `u = [1,0]` is independent of `v = [1,-1]`: for every rational `t = p/q` with `q > 0`,
    cleared by `q`, the counting cost of `q • u + p • v` does not fall below `q * cost u`. -/
theorem independent_of_probe (p q : Int) (hq : 0 < q) :
    q * cost [1,0] ≤ iabs (q + p) + iabs p := by
  have _ := hq
  have hcost : cost [1,0] = 1 := rfl
  rw [hcost, Int.mul_one]
  unfold iabs
  split <;> split <;> omega

/-- Probe independence under the counting cost is not symmetric: at `t = -1` the cost of `v` falls. -/
theorem independence_not_symmetric :
    cost (padd [1,-1] (psmul (-1) [1,0])) < cost [1,-1] := by decide

/-! ## Slice S4 — Witness capacity violation and integer capacity bound -/

/-- Doubled sector sums, integers by construction. -/
def eI  (c : Bool → Bool → Int) : Int := c false false + c true false
def eII (c : Bool → Bool → Int) : Int := c false true  - c true true

def ceiling : Bool → Bool → Int := fun x y => if x && y then -1 else 1
def allAgree : Bool → Bool → Int := fun _ _ => 1

theorem ceiling_table_violates_capacity :
    eI ceiling * eI ceiling + eII ceiling * eII ceiling = 8 := by decide

theorem all_agree_table_respects_capacity :
    eI allAgree * eI allAgree + eII allAgree * eII allAgree = 4 := by decide

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  if h : 0 ≤ x then
    exact Int.mul_nonneg h h
  else
    have hn : 0 ≤ -x := by omega
    have hp : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hp
    exact hp

theorem two_point_sq_identity (a b : Int) :
    (a + b) * (a + b) + (a - b) * (a - b) = 2 * (a * a + b * b) := by
  have h1 : (a + b) * (a + b) = a * a + a * b + b * a + b * b := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  have h2 : (a - b) * (a - b) = a * a - a * b - b * a + b * b := by
    have hsub : a - b = a + (-b) := Int.sub_eq_add_neg
    rw [hsub, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_neg, Int.neg_mul,
      Int.mul_neg, Int.neg_mul, Int.neg_neg]
    omega
  omega

/-- The integer inequality behind the capacity bound: `2(a² + b²) − (a + b)² = (a − b)² ≥ 0`. -/
theorem sum_sq_le_two_mul (a b : Int) : (a + b) * (a + b) ≤ 2 * (a * a + b * b) := by
  have hid := two_point_sq_identity a b
  have hnn := int_sq_nonneg (a - b)
  omega

/-- Capacity bound: if the doubled sector sums obey the capacity ceiling 4,
    the readout total is bounded by 8 in square. -/
theorem readout_sq_le_eight (x y s : Int)
    (hs : s = x + y) (hcap : x * x + y * y ≤ 4) : s * s ≤ 8 := by
  have hle := sum_sq_le_two_mul x y
  rw [hs]
  omega

end WitnessedDifference.CountingFailure
