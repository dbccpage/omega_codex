namespace Reasoning.ExactFixtures

/-- The coefficients of x², x³ and x⁴ and the numerator and positive
denominator of the exact integral on the unit interval. -/
structure IntegralCase where
  c2 : Int
  c3 : Int
  c4 : Int
  p : Int
  q : Nat

def integralCases : List IntegralCase :=
  [⟨1, 0, 0, 1, 3⟩, ⟨0, 1, 0, 1, 4⟩, ⟨0, 0, 1, 1, 5⟩, ⟨-1, 1, 0, -1, 12⟩]

/-- n⁴ times the polynomial at i/n. -/
def gridNumerator (f : IntegralCase) (n i : Int) : Int :=
  f.c2 * i^2 * n^2 + f.c3 * i^3 * n + f.c4 * i^4

/-- Sum the trapezoids with common denominator 2n⁵ and clear the
positive denominators in |T − p/q| ≤ M₂/(12n²). -/
def enclosed (f : IntegralCase) (n : Nat) : Bool :=
  let m := 2 * f.c2.natAbs + 6 * f.c3.natAbs + 12 * f.c4.natAbs
  let denom : Nat := 2 * n^5
  let numer := (List.range n).foldl (fun (a : Int) (i : Nat) =>
    a + gridNumerator f n i + gridNumerator f n (i + 1)) 0
  decide (0 < n ∧ 0 < f.q ∧
    (numer * (f.q : Int) - (denom : Int) * f.p).natAbs * (12 * n^2) ≤ m * denom * f.q)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem polynomial_grid_enclosures :
    integralCases.all (fun f => (List.range 64).all (fun k => enclosed f (k+1))) = true := by
  decide

/-- An incorrect proposed integral for x² fails at four panels. -/
theorem wrong_integral_refused : enclosed ⟨1, 0, 0, 0, 1⟩ 4 = false := by decide

/-- In units of 1/(12d), the sum of the three residuals is 13d.
Every finite tuple of rational potentials admits such a shared denominator. -/
theorem triangle_floor (d : Nat) (a b c : Int) :
    (13 * d : Int) ≤
      (6 * (d : Int) - (b-a)).natAbs +
      (4 * (d : Int) - (c-b)).natAbs +
      (3 * (d : Int) - (a-c)).natAbs := by
  omega

theorem triangle_floor_attained (d : Nat) :
    (6 * (d : Int) - (6*d - 0)).natAbs +
    (4 * (d : Int) - (10*d - 6*d)).natAbs +
    (3 * (d : Int) - (0 - 10*d)).natAbs = 13*d := by
  omega

/-- The direct rest segment has duration 10, and each timelike leg
through (5,3) has duration 4. An endpoint increment cannot take both values. -/
theorem worldline_duration :
    (10 : Int)^2 - 0^2 = 10^2 ∧ (5 : Int)^2 - 3^2 = 4^2 ∧
    (5 : Int)^2 - (-3)^2 = 4^2 ∧ ¬ ∃ delta : Rat, delta = 10 ∧ delta = 8 := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  rintro ⟨delta, rfl, h⟩
  exact (by decide : ¬ (10 : Rat) = 8) h

end Reasoning.ExactFixtures
