import WitnessedDifference.FiniteHermitianization

/-!
# Rational Lorentz boosts in one spatial dimension

Use the constructive rational quotient and the interval with `c = 1`.
The normalization of the boost coefficients is a hypothesis.
-/

namespace WitnessedDifference.RationalLorentzBoost

open WitnessedDifference.FiniteHermitianization

def squaredInterval (t x : Q) : Q := t * t - x * x

def boost (a b t x : Q) : Q × Q := (a * t - b * x, a * x - b * t)

/-- A normalized rational boost preserves the squared interval of every displacement. -/
theorem boost_preserves_interval (a b : Q) (normalized : a * a - b * b = 1) (t x : Q) :
    squaredInterval (boost a b t x).1 (boost a b t x).2 = squaredInterval t x := by
  calc
    squaredInterval (boost a b t x).1 (boost a b t x).2 =
        (a * a - b * b) * squaredInterval t x := by
      simp only [boost, squaredInterval]
      rat_ring
    _ = squaredInterval t x := by rw [normalized, Q.one_mul]

def threeFifthsBoost (t x : Q) : Q × Q :=
  ((5 * t - 3 * x) / 4, (5 * x - 3 * t) / 4)

/-- The boost at speed 3/5 has coefficients 5/4 and 3/4. -/
theorem three_fifths_boost_preserves_interval (t x : Q) :
    squaredInterval (threeFifthsBoost t x).1 (threeFifthsBoost t x).2 =
      squaredInterval t x := by
  have normalized : (5 / 4 : Q) * (5 / 4) - (3 / 4) * (3 / 4) = 1 := by decide +kernel
  have coordinate (u v : Q) : (5 / 4) * u - (3 / 4) * v = (5 * u - 3 * v) / 4 := by
    simp only [Q.div_def]
    rat_ring
  simpa only [boost, threeFifthsBoost, coordinate] using
    boost_preserves_interval (5 / 4) (3 / 4) normalized t x

#print axioms boost_preserves_interval
#print axioms three_fifths_boost_preserves_interval

end WitnessedDifference.RationalLorentzBoost
