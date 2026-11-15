import WitnessedDifference.FiniteHermitianization

namespace WitnessedDifference.MultiplicityNormalization

open WitnessedDifference.FiniteHermitianization

def total (weights : List Q) : Q := weights.foldr (· + ·) 0

def normalize (weights : List Q) : List Q :=
  weights.map (· / total weights)

theorem divided_total (weights : List Q) (denominator : Q) :
    total (weights.map (· / denominator)) = total weights / denominator := by
  induction weights with
  | nil => exact (Q.zero_div denominator).symm
  | cons head tail ih =>
    change head / denominator + total (tail.map (· / denominator)) =
      (head + total tail) / denominator
    rw [ih, Q.add_div]

theorem normalize_total (weights : List Q) (nonzero : total weights ≠ 0) :
    total (normalize weights) = 1 := by
  exact (divided_total weights (total weights)).trans (Q.div_self nonzero)

theorem two_unit_weights :
    normalize [1, 1] = [1 / (1 + 1), 1 / (1 + 1)] ∧
      total (normalize [1, 1]) = 1 := by decide

theorem integer_quotients_fail :
    (1 : Int) / 2 + 1 / 2 ≠ (1 + 1) / 2 := by decide

end WitnessedDifference.MultiplicityNormalization

#print axioms WitnessedDifference.MultiplicityNormalization.divided_total
#print axioms WitnessedDifference.MultiplicityNormalization.normalize_total
#print axioms WitnessedDifference.MultiplicityNormalization.two_unit_weights
#print axioms WitnessedDifference.MultiplicityNormalization.integer_quotients_fail
