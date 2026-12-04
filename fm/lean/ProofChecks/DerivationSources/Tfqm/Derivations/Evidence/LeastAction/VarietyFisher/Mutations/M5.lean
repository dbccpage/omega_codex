import VarietyFisher
open ClassicalActionWave VarietyFisher

-- Mutant 5: hypothesis D k = 0 dropped. Must fail.
theorem m5 {R : Type} [Lean.Grind.CommRing R] (D : Derivation R) (k a ai : R)
    (ha : a * ai = 1) :
    fisherEL D k (a * a) (ai * ai) = -4 * k * D (D a) * ai := by
  have hai := derivation_inv D a ai ha
  have h2 := derivation_two D
  simp only [fisherEL, Derivation.map_add, Derivation.map_mul, hai, h2]
  grind
