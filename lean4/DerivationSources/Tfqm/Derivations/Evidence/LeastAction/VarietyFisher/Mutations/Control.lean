import VarietyFisher
open ClassicalActionWave VarietyFisher

-- Control: the true statement, restated; must compile.
theorem control_true {R : Type} [Lean.Grind.CommRing R] (D : Derivation R) (k a ai : R)
    (ha : a * ai = 1) (hk : D k = 0) :
    fisherEL D k (a * a) (ai * ai) = -4 * k * D (D a) * ai :=
  fisher_el_eq_q D k a ai ha hk
