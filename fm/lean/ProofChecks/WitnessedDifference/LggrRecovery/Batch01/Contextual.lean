import WitnessedDifference.CfNegativeMassFixtures

/-!
`LGGR-PVII-C-14`.

The numerical claim is the certificate comparison already proved in
`CfNegativeMassFixtures`: `CF(p*) = 19/64`, `2 N_min(p*) = 25/128`, and the
ranking against `Q_{5/8}` reverses. This module names that row. It does not
restate the real-valued legacy inequality.
-/

namespace WitnessedDifference.LggrRecovery.Batch01.Contextual

open WitnessedDifference.CfNegativeMassFixtures

/-- `LGGR-PVII-C-14`: `19/64 > 25/128`, and `CF(p*) > CF(Q_{5/8})` while
`N_min(p*) < N_min(Q_{5/8})`. -/
theorem pvii_c14
    (v1 w1 v2 w2 : Int)
    (hv1 : PackingOptimum pstar v1) (hw1 : NminOptimum pstar w1)
    (hv2 : PackingOptimum q58 v2) (hw2 : NminOptimum q58 w2) :
    (768 - v1) * 64 = 19 * 768 ∧
    w1 * 256 = 25 * 768 ∧
    2 * w1 < 768 - v1 ∧
    768 - v2 < 768 - v1 ∧
    w1 < w2 := by
  exact ⟨pstar_cf_value v1 hv1, pstar_nmin_value w1 hw1, pstar_cf_gt_twice_nmin v1 w1 hv1 hw1,
    (ranking_reversal v1 w1 v2 w2 hv1 hw1 hv2 hw2).1,
    (ranking_reversal v1 w1 v2 w2 hv1 hw1 hv2 hw2).2⟩

end WitnessedDifference.LggrRecovery.Batch01.Contextual
