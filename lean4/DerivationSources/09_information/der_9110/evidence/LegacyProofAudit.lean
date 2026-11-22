import WitnessedDifference.LggrIZeroGate

/-! Audit-only replay of the unchanged historical proof, outside the active theorem registry. -/
open WitnessedDifference LggrIMetricDefinitions.Source LggrICountGap.Source LggrIZeroGate.Source PaperAE004
namespace E6LegacyProofAudit
theorem egd_count_zero_iff_all_zdr (samples : List EvalTriple) :
    egdCount samples = 0 ↔ allZDR samples := by
  induction samples with
  | nil =>
      simp [egdCount, classCount, allZDR]
  | cons x xs ih =>
      rcases x with ⟨e1, e2, eg⟩
      cases e1 <;> cases e2 <;> cases eg <;>
        simp [
          egdCount,
          classCount,
          allZDR,
          isEGDTriple,
          isNGDTriple,
          isPGDTriple,
          isZDRTriple,
          isNGD,
          isPGD,
          isZDR,
          deltaEval,
          localProduct,
          b2i
        ]
      all_goals
        simpa [
          egdCount,
          allZDR,
          isZDRTriple,
          isZDR,
          deltaEval,
          localProduct,
          b2i
        ] using ih

#print axioms egd_count_zero_iff_all_zdr
#check egd_count_zero_iff_all_zdr
end E6LegacyProofAudit
