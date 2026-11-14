import WitnessedDifference.LggrIFiveTraceSource
import WitnessedDifference.EvaluatorGluingDefect

/-! D4 correspondence: reuse Omega's existing cancellation proof for the exact
published two-trace claim. Original arithmetic definitions come from the
byte-preserved B2 source module. This is a counterexample to a proposed
implication, not a criterion for semantic adequacy. -/
namespace WitnessedDifference.LggrICancellation
namespace Source
open PaperAE004
-- Exact two published definitions from 02_delta_partition.lean.
def cancellationDeltaNeg : Int := deltaEval true true false
def cancellationDeltaPos : Int := deltaEval false false true
end Source

open Source

theorem source_delta_matches_omega (e1 e2 eg : Bool) :
    PaperAE004.deltaEval e1 e2 eg = EvaluatorGluingDefect.delta ⟨e1,e2,eg⟩ := by
  cases e1 <;> cases e2 <;> cases eg <;> rfl

theorem source_fixture_matches_omega :
    EvaluatorGluingDefect.cancelSample.map EvaluatorGluingDefect.delta =
      [cancellationDeltaNeg, cancellationDeltaPos] := by rfl

/-- The exact source D4 conclusion, obtained from the existing stronger proof. -/
theorem D4_cancellation_not_pointwise_zero :
    cancellationDeltaNeg + cancellationDeltaPos = 0 ∧
    (cancellationDeltaNeg ≠ 0 ∧ cancellationDeltaPos ≠ 0) := by
  have h := EvaluatorGluingDefect.cancellation_countermodel
  exact ⟨h.1, h.2.1 ⟨true,true,false⟩ (List.Mem.head _),
    h.2.1 ⟨false,false,true⟩ (List.Mem.tail _ (List.Mem.head _))⟩

theorem retained_defect_count :
    EvaluatorGluingDefect.egd EvaluatorGluingDefect.cancelSample = 2 :=
  EvaluatorGluingDefect.cancellation_countermodel.2.2

end WitnessedDifference.LggrICancellation
