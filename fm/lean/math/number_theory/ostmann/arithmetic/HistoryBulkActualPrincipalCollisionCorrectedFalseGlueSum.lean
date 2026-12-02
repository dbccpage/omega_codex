import number_theory.ostmann.arithmetic.HistoryBulkActualGoodPrincipalCorrectedFamily
import number_theory.ostmann.arithmetic.HistoryBulkActualPrincipalCollisionCorrectedFalseFamily
import number_theory.ostmann.arithmetic.HistoryBulkActualPrincipalCollisionCorrectedKernel
import number_theory.ostmann.arithmetic.HistoryBulkActualPrincipalCollisionCorrectedOptionFalse
import number_theory.ostmann.arithmetic.HistoryBulkActualPrincipalCollisionCorrectedSelectedBlockDefs
import number_theory.ostmann.arithmetic.HistoryBulkActualPrincipalCollisionCorrectedSelectedNormalForm
import number_theory.ostmann.arithmetic.HistoryBulkActualPrincipalCollisionNormalForm
import number_theory.ostmann.arithmetic.HistoryBulkPrincipalSourceReindexPatterns

namespace OAI

open _root_.Erdos970 _root_.OAI.Erdos970

open Erdos970.Erdos970Dependency.SiegelWalfisz

noncomputable section
namespace Ostmann.Arithmetic.HistoryBulkActualPrincipalCollisionCorrected
open Construction Conclusion CanonicalOccurrenceTransport CompensationEqualityPatterns
open HistoryPairSourceLaws HistoryPairReferenceFlagExpectation HistoryBulkActualRootReferenceFamily
open HistoryBulkActualPrincipalBlockFamily HistoryBulkSourceDisintegration
open HistoryBulkPrincipalCollisionError HistoryBulkActualGoodPrincipal
open HistoryBulkActualPrincipalCollision HistoryBulkIndependentFibreReference
open HistoryBulkUniversalPatternAggregation HistoryBulkPrincipalSourceReindex
open HistoryBulkFibreIntegralReplacementFrame HistoryBulkFibreOriginalReference
attribute [local instance] Classical.propDecidable actualGoodCorrectedFamilyInternalDecidable
variable {d : Decomposition} {Bs BD Bz L : ℝ} {k l : ℕ} {E : Finset ℕ}
  (C : InitialSourceChoice d Bs BD Bz k L E) (outside : List ℕ)
  (e : RemainingPermutation (k:=k) (L:=L) (l:=l))
  (he : PreservesRemainingBands _ e)
  (hlen : outside.length=2*(bulkSize k L/2)) (hp : ∀q∈outside,q.Prime)
  (hV : ∀q∈outside,∀j≤l,frequencyBound Bs BD Bz k L j<q)
  (bg : Background C l)

theorem selectedCollisionBlockValue_false_eq_sum (corrected mixed : Bool)
    (p : Pattern (pairedHistoryType (Template.initial (2*(bulkSize k L/2)) k) l))
    (b : Block p → CommonSample C.sources
      (pairedInternalOrigin (Template.initial (2*(bulkSize k L/2)) k) l)) :
    selectedCollisionBlockValue (l:=l) C outside e he hlen hp hV bg corrected mixed false p b =
    ∑i : Index (Bs:=Bs) (BD:=BD) (Bz:=Bz) (k:=k) (L:=L) (l:=l),
      (selectCorrectedOuterReference (l:=l) C p (restoreOuterBackground C l p bg b) outside e i).elim 0 (fun R=>
        (R.rawReference he hp).weight b mixed *
          (rootDensity (C:=C) (l:=l) (R.frame he hp) mixed *
            bulkMean (C:=C) (l:=l) (R.frame he hp) corrected mixed
              (outerNonbulk C l p (restoreOuterBackground C l p bg b)) R.permutation hV)) :=
  Finset.sum_congr rfl (fun i _=>
    @correctedOption_false d Bs BD Bz L k l E C p
      (restoreOuterBackground C l p bg b) outside e i he hlen hp hV
      (selectCorrectedOuterReference (l:=l) C p (restoreOuterBackground C l p bg b) outside e i)
      b corrected mixed)

end Ostmann.Arithmetic.HistoryBulkActualPrincipalCollisionCorrected

end

end OAI
