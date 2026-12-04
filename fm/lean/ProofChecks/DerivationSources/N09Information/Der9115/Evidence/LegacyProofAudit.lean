import WitnessedDifference.LggrIDefectMoments
namespace E11ProofPreview
open WitnessedDifference LggrIMetricDefinitions LggrIMetricDefinitions.Source LggrICountGap.Source LggrIZeroGate.Source LggrIDecomposition.Source LggrISignedBalance.Source PaperAE004
def isLocalAndGlobalGreenTriple (t : EvalTriple) : Bool :=
  isLocalGreenTriple t && isGlobalGreenTriple t

def localAndGlobalGreenCount (samples : List EvalTriple) : Nat :=
  classCount isLocalAndGlobalGreenTriple samples

theorem pointwise_local_green_iff_lgg_or_ngd (t : EvalTriple) :
    isLocalGreenTriple t = true ↔
      isLocalAndGlobalGreenTriple t = true ∨ isNGDTriple t = true := by
  rcases t with ⟨e1, e2, eg⟩
  cases e1 <;> cases e2 <;> cases eg <;> decide

theorem local_pass_count_eq_lgg_count_plus_ngd_count
    (samples : List EvalTriple) :
    localPassCount samples =
      localAndGlobalGreenCount samples + classCount isNGDTriple samples := by
  induction samples with
  | nil =>
      rfl
  | cons x xs ih =>
      have ih' :
          classCount isLocalGreenTriple xs =
            classCount isLocalAndGlobalGreenTriple xs +
              classCount isNGDTriple xs := by
        simpa [localPassCount, localAndGlobalGreenCount] using ih
      rcases x with ⟨e1, e2, eg⟩
      cases e1 <;> cases e2 <;> cases eg <;>
        simp [
          localPassCount,
          localAndGlobalGreenCount,
          classCount,
          isLocalAndGlobalGreenTriple,
          isLocalGreenTriple,
          isGlobalGreenTriple,
          isNGDTriple,
          isNGD,
          deltaEval,
          localProduct,
          b2i
        ]
      all_goals omega

theorem ngd_count_le_local_pass_count (samples : List EvalTriple) :
    classCount isNGDTriple samples ≤ localPassCount samples := by
  have h := local_pass_count_eq_lgg_count_plus_ngd_count samples
  omega

theorem local_pass_count_zero_implies_ngd_count_zero
    (samples : List EvalTriple) :
    localPassCount samples = 0 → classCount isNGDTriple samples = 0 := by
  intro hzero
  have h := local_pass_count_eq_lgg_count_plus_ngd_count samples
  omega

theorem ngd_count_positive_implies_local_pass_count_positive
    (samples : List EvalTriple) :
    0 < classCount isNGDTriple samples → 0 < localPassCount samples := by
  intro hpos
  have h := ngd_count_le_local_pass_count samples
  omega
theorem E11_ngd_bounded_by_local_pass_count (samples : List EvalTriple) :
    classCount isNGDTriple samples ≤ localPassCount samples :=
  ngd_count_le_local_pass_count samples
#print axioms pointwise_local_green_iff_lgg_or_ngd
#print axioms local_pass_count_eq_lgg_count_plus_ngd_count
#print axioms ngd_count_le_local_pass_count
#print axioms local_pass_count_zero_implies_ngd_count_zero
#print axioms ngd_count_positive_implies_local_pass_count_positive
#print axioms E11_ngd_bounded_by_local_pass_count
end E11ProofPreview
