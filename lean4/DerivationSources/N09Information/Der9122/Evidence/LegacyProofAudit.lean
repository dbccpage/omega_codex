import WitnessedDifference.LggrICountGap
namespace E18HistoricalReplay
open WitnessedDifference LggrIMetricDefinitions LggrIMetricDefinitions.Source LggrICountGap.Source PaperAE004
def isLRGRTriple (t : EvalTriple) : Bool :=
  (!isLocalGreenTriple t) && (!t.eg)

def isGlobalFailureTriple (t : EvalTriple) : Bool :=
  !t.eg

def globalFailureCount (samples : List EvalTriple) : Nat :=
  classCount isGlobalFailureTriple samples

def lrgrCount (samples : List EvalTriple) : Nat :=
  classCount isLRGRTriple samples

theorem sample_count_eq_global_pass_add_global_failure (samples : List EvalTriple) :
    samples.length = globalPassCount samples + globalFailureCount samples := by
  induction samples with
  | nil =>
      rfl
  | cons t ts ih =>
      cases t with
      | mk e1 e2 eg =>
          cases eg <;>
            simp [
              globalPassCount,
              globalFailureCount,
              classCount,
              isGlobalGreenTriple,
              isGlobalFailureTriple,
              ih
            ] <;> omega

theorem global_failure_indicator_eq_ngd_add_lrgr (t : EvalTriple) :
    (if isGlobalFailureTriple t then 1 else 0 : Nat) =
      (if isNGDTriple t then 1 else 0) +
      (if isLRGRTriple t then 1 else 0) := by
  cases t with
  | mk e1 e2 eg =>
      cases e1 <;> cases e2 <;> cases eg <;>
        decide

theorem global_failure_count_eq_ngd_add_lrgr (samples : List EvalTriple) :
    globalFailureCount samples =
      classCount isNGDTriple samples + lrgrCount samples := by
  induction samples with
  | nil =>
      rfl
  | cons t ts ih =>
      change
        (if isGlobalFailureTriple t then 1 else 0) + globalFailureCount ts =
          ((if isNGDTriple t then 1 else 0) + classCount isNGDTriple ts) +
          ((if isLRGRTriple t then 1 else 0) + lrgrCount ts)
      rw [global_failure_indicator_eq_ngd_add_lrgr, ih]
      omega
theorem E18_global_failure_decomposition (samples : List EvalTriple) :
    globalFailureCount samples =
      classCount isNGDTriple samples + lrgrCount samples :=
  global_failure_count_eq_ngd_add_lrgr samples
#print axioms sample_count_eq_global_pass_add_global_failure
#print axioms global_failure_indicator_eq_ngd_add_lrgr
#print axioms global_failure_count_eq_ngd_add_lrgr
#print axioms E18_global_failure_decomposition
end E18HistoricalReplay
