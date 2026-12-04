import «22_detector_adequacy»
import WitnessedDifference.EvaluatorGluingDefect
namespace LggrDetectorRecovery
open PaperAE004

def toOmega (t : EvalTriple) : WitnessedDifference.EvaluatorGluingDefect.EvalTriple := ⟨t.e1,t.e2,t.eg⟩

theorem count_transport (xs : List EvalTriple) (f : EvalTriple → Bool)
    (g : WitnessedDifference.EvaluatorGluingDefect.EvalTriple → Bool)
    (same : ∀ t, f t = g (toOmega t)) :
    classCount f xs = WitnessedDifference.EvaluatorGluingDefect.cnt g (xs.map toOmega) := by
  induction xs with
  | nil => rfl
  | cons t ts ih =>
    simp only [classCount,List.map_cons,WitnessedDifference.EvaluatorGluingDefect.cnt,same,ih]
    cases g (toOmega t) <;> rfl

theorem ngd_transport (t : EvalTriple) : isNGDTriple t = WitnessedDifference.EvaluatorGluingDefect.ngd (toOmega t) := by
  rcases t with ⟨a,b,c⟩; cases a <;> cases b <;> cases c <;> rfl

theorem lrgr_transport (t : EvalTriple) : isLRGRTriple t = WitnessedDifference.EvaluatorGluingDefect.lrgr (toOmega t) := by
  rcases t with ⟨a,b,c⟩; cases a <;> cases b <;> cases c <;> rfl

theorem failure_transport (t : EvalTriple) : isGlobalFailureTriple t = WitnessedDifference.EvaluatorGluingDefect.gfail (toOmega t) := rfl

theorem recover_H2a {samples : List EvalTriple} {claims : DetectorStructuralClaims}
    (guard : DetectorStructuralGuard samples claims) :
    classCount isNGDTriple samples < globalFailureCount samples := by
  unfold globalFailureCount
  rw [count_transport _ _ _ ngd_transport, count_transport _ _ _ failure_transport]
  apply (WitnessedDifference.EvaluatorGluingDefect.ngd_lt_failures_iff_lrgr _).mpr
  obtain ⟨t, member, positive⟩ := guard.lrgrWitness
  exact ⟨toOmega t,List.mem_map.mpr ⟨t,member,rfl⟩,(lrgr_transport t).symm.trans positive⟩

theorem failure_partition (samples : List EvalTriple) :
    globalFailureCount samples = classCount isNGDTriple samples + lrgrCount samples := by
  unfold globalFailureCount lrgrCount
  rw [count_transport _ _ _ ngd_transport, count_transport _ _ _ lrgr_transport,
      count_transport _ _ _ failure_transport]
  exact WitnessedDifference.EvaluatorGluingDefect.failures_eq_ngd_add_lrgr _

-- Reuse the published complementary-count proof; its axioms are reported explicitly.
theorem recover_H2b (samples : List EvalTriple) :
    samples.length - globalPassCount samples = classCount isNGDTriple samples + lrgrCount samples := by
  have complement := PaperAE004.sample_count_eq_global_pass_add_global_failure samples
  have partition := failure_partition samples
  omega

-- Counts under the source's actual all-local-green predicate.
theorem absent_red_counts (samples : List EvalTriple)
    (green : ∀ t ∈ samples, isLocalGreenTriple t = true) :
    lrgrCount samples = 0 ∧ classCount isPGDTriple samples = 0 := by
  induction samples with
  | nil => exact ⟨rfl,rfl⟩
  | cons t ts ih =>
    have ht := green t List.mem_cons_self
    have rest := ih (fun s hs => green s (List.mem_cons_of_mem t hs))
    rcases t with ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> (try cases ht)
    all_goals
      constructor
      · change 0 + lrgrCount ts = 0
        exact (Nat.zero_add _).trans rest.1
      · change 0 + classCount isPGDTriple ts = 0
        exact (Nat.zero_add _).trans rest.2

theorem egd_transport (t : EvalTriple) : isEGDTriple t = WitnessedDifference.EvaluatorGluingDefect.nz (toOmega t) := by
  rcases t with ⟨a,b,c⟩; cases a <;> cases b <;> cases c <;> rfl

theorem pgd_transport (t : EvalTriple) : isPGDTriple t = WitnessedDifference.EvaluatorGluingDefect.pgd (toOmega t) := by
  rcases t with ⟨a,b,c⟩; cases a <;> cases b <;> cases c <;> rfl

theorem egd_partition (samples : List EvalTriple) :
    egdCount samples = classCount isNGDTriple samples + classCount isPGDTriple samples := by
  unfold egdCount
  rw [count_transport _ _ _ egd_transport,count_transport _ _ _ ngd_transport,count_transport _ _ _ pgd_transport]
  exact WitnessedDifference.EvaluatorGluingDefect.egd_eq_ngd_add_pgd _

theorem recover_H2c (samples : List EvalTriple)
    (green : ∀ t ∈ samples, isLocalGreenTriple t = true) :
    lrgrCount samples = 0 ∧ classCount isPGDTriple samples = 0 ∧
    classCount isNGDTriple samples = egdCount samples ∧
    egdCount samples = samples.length - globalPassCount samples := by
  have zero := absent_red_counts samples green
  have counts := egd_partition samples
  have failures := recover_H2b samples
  exact ⟨zero.1,zero.2,by omega,by omega⟩

theorem delta_transport (a b g : Bool) :
    deltaEval a b g = WitnessedDifference.EvaluatorGluingDefect.delta ⟨a,b,g⟩ := by
  cases a <;> cases b <;> cases g <;> rfl

theorem recover_H1_aligned (a b g : Bool) (aligned : g = (a && b)) : deltaEval a b g = 0 := by
  rw [delta_transport]
  exact (WitnessedDifference.EvaluatorGluingDefect.delta_zero_iff_aligned ⟨a,b,g⟩).mpr aligned.symm

theorem recover_H1_copied (v : Bool) : deltaEval v true v = 0 := by
  rw [delta_transport]
  exact WitnessedDifference.EvaluatorGluingDefect.copied_validator_collapses_with_passing_peer v

theorem recover_H1_constants : deltaEval false false false = 0 ∧ deltaEval true true true = 0 :=
  ⟨recover_H1_aligned false false false rfl,recover_H1_aligned true true true rfl⟩

theorem copied_needs_passing_peer : deltaEval true false true = 1 := by
  rw [delta_transport]
  exact WitnessedDifference.EvaluatorGluingDefect.copied_validator_failing_peer

#print recover_H2a
#print axioms count_transport
#print axioms ngd_transport
#print axioms lrgr_transport
#print axioms failure_transport
#print axioms recover_H2a
#print axioms failure_partition
#print axioms recover_H2b
#print axioms absent_red_counts
#print axioms egd_transport
#print axioms pgd_transport
#print axioms egd_partition
#print axioms recover_H2c
#print axioms delta_transport
#print axioms recover_H1_aligned
#print axioms recover_H1_copied
#print axioms recover_H1_constants
#print axioms copied_needs_passing_peer
end LggrDetectorRecovery
