import WitnessedDifference.LggrISignedBalance
namespace WitnessedDifference.LggrITwoRateDashboard
open WitnessedDifference LggrIMetricDefinitions LggrIMetricDefinitions.Source LggrICountGap.Source LggrIZeroGate.Source PaperAE004
namespace Source
def rateMatchedCleanSamples : List EvalTriple :=
  [{ e1 := true, e2 := true, eg := true },
    { e1 := false, e2 := false, eg := false }]

def rateMatchedCancellingSamples : List EvalTriple :=
  [{ e1 := true, e2 := true, eg := false },
    { e1 := false, e2 := false, eg := true }]

theorem rate_matched_clean_sample_counts :
    rateMatchedCleanSamples.length = 2 ∧
      localPassCount rateMatchedCleanSamples = 1 ∧
      globalPassCount rateMatchedCleanSamples = 1 ∧
      deltaSum rateMatchedCleanSamples = 0 ∧
      egdCount rateMatchedCleanSamples = 0 ∧
      classCount isNGDTriple rateMatchedCleanSamples = 0 ∧
      classCount isPGDTriple rateMatchedCleanSamples = 0 ∧
      classCount isZDRTriple rateMatchedCleanSamples = 2 := by
  decide

theorem rate_matched_cancelling_sample_counts :
    rateMatchedCancellingSamples.length = 2 ∧
      localPassCount rateMatchedCancellingSamples = 1 ∧
      globalPassCount rateMatchedCancellingSamples = 1 ∧
      deltaSum rateMatchedCancellingSamples = 0 ∧
      egdCount rateMatchedCancellingSamples = 2 ∧
      classCount isNGDTriple rateMatchedCancellingSamples = 1 ∧
      classCount isPGDTriple rateMatchedCancellingSamples = 1 ∧
      classCount isZDRTriple rateMatchedCancellingSamples = 0 := by
  decide

theorem same_lpr_gpr_and_delta_sum_different_egd :
    rateMatchedCleanSamples.length = rateMatchedCancellingSamples.length ∧
      localPassCount rateMatchedCleanSamples =
        localPassCount rateMatchedCancellingSamples ∧
      globalPassCount rateMatchedCleanSamples =
        globalPassCount rateMatchedCancellingSamples ∧
      deltaSum rateMatchedCleanSamples = deltaSum rateMatchedCancellingSamples ∧
      egdCount rateMatchedCleanSamples ≠
        egdCount rateMatchedCancellingSamples ∧
      classCount isNGDTriple rateMatchedCleanSamples ≠
        classCount isNGDTriple rateMatchedCancellingSamples ∧
      classCount isPGDTriple rateMatchedCleanSamples ≠
        classCount isPGDTriple rateMatchedCancellingSamples ∧
      classCount isZDRTriple rateMatchedCleanSamples ≠
        classCount isZDRTriple rateMatchedCancellingSamples := by
  decide

theorem pass_rates_do_not_determine_egd :
    ∃ clean cancelling : List EvalTriple,
      clean.length = cancelling.length ∧
        localPassCount clean = localPassCount cancelling ∧
        globalPassCount clean = globalPassCount cancelling ∧
        deltaSum clean = deltaSum cancelling ∧
        egdCount clean ≠ egdCount cancelling := by
  exact ⟨rateMatchedCleanSamples, rateMatchedCancellingSamples, by decide⟩

theorem pass_rates_do_not_determine_defect_partition :
    ∃ clean cancelling : List EvalTriple,
      clean.length = cancelling.length ∧
        localPassCount clean = localPassCount cancelling ∧
        globalPassCount clean = globalPassCount cancelling ∧
        deltaSum clean = deltaSum cancelling ∧
        classCount isNGDTriple clean ≠ classCount isNGDTriple cancelling ∧
        classCount isPGDTriple clean ≠ classCount isPGDTriple cancelling ∧
        classCount isZDRTriple clean ≠ classCount isZDRTriple cancelling := by
  exact ⟨rateMatchedCleanSamples, rateMatchedCancellingSamples, by decide⟩
end Source
open Source
theorem E9_pass_rates_do_not_determine_egd :
    rateMatchedCleanSamples.length = rateMatchedCancellingSamples.length ∧
    localPassCount rateMatchedCleanSamples = localPassCount rateMatchedCancellingSamples ∧
    globalPassCount rateMatchedCleanSamples = globalPassCount rateMatchedCancellingSamples ∧
    deltaSum rateMatchedCleanSamples = deltaSum rateMatchedCancellingSamples ∧
    egdCount rateMatchedCleanSamples ≠ egdCount rateMatchedCancellingSamples ∧
    classCount isNGDTriple rateMatchedCleanSamples ≠ classCount isNGDTriple rateMatchedCancellingSamples ∧
    classCount isPGDTriple rateMatchedCleanSamples ≠ classCount isPGDTriple rateMatchedCancellingSamples ∧
    classCount isZDRTriple rateMatchedCleanSamples ≠ classCount isZDRTriple rateMatchedCancellingSamples :=
  same_lpr_gpr_and_delta_sum_different_egd

theorem clean_to_omega : rateMatchedCleanSamples.map toOmega = EvaluatorGluingDefect.sampleD := rfl
theorem cancelling_to_omega : rateMatchedCancellingSamples.map toOmega = EvaluatorGluingDefect.sampleC := rfl

theorem complete_source_counterexample_from_omega :
    rateMatchedCleanSamples.length = rateMatchedCancellingSamples.length ∧
    localPassCount rateMatchedCleanSamples = localPassCount rateMatchedCancellingSamples ∧
    globalPassCount rateMatchedCleanSamples = globalPassCount rateMatchedCancellingSamples ∧
    deltaSum rateMatchedCleanSamples = deltaSum rateMatchedCancellingSamples ∧
    egdCount rateMatchedCleanSamples ≠ egdCount rateMatchedCancellingSamples ∧
    classCount isNGDTriple rateMatchedCleanSamples ≠ classCount isNGDTriple rateMatchedCancellingSamples ∧
    classCount isPGDTriple rateMatchedCleanSamples ≠ classCount isPGDTriple rateMatchedCancellingSamples ∧
    classCount isZDRTriple rateMatchedCleanSamples ≠ classCount isZDRTriple rateMatchedCancellingSamples := by
  have h := EvaluatorGluingDefect.dashboard_rates_countermodel
  rcases h with ⟨hl,hlo,hg,hd,he,hn,hp,hz⟩
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [LggrICountGap.source_local_count,LggrICountGap.source_local_count,clean_to_omega,cancelling_to_omega]
    exact hlo.symm
  · rw [LggrICountGap.source_global_count,LggrICountGap.source_global_count,clean_to_omega,cancelling_to_omega]
    exact hg.symm
  · rw [LggrICountGap.source_delta_sum,LggrICountGap.source_delta_sum,clean_to_omega,cancelling_to_omega]
    exact hd.symm
  · rw [LggrIZeroGate.source_egd_count,LggrIZeroGate.source_egd_count,clean_to_omega,cancelling_to_omega]
    exact Ne.symm he
  · rw [source_class_count _ _ _ source_ngd,source_class_count _ _ _ source_ngd,clean_to_omega,cancelling_to_omega]
    exact Ne.symm hn
  · rw [source_class_count _ _ _ source_pgd,source_class_count _ _ _ source_pgd,clean_to_omega,cancelling_to_omega]
    exact Ne.symm hp
  · rw [source_class_count _ _ _ source_zdr,source_class_count _ _ _ source_zdr,clean_to_omega,cancelling_to_omega]
    exact Ne.symm hz

end WitnessedDifference.LggrITwoRateDashboard
