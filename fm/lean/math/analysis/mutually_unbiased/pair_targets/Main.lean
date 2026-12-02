import analysis.mutually_unbiased.pair_targets.Weighted0
import analysis.mutually_unbiased.pair_targets.Weighted1
import analysis.mutually_unbiased.pair_targets.Weighted2
import analysis.mutually_unbiased.pair_targets.Weighted3
import analysis.mutually_unbiased.pair_targets.Weighted4
import analysis.mutually_unbiased.pair_targets.Weighted5
import analysis.mutually_unbiased.pair_targets.Weighted6
import analysis.mutually_unbiased.pair_targets.Weighted7
import analysis.mutually_unbiased.pair_targets.Weighted8
import analysis.mutually_unbiased.pair_targets.Weighted9
import analysis.mutually_unbiased.pair_targets.Weighted10
import analysis.mutually_unbiased.pair_targets.Weighted11
import analysis.mutually_unbiased.pair_targets.Weighted12
import analysis.mutually_unbiased.pair_targets.Weighted13
import analysis.mutually_unbiased.pair_targets.Weighted14
import analysis.mutually_unbiased.pair_targets.Weighted15
import analysis.mutually_unbiased.pair_targets.Weighted16
import analysis.mutually_unbiased.pair_targets.Weighted17
import analysis.mutually_unbiased.pair_targets.Weighted18
import analysis.mutually_unbiased.pair_targets.Weighted19
import analysis.mutually_unbiased.pair_targets.Weighted20
import analysis.mutually_unbiased.pair_targets.Weighted21
import analysis.mutually_unbiased.pair_targets.Weighted22
import analysis.mutually_unbiased.pair_targets.Weighted23
import analysis.mutually_unbiased.pair_targets.Weighted24
import analysis.mutually_unbiased.pair_targets.Weighted25
import analysis.mutually_unbiased.pair_targets.Weighted26
import analysis.mutually_unbiased.pair_moments.PairTermSums
import analysis.mutually_unbiased.pair_sources.Main
import analysis.mutually_unbiased.pair_targets.Assembly

namespace OAI

namespace MUB6.Certificate.PairTargetSemantics

open scoped BigOperators

theorem expandedIdentity0 {H : CMatrix} (hH : IsHadamard H) :
    (47029248 : ℝ) * expanded0 H =
      Integer.Sparse.eval integerMerge24 (PairSemantics.momentVector H) := by
  rw [integerMergeEval24]
  unfold expanded0
  rw [sum_terms0_expand]
  simp only [mul_add]
  rw [weightedTerm0 hH, weightedTerm1 hH, weightedTerm2 hH, weightedTerm3 hH, weightedTerm4 hH, weightedTerm5 hH, weightedTerm6 hH, weightedTerm7 hH, weightedTerm8 hH, weightedTerm9 hH, weightedTerm10 hH, weightedTerm11 hH, weightedTerm12 hH, weightedTerm13 hH, weightedTerm14 hH, weightedTerm15 hH, weightedTerm16 hH, weightedTerm17 hH, weightedTerm18 hH, weightedTerm19 hH, weightedTerm20 hH, weightedTerm21 hH, weightedTerm22 hH, weightedTerm23 hH, weightedTerm24 hH, weightedTerm25 hH]

theorem certificate_zero0 {H : CMatrix} (hH : IsHadamard H) : expanded0 H = 0 := by
  have hz := PairSourceBridge.targetZero0 hH
  unfold PairSourceBridge.momentVector at hz
  rw [← Integer.Sparse.eval_reindex] at hz
  rw [Integer.Sparse.eval_perm finalReindex0] at hz
  have he := expandedIdentity0 hH
  rw [hz] at he
  linarith

theorem expandedIdentity1 {H : CMatrix} (hH : IsHadamard H) :
    (47029248 : ℝ) * expanded1 H =
      Integer.Sparse.eval integerMerge49 (PairSemantics.momentVector H) := by
  rw [integerMergeEval49]
  unfold expanded1
  rw [sum_terms1_expand]
  simp only [mul_add]
  rw [weightedTerm0 hH, weightedTerm1 hH, weightedTerm2 hH, weightedTerm3 hH, weightedTerm4 hH, weightedTerm5 hH, weightedTerm6 hH, weightedTerm7 hH, weightedTerm8 hH, weightedTerm9 hH, weightedTerm10 hH, weightedTerm11 hH, weightedTerm12 hH, weightedTerm13 hH, weightedTerm14 hH, weightedTerm15 hH, weightedTerm16 hH, weightedTerm17 hH, weightedTerm18 hH, weightedTerm19 hH, weightedTerm20 hH, weightedTerm21 hH, weightedTerm22 hH, weightedTerm23 hH, weightedTerm24 hH, weightedTerm26 hH]

theorem certificate_zero1 {H : CMatrix} (hH : IsHadamard H) : expanded1 H = 0 := by
  have hz := PairSourceBridge.targetZero1 hH
  unfold PairSourceBridge.momentVector at hz
  rw [← Integer.Sparse.eval_reindex] at hz
  rw [Integer.Sparse.eval_perm finalReindex1] at hz
  have he := expandedIdentity1 hH
  rw [hz] at he
  linarith

end MUB6.Certificate.PairTargetSemantics

end OAI
