import OaiMub_PairTargets_Weighted0
import OaiMub_PairTargets_Weighted1
import OaiMub_PairTargets_Weighted2
import OaiMub_PairTargets_Weighted3
import OaiMub_PairTargets_Weighted4
import OaiMub_PairTargets_Weighted5
import OaiMub_PairTargets_Weighted6
import OaiMub_PairTargets_Weighted7
import OaiMub_PairTargets_Weighted8
import OaiMub_PairTargets_Weighted9
import OaiMub_PairTargets_Weighted10
import OaiMub_PairTargets_Weighted11
import OaiMub_PairTargets_Weighted12
import OaiMub_PairTargets_Weighted13
import OaiMub_PairTargets_Weighted14
import OaiMub_PairTargets_Weighted15
import OaiMub_PairTargets_Weighted16
import OaiMub_PairTargets_Weighted17
import OaiMub_PairTargets_Weighted18
import OaiMub_PairTargets_Weighted19
import OaiMub_PairTargets_Weighted20
import OaiMub_PairTargets_Weighted21
import OaiMub_PairTargets_Weighted22
import OaiMub_PairTargets_Weighted23
import OaiMub_PairTargets_Weighted24
import OaiMub_PairTargets_Weighted25
import OaiMub_PairTargets_Weighted26
import OaiMub_PairMoments_PairTermSums
import OaiMub_PairSources_Main
import OaiMub_PairTargets_Assembly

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
