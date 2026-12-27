/- Co-import regression for PR #1277 M02: 187 (Int) and 188 (Rat) previously
   shared namespace WitnessedDifference.WdpBatch8 with 25 colliding names.
   Home: fm/lean/Verifications/ (regression check, not part of the Aleph
   aggregate root; neither module is imported by Aleph.lean). Compile with
   the Aleph modules on LEAN_PATH, e.g. under pinned v4.33.0 and v4.35.0.
   AuthorityEffect: None. -/
import Aleph.«1.1.0.0.187.WdpBatch8»
import Aleph.«1.1.0.0.188.WdpBatch8Rat»

#check @WitnessedDifference.WdpBatch8.snPi0
#check @WitnessedDifference.WdpBatch8Rat.snPi0
#check @WitnessedDifference.WdpBatch8.sixCostTwoMinima
#check @WitnessedDifference.WdpBatch8Rat.sixCostTwoMinima
#check @WitnessedDifference.WdpBatch8.sixCostTwoMinima_has_duplicates
#check @WitnessedDifference.WdpBatch8.all_branches_terminate_iff_zero_cut_or_open
#check @WitnessedDifference.WdpBatch8Rat.all_branches_terminate_iff_zero_cut_or_open
#check @WitnessedDifference.WdpBatch8.weightedEdgeL1
#check @WitnessedDifference.WdpBatch8Rat.weightedEdgeL1
