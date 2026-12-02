import number_theory.ostmann.arithmetic.HistoryBulkActualUniversalComparison
import number_theory.ostmann.conclusion.ActualDiagonalGoodComparison
import number_theory.ostmann.conclusion.ActualFourComparisonConsumer
import number_theory.ostmann.conclusion.ActualGoodCovarianceComparison
import number_theory.ostmann.Setup

namespace OAI

open _root_.Erdos970 _root_.OAI.Erdos970

open Erdos970.Erdos970Dependency.SiegelWalfisz

namespace Ostmann.Conclusion

theorem actual_no_decomposition : ∀ _d : Decomposition, False :=
  no_decomposition_of_actual_four_comparison_providers 17 17
    Ostmann.Arithmetic.HistoryBulkActualUniversalComparison.actual_singleComparisonProvider
    actual_diagonal_good_comparison_provider
    Ostmann.Arithmetic.HistoryBulkActualUniversalComparison.actual_badCovarianceComparisonProvider
    actualGoodCovarianceComparisonProvider

end Ostmann.Conclusion

end OAI
