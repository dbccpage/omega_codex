import Gln.Motives.AbelianVarieties.Comparison.MostPrimesBound
import Gln.Motives.AbelianVarieties.Comparison.SquareRootCancellation
import Gln.Motives.AbelianVarieties.Comparison.SumOverPlaces
import Gln.Motives.AbelianVarieties.Weights.Purity.Main
import Gln.Motives.AbelianVarieties.Weights.Representation.Main
import Gln.Motives.AbelianVarieties.Weights.NumberField.SumOverPlaces
import Gln.Motives.AbelianVarieties.Weights.LFunction.Main
import Gln.Motives.AbelianVarieties.Weights.SatoTate.Main
import Gln.Motives.AbelianVarieties.Weights.Variety.Main

namespace Weights
variable (ℓ ℓ' : ℕ) [Fact ℓ.Prime] [Fact ℓ'.Prime]

theorem mostPrimesBoundEveryPrime_five : Statement.MostPrimesBoundEveryPrime ℓ 5 :=
  AbelianMotives.ModelBaseHypothesis.mostPrimesBoundEveryPrime_holds ℓ 5

theorem firstWeightTheoremNumberField_five : Statement.MostPrimesBoundEveryPrimeNumberField ℓ 5 :=
  AbelianMotives.ModelBaseHypothesis.firstWeightTheoremNumberField_of_prime ℓ 5

theorem square_root_cancellation_weights : Statement.TheoremB ℓ := AbelianMotives.ModelBaseHypothesis.square_root_cancellation ℓ

theorem theoremC : Statement.PurityOfConstituents ℓ 5 := Purity.theoremC (mostPrimesBoundEveryPrime_five ℓ) (square_root_cancellation_weights ℓ)

theorem secondWeightTheoremNumberField_five : Statement.PurityOfConstituentsNumberField ℓ 5 := Purity.secondWeightTheoremNumberField_of_secondWeightTheorem (theoremC ℓ)

theorem traceSum : TraceSumTheorem ℓ := AbelianMotives.ModelBaseHypothesis.traceSum ℓ

theorem primeSumTheorem : PrimeSumTheorem ℓ := Field.primeSum_of_traceSum (traceSum ℓ)

theorem weightDecomposition : Purity.WeightDecomposition ℓ :=
  Purity.weightDecomposition (Purity.systemPurity (secondWeightTheoremNumberField_five ℓ))

theorem lFunctionTheorem : Statement.LFunctionZeroFreeHalfPlane ℓ := LFunction.lFunctionTheorem (primeSumTheorem ℓ)

theorem satoTateTheorem : Statement.SatoTateTheorem ℓ := SatoTate.satoTateTheorem (traceSum ℓ)

theorem theoremD : Statement.TheoremD ℓ := Variety.theoremD (lFunctionTheorem ℓ) (satoTateTheorem ℓ)

theorem cuspFormTheorem : Statement.CuspFormTheorem ℓ :=
  LFunction.cuspFormTheorem (traceSum ℓ) (primeSumTheorem ℓ) (weightDecomposition ℓ)

theorem independenceOfEll_holds : Statement.IndependenceOfEllOverRat ℓ ℓ' :=
  Rep.theoremF (mostPrimesBoundEveryPrime_five ℓ) (traceSum ℓ) (traceSum ℓ') (weightDecomposition ℓ) (weightDecomposition ℓ')

theorem weightTheoremWithTraces_holds : Statement.IndependenceOfEllNumberField ℓ ℓ' :=
  Rep.weightTheoremWithTraces_of_traceSumTheorem (traceSum ℓ) (traceSum ℓ') (weightDecomposition ℓ) (weightDecomposition ℓ')

end Weights
