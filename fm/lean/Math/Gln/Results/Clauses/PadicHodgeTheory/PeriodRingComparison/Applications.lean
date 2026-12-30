import Gln.Results.Clauses.PadicHodgeTheory.PeriodRingComparison.Main
import Gln.Results.Clauses.PadicHodgeTheory.PeriodRingComparison.NumberFieldComparison
import Gln.Results.Clauses.PadicHodgeTheory.PeriodRingComparison.AdmissibilityComparison
import Gln.Results.Clauses.PadicHodgeTheory.PeriodRingComparison.CohomologyCuspForms
import Gln.Results.Clauses.PadicHodgeTheory.PeriodRingComparison.WeightMonodromy
import Gln.Results.Clauses.LFunctions.Varieties.HodgeNumbersMain
import Gln.Results.Clauses.Statements.Definitions.ChosenObjects
import Gln.GaussianModel.RankTwo.SupplementaryTheorems

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.Ring

theorem fieldsAgree : EveryField ∧ AdmissibleAgrees :=
  ⟨everyField base st_basis periodRingsComparison_holds functors, admissibleAgrees base st_basis periodRingsComparison_holds functors⟩

theorem applications : MainClauses.ArithmeticGeometry.Words ∧ Rings ∧ Applications :=
  ⟨MainClauses.ArithmeticGeometry.words, rings, applications_of rings functors wordsAgree
    Collection.Top.weightMonodromy.2.1 Collection.Top.weightMonodromy.2.2.2.1.2 Variety.result.2.2.2.1 hodgeTate.2 ReciprocityAllWeights.MainTheorems₅.rings.1
    Collection.Top.reciprocity.1 Collection.Top.reciprocity.2.2.2.2.1 Collection.Top.reciprocity.2.2.2.2.2
    (fun _ => Collection.Top.semistablePlaces) Collection.TransferMainTheorems.semisimple.1⟩

theorem weights : MainClauses.ArithmeticGeometry.Words ∧ Rings ∧ Functors ∧ FontaineDefinitionsAgree ∧ Weights :=
  ⟨MainClauses.ArithmeticGeometry.words, rings, functors, wordsAgree, weights_of rings functors wordsAgree⟩

end MainClauses.ArithmeticGeometry.Ring
