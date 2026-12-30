import Gln.Reciprocity.AllWeights.Assembly.MainTheorems.AllTheorems
import Gln.Reciprocity.AllWeights.GaloisRepresentations.IwahoriSemistable.SemistablePlaces
import Gln.Results.Fronts.TransfersAndConsequences
import Gln.Reciprocity.FontaineMazur.Conclusions.EveryField
import Gln.Results.Clauses.MainTheorems
import Gln.Results.Clauses.SecondPart
import Gln.Results.Clauses.RankinSelbergFromTransfers
import Gln.Results.Clauses.AbelianVarieties.Assembly.Main
import Gln.Results.Clauses.AbelianVarieties.Assembly.MainFromFaltings
import Gln.Results.Clauses.AbelianVarieties.Assembly.GeometricTheorems
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.LanglandsGroupLocalParameters.FromTransfers

set_option autoImplicit false

namespace Collection.Top

theorem transfers : GeneralLinearForms.AdelicTransferComparison.Transfers := ReciprocityAllWeights.transfers

theorem combined_result : GeneralLinearForms.MainTheorems₃.Result := Collection.AutomorphicMainTheorems.result_of_transfers transfers

theorem everything : GeneralLinearForms.MainTheorems₃.Extras ∧ GeneralLinearForms.MainTheorems₃.Varieties ∧ GeneralLinearForms.Reciprocity.AlmostEverywhere :=
  Collection.AutomorphicMainTheorems.everything transfers

theorem reciprocity : ReciprocityAllWeights.GaloisAwayFromEll.Reciprocity ∧ ReciprocityAllWeights.CorrespondenceIsUnique ∧ ReciprocityAllWeights.GaloisAwayFromEll.AwayFromEll ∧
    ReciprocityAllWeights.GaloisConjugates.AlgebraicFormsAreArithmetic ∧ ReciprocityAllWeights.LocalGlobalCompatibility.Untwisted ∧ ReciprocityAllWeights.LocalGlobalCompatibility.GoodPlaces :=
  ReciprocityAllWeights.MainTheorems₅.reciprocity.2 (Collection.AutomorphicMainTheorems.reciprocity_existence_of_transfers transfers)

theorem semistablePlaces : ReciprocityAllWeights.LocalGlobalCompatibility.ForMatchingPairs fun σ R P => ReciprocityAllWeights.LocalGlobalCompatibility.SemistableAway σ R P ∧ ReciprocityAllWeights.LocalGlobalCompatibility.SemistableAbove σ R P :=
  ReciprocityAllWeights.LocalGlobalCompatibility.semistablePlaces reciprocity.1

theorem langlandsGroup : AutomorphicRepresentationsGL.IsRecs AutomorphicRepresentationsGL.rec' ∧ (∃ D : LocalLanglandsTheory.Datum, D.IsLanglands ∧ LocalLanglandsTheory.Compatibility D ∧ LocalLanglandsTheory.Correspondence D) ∧ LocalLanglandsTheory.Consequences :=
  ⟨LocalLanglandsTheory.localGlobal.1, LocalLanglandsTheory.ofClaim (GeneralLinearForms.Langlands.completedLFunctionComparison_of_transfers transfers)⟩

theorem langlandsGroup_tied : AutomorphicRepresentationsGL.IsRecs AutomorphicRepresentationsGL.rec' ∧
    ∃ D : LocalLanglandsTheory.Datum, D.IsLanglands ∧ GeneralLinearForms.Langlands.LocalParameterCompatibility D ∧ LocalLanglandsTheory.Compatibility D ∧ LocalLanglandsTheory.Correspondence D :=
  ⟨LocalLanglandsTheory.localGlobal.1, (GeneralLinearForms.Langlands.tied transfers).imp fun D h => ⟨h.1, h.2, (LocalLanglandsTheory.localGlobal.2 D h.1).1, (LocalLanglandsTheory.localGlobal.2 D h.1).2.1⟩⟩

theorem abelianVarieties : MainClauses.AbelianCuspForms.Faltings → MainClauses.AbelianCuspForms.TheoremB 2 → MainClauses.AbelianCuspForms.CorrespondenceAllNumberFields :=
  MainClauses.AbelianCuspForms.theorem1_of_faltings MainClauses.AbelianCuspForms.fromFermatFiles transfers

end Collection.Top
