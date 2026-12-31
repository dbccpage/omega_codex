import Gln.Results.AllFields.CohomologyOfPairs.Adjunctions
import Gln.Results.AllFields.AffineReduction.AffineModel
import Gln.Results.AllFields.AffineReduction.GluingAffineSchemes
import Gln.Results.AllFields.WeightFiltration.PureObjects
import Gln.Results.AllFields.CohomologyOfPairs.ProperExcision
import Gln.Results.AllFields.CohomologyOfPairs.Continuity
import Gln.Results.AllFields.Duality.LimitPairings
import Gln.Results.AllFields.AffineReduction.Embedding
import Gln.Results.AllFields.WeightFiltration.GradedPieces
import Gln.Results.AllFields.ExtGroups.KoszulResolution
import Gln.Results.AllFields.ExtGroups.Limit
import Gln.Results.AllFields.WeightFiltration.NormalCrossings
import Gln.Results.AllFields.CohomologyOfPairs.Towers
import Gln.Results.AllFields.Duality.PairingVerdier
import Gln.Results.AllFields.Duality.Poincare
import Gln.Results.AllFields.WeightFiltration.StrataPurity
import Gln.Results.AllFields.WeightFiltration.Reduction
import Gln.Results.AllFields.AffineReduction.AffinePairCohomology
import Gln.Results.AllFields.CohomologyOfPairs.SmoothDevissage
import Gln.Results.AllFields.CohomologyOfPairs.AdicCohomology
import Gln.Results.AllFields.CohomologyOfPairs.Specialisation
import Gln.Results.AllFields.CohomologyOfPairs.OpenSpecialisation
import Gln.Results.AllFields.CohomologyOfPairs.SpreadingOut
import Gln.Results.AllFields.ExtGroups.ComplexFiltration
import Gln.Results.AllFields.ExtGroups.Resolutions
import Gln.Results.AllFields.WeightFiltration.Strictness
import Gln.Results.AllFields.CohomologyOfPairs.Unramified
import Gln.Results.AllFields.NormalCrossings.ProjectiveClosure
import Gln.Results.AllFields.NormalCrossings.Strata
import Gln.Results.AllFields.NormalCrossings.SmoothIntegral
import Gln.Results.AllFields.NormalCrossings.Configurations
import Gln.Results.AllFields.NormalCrossings.Crossings
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.LFunctionMain

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.Mixed.Base

theorem hrs : RelativeCohomologyLawsAllRings := Mixed.hrs subs

theorem etale_triple_long_exact_sequence : EtaleTripleLongExactSequence := Mixed.longExactSequence_of_openClosedFunctorLaws subs hrs

theorem towerLimitLaws_holds : TowerLimitLaws := Mixed.towerLimitLaws_holds filt

theorem chg : St_Chg := Mixed.chg subs hrs

theorem rels : St_Rels := Mixed.rels subs hrs etale_triple_long_exact_sequence extLaws towerLimitLaws_holds

theorem excOver : ExcisionOverField := Mixed.excisionOverField_of_steps baseChange_laws chg rels (exc subs hrs)

theorem devissage : St_Devissage := Mixed.devissage baseChange_laws Proper.modification

theorem adj : St_Adj := Mixed.adj subs extLaws

theorem cls : St_Class := Mixed.cls filt pd

theorem aff : St_Aff := Mixed.aff hrs etale_triple_long_exact_sequence chg rels affGeom (affCoh hrs etale_triple_long_exact_sequence)

theorem shift : St_Shift := Mixed.shift hrs chg rels towerLimitLaws_holds

theorem reduce : St_Reduce :=
  Mixed.reduce towerLimitLaws_holds rels aff embed shift (SchemeModifications.config Resolution.normalCrossings SchemeModifications.st_chart SchemeModifications.st_krull SchemeModifications.components SchemeModifications.st_family baseChange_laws) excOver

theorem all : St_All :=
  Mixed.all towerLimitLaws_holds cls reduce (master subs towerLimitLaws_holds extLaws (stair₁ towerLimitLaws_holds extLaws) (stair₂ towerLimitLaws_holds extLaws) (koszul subs) cls
    (Mixed.pure subs filt towerLimitLaws_holds (Mixed.dual towerLimitLaws_holds) extLaws rels adj (pairRes subs extLaws) pd cls) adj rels)

theorem cont : St_Cont := Mixed.cont subs hrs towerLimitLaws_holds lift rels

theorem spaces : St_Spaces :=
  Mixed.spaces filt towerLimitLaws_holds (Mixed.dual towerLimitLaws_holds) hrs rels adj (pairSub subs extLaws) all cont
    (overs baseChange_laws chg rels (exc subs hrs) (inj subs hrs baseChange_laws (semi baseChange_laws (semiAffine baseChange_laws))))

theorem unramified : Unramified := Mixed.unramified towerLimitLaws_holds hrs chg rels reduce spread (spec subs hrs etale_triple_long_exact_sequence (specOpen subs hrs))

theorem compact : CompactSupport := Mixed.compact towerLimitLaws_holds rels (excision_for_proper_maps hrs etale_triple_long_exact_sequence rels excOver devissage)

theorem strict : St_Strict := Mixed.strict filt cls (gr filt)

end MainClauses.ArithmeticGeometry.Mixed.Base
