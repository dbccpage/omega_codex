import Gln.Reciprocity.LocalLanglands.Archimedean.GammaEpsilonQuotient
import Gln.Reciprocity.LocalLanglands.Induction.BrauerInduction
import Gln.Reciprocity.LocalLanglands.Characters.Main
import Gln.Reciprocity.LocalLanglands.FunctionalEquations.Comparison
import Gln.Reciprocity.LocalLanglands.Consequences.GlobalCorrespondence
import Gln.Reciprocity.LocalLanglands.WeilGroups.Comparison
import Gln.Reciprocity.LocalLanglands.WeilGroups.FrobeniusEigenvalues
import Gln.Reciprocity.LocalLanglands.FunctionalEquations.DeligneSerreDivisors
import Gln.Reciprocity.LocalLanglands.EulerFactors.Main
import Gln.Reciprocity.LocalLanglands.CharacterFamily.GaloisCharacters
import Gln.Reciprocity.LocalLanglands.Consequences.Functoriality
import Gln.Reciprocity.LocalLanglands.Archimedean.DiscreteSeriesReflection
import Gln.Reciprocity.LocalLanglands.Induction.MackeyFormula
import Gln.Reciprocity.LocalLanglands.Archimedean.RealPlaceSigns
import Gln.Reciprocity.LocalLanglands.CuspidalSupport.HenniartIsometry
import Gln.Reciprocity.LocalLanglands.EulerFactors.RankinSelbergFactors
import Gln.Reciprocity.LocalLanglands.Characters.RankOne
import Gln.Reciprocity.LocalLanglands.Consequences.RootNumber
import Gln.Reciprocity.LocalLanglands.CuspidalSupport.JacquetShalikaBound
import Gln.Reciprocity.LocalLanglands.CuspidalSupport.WeilCharacter
import Gln.Reciprocity.LocalLanglands.Consequences.StrongArtin
import Gln.Reciprocity.LocalLanglands.FunctionalEquations.DeligneSerre
import Gln.Reciprocity.LocalLanglands.Weights.Main

namespace LocalLanglandsTheory
theorem localGlobal_of' (K : CompatibilityPrerequisites) (weil : St_weil) (reps : St_reps) (circle : St_circle) (seg : St_seg) (sep : St_sep) : LocalGlobal :=
  glue K weil reps circle seg sep s_gamma s_two lawsTranslation_holds s_bridge s_chars s_wt s_seven s_factor s_fac s_ev s_inner s_indRep s_ind s_family s_arch s_local s_cmp s_div
    deligneSerreDivisorComparison_holds rankOneCompatibility_holds henniartIsometry_holds brauerInductionReduction_holds cuspidalSupportCharacter_holds s_small s_fin s_outer s_root correspondenceOfCompatibility_holds s_transfers s_functoriality
end LocalLanglandsTheory
