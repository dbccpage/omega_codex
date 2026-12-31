import Gln.GaussianModel.RankTwo.CombinedTheorems
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsComparison.Main

set_option autoImplicit false

namespace Collection.Top

theorem copied_defs_eq_localLanglands_defs : @GeneralLinearForms.LocalLanglandsComparisonSteps.Copy.IsParameterAlmostEverywhere = @LocalLanglandsTheory.IsAttachedParameter ∧ @GeneralLinearForms.LocalLanglandsComparisonSteps.Copy.TemperedFin = @LocalLanglandsTheory.TemperedFin ∧ @GeneralLinearForms.LocalLanglandsComparisonSteps.Copy.trF = @LocalLanglandsTheory.finiteParameterCharacter :=
  ⟨rfl, rfl, rfl⟩

theorem localLanglands_duality_hypotheses : GeneralLinearForms.LocalLanglandsComparisonSteps.Given where
  transfers := transfers
  recs := LocalLanglandsTheory.localGlobal.1
  compatibility D h k _ A n ρ a := ⟨((LocalLanglandsTheory.localGlobal.2 D h).1 k A n ρ a).temperedFin, ((LocalLanglandsTheory.localGlobal.2 D h).1 k A n ρ a).fin⟩
  down := RamanujanSelberg.down
  hkL := RamanujanSelberg.hkL
  satU := RamanujanSelberg.satakeLocalComponentProperties_holds
  locD := RamanujanSelberg.linkedFormLocalComparison_holds

theorem localLanglands_correspondences_dual : GeneralLinearForms.LocalLanglandsComparisonSteps.Result := GeneralLinearForms.LocalLanglandsComparisonSteps.result localLanglands_duality_hypotheses

end Collection.Top
