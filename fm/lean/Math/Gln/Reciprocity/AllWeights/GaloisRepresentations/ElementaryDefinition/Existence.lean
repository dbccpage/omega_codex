import Gln.Reciprocity.AllWeights.GaloisRepresentations.ElementaryDefinition.CuspFormToStandard
import Gln.AutomorphicForms.GeneralLinear.BridgeGalois.Equivalence
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.SatakeParameterComparison
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Adeles.HaarMeasure
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Averages.Main
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.AdelicGroup.CuspForms

namespace ReciprocityAllWeights.RankinSelbergTransfers
open GeneralLinearForms.RamanujanBridge.Top

theorem cusps : GeneralLinearForms.AdelicTransferComparison.Cusps :=
  have mu := GeneralLinearForms.Proofs₂.AdeleHaarMeasure.main adele_basic_properties adelic_box adelic_strong_approximation₂
  have av := GeneralLinearForms.Proofs₂.AdelicAverages.main adele_basic_properties adelic_box adelic_strong_approximation₂ mu
  have cu := GeneralLinearForms.Proofs₂.AdelicCuspForms.main adelic_strong_approximation₂ mu av
  ⟨av, cu, fun _ _ _ _ _ => GeneralLinearForms.Main.SatakeParameterComparison.isCuspForm s_Ra_adelesLocallyCompact adelic_box adelic_strong_approximation₂ av cu⟩

theorem existence_of_claim (h : GeneralLinearForms.InfinitesimalCharacterComparison.Claim) : ∀ (F : Type) [Field F] [NumberField F], ReciprocityAllWeights.GaloisAwayFromEll.AlgebraicFormsHaveRepresentations F :=
  GeneralLinearForms.InfinitesimalCharacterComparison.ofClaim cusps galFrom h

end ReciprocityAllWeights.RankinSelbergTransfers
