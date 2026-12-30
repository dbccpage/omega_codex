import Gln.Reciprocity.AllWeights.AutomorphicForms.Transfers.ExactStatement
import Gln.Reciprocity.AllWeights.AutomorphicForms.Transfers.InducedEulerPolynomial
import Gln.AutomorphicForms.GeneralLinear.BridgeTransfers.Equivalence
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Adeles.HaarMeasure
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Averages.Main
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.AdelicGroup.CuspForms
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.SatakeParameterComparison

open NumberField IsDedekindDomain Filter
open GeneralLinearForms.RamanujanBridge.Top

theorem ReciprocityAllWeights.cusps : GeneralLinearForms.AdelicTransferComparison.Cusps :=
  have mu := GeneralLinearForms.Proofs₂.AdeleHaarMeasure.main adele_basic_properties adelic_box adelic_strong_approximation₂
  have av := GeneralLinearForms.Proofs₂.AdelicAverages.main adele_basic_properties adelic_box adelic_strong_approximation₂ mu
  have cu := GeneralLinearForms.Proofs₂.AdelicCuspForms.main adelic_strong_approximation₂ mu av
  ⟨av, cu, fun _ _ _ _ _ => GeneralLinearForms.Main.SatakeParameterComparison.isCuspForm s_Ra_adelesLocallyCompact adelic_box adelic_strong_approximation₂ av cu⟩

theorem ReciprocityAllWeights.transfers_of_exact (h : GeneralLinearForms.Transfers.Exact) : GeneralLinearForms.AdelicTransferComparison.Transfers := by
  refine (GeneralLinearForms.AdelicTransferComparison.equiv ReciprocityAllWeights.cusps).2 fun k _ _ => ⟨fun f g => ((h k).1 f g).imp fun _ p => p.2.1,
    fun K _ _ _ => ⟨fun f => ?_, fun f => (((h k).2 K).2 f).imp fun _ p => p.2.2.1⟩⟩
  refine (((h k).2 K).1 f).imp fun Y hY => ?_
  filter_upwards [ReciprocityAllWeights.Euler.eventually_above (F := k) (K := K) (P := fun _ => True) (.of_forall fun _ => trivial)] with v hv b p
  exact hY.2.2.1 v b fun w hw => ⟨(hv w hw).1, p w hw⟩
