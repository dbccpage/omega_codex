import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.WeilPairingTheorems
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.ThetaSeriesConvergence
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.ThetaBasis
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.BasePointFree
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.PeriodMatrix
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.ParameterExistence
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.HolomorphicMapLinear
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.ParameterOfTorus
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.FormsSurjective
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.ThetaTransformation
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.Rigidity
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.HypersurfaceComplementConnected
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.ShortestVectorLowerBound
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.RadicalIdeal
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.MahlerCompactness
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.SymplecticStrongApproximation
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.NoetherNormalisation
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.EtaleNormalisation
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.TorsionContinuity
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.MetricComparison
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.ParameterLimit
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.Deformation
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.TorsionStationary
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.HolomorphicCharts
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.LevelCoversIrreducible
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.SmoothBase
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.LevelCovers

namespace AbelianMotives.ClassicalResults₂.SiegelFamily

theorem appellHumbertInputs_holds : AppellHumbertInputs := ⟨AppellHumbert₂.osgood, AppellHumbert₂.log, AppellHumbert₂.liouville, AppellHumbert₂.semi, AppellHumbert₂.symplectic, AppellHumbert₂.fourier, AppellHumbert₂.stCount⟩
theorem series_holds : StSeries := series appellHumbertInputs_holds
theorem basis_holds : StBasis := basis appellHumbertInputs_holds series_holds
theorem noBase_holds : StNoBase := noBase appellHumbertInputs_holds series_holds basis_holds
theorem realise_holds : StRealise := realise appellHumbertInputs_holds series_holds basis_holds period
theorem hom_holds : StHom := hom appellHumbertInputs_holds series_holds (lift appellHumbertInputs_holds)
theorem transport_holds : StTransport := transport appellHumbertInputs_holds series_holds basis_holds noBase_holds period
theorem rigid_holds : StRigid := rigid appellHumbertInputs_holds series_holds basis_holds noBase_holds
theorem torsion_holds : StTorsion := torsion appellHumbertInputs_holds
theorem limit_holds : StLimit := limit appellHumbertInputs_holds series_holds basis_holds period realise_holds hom_holds transport_holds
  (short appellHumbertInputs_holds) (mahler appellHumbertInputs_holds) torsion_holds (osc appellHumbertInputs_holds (onto appellHumbertInputs_holds) torsion_holds)
theorem deform_holds : StDeform := deform appellHumbertInputs_holds series_holds basis_holds noBase_holds hom_holds
theorem chart_holds : StChart :=
  chart appellHumbertInputs_holds series_holds realise_holds hom_holds rigid_holds deform_holds (still series_holds) limit_holds
theorem prime_holds : StPrime := prime appellHumbertInputs_holds series_holds realise_holds hom_holds conn deform_holds
theorem smooth_holds : StSmooth := smooth appellHumbertInputs_holds realise_holds prime_holds chart_holds proj etale
theorem level_holds : StLevel := level appellHumbertInputs_holds realise_holds symplecticStrongApproximation_holds radical prime_holds

end AbelianMotives.ClassicalResults₂.SiegelFamily
