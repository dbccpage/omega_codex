import Gln.Functoriality.SmallRank.Statements.SolubleTransfers.NonNormalExtensions
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.Statement
import Gln.Reciprocity.FontaineMazur.Automorphy.Statement

open NumberField Polynomial

namespace FontaineMazurTheory

def EllipticCurvesAreModular (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ (W : WeierstrassCurve F) [W.IsElliptic], ∃ π : RamanujanSelberg.RealIsobaricSum F, π.Unitary ∧
    ∀ v, TotallyRealModularity.Good W v → π.HasIsobaricSatakeParameters v (X ^ 2 - C ((TotallyRealModularity.a W v : ℂ) / (√(TotallyRealModularity.q v) : ℝ)) * X + 1 : ℂ[X]).roots

def AutomorphyFromEllipticCurves : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], RamanujanSelberg.C1 ℚ F → RamanujanSelberg.BaseChangeExists ℚ F → SolubleTowers.TensorProductWithTemperedFactor F → EllipticCurvesAreModular F →
    PureRepresentationsAreAutomorphic F RamanujanSelberg.Form.IsTemperedAtAlmostAllPlaces

end FontaineMazurTheory
