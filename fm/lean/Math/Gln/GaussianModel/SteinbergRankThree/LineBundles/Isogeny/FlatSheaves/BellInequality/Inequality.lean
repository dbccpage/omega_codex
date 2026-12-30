import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.BellInequality.ProductBound
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.HeightBound
noncomputable section
namespace SteinbergRankThree.Isogeny.Layers
open Function
open scoped UpperHalfPlane
variable {S M ι : Type} [Ring S] [Algebra ℂ S] [AddCommGroup M] [Module S M] [Module ℂ M] [IsScalarTower ℂ S M] [Fintype ι] [DecidableEq ι]
  [HasDim S] {τ : Bool → ℍ}

theorem Bell.le_value [FinMod S M] [Strict S M] (T : Bell τ) (F : Sheaf S M ι τ) (e : Bool ↪ ι) {u : ℝ} (p : 0 < u) (h : F.values u = ⊤) :
    (T.bound - T.side ^ 4 * u) * size S M ≤ T.value F e :=
  have := e.injective.nontrivial
  T.le_value_of_count F e fun c c' => by simpa using F.le_realDim_plane_one h (s := Pi.single (e true) 1) (t := Pi.single (e true) 1) (by simp) _ c c'
