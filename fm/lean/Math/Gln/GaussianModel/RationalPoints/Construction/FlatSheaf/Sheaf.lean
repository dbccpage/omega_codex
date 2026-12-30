import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.SheafOfOptimalSequences
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.LimitExists
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.SmoothedSubsheaves
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.OptimalSequence

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I ι : Type} [AddCommGroup U]
  [Module ℝ U] [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U] [Finite ι] {k : Type} [Field k] [Module k L.M] [Scalars k L] [c.C.toClass.HasScalars k]
  {W : Stages c U I} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {K : Lin} [Ranked K] [Module k K.M] [Linear k K]

namespace Stages

theorem IsWeaklyFlat.exists_gives (h : W.IsWeaklyFlat 𝒰) (sw : c.C.HasSwaps) (Λ : W.Limit 𝒰 k K) : ∃ F, Λ.Gives F :=
  h.neutral.exists_gives sw Λ (fun f n => ⟨_, f.htForm_apply n⟩) (h.exists_best sw)

variable (k) in
theorem IsWeaklyFlat.exists_sheaf (h : W.IsWeaklyFlat 𝒰) (sw : c.C.HasSwaps) :
    ∃ (K : Lin) (_ : Ranked K) (_ : Complete K) (_ : Module k K.M) (_ : Linear k K) (Λ : W.Limit 𝒰 k K) (F : FlatSheaf k U K), Λ.Gives F :=
  let ⟨K, _, _, _, ⟨Λ⟩⟩ := W.exists_limit k h.size; ⟨K, _, Λ.complete, _, _, Λ, h.exists_gives sw Λ⟩

end Stages
end GaussianFoundations.Points.Construction.Flat
