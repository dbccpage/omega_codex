import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.FixedSystems.Embeddings
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.FixedSystems.Mixtures
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.FixedSystems.Semicontinuity
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.BogomolovSubsystems
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.RiemannTheorem.Main

namespace SteinbergRankThree.Hodge.Variety
open GaussianFoundations Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω}

theorem IsSharp.exists_polarisation (sharp : V.IsSharp) (tight : ∀ η > 0, ∀ η' > 0, ∀ ε > 0, ∀ᶠ q in V.pads η', ∀ᶠ p in V.pads η,
    V.cls (p.1 * q.1) ⬝ V.cls (p.1 * q.1) ≤ (η + η') ^ 2 + ε) :
      ∃ H, Nef H ∧ H ⬝ H = 1 ∧ ∀ η > 0, Tendsto (fun p => V.cls p.1) (V.pads η) (𝓝 (η • H)) :=
  exists_polarisation_of (fun _ n _ e => sharp.pad_volume n e) tight

end SteinbergRankThree.Hodge.Variety
