import Gln.GaussianModel.MaassForms.Variety.Systems

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {Ω : Lin} [Tensor Ω]

structure NoEntropy (k : SubField Ω) (A : Ω.Sub Unit) : Prop where
  direct {q : ℝ} : 1 < q → Tendsto (fun m : ℕ => (sys ⊤ A ^ m).hull k (q ^ m) / q ^ m) atTop (𝓝 0)
  opposite {q : ℝ} : 1 < q → Tendsto (fun m : ℕ => (sys A ⊥ ^ m).hull k (q ^ m)⁻¹) atTop (𝓝 0)

end SteinbergRankThree
