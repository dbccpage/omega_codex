import Gln.GaussianModel.MaassForms.AdicConstants.Kernel
import Gln.GaussianModel.MaassForms.AdicConstants.LargeMatrices.Extension

noncomputable section
namespace Maass.Adic
open GaussianFoundations GaussianFoundations.Galois

variable {σ : Scale} {E : Type} [NontriviallyNormedField E] {ι : σ → Type} {k k' : Lin} [Tensor k] [Tensor k'] (𝒜 : Adic σ E k) (R : Chart ι) (j : SitedFieldEmbedding k k')

def map : Adic σ E k' := ⟨𝒜.toMatrices.map j, fun R _ h => by simp [𝒜.act_null R h]⟩

theorem map_op (a) : j.onMap (𝒜.op R a) = (𝒜.map j).op R a := by unfold op; split <;> simp [map]

theorem map_top : j (𝒜.top R) = (𝒜.map j).top R := by simp [top, map_op]

variable [∀ i, Fintype (ι i)] [Complete k] [Complete k']

theorem map_ker' (P) : j (𝒜.ker R P) = (𝒜.map j).ker R P := by simp [ker, sub, map_op]

theorem map_ker {P} (_ : IsCond P) : j (𝒜.ker R P) = (𝒜.map j).ker R P := map_ker' ..

end Maass.Adic
