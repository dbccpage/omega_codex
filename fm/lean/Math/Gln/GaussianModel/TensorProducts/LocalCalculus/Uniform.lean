import Gln.GaussianModel.TensorProducts.LocalCalculus.PresentationExistence
import Gln.GaussianModel.TensorProducts.LocalCalculus.Exact

noncomputable section
namespace GaussianTensorProducts
open Grand.Limit Finset

variable {I P : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {ι κ J : Type} {R : ι → ℝ} {𝒯 𝒮 : Theory R P} {A : ι → Type} {s : ∀ i, Finset (A i)}
  {ϑ : ι → P → ℝ} {t : ι → ℝ} {X : ι → Loc P} {S : ι → Set P}

namespace Theory

namespace Solid
theorem cert (h : 𝒯.Solid X) (b : 𝒯.Slim ϑ) (e : 𝒯.NullOff S fun i => GaussianTensorProducts.cut (ϑ i) * X i) : 𝒯.Cert S ϑ fun i W _ => eval W (X i) := by
  exact Calculus.solid_certificate h b e

theorem certificate_symm (h : 𝒯.Solid X) (e : 𝒯.IsTest ϑ X) : 𝒯.Cert (fun _ => ∅) ϑ fun i W W' => cl W' * eval W (X i) - cl W * eval W' (X i) := by
  exact Calculus.solid_certificate_symm h e
end Solid

end Theory
end GaussianTensorProducts
