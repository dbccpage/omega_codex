import Gln.GaussianModel.MaassForms.Variety.Classes

namespace Maass
open GaussianFoundations GaussianFoundations.Galois Filter Topology

def General.Fills {Ω : Lin} [Tensor Ω] (k : SubField Ω) (θ : ℝ) (X : Sys Ω) (N A G : Ω.Sub Unit) : Prop :=
  ∃ (S : Set Site) (P B Z : Ω.Sub Unit), (On S N ∧ On S A ∧ On S G ∧ On Sᶜ P ∧ On Sᶜ B) ∧ sys P B = X ∧ k Z ∧ N ⊓ P ≤ G ⊓ P ⊔ Z ∧
    exc Z (A ⊔ B) ≤ θ * (exc N A * exc P B)

namespace Varieties
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {ι : Type} [Fintype ι] (𝓕 : Varieties Ω ι) (N A G : ∀ n, (Ω n).Sub Unit)

structure IsSubsystem (σ : ℝ) : Prop where
  const : ∀ᶠ n in 𝓕.𝒰, 𝓕.const n (G n)
  le : ∀ᶠ n in 𝓕.𝒰, G n ≤ N n
  share : Tendsto (fun n => exc (G n) (A n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 σ)

structure IsGeneral : Prop where
  const : ∀ᶠ n in 𝓕.𝒰, 𝓕.const n (G n)
  le : ∀ᶠ n in 𝓕.𝒰, G n ≤ N n
  fills : ∀ θ > 0, ∃ X, 𝓕.Rational X ∧ ∀ᶠ n in 𝓕.𝒰, General.Fills (𝓕.const n) θ (X n) (N n) (A n) (G n)

end Varieties
end Maass
