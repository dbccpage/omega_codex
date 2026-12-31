import Gln.GaussianModel.Foundations.LinearAlgebra.Homomorphisms

namespace GaussianFoundations.Moduli
variable {L Ω : Lin} [Ranked L] [Ranked Ω]

def Imitates (P : Class L) (Q : Class Ω) : Prop :=
  ∀ ⦃I ι : Type⦄ [Finite I] [Finite ι] (X : I → Ω.Sub ι), (∀ i, Q (X i)) → ∀ ε > 0,
    ∃ (κ : Type) (_ : Finite κ) (Y : I → L.Sub κ) (u r : ℝ), 0 < u ∧ (∀ i, P (Y i)) ∧
      ∀ i j, |u * rk (Y i ⊓ Y j) - r - rk (X i ⊓ X j)| ≤ ε

end GaussianFoundations.Moduli
