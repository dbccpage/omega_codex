import Gln.GaussianModel.Foundations.LinearAlgebra.Homomorphisms

namespace Maass.HardSubspace₂
open GaussianFoundations Filter
variable {L : Lin} [Ranked L] {ι κ : Type} [Finite ι] [Finite κ]

noncomputable def moved (X : L.Sub ι) (g : Mat (κ × ι) (κ × ι)) : ℝ :=
  exc ((X.right κ).map g) (X.right κ) / (Nat.card κ * Nat.card ι)

def Separating (P : Class L) : Prop := ∃ c > (0 : ℝ), ∀ J : ℕ, ∀ ε > (0 : ℝ), ∃ᶠ n : ℕ in atTop,
  ∀ (k : Fin J → ℕ) (g : ∀ j, Mat ((Fin (k j) → Bool) × (Fin n → Bool)) ((Fin (k j) → Bool) × (Fin n → Bool))),
    ∃ X : L.Sub (Fin n → Bool), P X ∧ c ≤ moved X (.pull Prod.swap) ∧ ∀ j, c * moved X (g j) ≤ ε + (k j / n : ℝ) ^ c

end Maass.HardSubspace₂
