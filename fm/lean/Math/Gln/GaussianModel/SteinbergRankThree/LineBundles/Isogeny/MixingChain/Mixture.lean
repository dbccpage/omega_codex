import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.Defs
namespace SteinbergRankThree.Isogeny.GaussianMixingBounds
open Matrix Sheaf
open scoped UpperHalfPlane
variable {τ : Bool → ℍ} {b : ℕ}

def Spells (Λ : ℕ) (ω : Matrix (Fin b) (Fin b) ℤ) (T : Twist τ (Fin b ⊕ Fin b)) : Prop :=
  ∀ f, ∃ ε : Fin b → ℤˣ, T.M f = (2 : ℤ) • fromBlocks 0 ((bif f then Λ else -Λ : ℤ) • ω) ((bif f then Λ else -Λ : ℤ) • ωᵀ)
    (of fun j k => if j = k then 0 else ∑ i, ε i * ω i j * ω i k)
