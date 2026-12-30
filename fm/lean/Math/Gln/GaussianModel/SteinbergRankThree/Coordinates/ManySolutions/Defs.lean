import Gln.GaussianModel.SteinbergRankThree.Coordinates.Defs

noncomputable section

namespace SteinbergRankThree.Coordinates
open GaussianFoundations GaussianFoundations.Galois Maass Half

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [Complete K] [AdicAction σ K]

def ManySolutions (P : Class K) : Prop := ∀ A, IsThickness A → ∀ w > 0, ∀ ρ > 0, ∃ c > 0, ∀ δ > 0,
  ∃ (n : ℕ) (B : Fin n → Addr → ℝ) (Y : Fin n → K.Sub Unit), (∀ a, IsThickness (B a)) ∧ (∀ a, P (Y a)) ∧
    (∀ a u, 0 < B a u → B a u ≤ A u ∧ ∀ b, 0 < B b u → b = a) ∧
    (∀ X : K.Sub Unit, mass A * rk X ≤ ∑ a, mass (B a) * exc X (Y a) + ρ * rk X + δ) ∧
    ∀ (z : Hs) (𝕜 : Coef), 𝕜.Has z → c ≤ count (adic K 𝕜) (lower 𝕜 z.vec) w (.range fun a => ⟨0, B a, Y a⟩)

end SteinbergRankThree.Coordinates
