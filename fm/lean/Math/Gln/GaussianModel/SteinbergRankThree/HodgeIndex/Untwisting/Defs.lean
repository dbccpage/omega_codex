import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Classes

namespace SteinbergRankThree.Hodge.Variety
open GaussianFoundations GaussianFoundations.Galois Maass Filter
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω}

def Steady (ξ : V.Cl) : Prop := ∀ ⦃𝓕 : Family V⦄ ⦃u : ℕ → ℕ⦄ ⦃X Y ζ ε⦄, (∀ n, 𝓕.unit n = u n) → 𝓕.Rational X → (∀ᶠ n in 𝓕.𝒰, V.Finite (Y n)) →
  𝓕.Covers Y X → (∀ Z, V.Finite Z → V.cls Z ⬝ ζ ≤ 𝓕.inter (fun n => Z ^ u n) X) → 0 < ε → ∀ᶠ n in 𝓕.𝒰, (ξ ⬝ ζ - ε) * 𝓕.unit n ≤ ξ ⬝ V.cls (Y n)

end SteinbergRankThree.Hodge.Variety
