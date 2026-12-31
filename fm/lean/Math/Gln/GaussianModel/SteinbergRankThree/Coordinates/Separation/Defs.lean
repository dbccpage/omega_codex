import Gln.GaussianModel.SteinbergRankThree.Coordinates.Defs

namespace SteinbergRankThree.Coordinates
open GaussianFoundations Maass Half

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [Complete K] [AdicAction σ K]

def Pattern.Basic (p : Pattern K) : Prop := ∃ ρ, (region Hs ρ).Nonempty ∧ ∃ s : Finset Addr, ∃ ε > 0,
  ∀ z ∈ region Hs ρ, ∀ ζ, ∃ u ∈ s, ε ≤ dist ((p.pull 1 u).value z ζ) (p.value z ζ)

end SteinbergRankThree.Coordinates
