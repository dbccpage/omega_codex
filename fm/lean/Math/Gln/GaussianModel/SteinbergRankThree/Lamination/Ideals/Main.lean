import Gln.GaussianModel.SteinbergRankThree.Lamination.Ideals.Products

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Filter Topology

variable [Datum] {σ : Scale} (K : Lin) [Tensor K] [ValuedField K] [AdicField σ K]

theorem ideals_of_sparse {V : Set Gt} (s : Sparse graphSpread V) (v : V ∈ 𝓝 1) : Frame.Ideals (frames K) V (rate * (4 * graphCostWidth + 1)) where
  disjoint := Ideals.disjoint s
  triangle a b c l A := Ideals.triangle s a b c l (mul_assoc rate .. ▸ A)
  mul_le := Ideals.mul_le s v
  le_mul := Ideals.le_mul s v

theorem exists_ideals : ∃ V ∈ 𝓝 1, ∃ C, Frame.Ideals (frames K) V C :=
  let ⟨V, v, s⟩ := (eventually_sparse graphSpread).exists_mem_of_smallSets; ⟨V, v, _, ideals_of_sparse K s v⟩

end SteinbergRankThree.Lam
