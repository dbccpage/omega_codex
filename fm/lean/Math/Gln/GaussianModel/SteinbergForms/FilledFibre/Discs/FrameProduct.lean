import Gln.GaussianModel.SteinbergForms.FilledFibre.FractionOperators.FractionConstruction

noncomputable section
namespace SteinbergForms.Filling.Discs
open GaussianFoundations Maass RankTwoForms ValuedField Stage
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop
variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {α J : Type} [Fintype α]

structure Bridge (T Z : Set Site) (π : α → Bop K) (p s : J → Bop K) (r : J → α → Bop K) (U V : Bop K) (θ δ ε : ℝ) : Prop where
  left : IsProj U ∧ U.On T ∧ 0 < U.rank
  right : IsProj V ∧ V.On Z
  out : ∃ (z : α → Bop K) (n : Bop K), (∀ i, (z i).On T ∧ Deep (-δ) (z i) ∧ z i * U = z i ∧ (1 - ε) * U.rank ≤ (z i).count δ) ∧
    (n.On Z ∧ Deep (-δ) n ∧ n * V = n) ∧ ∀ j, ∃ M, Deep (-δ) M ∧ Small θ (ε * (V.rank * (p j).rank)) (mix π z * s j - mix π (r j) * n * M)

end SteinbergForms.Filling.Discs
