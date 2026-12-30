import Gln.GaussianModel.RankTwo.BaseChange.Classes

noncomputable section
namespace RankTwoForms.Surf
open GaussianFoundations GaussianFoundations.Galois Maass

variable {k : Lin} [Tensor k] [Complete k] (S : Surf k) {ι : Type} [Finite ι]

open Classical in
@[irreducible] def poles (Y : (Fun k).Sub ι) : S.SystemClass₂ :=
  if h : S.V.Subsheaf Y ∧ ∃ Φ : (Fun k).Sub (ι ⊕ Unit), IsPacking Φ ∧ S.V.const Φ ∧ Indep Y Φ then (Nat.card ι : ℝ) • S.chern (pack h.2.choose Y) else 0

end RankTwoForms.Surf
