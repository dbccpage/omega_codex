import Gln.GaussianModel.RankTwo.BaseChange.GroundField

namespace RankTwoForms.Algebraicity₂.Gauss
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter

structure Rises {F A A' : Ground} (η : ℝ) (f : F.Hom A) (f' : F.Hom A') (y : ℕ → A.k.Sub Unit) (y' : ℕ → A'.k.Sub Unit) : Prop where
  subsheaf : A.S.V.Subsheaf (ulim _ y)
  field : A'.S.V.field (ulim _ y')
  rk_le : rk (ulim (hyperfilter ℕ) y') ≤ rk (ulim (hyperfilter ℕ) y) + η
  le : ∃ S : Set Site, S.Countable ∧ ∃ s ∈ hyperfilter ℕ, ∀ (ι : Type) [Fintype ι] (n : ι → ℕ) (N : F.k.Sub Unit) (a : ι → F.k.Sub Unit), ∀ Z ≤ N.right ι,
    (∀ j, n j ∈ s) → On Sᶜ N → (∀ j, On Sᶜ (a j)) → On Sᶜ Z →
      exc (f'.emb Z) (.pi fun j => f'.emb (a j) ⊔ y' (n j)) ≤ exc (f.emb Z) (.pi fun j => f.emb (a j) ⊔ y (n j)) + η * ∑ j, exc N (a j)

end RankTwoForms.Algebraicity₂.Gauss
