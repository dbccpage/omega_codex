import Gln.GaussianModel.RankTwo.SignComparison.Cuts.Main
import Gln.GaussianModel.RankTwo.SignComparison.NearClasses.Main

namespace RankTwoForms.Stage
open GaussianFoundations Maass Points Descent Filter Same
open scoped RealInnerProductSpace

theorem both (X : Stage) (diagonals : HasDiagonals X.S) (φ) (type : IsType φ) : ∀ᶠ F in typicalFar X.W, F.IsFine → ∀ f (good : F.IsGood X.R f),
    ∃ η, Reciprocal X.Q φ good η ∧
      ∀ (E : Coeff X.S) (e : E.Hom (huge good 0).coeff) v, Homogeneous X.Q e → (∀ Z, ⟪Z, v⟫ = ⟪e.prim Z, η 0⟫) → HasKnives v :=
  (X.reciprocal diagonals type).mono fun _ h _ f good => (h f good).imp fun _ ⟨r, h⟩ => ⟨r, fun E e _ k => (h E e k).hasKnives (r.near 0 rfl)⟩

end RankTwoForms.Stage
