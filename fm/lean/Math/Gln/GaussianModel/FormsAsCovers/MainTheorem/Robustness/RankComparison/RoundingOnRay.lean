import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.HilbertPolynomial
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.CoveredModuleRounding

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Compare

open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Transport.Frame Values Set
open Grand.Limit (Divisors)
open FormsAsCovers.Shear (tw)
open Products.Rough (ex submoduleKoszulLength)

def Rounds {d : ℕ} {C : ℝ} (k : Framing d C) (K N : ℕ) : Prop := ∀ ⦃P : Type⦄ [Divisors P] ⦃X : Summit.Model P d⦄ ⦃Y : X.Over⦄ ⦃H h z⦄ ⦃σ : Stability (Y.Cx H)⦄
  (f : IsSharp (Y.all.rich H) h C z σ) (E : Y.Sheaf H) (S : Products.GradedSubmodules E.M) ⦃D η⦄, IsThick E.cx → AreSmall Y D ((N : ℝ)⁻¹ • h) → 0 < η →
  (∀ x ∈ Icc (1 : ℝ) N, submoduleKoszulLength f.ample.axes.cen h (⊤ : Products.GradedSubmodules (Products.GradedSubmodules.quot S)) (x • h) ≤ η) →
  (∀ n ∈ Icc 1 N, ∀ g : Deg H, g.1 ∈ D → ∀ v, E.M.act (n • h) (n • h + g) (Y.all.of g 1) v ∈ S.1 _) →
  ∃ (Q : Y.Cx H) (π : E.M ⟶ rowsOf Q), (kind Y H D).Has h Q ∧ Exact.IsQuotient σ ((tw _ _ (k.o • h)).obj E.cx) ((tw _ _ (k.o • h)).obj Q) ∧
    Below (Y.all.rich H) h N 1 Q E.cx ∧
    ∀ x ∈ Icc (1 : ℝ) K, letI u := (π.app (x • h)).hom
      irreg Q (x • h) ≤ N * η ∧ ex ⊤ u.range ≤ N * η ∧ ex (S.1 _) u.ker ≤ N * η ∧ ex u.ker (S.1 _) ≤ N * η

end FormsAsCovers.Summit.Robustness.Compare
