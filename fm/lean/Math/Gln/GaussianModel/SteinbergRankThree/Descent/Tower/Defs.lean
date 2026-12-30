import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Defs

namespace SteinbergRankThree.Descent
open RankTwoForms RankTwoForms.Hybrid RankTwoForms.Surf Filter

def HasTowers (K : RankTwoForms.Ground) : Prop := ∀ {F : RankTwoForms.Ground} (e : K.Hom F) {D : F.S.Prim}, D ≠ 0 → Nef (1 / 2, D) → Nef (1 / 2, -D) →
  ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ ε > 0, ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ (β : Type) [Fintype β], Fintype.card β ≤ ρ⁻¹ ^ n →
    ∀ {A₀ A : Multi} (base : A₀.Hom A) (low : ∀ j, K.Hom (A₀.ground j)) (high : ∀ j, F.Hom (A.ground j)),
      (∀ j, (base.ground j).comp (low j) = (high j).comp e) →
        ∃ lam, Nef lam ∧ ‖lam - (1, D)‖ ≤ ε ∧ Nonempty (RankTwoForms.Hybrid.Tower base (fun j : Fin n => (high j).cl lam) β (ρ ^ n) (2 ^ n ^ C))

end SteinbergRankThree.Descent
