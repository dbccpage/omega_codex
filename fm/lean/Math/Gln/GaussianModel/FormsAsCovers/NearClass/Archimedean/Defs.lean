import Gln.GaussianModel.FormsAsCovers.NearClass.NormBound.Defs

namespace FormsAsCovers.Near

open Tests

variable {P : Type} (T : Sheaves P) (E : P → ℝ)

def Shallow (K : ℝ) : Prop := ∀ ⦃A M t c a⦄, -A ∈ T.Nef → -A ⊔ 0 ∈ T.Nef → T.LiesOn A M → T.IsTest (fun _ => True) c t → 0 ≤ a →
  (∀ l : ℕ, ∃ (ι : Type) (_ : Fintype ι) (D : ι → P → ℝ), (∀ i, T.Eff (D i)) ∧ ∑ i, D i ≤ A ⊔ 0 ∧ (l : ℝ) • (A ⊔ 0 - ∑ i, D i) ≤ E ∧
    ∀ i N, T.LiesOn (D i) N → Inherits T M N → |t N| ≤ a * T.mass N) → |t M| ≤ K * a * T.mass M

end FormsAsCovers.Near
