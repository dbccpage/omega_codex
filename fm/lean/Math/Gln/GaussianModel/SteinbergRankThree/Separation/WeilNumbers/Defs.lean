import Gln.GaussianModel.SteinbergRankThree.Shimura.Defs

noncomputable section
namespace SteinbergRankThree.Separation
open Filter Topology GaussianFoundations.Ideles
open scoped MatrixGroups

def slope (p : ℕ) [Fact p.Prime] : SL(3, ℚ_[p]) := ⟨Matrix.diagonal ![(p : ℚ_[p]) ^ 2, (p : ℚ_[p])⁻¹, (p : ℚ_[p])⁻¹], by
  have : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp [Fin.prod_univ_three]; field_simp⟩

variable [Datum]

def ManyWeil : Prop := ∀ (p : ℕ) [Fact p.Prime] (v : Place E) (s : Split ℚ_[p]), s.IsAt v → ∀ O : Set G, IsOpen O →
  (∃ γ ∈ O, Commute (s.mat γ.1.1) (Matrix.single 0 0 1)) → ∃ c > 0, ∀ᶠ n : ℕ in atTop, ∃ t : Finset (E × E), c * (p : ℝ) ^ (3 * n) ≤ t.card ∧
    ∀ a ∈ t, ∃ (δ : Γ) (g : G), (divisionReducedTrace δ.1.1, reducedSecondCoeffBase δ.1.1) = a ∧ Inert δ.1.1 ∧
      ∃ γ ∈ O, Commute (s.mat γ.1.1) (Matrix.single 0 0 1) ∧ g * Γ.toG δ * g⁻¹ = s.sl (slope p ^ n) * γ

end SteinbergRankThree.Separation
