import Gln.Reciprocity.RegularWeight.Statements.EndStatements.Nonvacuity
open DworkFamily.St NumberField
namespace RegularReciprocity.St
def StrongIrr {p n : ℕ} [Fact p.Prime] (F : Fld) (ρ : Rep p n) : Prop := ∀ L : Fld, F ≤ L → FiniteDimensional ℚ L → Irr L ρ
def BigExist : Prop := ∀ (p : ℕ) [Fact p.Prime],
  (∃ (F : Fld) (_ : NumberField F) (ρ : Rep p 2) (μ : _), IsCMField F ∧ RegGeom .dR F μ ρ ∧ StrongIrr F ρ) ∧
  ∀ m₀, ∃ (m : ℕ) (F : Fld) (_ : NumberField F) (ρ : Rep p m) (μ : _), m₀ ≤ m ∧ IsCMField F ∧ RegGeom .dR F μ ρ ∧ StrongIrr F ρ
end RegularReciprocity.St
