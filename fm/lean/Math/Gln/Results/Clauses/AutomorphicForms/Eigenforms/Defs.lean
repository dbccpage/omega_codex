import Mathlib

set_option autoImplicit false

open MeasureTheory Matrix

namespace MainClauses.ArithmeticGeometry.Eigen

variable {F : Type} [Field F] [TopologicalSpace F] {n : ℕ}

variable (F n) in
abbrev PGL : Type := GL (Fin n) F ⧸ Subgroup.center (GL (Fin n) F)

def IsAlmostSquareIntegrable (c : GL (Fin n) F → ℂ) : Prop :=
  letI : MeasurableSpace (PGL F n) := borel _
  (∃ ν : Measure (PGL F n), ν.IsHaarMeasure) ∧ ∃ a : PGL F n → ℝ, (∀ g : GL (Fin n) F, a g = ‖c g‖) ∧
    ∀ ν : Measure (PGL F n), ν.IsHaarMeasure → ∀ p : ℝ, 2 < p → MemLp a (ENNReal.ofReal p) ν

def IsAlmostSquareIntegrableOnSL (c : GL (Fin n) F → ℂ) : Prop :=
  letI : MeasurableSpace (GeneralLinearGroup.det : GL (Fin n) F →* Fˣ).ker := borel _
  ∀ ν : Measure (GeneralLinearGroup.det : GL (Fin n) F →* Fˣ).ker, ν.IsHaarMeasure → ∀ p : ℝ, 2 < p → MemLp (fun x => c x.1) (ENNReal.ofReal p) ν

def St_centre : Prop := ∀ (F : Type) [NormedField F] [ProperSpace F] [CharZero F], (∃ t : Fˣ, ‖t.val‖ < 1) → ∀ (n : ℕ) (c : GL (Fin n) F → ℂ), 0 < n → Continuous c →
  (∀ (z : Fˣ) g, ‖c (GeneralLinearGroup.scalar (Fin n) z * g)‖ = ‖c g‖) → (IsAlmostSquareIntegrable c ↔ ∀ g : GL (Fin n) F, IsAlmostSquareIntegrableOnSL fun h : GL (Fin n) F => c (g * h))

end MainClauses.ArithmeticGeometry.Eigen
