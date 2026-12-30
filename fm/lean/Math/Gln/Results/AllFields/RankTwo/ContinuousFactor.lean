import Mathlib

set_option autoImplicit false

theorem MainClauses.ArithmeticGeometry.Eigen.Level.continuous_factor {X : Type} [TopologicalSpace X] {u c : X → ℂ} {y : ℂ} (hu : Continuous u) (hy : y ≠ 0)
    (e : ∀ x, u x = c x * y) : Continuous c := by
  have : c = fun x => u x * y⁻¹ := funext fun x => by rw [e, mul_inv_cancel_right₀ hy]
  rw [this]; fun_prop
