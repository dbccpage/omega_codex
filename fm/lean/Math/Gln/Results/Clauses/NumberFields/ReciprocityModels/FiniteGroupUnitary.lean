import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix
open scoped MatrixOrder ComplexOrder

namespace MainClauses.ArithmeticGeometry.Model

theorem exists_unitary_conj {n : ℕ} (S : Subgroup (GL (Fin n) ℂ)) [Finite S] :
    ∃ a : GL (Fin n) ℂ, ∀ s ∈ S, (a * s * a⁻¹).valᴴ * (a * s * a⁻¹).val = 1 := by
  have := Fintype.ofFinite S
  have pd : (∑ g : S, g.val.valᴴ * g.val.val).PosDef := posDef_sum Finset.univ_nonempty fun g _ =>
    PosDef.conjTranspose_mul_self _ (mulVec_injective_iff_isUnit.2 g.val.isUnit)
  obtain ⟨b, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 pd.posSemidef.nonneg
  obtain ⟨u, rfl⟩ : IsUnit b := by
    have := pd.isUnit
    rw [hb, isUnit_iff_isUnit_det, det_mul] at this
    exact (isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right this)
  refine ⟨u, fun s hs => ?_⟩
  have inv : s.valᴴ * (u.valᴴ * (u.val * s.val)) = u.valᴴ * u.val := by
    rw [← Matrix.mul_assoc u.valᴴ, ← star_eq_conjTranspose u.val, ← hb, Finset.sum_mul, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight ⟨s, hs⟩) _ _ fun h => ?_
    simp only [Equiv.coe_mulRight, Subgroup.coe_mul, Units.val_mul, conjTranspose_mul, Matrix.mul_assoc]
  calc _ = u⁻¹.valᴴ * (s.valᴴ * (u.valᴴ * (u.val * s.val))) * u⁻¹.val := by simp only [Units.val_mul, conjTranspose_mul, Matrix.mul_assoc]
    _ = (u.val * u⁻¹.val)ᴴ * (u.val * u⁻¹.val) := by rw [inv]; simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [Units.mul_inv, conjTranspose_one, Matrix.one_mul]

end MainClauses.ArithmeticGeometry.Model
