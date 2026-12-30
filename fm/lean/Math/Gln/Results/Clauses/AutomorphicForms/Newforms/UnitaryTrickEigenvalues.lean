import Gln.Results.Clauses.AutomorphicForms.Newforms.Steps

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Complex Matrix
open scoped Classical ComplexConjugate

noncomputable section
namespace MainClauses.ArithmeticGeometry.Newform
open LocalLanglandsTheory WeilDeligneTheory GeneralLinearForms.MainStatements₂.Classical2
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob)

namespace Dual

open scoped MatrixOrder ComplexOrder in
theorem unitary {G : Type} [Group G] [Finite G] {n : ℕ} (r : G →* GL (Fin n) ℂ) :
    ∃ s : G →* LocalLanglandsTheory.Mat n, (∀ g, (s g).trace = (r g⁻¹).val.trace) ∧ ∀ g, (s g)ᴴ * s g = 1 := by
  have := Fintype.ofFinite G
  let d : G →* LocalLanglandsTheory.Mat n := ⟨⟨fun g => (r g⁻¹).valᵀ, by simp⟩, fun g h => by
    show (r (g * h)⁻¹).valᵀ = (r g⁻¹).valᵀ * (r h⁻¹).valᵀ
    rw [_root_.mul_inv_rev, map_mul, Units.val_mul, transpose_mul]⟩
  have pd : (∑ g, (d g)ᴴ * d g).PosDef := posDef_sum Finset.univ_nonempty fun g _ =>
    PosDef.conjTranspose_mul_self _ (mulVec_injective_iff_isUnit.2 ((Group.isUnit g).map d))
  obtain ⟨b, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 pd.posSemidef.nonneg
  have ub : IsUnit b := by
    have := pd.isUnit
    rw [hb, isUnit_iff_isUnit_det, det_mul] at this
    exact (isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right this)
  obtain ⟨u, rfl⟩ := ub
  have inv (g : G) : (d g)ᴴ * (u.valᴴ * (u.val * d g)) = u.valᴴ * u.val := by
    rw [← Matrix.mul_assoc u.valᴴ, ← star_eq_conjTranspose u.val, ← hb, Finset.sum_mul, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h => ?_
    simp only [Equiv.coe_mulRight, map_mul, conjTranspose_mul, Matrix.mul_assoc]
  refine ⟨⟨⟨fun g => u.val * d g * u⁻¹.val, by simp⟩, fun g h => ?_⟩, fun g => ?_, fun g => ?_⟩
  · show u.val * d (g * h) * u⁻¹.val = u.val * d g * u⁻¹.val * (u.val * d h * u⁻¹.val)
    simp only [map_mul, mul_assoc, Units.inv_mul_cancel_left]
  · show (u.val * d g * u⁻¹.val).trace = _
    rw [trace_mul_cycle, Units.inv_mul, one_mul]
    exact trace_transpose _
  · show (u.val * d g * u⁻¹.val)ᴴ * (u.val * d g * u⁻¹.val) = 1
    calc _ = u⁻¹.valᴴ * ((d g)ᴴ * (u.valᴴ * (u.val * d g))) * u⁻¹.val := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = (u.val * u⁻¹.val)ᴴ * (u.val * u⁻¹.val) := by rw [inv]; simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [Units.mul_inv, conjTranspose_one, one_mul]

open Polynomial in
theorem roots_two (F : LocalLanglandsTheory.Mat 2) (a : Multiset ℂ) (h : ∀ m : ℕ, (F ^ m).trace = (a.map (· ^ m)).sum) : a = F.charpoly.roots := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have c : a.card = 2 := by
    have : (a.card : ℂ) = (2 : ℕ) := by simpa using h0.symm
    exact_mod_cast this
  obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.1 c
  have t : F.trace = x + y := by simpa using h1
  have d : F.det = x * y := by
    have t' := t
    have h3 : (F * F).trace = x ^ 2 + y ^ 2 := by simpa [pow_two] using h2
    simp only [trace_fin_two, mul_apply, Fin.sum_univ_two] at t' h3
    rw [det_fin_two]
    linear_combination ((F 0 0 + F 1 1 + x + y) / 2) * t' - h3 / 2
  have e : F.charpoly = (X - C x) * (X - C y) := by
    rw [charpoly_fin_two, t, d, C_add, C_mul]; ring
  rw [e, roots_mul (mul_ne_zero (X_sub_C_ne_zero x) (X_sub_C_ne_zero y)), roots_X_sub_C, roots_X_sub_C]
  rfl

theorem roots_top (F : LocalLanglandsTheory.Mat 2) (U : Submodule ℂ (Fin 2 → ℂ)) (h : ∀ w ∈ U, F.toLin' w ∈ U) (c : (F.toLin'.restrict h).charpoly.roots.card = 2) :
    F.charpoly = (F.toLin'.restrict h).charpoly := by
  rw [IsAlgClosed.card_roots_eq_natDegree, LinearMap.charpoly_natDegree] at c
  obtain rfl : U = ⊤ := Submodule.eq_top_of_finrank_eq (by simpa using c)
  rw [← LinearEquiv.charpoly_conj Submodule.topEquiv, ← charpoly_toLin']
  exact congrArg _ (LinearMap.ext fun x => rfl)

end Dual
end MainClauses.ArithmeticGeometry.Newform
