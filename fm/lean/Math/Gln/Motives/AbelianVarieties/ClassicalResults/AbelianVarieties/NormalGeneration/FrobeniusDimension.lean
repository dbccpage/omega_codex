import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.NormalGeneration.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open ShtukaTheory.Abelian Complex
open SiegelFamily (classicalThetaSeries)

theorem kDim_of (hC : CitedThetaStatements) (hD : CanonicalToClassicalTheta) : FrobeniusThetaDimensionFormula := by
  obtain ⟨-, -, hS, hB, -⟩ := hC
  intro g k Ω hΩ hk
  obtain ⟨τ, L, q, hτ, -, -, h, -⟩ := hD g Ω hΩ
  have hd : 0 < 6 * k := by omega
  obtain ⟨h1, h2⟩ := hB g (6 * k) τ 0 hd hτ
  let e : Fin ((6 * k) ^ g) ≃ (Fin g → Fin (6 * k)) := finFunctionFinEquiv.symm
  have h0 : ∀ x y : ℂ, exp x * (exp (-x) * y) = y := fun x y => by
    rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  refine ⟨fun i v => exp (-(6 * k * q (L.symm v))) * classicalThetaSeries (6 * k) (e i) τ (L.symm v + 0), fun i => ?_, ?_, fun φ hφ => ?_⟩
  · rw [h]
    simp only [ContinuousLinearEquiv.symm_apply_apply, h0]
    exact ((((hS g).2.2 (6 * k) (e i) hd).2 τ hτ).2 0)
  · have h3 := h1.comp e e.injective
    rw [Fintype.linearIndependent_iff] at h3 ⊢
    intro c hc
    refine h3 c ?_
    funext z
    have h4 := congrFun hc (L z)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ContinuousLinearEquiv.symm_apply_apply,
      Function.comp_apply, mul_left_comm (c _), ← Finset.mul_sum] at h4 ⊢
    exact (mul_eq_zero.1 h4).resolve_left (Complex.exp_ne_zero _)
  · obtain ⟨c, hc⟩ := h2 _ ((h k φ).1 hφ)
    refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨c ∘ e, ?_⟩
    funext v
    obtain ⟨z, rfl⟩ := L.surjective v
    have h4 := hc z
    rw [← e.sum_comp] at h4
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ContinuousLinearEquiv.symm_apply_apply,
      Function.comp_apply, mul_left_comm (c _), ← Finset.mul_sum, ← h4]
    simpa using h0 (-(6 * k * q z)) (φ (L z))

end AbelianMotives.ClassicalResults₂.Cv
