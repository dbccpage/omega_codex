import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.Projections

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open Matrix Complex NumberField Module
open MainClauses.AbelianCuspForms (part)
open MainClauses.AbelianCuspForms.TraceFormEigenspaces
open NumberField.ComplexEmbedding (conjugate)
open scoped Classical ComplexConjugate
open RiemannFormAverage

theorem stSig : StSig := by
  intro F _ _ N z ψ j h
  let b := finBasis ℚ F
  refine ⟨fun a => ?_, fun φ => ?_⟩
  · have e1 : (((z a).trace : ℚ) : ℂ) = ∑ φ : F →+* ℂ, φ a * (proj b z φ).trace := by
      have : (((z a).trace : ℚ) : ℂ) = (Z ℂ z a).trace := by simp [Matrix.trace, Z_apply]
      rw [this, Z_eq b, fn, trace_sum]
      simp only [trace_smul, smul_eq_mul]
    have e2 : (((j * rat ℝ (z a)).trace : ℝ) : ℂ) = ∑ φ : F →+* ℂ, φ a * (proj b z φ * cplx j).trace := by
      rw [← trace_cplx, (h.comm a).eq, map_mul, cplx_z, Z_eq b, fn, Finset.sum_mul, trace_sum]
      simp only [Matrix.smul_mul, trace_smul, smul_eq_mul]
    rw [complexTrace₂, e1, e2, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [sig_eq b z h.pol.sq h.comm]; ring
  · have e : ((sig z j φ + sig z j (conjugate φ) : ℕ) : ℂ) = finrank ℂ (part z φ) := by
      rw [Nat.cast_add, sig_conj b z h.pol.sq h.comm, sig_eq b z h.pol.sq h.comm, finrank_part b]; ring
    rw [Nat.cast_injective e, finrank_mul b]

end AbelianMotives.ClassicalResults₂.HalfTwist₂
