import Gln.Motives.AbelianVarieties.ClassicalResults.Families.Properties.Basic

noncomputable section
namespace AbelianMotives.ClassicalResults₂
open ShtukaTheory.Abelian Matrix

theorem lGalPairing (ℓ : ℕ) [Fact ℓ.Prime] : LGalPairing ℓ := by
  rintro X g hg B ⟨c, hc, P⟩ x σ hx
  let e : Qbar →+* ℂ := (IsAlgClosed.lift : Qbar →ₐ[ℚ] ℂ)
  obtain ⟨ψ, -, hψ⟩ := B.principal ((hx.gal σ).map e)
  have h₁ := P e hg (hx.gal σ) hψ
  have h₂ := P (e.comp σ) hg hx hψ
  have u := B.isUnit_betti hx (e.comp σ)
  rw [B.betti_gal hx, hc e σ, mul_smul, ← h₂, transpose_mul] at h₁
  refine u.mul_right_cancel (((isUnit_transpose _).2 u).mul_left_cancel ?_)
  simpa only [Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul] using h₁

end AbelianMotives.ClassicalResults₂
