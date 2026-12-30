import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.WeilPairing.AdicSymplecticBasis

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open ShtukaTheory.Abelian Matrix Complex Filter Topology
open SiegelFamily (sym siegel pos)
open scoped Real

theorem stSympQ : StSympQ := by
  intro n _ _ ψ hψ hdet
  have hev : Even (Fintype.card n) := by
    by_contra h
    have e := det_neg ψ
    rw [← hψ, det_transpose, (Nat.not_even_iff_odd.1 h).neg_one_pow] at e
    exact hdet (by linarith)
  obtain ⟨g, hg⟩ := hev
  let e : HomologyBasisIndex g ≃ n := Fintype.equivOfCardEq (by simp [hg])
  obtain ⟨F, hF, h⟩ := VersalFamily.AlternatingFormSymplecticBasis.exists_basis g (ψ.submatrix e e) (by rw [transpose_submatrix, hψ]; rfl)
    (by rw [det_submatrix_equiv_self]; exact isUnit_iff_ne_zero.2 hdet)
  refine ⟨g, F⁻¹.submatrix id e.symm, F.submatrix e.symm id, ?_, ?_, ?_⟩
  · rw [submatrix_mul_equiv, nonsing_inv_mul _ hF, submatrix_id_id]
  · rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, mul_nonsing_inv _ hF, submatrix_one_equiv]
  · have h' : F⁻¹ᵀ * J (Fin g) ℚ * F⁻¹ = ψ.submatrix e e := by
      rw [← h, ← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc, mul_nonsing_inv _ hF, transpose_one, one_mul, mul_one]
    rw [transpose_submatrix, ← submatrix_id_id (J (Fin g) ℚ), ← submatrix_mul _ _ _ _ _ Function.bijective_id,
      ← submatrix_mul _ _ _ _ _ Function.bijective_id, h']
    simp

end AbelianMotives.ClassicalResults₂.HalfTwist₂
