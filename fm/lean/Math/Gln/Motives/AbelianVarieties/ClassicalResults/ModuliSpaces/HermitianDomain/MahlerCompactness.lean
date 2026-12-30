import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.HermitianDomain.MahlerComplexStructuresProper

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open ShtukaTheory.Abelian Matrix Filter Topology SymplecticGroup
open SiegelFamily (sym siegel)
open SiegelFamily.MahlerCompactnessTori (form_mul form_ext intMat_mul)
open GodementCompactness

theorem stMahlerS (hC : SiegelSpaceComplexStructures) : StMahlerS := by
  intro g ε hε
  have : WeaklyLocallyCompactSpace (Mx g ℝ) := inferInstanceAs (WeaklyLocallyCompactSpace (HomologyBasisIndex g → HomologyBasisIndex g → ℝ))
  have : SigmaCompactSpace (Mx g ℝ) := inferInstanceAs (SigmaCompactSpace (HomologyBasisIndex g → HomologyBasisIndex g → ℝ))
  let C := CompactExhaustion.choice (Mx g ℝ)
  by_contra! H
  choose τ hτ hl hn using fun k => H _ (isCompact_pre hC (C.isCompact k)) fun _ h => h.1
  choose M hM using fun k => exists_root ((hC g).1 _ (hτ k)).2
  have p : (0 : ℝ) < Fintype.card (HomologyBasisIndex g) + 1 := by positivity
  have hJ : intMat ℝ (J (Fin g) ℤ) = J (Fin g) ℝ := map_J _ (Int.castRingHom ℝ)
  obtain ⟨φ, S, A, hφ, hS, hA⟩ := SiegelFamily.MahlerCompactnessTori.matrices (Real.sqrt_pos.2 (div_pos hε p)) (fun k => (M k).1) (J (Fin g) ℝ)
    (fun _ => J (Fin g) ℤ) (fun k => by rw [det_eq_one (M k).2, abs_one]) (fun k a a0 => by
      have h : ε ≤ B (cx (τ k)) _ _ := hl k a a0
      rw [← B_move (M k).2 (hM k), B_std] at h
      generalize ((M k).1 *ᵥ fun i => (a i : ℝ)) = x at h ⊢
      rw [Real.sqrt_le_left (norm_nonneg _), div_le_iff₀' p]
      have : ∑ i, x i ^ 2 ≤ ∑ _ : HomologyBasisIndex g, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm x i) 2
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
      nlinarith [sq_nonneg ‖x‖]) fun k => by rw [hJ, mem_iff'.1 (M k).2]
  have hs (k) : S k ∈ Sp g ℤ := by
    refine mem_iff'.2 (Matrix.map_injective (Int.cast_injective (α := ℝ)) ?_)
    have := (hS k).2
    rwa [← transpose_map, ← intMat_mul, ← intMat_mul] at this
  have c : Continuous fun A : Mx g ℝ => -(J (Fin g) ℝ * Aᵀ * A) :=
    ((continuous_const.matrix_mul continuous_id.matrix_transpose).matrix_mul continuous_id).neg
  obtain ⟨n, hn'⟩ := C.exists_mem_nhds (-(J (Fin g) ℝ * Aᵀ * A))
  obtain ⟨k, hk, hk'⟩ := ((((c.tendsto A).comp hA).eventually hn').and (hφ.tendsto_atTop.eventually_ge_atTop n)).exists
  let s := toReal ⟨S k, hs k⟩
  obtain ⟨τ', h1, h2⟩ := exists_rel hC s⁻¹ (hτ (φ k))
  have h3 := rel_inv _ h2
  rw [inv_inv] at h3
  refine hn (φ k) _ (hs k) τ' ⟨h1, C.subset hk' ?_⟩ h3
  have h4 : (M (φ k) * s).1 * cx τ' = -J (Fin g) ℝ * (M (φ k) * s).1 := SemiconjBy.mul_left (hM (φ k)).symm h3.symm
  have h5 : cx τ' = -(J (Fin g) ℝ * (M (φ k) * s).1ᵀ * (M (φ k) * s).1) := by
    rw [← one_mul (cx τ'), ← inv_mul (M (φ k) * s), Matrix.mul_assoc, h4, coe_inv]
    simp only [Matrix.mul_assoc, neg_mul, mul_neg, neg_neg, J_mul_J_mul₂]
  rw [h5]
  exact hk

end AbelianMotives.ClassicalResults₂.HalfTwist₂
