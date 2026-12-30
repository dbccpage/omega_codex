import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SpectralSide.Expansion
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Hecke.Cartan

noncomputable section
namespace AutomorphicGLn.Family.Spectral
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField MeasureTheory ComplexConjugate

variable {k : Type} [Field k] [NumberField k] [IsImaginaryQuadratic k] {n p₀ p₁ : ℕ} {ψ : AddChar (Adele k) Circle}
  {F : Forms k} {V : ∀ n, F.Form → Submodule ℂ (G k n → ℂ)} {pr : F.Form → Module.End ℂ (G k n → ℂ)}
  {φ φ' : G k n → ℂ} {σ : F.Form} {v : Place k} {j : ℕ}

namespace Expansion

theorem completeHomogeneous_map_conj (α : Multiset ℂ) (j : ℕ) : hsym (α.map conj) j = conj (hsym α j) := by
  rw [hsym, hsym, ← PowerSeries.coeff_map, map_multiset_prod (PowerSeries.map _), Multiset.map_map, Multiset.map_map]
  congr 3
  ext a i
  simp

theorem petersson_inv (hn : 2 ≤ n) (h : φ ∈ cusp k n) (h' : φ' ∈ cusp k n) (fix : Fixed (congruence n {v} 0) φ)
    (fix' : Fixed (congruence n {v} 0) φ') {a : G k n} (ha : a ∈ orderSet n v j) :
    petersson (right a⁻¹ φ) φ' = petersson φ (right (transp a) φ') := by
  obtain ⟨κ, hκ, κ', hκ', e⟩ := HeckeAction.exists_transp_eq ha
  rw [← petersson_right hn (right_mem_cusp h _) h' (κ * a), e]
  congr 1 <;> ext g
  · simp only [right, ← mul_assoc, mul_inv_cancel_right, fix κ hκ]
  · simp only [right, ← mul_assoc, fix' κ' hκ']

theorem heckeT_eigen (hV : Adelic.AdelicCuspFormHypotheses F V) (hn : 2 ≤ n) (h : φ ∈ cusp k n) (hσ : φ ∈ V n σ)
    (fix : Fixed (congruence n {v} 0) φ) (j : ℕ) : heckeT v j φ = hsym ((F.α σ v).map conj) j • φ := by
  obtain ⟨R, hR, hT⟩ := exists_isReps n v j
  set c : ℂ := (((√(ResidueFieldSize v) : ℝ) : ℂ) ^ (j * (n - 1)))⁻¹ with hc
  have e : heckeT v j φ = c • ∑ a ∈ R, right a⁻¹ φ := funext fun g => by simp [hT, right]
  set φ' := heckeT v j φ - hsym ((F.α σ v).map conj) j • φ with hφ'
  have mem : φ' ∈ cuspSpace k n ⊓ V n σ := by
    refine Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _ ⟨h, hσ⟩)
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ => ⟨right_mem_cusp h _, ((hV.meaning n σ).stable φ hσ).1 _⟩)
  have h' : φ' ∈ cusp k n := mem.1
  have fix' : Fixed (congruence n {v} 0) φ' := fun a ha g => by
    simp only [hφ', Pi.sub_apply, Pi.smul_apply, fix a ha, fixed_heckeT fix v j a ha]
  have e' : c • ∑ a ∈ R, right (transp a) φ' = hsym (F.α σ v) j • φ' := by
    ext g
    have := congrFun (heckeT_comp_dual (ι := invTranspose₃) (hasOrder_one v) (fun g => by
      rw [inv_one, Units.val_one, one_mul, mul_one]; rfl) fix' j) (invTranspose₃ g)
    have ne : ((√(ResidueFieldSize v) : ℝ) : ℂ) ^ (j * (n - 1)) ≠ 0 := pow_ne_zero _ (mod_cast (Real.sqrt_pos.2 (placeNorm_pos₈ v)).ne')
    rw [hT, (hV.meaning n σ).hecke v j φ' mem.2 fix'] at this
    simp only [Function.comp, map_mul, invTranspose_invTranspose₁₂, Pi.smul_apply, smul_eq_mul, heckeValue, mul_assoc,
      inv_mul_cancel_left₀ ne] at this
    simpa only [invTranspose_eq, inv_inv, Pi.smul_apply, Finset.sum_apply, right, smul_eq_mul, hsym] using this
  have key : inner ℂ (toL2 φ') (toL2 (heckeT v j φ)) = inner ℂ (toL2 (hsym (F.α σ v) j • φ')) (toL2 φ) := by
    rw [e, ← e', map_smul, map_smul, map_sum, map_sum, inner_smul_left, inner_smul_right, inner_sum, sum_inner]
    congr 1
    · simp [hc]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← petersson_eq (right_mem_cusp h _) h', ← petersson_eq h (right_mem_cusp h' _), petersson_inv hn h h' fix fix' (hR.mem a ha)]
  have zero : petersson φ' φ' = 0 := by
    clear_value φ'
    rw [petersson_eq h' h']
    nth_rw 2 [hφ']
    rw [map_sub, inner_sub_right, key, map_smul, map_smul, inner_smul_left, inner_smul_right, completeHomogeneous_map_conj, sub_self]
  by_contra ne
  obtain ⟨t, pos, ht⟩ := petersson_self_pos hn h' (sub_ne_zero.2 ne)
  exact pos.ne' (mod_cast ht.symm.trans zero)

theorem act_eq_smul (hV : Adelic.AdelicCuspFormHypotheses F V) (hn : 2 ≤ n) (h : φ ∈ cusp k n) (hσ : φ ∈ V n σ) {B : Poly k} (hB : Unram B φ) :
    act B φ = MvPolynomial.eval (powerSums fun v => (F.α σ v).map conj) B • φ :=
  act_eigen fun x hx => heckeT_eigen hV hn h hσ (hB x hx)

end Expansion

end AutomorphicGLn.Family.Spectral
