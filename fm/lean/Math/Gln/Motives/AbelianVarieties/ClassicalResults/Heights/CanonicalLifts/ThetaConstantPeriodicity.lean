import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.Defs

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
open ShtukaTheory.Abelian Matrix
open ComplexMultiplication (Mx)
open CanonicalThetaHeight (cst)
open SiegelFamily (sym siegel pos)
open scoped Real

variable {g : ℕ}

theorem frac_add {M : ℕ} (hM : 0 < M) (y w : HomologyBasisIndex g → ℤ) (i : HomologyBasisIndex g) :
    ((frac M (y + (2 * M ^ 2) • w) i : ℚ) : ℂ) = (frac M y i : ℚ) + 2 * M * w i := by
  have : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [frac, frac, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
  push_cast
  field_simp

theorem mul_frac {M : ℕ} (hM : 0 < M) (y : HomologyBasisIndex g → ℤ) (i : HomologyBasisIndex g) : (y i : ℂ) = M * ((frac M y i : ℚ) : ℂ) := by
  have : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [frac]
  push_cast
  field_simp

theorem cst_periodic {M : ℕ} (hM : 0 < M) (τ : sym g) (y w : HomologyBasisIndex g → ℤ) :
    cst τ (frac M (y + (2 * M ^ 2) • w)) = cst τ (frac M y) := by
  rw [cst, cst]
  refine Eq.trans ?_ ((Equiv.addRight fun i => 2 * (M : ℤ) * w (.inl i)).tsum_eq _)
  refine tsum_congr fun ν => ?_
  have e (i : Fin g) : (ν i : ℂ) + (frac M (y + (2 * M ^ 2) • w) (.inl i) : ℚ) =
      ((Equiv.addRight (fun i => 2 * (M : ℤ) * w (.inl i)) ν i : ℤ) : ℂ) + (frac M y (.inl i) : ℚ) := by
    rw [frac_add hM]
    simp only [Equiv.coe_addRight, Pi.add_apply]
    push_cast
    ring
  simp only [e]
  generalize Equiv.addRight (fun i => 2 * (M : ℤ) * w (.inl i)) ν = μ
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨∑ i, (μ i * M + y (.inl i)) * 2 * w (.inr i), ?_⟩
  rw [add_assoc, mul_comm (Int.cast _), ← mul_add]
  congr 2
  push_cast
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [frac_add hM, mul_frac hM y (.inl i)]
  ring

theorem symmetricThetaConstant_periodic {M : ℕ} (hM : 0 < M) (τ : sym g) (y w : HomologyBasisIndex g → ℤ) :
    SiegelHeight τ (frac M (y + (2 * M ^ 2) • w)) = SiegelHeight τ (frac M y) := by
  rw [SiegelHeight, SiegelHeight, cst_periodic hM, ex, ex]
  congr 1
  refine Complex.exp_eq_exp_iff_exists_int.2
    ⟨-∑ i, (y (.inl i) * w (.inr i) + w (.inl i) * y (.inr i) + 2 * M ^ 2 * w (.inl i) * w (.inr i)), ?_⟩
  rw [mul_comm (Int.cast _), ← mul_add]
  congr 1
  push_cast
  rw [neg_div, neg_div, ← neg_add, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [frac_add hM, frac_add hM, mul_frac hM y (.inl i), mul_frac hM y (.inr i)]
  ring

theorem ConjugatesThetaConstants.par {σ : ℂ ≃+* ℂ} {τ τ' : sym g} {u : ℕ → Mx g ℤ} (h : ConjugatesThetaConstants σ τ τ' u) {M : ℕ} (hM : 0 < M)
    (c : Cong (2 * M ^ 2) (u (2 * M ^ 2)) 1) : Par (σ ∘ thetaConstantOfLevel M τ) (thetaConstantOfLevel M τ') := by
  obtain ⟨κ, hκ, H⟩ := h.val
  obtain ⟨w, hw⟩ := c
  refine ⟨κ, hκ, funext fun a => ?_⟩
  have := H M (2 * M ^ 2) (by positivity) dvd_rfl fun i => ((a i : ℕ) : ℤ)
  rw [sub_eq_iff_eq_add'.1 hw, add_mulVec, one_mulVec, smul_mulVec, symmetricThetaConstant_periodic hM] at this
  have e : frac M (fun i => ((a i : ℕ) : ℤ)) = fun i => ((a i : ℕ) : ℚ) / M := by
    funext i
    simp [frac]
  rw [e] at this
  exact this

theorem Cong.conj {N : ℕ} {A B : Mx g ℤ} (h : Cong N A B) (P Q : Mx g ℤ) : Cong N (P * A * Q) (P * B * Q) := by
  obtain ⟨w, h⟩ := h
  exact ⟨P * w * Q, by rw [← sub_mul, ← mul_sub, h, mul_smul_comm, smul_mul_assoc]⟩

theorem siegel_iff (τ : sym g) : τ ∈ siegel g ↔ (Matrix.of τ.1).IsSymm ∧ ((Matrix.of τ.1).map Complex.im).PosDef := by
  have e (a : Fin g → ℝ) : star a ⬝ᵥ (Matrix.of τ.1).map Complex.im *ᵥ a = ∑ i, ∑ j, a i * (τ.1 i j).im * a j := by
    simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  constructor
  · intro h
    refine ⟨by ext i j; exact τ.2 j i, posDef_iff_dotProduct_mulVec.2 ⟨?_, fun a ha => ?_⟩⟩
    · ext i j
      simp [τ.2 j i]
    · rw [e]
      exact h a ha
  · intro h a ha
    rw [← e]
    exact (posDef_iff_dotProduct_mulVec.1 h.2).2 ha

theorem J_mul_neg : J (Fin g) ℤ * -J (Fin g) ℤ = 1 := by rw [mul_neg, J_squared, neg_neg]

theorem neg_J_mul : -J (Fin g) ℤ * J (Fin g) ℤ = 1 := by rw [neg_mul, J_squared, neg_neg]

theorem act_of_rel {τ τ' : sym g} {γ : Mx g ℤ} (h : Rel τ τ' γ) :
    ∀ γ₀ : Mx g ℂ, γ₀ = (-J (Fin g) ℤ * γ * J (Fin g) ℤ).map Int.cast →
    (γ₀.toBlocks₁₁ * Matrix.of τ.1 + γ₀.toBlocks₁₂) * (γ₀.toBlocks₂₁ * Matrix.of τ.1 + γ₀.toBlocks₂₂)⁻¹ = Matrix.of τ'.1 := by
  rintro _ rfl
  obtain ⟨hγ, L, hL⟩ := h
  obtain ⟨G, hG⟩ : ∃ G : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ, G = γ.map Int.cast := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = Matrix.of τ.1 := ⟨_, rfl⟩
  obtain ⟨T', hT'⟩ : ∃ T', T' = Matrix.of τ'.1 := ⟨_, rfl⟩
  have key : LinearMap.toMatrix' L * fromCols T (1 : Matrix (Fin g) (Fin g) ℂ) =
      fromCols T' (1 : Matrix (Fin g) (Fin g) ℂ) * G := by
    ext i k
    have e : pos τ (Pi.single k 1) = fun j => fromCols T 1 j k := by
      funext j
      rcases k with k | k <;> simp [pos, hT, Pi.single_apply, one_apply, apply_ite Complex.ofReal]
    have := congrFun (hL (Pi.single k 1)) i
    rw [e, ← LinearMap.toMatrix'_mulVec] at this
    refine this.trans ?_
    simp [pos, hT', hG, mul_apply, one_apply]
  rw [← fromBlocks_toBlocks G, mul_fromCols, fromCols_mul_fromBlocks, fromCols_ext_iff] at key
  simp only [Matrix.mul_one, Matrix.one_mul] at key
  have e : (-J (Fin g) ℤ * γ * J (Fin g) ℤ).map (Int.cast : ℤ → ℂ) =
      fromBlocks G.toBlocks₂₂ (-G.toBlocks₂₁) (-G.toBlocks₁₂) G.toBlocks₁₁ := by
    rw [hG]
    ext (i | i) (j | j) <;> simp [J, mul_apply, one_apply, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂]
  have num : G.toBlocks₂₂ * T + -G.toBlocks₂₁ = T' * (-G.toBlocks₁₂ * T + G.toBlocks₁₁) := by
    have := key.1
    rw [key.2] at this
    rw [mul_add, neg_mul, mul_neg, ← mul_assoc, ← sub_eq_zero, ← sub_eq_zero.2 this, add_mul]
    abel
  obtain ⟨F, hF⟩ : ∃ F : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ, F * G = 1 := by
    refine ⟨(-J (Fin g) ℤ * (γᵀ * J (Fin g) ℤ)).map Int.cast, ?_⟩
    have : -J (Fin g) ℤ * (γᵀ * J (Fin g) ℤ) * γ = 1 := by rw [mul_assoc, hγ, neg_J_mul]
    have := congrArg (Int.castRingHom ℂ).mapMatrix this
    rw [map_mul, map_one] at this
    rw [hG]
    exact this
  rw [← fromBlocks_toBlocks F, ← fromBlocks_toBlocks G, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at hF
  have inv : (F.toBlocks₁₁ - F.toBlocks₁₂ * T') * (-G.toBlocks₁₂ * T + G.toBlocks₁₁) = 1 := by
    rw [sub_mul, mul_assoc, ← num, ← hF.1, ← sub_eq_zero, ← neg_zero, ← zero_mul T, ← hF.2.1]
    noncomm_ring
  rw [e, ← hT, ← hT']
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  rw [num, mul_nonsing_inv_cancel_right _ _ (isUnit_det_of_left_inverse inv)]

end AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
