import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open ShtukaTheory.Abelian Matrix Complex Filter Topology
open AppellHumbert₂ (E)

namespace SymplecticPeriodMatrix
variable {g : ℕ}

def rl (x : Fin g → ℝ) : Fin g → ℂ := fun i => x i

def matrixRealPart (τ : Fin g → Fin g → ℂ) : Matrix (Fin g) (Fin g) ℝ := of fun i j => (τ i j).re

def mim (τ : Fin g → Fin g → ℂ) : Matrix (Fin g) (Fin g) ℝ := of fun i j => (τ i j).im

def periodPoint₂ (τ : Fin g → Fin g → ℂ) (a : HomologyBasisIndex g → ℝ) : Fin g → ℂ := fun i => ∑ j, τ i j * a (.inl j) + a (.inr i)

theorem realEmbedding_zero : rl (0 : Fin g → ℝ) = 0 := by
  ext i; simp [rl]

theorem periodPoint_elim (τ : Fin g → Fin g → ℂ) (x y : Fin g → ℝ) :
    periodPoint₂ τ (Sum.elim x y) = rl (matrixRealPart τ *ᵥ x + y) + I • rl (mim τ *ᵥ x) := by
  ext i
  apply Complex.ext <;> simp [periodPoint₂, rl, matrixRealPart, mim, mulVec, dotProduct]

theorem form_elim (x y x' y' : Fin g → ℝ) :
    Sum.elim x y ⬝ᵥ J (Fin g) ℝ *ᵥ Sum.elim x' y' = y ⬝ᵥ x' - x ⬝ᵥ y' := by
  simp [J, fromBlocks_mulVec, neg_mulVec, sub_eq_neg_add]

theorem re_add_im (z : Fin g → ℂ) : z = rl (fun i => (z i).re) + I • rl (fun i => (z i).im) := by
  ext i
  apply Complex.ext <;> simp [rl]

theorem elim_eta (a : HomologyBasisIndex g → ℝ) : a = Sum.elim (a ∘ .inl) (a ∘ .inr) := by
  ext (i | i) <;> rfl

section
variable (L : (Fin g → ℂ) →L[ℂ] E g)

def B (x y : Fin g → ℝ) : ℂ := inner ℂ (L (rl x)) (L (rl y))

theorem B_zero_left (y : Fin g → ℝ) : B L 0 y = 0 := by simp [B, realEmbedding_zero]

theorem B_zero_right (y : Fin g → ℝ) : B L y 0 = 0 := by simp [B, realEmbedding_zero]

theorem B_re_symm (x y : Fin g → ℝ) : (B L x y).re = (B L y x).re := by
  rw [B, B, ← inner_conj_symm, Complex.conj_re]

theorem im_expand (p q r s : Fin g → ℝ) :
    (inner ℂ (L (rl p + I • rl q)) (L (rl r + I • rl s))).im =
      (B L p r).im + (B L p s).re - (B L q r).re + (B L q s).im := by
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, B]
  simp only [Complex.conj_I, add_im, mul_im, mul_re, add_re, I_re, I_im, neg_re, neg_im]
  ring

variable {L} {τ : Fin g → Fin g → ℂ}

theorem std_elim (h : Std fun a => L (periodPoint₂ τ a)) (x y x' y' : Fin g → ℝ) :
    (B L (matrixRealPart τ *ᵥ x + y) (matrixRealPart τ *ᵥ x' + y')).im + (B L (matrixRealPart τ *ᵥ x + y) (mim τ *ᵥ x')).re -
      (B L (mim τ *ᵥ x) (matrixRealPart τ *ᵥ x' + y')).re + (B L (mim τ *ᵥ x) (mim τ *ᵥ x')).im = y ⬝ᵥ x' - x ⬝ᵥ y' := by
  have := h (Sum.elim x y) (Sum.elim x' y')
  simp only [periodPoint_elim] at this
  rwa [im_expand, form_elim] at this

theorem B_im (h : Std fun a => L (periodPoint₂ τ a)) (y y' : Fin g → ℝ) : (B L y y').im = 0 := by
  simpa [B_zero_left, B_zero_right] using std_elim h 0 y 0 y'

theorem B_re (h : Std fun a => L (periodPoint₂ τ a)) (x y : Fin g → ℝ) : (B L (mim τ *ᵥ x) y).re = x ⬝ᵥ y := by
  simpa [B_zero_left, B_zero_right, B_im h] using std_elim h x 0 0 y

theorem symm_of_std (h : Std fun a => L (periodPoint₂ τ a)) (i j : Fin g) : τ i j = τ j i := by
  apply Complex.ext
  · have := std_elim h (Pi.single j 1) 0 (Pi.single i 1) 0
    rw [B_im h, B_im h, B_re_symm, B_re h, B_re h] at this
    simp [matrixRealPart] at this
    linarith
  · have := B_re_symm L (mim τ *ᵥ Pi.single i 1) (mim τ *ᵥ Pi.single j 1)
    rw [B_re h, B_re h] at this
    simpa [mim] using this

theorem pos_of_std (h : Std fun a => L (periodPoint₂ τ a)) (a : Fin g → ℝ) (ha : a ≠ 0) :
    0 < ∑ i, ∑ j, a i * (τ i j).im * a j := by
  have h1 : ∑ i, ∑ j, a i * (τ i j).im * a j = a ⬝ᵥ mim τ *ᵥ a := by
    simp [mim, mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have h2 : L (rl (mim τ *ᵥ a)) ≠ 0 := by
    intro h0
    have := B_re h a a
    rw [B, h0, inner_zero_left, zero_re] at this
    exact ha (dotProduct_self_eq_zero.1 this.symm)
  rw [h1, ← B_re h, B]
  have h3 := inner_self_eq_norm_sq (𝕜 := ℂ) (L (rl (mim τ *ᵥ a)))
  rw [RCLike.re_to_complex] at h3
  rw [h3]
  exact pow_pos (norm_pos_iff.2 h2) 2

theorem col_eq (τ : Fin g → Fin g → ℂ) (j : Fin g) :
    (fun i => ((τ i j).im : ℂ)) = rl (mim τ *ᵥ Pi.single j 1) := by
  ext i; simp [rl, mim]

theorem inner_of_std (h : Std fun a => L (periodPoint₂ τ a)) (z : Fin g → ℂ) (j : Fin g) :
    inner ℂ (L fun i => (τ i j).im) (L z) = z j := by
  have hB (y : Fin g → ℝ) : inner ℂ (L (rl (mim τ *ᵥ Pi.single j 1))) (L (rl y)) = y j := by
    apply Complex.ext
    · simpa [B] using B_re h (Pi.single j 1) y
    · simpa [B] using B_im h (mim τ *ᵥ Pi.single j 1) y
  rw [col_eq]
  conv_lhs => rw [re_add_im z]
  rw [map_add, map_smul, inner_add_right, inner_smul_right, hB, hB, mul_comm, Complex.re_add_im]

theorem std_of_inner (hs : ∀ i j, τ i j = τ j i) (hp : ∀ a : Fin g → ℝ, a ≠ 0 → 0 < ∑ i, ∑ j, a i * (τ i j).im * a j)
    (h : ∀ (z : Fin g → ℂ) (j), inner ℂ (L fun i => (τ i j).im) (L z) = z j) : Std fun a => L (periodPoint₂ τ a) := by
  have hB (x y : Fin g → ℝ) : B L (mim τ *ᵥ x) y = (x ⬝ᵥ y : ℝ) := by
    have : rl (mim τ *ᵥ x) = ∑ j, (x j : ℂ) • fun i => ((τ i j).im : ℂ) := by
      ext i; simp [rl, mim, mulVec, dotProduct, mul_comm]
    rw [B, this, map_sum, sum_inner]
    simp only [map_smul, inner_smul_left, h]
    simp [rl, dotProduct]
  have hinj : Function.Injective (mim τ).mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra h0
    have h1 : ∑ i, ∑ j, a i * (τ i j).im * a j = a ⬝ᵥ mim τ *ᵥ a := by
      simp [mim, mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    have h2 := hp a h0
    rw [mulVecLin_apply] at ha
    rw [h1, ha, dotProduct_zero] at h2
    exact lt_irrefl _ h2
  have hsurj := LinearMap.injective_iff_surjective.1 hinj
  have him (x y : Fin g → ℝ) : (B L x y).im = 0 := by
    obtain ⟨c, rfl⟩ := hsurj x
    rw [mulVecLin_apply, hB, ofReal_im]
  have hX : (matrixRealPart τ)ᵀ = matrixRealPart τ := by
    ext i j; simp [matrixRealPart, hs i j]
  intro a b
  rw [elim_eta a, elim_eta b]
  simp only [periodPoint_elim]
  rw [im_expand, form_elim, him, him, B_re_symm, hB, hB, ofReal_re, ofReal_re, dotProduct_add, dotProduct_add,
    dotProduct_mulVec (b ∘ Sum.inl), ← mulVec_transpose, hX, dotProduct_comm (matrixRealPart τ *ᵥ _),
    dotProduct_comm (b ∘ Sum.inl)]
  ring
end

def half (A : (HomologyBasisIndex g → ℝ) →L[ℝ] E g) : (Fin g → ℂ) →L[ℂ] E g :=
  ∑ k, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g => ℂ) k).smulRight (A (Pi.single (.inr k) 1))

theorem half_apply (A : (HomologyBasisIndex g → ℝ) →L[ℝ] E g) (z : Fin g → ℂ) : half A z = ∑ k, z k • A (Pi.single (.inr k) 1) := by
  simp [half]

theorem apply_eq (A : (HomologyBasisIndex g → ℝ) →L[ℝ] E g) (a : HomologyBasisIndex g → ℝ) :
    A a = ∑ j, (a (.inl j) : ℂ) • A (Pi.single (.inl j) 1) + half A (rl (a ∘ .inr)) := by
  rw [half_apply]
  conv_lhs => rw [pi_eq_sum_univ' a]
  rw [map_sum, Fintype.sum_sum_type]
  simp only [map_smul, rl, Complex.coe_smul, Function.comp_apply]

theorem half_realEmbedding (A : (HomologyBasisIndex g → ℝ) →L[ℝ] E g) (x : Fin g → ℝ) : half A (rl x) = A (Sum.elim 0 x) := by
  rw [apply_eq A (Sum.elim 0 x)]
  simp

theorem half_injective {A : (HomologyBasisIndex g → ℝ) →L[ℝ] E g} (h : Std A) : Function.Injective (half A) := by
  have h0 (x : Fin g → ℝ) (hx : half A (rl x) = 0) : x = 0 := by
    have := h (Sum.elim 0 x) (Sum.elim x 0)
    rw [← half_realEmbedding, hx, inner_zero_left, form_elim, zero_im, dotProduct_zero, sub_zero] at this
    exact dotProduct_self_eq_zero.1 this.symm
  rw [injective_iff_map_eq_zero]
  intro z hz
  rw [re_add_im z] at hz ⊢
  generalize (fun i => (z i).re) = x at hz ⊢
  generalize (fun i => (z i).im) = y at hz ⊢
  rw [map_add, map_smul] at hz
  have h1 := h (Sum.elim 0 y) (Sum.elim 0 x)
  rw [← half_realEmbedding, ← half_realEmbedding, form_elim, eq_neg_of_add_eq_zero_left hz, inner_neg_right, inner_smul_right] at h1
  have h3 := inner_self_eq_norm_sq (𝕜 := ℂ) (half A (rl y))
  rw [RCLike.re_to_complex] at h3
  simp only [neg_im, mul_im, I_re, I_im, h3, zero_mul, one_mul, zero_add, dotProduct_zero, zero_dotProduct, sub_zero,
    neg_eq_zero] at h1
  have hy : half A (rl y) = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)
  rw [hy, smul_zero, add_zero] at hz
  rw [h0 x hz, h0 y hy, realEmbedding_zero, smul_zero, add_zero]

theorem continuous_half : Continuous (half (g := g)) := by
  rw [continuous_clm_apply]
  intro z
  simp only [half_apply]
  fun_prop

def coord (A : (HomologyBasisIndex g → ℝ) →L[ℝ] E g) : Fin g → Fin g → ℂ := fun i j => (half A).inverse (A (Pi.single (.inl j) 1)) i

def per (A : (HomologyBasisIndex g → ℝ) →L[ℝ] E g) : sym g :=
  ⟨fun i j => (coord A i j + coord A j i) / 2, fun _ _ => congrArg (· / 2) (add_comm _ _)⟩

theorem exists_equiv {A : (HomologyBasisIndex g → ℝ) →L[ℝ] E g} (h : Std A) :
    ∃ L : (Fin g → ℂ) ≃L[ℂ] E g, (L : (Fin g → ℂ) →L[ℂ] E g) = half A := by
  refine ⟨(LinearMap.linearEquivOfInjective (half A : (Fin g → ℂ) →ₗ[ℂ] E g) (half_injective h)
    (by simp)).toContinuousLinearEquiv, ?_⟩
  exact ContinuousLinearMap.ext fun _ => rfl

theorem apply_eq_coord {A : (HomologyBasisIndex g → ℝ) →L[ℝ] E g} (h : Std A) (a : HomologyBasisIndex g → ℝ) : A a = half A (periodPoint₂ (coord A) a) := by
  obtain ⟨L, hL⟩ := exists_equiv h
  have : periodPoint₂ (coord A) a = ∑ j, (a (.inl j) : ℂ) • L.symm (A (Pi.single (.inl j) 1)) + rl (a ∘ .inr) := by
    ext i
    simp [periodPoint₂, coord, ← hL, rl, mul_comm]
  rw [this, apply_eq A a, map_add, map_sum, ← hL]
  simp only [map_smul, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]

theorem std_coord {A : (HomologyBasisIndex g → ℝ) →L[ℝ] E g} (h : Std A) : Std fun a => half A (periodPoint₂ (coord A) a) := by
  intro a b
  simp only [← apply_eq_coord h]
  exact h a b

theorem per_val {A : (HomologyBasisIndex g → ℝ) →L[ℝ] E g} (h : Std A) : (per A).1 = coord A := by
  ext i j
  change (coord A i j + coord A j i) / 2 = _
  rw [symm_of_std (std_coord h) j i]
  ring

theorem continuousAt_per {A : (HomologyBasisIndex g → ℝ) →L[ℝ] E g} (h : Std A) : ContinuousAt per A := by
  obtain ⟨L, hL⟩ := exists_equiv h
  have h1 : ContinuousAt ContinuousLinearMap.inverse (half A) := by
    rw [← hL]
    exact (contDiffAt_map_inverse (n := 0) L).continuousAt
  have h2 : ContinuousAt (fun C : (HomologyBasisIndex g → ℝ) →L[ℝ] E g => (half C).inverse) A := h1.comp continuous_half.continuousAt
  have h3 (i j : Fin g) : ContinuousAt (fun C : (HomologyBasisIndex g → ℝ) →L[ℝ] E g => coord C i j) A :=
    (continuous_apply i).continuousAt.comp
      (h2.clm_apply (g := fun C : (HomologyBasisIndex g → ℝ) →L[ℝ] E g => C (Pi.single (.inl j) 1)) (by fun_prop))
  rw [Topology.IsInducing.subtypeVal.continuousAt_iff, continuousAt_pi]
  intro i
  rw [continuousAt_pi]
  intro j
  exact ((h3 i j).add (h3 j i)).div_const 2

theorem eq_per {A : (HomologyBasisIndex g → ℝ) →L[ℝ] E g} {τ : sym g} (h : HasPeriod A τ) : τ = per A := by
  obtain ⟨h, L, hL⟩ := h
  have h1 : half A = (L : (Fin g → ℂ) →L[ℂ] E g) := by
    have h2 (x : Fin g → ℝ) : half A (rl x) = L (rl x) := by
      rw [half_realEmbedding, hL]
      congr 1
      ext i
      simp [pos, rl]
    refine ContinuousLinearMap.ext fun z => ?_
    rw [re_add_im z, map_add, map_smul, map_add, map_smul, h2, h2]
    rfl
  apply Subtype.ext
  rw [per_val h]
  ext i j
  simp [coord, h1, hL, pos, Pi.single_apply, apply_ite]

end SymplecticPeriodMatrix

open SymplecticPeriodMatrix in
theorem period : StPeriod := by
  intro g
  refine ⟨⟨per, fun A h => ⟨?_, ⟨h, ?_⟩, (continuousAt_per h).continuousWithinAt, fun τ => eq_per⟩⟩,
    fun τ L hτ => ⟨fun h => inner_of_std (τ := τ.1) h, fun h => std_of_inner τ.2 hτ h⟩⟩
  · intro a ha
    rw [per_val h]
    exact pos_of_std (std_coord h) a ha
  · obtain ⟨L, hL⟩ := exists_equiv h
    refine ⟨L, fun a => ?_⟩
    rw [apply_eq_coord h a, ← hL, ← per_val h]
    rfl

end AbelianMotives.ClassicalResults₂.SiegelFamily
