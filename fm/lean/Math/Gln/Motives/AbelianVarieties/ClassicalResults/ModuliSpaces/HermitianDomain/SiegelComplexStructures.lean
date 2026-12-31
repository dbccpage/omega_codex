import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.Defs

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open ShtukaTheory.Abelian Matrix Complex Filter Topology
open SiegelFamily (sym siegel pos)
open scoped Real

namespace SiegelComplexStructures
variable {g : ℕ}

def siegelRealPart (τ : sym g) : Matrix (Fin g) (Fin g) ℝ := .of fun i j => (τ.1 i j).re

def mim (τ : sym g) : Matrix (Fin g) (Fin g) ℝ := .of fun i j => (τ.1 i j).im

def cc {n : Type} [Fintype n] [DecidableEq n] : Matrix n n ℝ →+* Matrix n n ℂ := ofRealHom.mapMatrix

theorem cx_eq_fromBlocks (τ : sym g) : cx τ = fromBlocks ((mim τ)⁻¹ * siegelRealPart τ) (mim τ)⁻¹ (-mim τ - siegelRealPart τ * (mim τ)⁻¹ * siegelRealPart τ)
    (-(siegelRealPart τ * (mim τ)⁻¹)) := rfl

theorem transpose_mre (τ : sym g) : (siegelRealPart τ)ᵀ = siegelRealPart τ := by
  ext i j
  exact congrArg re (τ.2 j i)

theorem transpose_mim (τ : sym g) : (mim τ)ᵀ = mim τ := by
  ext i j
  exact congrArg im (τ.2 j i)

theorem of_eq (τ : sym g) : Matrix.of τ.1 = cc (siegelRealPart τ) + I • cc (mim τ) := by
  ext i j
  simp [cc, siegelRealPart, mim, mul_comm I]

theorem mem_iff {τ : sym g} : τ ∈ siegel g ↔ ∀ a, a ≠ 0 → 0 < a ⬝ᵥ mim τ *ᵥ a := by
  simp only [siegel, Set.mem_ofPred_eq, mim, mulVec, dotProduct, Finset.mul_sum, mul_assoc, of_apply]

theorem unit_of_pos {Y : Matrix (Fin g) (Fin g) ℝ} (h : ∀ a, a ≠ 0 → 0 < a ⬝ᵥ Y *ᵥ a) : IsUnit Y.det :=
  isUnit_iff_ne_zero.2 fun h0 => by
    obtain ⟨v, hv, e⟩ := exists_mulVec_eq_zero_iff.2 h0
    simpa [e] using h v hv

theorem inv_pos {Y : Matrix (Fin g) (Fin g) ℝ} (h : ∀ a, a ≠ 0 → 0 < a ⬝ᵥ Y *ᵥ a) (a) (ha : a ≠ 0) : 0 < a ⬝ᵥ Y⁻¹ *ᵥ a := by
  have e : Y *ᵥ Y⁻¹ *ᵥ a = a := by rw [mulVec_mulVec, mul_nonsing_inv _ (unit_of_pos h), one_mulVec]
  have := h (Y⁻¹ *ᵥ a) fun h0 => ha (by rw [← e, h0, mulVec_zero])
  rwa [e, dotProduct_comm] at this

theorem J_mul (A B C D : Matrix (Fin g) (Fin g) ℝ) : J (Fin g) ℝ * fromBlocks A B C D = fromBlocks (-C) (-D) A B := by
  simp [J, fromBlocks_multiply]

theorem form_blocks (A B C D : Matrix (Fin g) (Fin g) ℝ) (x y : Fin g → ℝ) :
    Sum.elim x y ⬝ᵥ J (Fin g) ℝ *ᵥ fromBlocks A B C D *ᵥ Sum.elim x y =
      x ⬝ᵥ (-(C *ᵥ x) + -(D *ᵥ y)) + y ⬝ᵥ (A *ᵥ x + B *ᵥ y) := by
  rw [mulVec_mulVec, J_mul, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  simp [neg_mulVec]

theorem pol {τ : sym g} (hτ : τ ∈ siegel g) : Pol (J (Fin g) ℝ) (cx τ) := by
  have hY := mem_iff.1 hτ
  have hZ := inv_pos hY
  have e1 := mul_nonsing_inv _ (unit_of_pos hY)
  have e2 := nonsing_inv_mul _ (unit_of_pos hY)
  have sX := transpose_mre τ
  have sY := transpose_mim τ
  have sZ : (mim τ)⁻¹ᵀ = (mim τ)⁻¹ := by rw [transpose_nonsing_inv, sY]
  have e := cx_eq_fromBlocks τ
  generalize (mim τ)⁻¹ = Z at *
  generalize mim τ = Y at *
  generalize siegelRealPart τ = X at *
  have sq : cx τ * cx τ = -1 := by
    rw [e, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg, fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← e2]; noncomm_ring
    · noncomm_ring
    · calc _ = X * (Z * Y) - Y * Z * X := by noncomm_ring
        _ = _ := by rw [e1, e2]; simp
    · rw [← e1]; noncomm_ring
  have sy : (J (Fin g) ℝ * cx τ)ᵀ = J (Fin g) ℝ * cx τ := by
    rw [e, J_mul, fromBlocks_transpose]
    simp [sX, sY, sZ, mul_assoc]
  refine ⟨sq, J_transpose _ _, ?_, fun a ha => ?_⟩
  · rw [transpose_mul, J_transpose, mul_neg, neg_eq_iff_eq_neg] at sy
    rw [sy, neg_mul, mul_assoc, sq, mul_neg_one, neg_neg]
  · obtain ⟨x, y, rfl⟩ : ∃ x y, a = Sum.elim x y := ⟨_, _, (Sum.elim_comp_inl_inr a).symm⟩
    have t (v) : x ⬝ᵥ X *ᵥ v = X *ᵥ x ⬝ᵥ v := by rw [dotProduct_mulVec, ← mulVec_transpose, sX]
    have f : Sum.elim x y ⬝ᵥ J (Fin g) ℝ *ᵥ cx τ *ᵥ Sum.elim x y = x ⬝ᵥ Y *ᵥ x + (X *ᵥ x + y) ⬝ᵥ Z *ᵥ (X *ᵥ x + y) := by
      rw [e, form_blocks]
      simp only [neg_mulVec, sub_mulVec, ← mulVec_mulVec, mulVec_add, dotProduct_add, add_dotProduct, dotProduct_neg,
        dotProduct_sub, t]
      ring
    rw [f]
    by_cases hx : x = 0
    · subst hx
      simpa using hZ y (by rintro rfl; exact ha Sum.elim_zero_zero)
    · by_cases hw : X *ᵥ x + y = 0
      · simpa [hw] using hY x hx
      · exact add_pos (hY x hx) (hZ _ hw)

theorem complexStructure_injOn_siegel {τ τ' : sym g} (hτ : τ ∈ siegel g) (hτ' : τ' ∈ siegel g) (h : cx τ = cx τ') : τ = τ' := by
  rw [cx_eq_fromBlocks, cx_eq_fromBlocks, fromBlocks_inj] at h
  have u := unit_of_pos (mem_iff.1 hτ)
  have hY : mim τ = mim τ' := by
    rw [← nonsing_inv_nonsing_inv _ u, h.2.1, nonsing_inv_nonsing_inv _ (unit_of_pos (mem_iff.1 hτ'))]
  have hX : siegelRealPart τ = siegelRealPart τ' := by
    have := congrArg (mim τ * ·) h.1
    simpa only [← hY, mul_nonsing_inv_cancel_left _ _ u] using this
  exact Subtype.ext (Matrix.of.injective (by rw [of_eq, of_eq, hX, hY]))

theorem exists_siegel_cx_eq {j : Mx g ℝ} (h : Pol (J (Fin g) ℝ) j) : ∃ τ ∈ siegel g, cx τ = j := by
  have sy : (J (Fin g) ℝ * j)ᵀ = J (Fin g) ℝ * j := by
    have := congrArg (· * j) h.inv
    simp only [mul_assoc, h.sq] at this
    rw [transpose_mul, J_transpose, ← this, mul_neg_one]
  obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D, j = fromBlocks A B C D := ⟨_, _, _, _, (fromBlocks_toBlocks j).symm⟩
  have sq := h.sq
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg, fromBlocks_inj] at sq
  rw [J_mul, fromBlocks_transpose, fromBlocks_inj] at sy
  have hB (y) (hy : y ≠ 0) : 0 < y ⬝ᵥ B *ᵥ y := by
    have := h.pos (Sum.elim 0 y) fun e => hy (funext fun i => congrFun e (.inr i))
    rw [form_blocks] at this
    simpa using this
  have u := unit_of_pos hB
  have e1 := mul_nonsing_inv _ u
  have e2 := nonsing_inv_mul _ u
  have sY : B⁻¹ᵀ = B⁻¹ := by rw [transpose_nonsing_inv, sy.2.2.2]
  have hD : -(B⁻¹ * A * B) = D := by
    rw [mul_assoc, eq_neg_of_add_eq_zero_left (sq.2.1.trans neg_zero), mul_neg, neg_neg, ← mul_assoc, e2, one_mul]
  have sX : (B⁻¹ * A)ᵀ = B⁻¹ * A := by rw [transpose_mul, sY, sy.2.1, ← hD, neg_neg, mul_assoc, e1, mul_one]
  let τ : sym g := ⟨fun i k => ⟨(B⁻¹ * A) i k, B⁻¹ i k⟩, fun i k =>
    Complex.ext (congrFun (congrFun sX k) i) (congrFun (congrFun sY k) i)⟩
  have hX : siegelRealPart τ = B⁻¹ * A := rfl
  have hY : mim τ = B⁻¹ := rfl
  refine ⟨τ, mem_iff.2 (inv_pos hB), ?_⟩
  rw [cx_eq_fromBlocks, hX, hY, nonsing_inv_nonsing_inv _ u, hD, mul_assoc _ B, mul_nonsing_inv_cancel_left _ _ u, mul_assoc,
    eq_sub_of_add_eq sq.1, mul_sub, nonsing_inv_mul_cancel_left _ _ u]
  simp

theorem continuousOn_complexStructure_siegel : ContinuousOn cx (siegel g) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h (i j) : Continuous fun τ : siegel g => τ.1.1 i j :=
    (continuous_apply_apply i j).comp (continuous_subtype_val.comp continuous_subtype_val)
  have hX : Continuous fun τ : siegel g => siegelRealPart τ.1 := continuous_matrix fun i j => continuous_re.comp (h i j)
  have hY : Continuous fun τ : siegel g => mim τ.1 := continuous_matrix fun i j => continuous_im.comp (h i j)
  have hZ : Continuous fun τ : siegel g => (mim τ.1)⁻¹ := continuous_iff_continuousAt.2 fun τ =>
    ContinuousAt.comp (f := fun τ : siegel g => mim τ.1) (continuousAt_matrix_inv _ (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (unit_of_pos (mem_iff.1 τ.2)).ne_zero)) hY.continuousAt
  exact (hZ.matrix_mul hX).matrix_fromBlocks hZ (hY.neg.sub ((hX.matrix_mul hZ).matrix_mul hX)) (hX.matrix_mul hZ).neg

theorem cc_blocks (A B C D : Matrix (Fin g) (Fin g) ℝ) : cc (fromBlocks A B C D) = fromBlocks (cc A) (cc B) (cc C) (cc D) :=
  fromBlocks_map _ _ _ _ _

theorem linear_iff {τ : sym g} (hτ : τ ∈ siegel g) (P Q : Matrix (Fin g) (Fin g) ℂ) :
    fromBlocks P Q 0 0 * cc (cx τ) = I • (fromBlocks P Q 0 0 : Mx g ℂ) ↔ P = Q * Matrix.of τ.1 := by
  have u := unit_of_pos (mem_iff.1 hτ)
  have e1 := congrArg cc (mul_nonsing_inv _ u)
  have e2 := congrArg cc (nonsing_inv_mul _ u)
  rw [cx_eq_fromBlocks, cc_blocks, of_eq, fromBlocks_multiply, fromBlocks_smul, fromBlocks_inj]
  simp only [_root_.map_mul, _root_.map_sub, _root_.map_neg, _root_.map_one] at e1 e2 ⊢
  generalize cc (mim τ)⁻¹ = Z at *
  generalize cc (mim τ) = Y at *
  generalize cc (siegelRealPart τ) = X at *
  constructor
  · intro h
    have := congrArg (· * Y) h.2.1
    simp only [add_mul, mul_assoc, mul_neg, neg_mul, e2, mul_one, smul_mul_assoc] at this
    rw [mul_add, mul_smul_comm, ← this]
    abel
  · rintro rfl
    have e3 (W : Matrix (Fin g) (Fin g) ℂ) : Y * (Z * W) = W := by rw [← mul_assoc, e1, one_mul]
    refine ⟨?_, ?_, by simp, by simp⟩
    · simp only [mul_add, add_mul, mul_sub, mul_neg, mul_assoc, smul_mul_assoc, mul_smul_comm, e3, smul_add, smul_smul, I_mul_I,
        neg_smul, one_smul]
      abel
    · simp only [mul_add, add_mul, mul_neg, mul_assoc, smul_mul_assoc, mul_smul_comm, e1, mul_one]
      abel

theorem pos_cx_mulVec {τ : sym g} (hτ : τ ∈ siegel g) (a) : pos τ (cx τ *ᵥ a) = I • pos τ a := by
  have e (a : HomologyBasisIndex g → ℝ) (i) : pos τ a i = ((fromBlocks (Matrix.of τ.1) 1 0 0 : Mx g ℂ) *ᵥ (ofRealHom ∘ a)) (.inl i) := by
    rw [fromBlocks_mulVec, one_mulVec]
    rfl
  have e' : ofRealHom ∘ (cx τ *ᵥ a) = cc (cx τ) *ᵥ (ofRealHom ∘ a) := funext fun i => RingHom.map_mulVec _ _ _ i
  ext i
  rw [Pi.smul_apply, e, e, e', mulVec_mulVec, (linear_iff hτ _ 1).2 (one_mul _).symm, smul_mulVec, Pi.smul_apply]

theorem formula {τ τ' : sym g} (hτ : τ ∈ siegel g) (hτ' : τ' ∈ siegel g) {A B C D : Matrix (Fin g) (Fin g) ℝ} {s : Mx g ℝ}
    (hs : fromBlocks A B C D * s = 1) (r : cx τ * fromBlocks A B C D = fromBlocks A B C D * cx τ') :
    IsUnit (Matrix.of τ.1 * cc B + cc D).det ∧ (Matrix.of τ.1 * cc B + cc D)⁻¹ * (Matrix.of τ.1 * cc A + cc C) = Matrix.of τ'.1 := by
  have e : (fromBlocks (Matrix.of τ.1) 1 0 0 : Mx g ℂ) * cc (fromBlocks A B C D) =
      fromBlocks (Matrix.of τ.1 * cc A + cc C) (Matrix.of τ.1 * cc B + cc D) 0 0 := by
    rw [cc_blocks, fromBlocks_multiply]
    simp only [one_mul, zero_mul, add_zero]
  have h := (linear_iff hτ' (Matrix.of τ.1 * cc A + cc C) (Matrix.of τ.1 * cc B + cc D)).1 (by
    rw [← e, mul_assoc, ← _root_.map_mul, ← r, _root_.map_mul, ← mul_assoc, (linear_iff hτ _ 1).2 (one_mul _).symm,
      smul_mul_assoc])
  have e' := congrArg (· * cc s) e
  rw [mul_assoc, ← _root_.map_mul, hs, _root_.map_one, mul_one, h, ← fromBlocks_toBlocks (cc s), fromBlocks_multiply,
    fromBlocks_inj] at e'
  have e3 := e'.2.1
  rw [mul_assoc, ← mul_add] at e3
  have u := isUnit_det_of_right_inverse e3.symm
  exact ⟨u, by rw [h, nonsing_inv_mul_cancel_left _ _ u]⟩

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {M N : V → Matrix (Fin g) (Fin g) ℂ} {x : V}

theorem analytic_det (h : ∀ i j, AnalyticAt ℂ (M · i j) x) : AnalyticAt ℂ (fun y => (M y).det) x := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)

theorem analytic_inv (h : ∀ i j, AnalyticAt ℂ (M · i j) x) (u : IsUnit (M x).det) (i j) :
    AnalyticAt ℂ (fun y => (M y)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
  refine ((analytic_det h).inv u.ne_zero).mul (analytic_det fun k l => ?_)
  simp only [updateRow_apply]
  split_ifs
  exacts [analyticAt_const, h _ _]

theorem analytic_mul (h : ∀ i j, AnalyticAt ℂ (M · i j) x) (h' : ∀ i j, AnalyticAt ℂ (N · i j) x) (i j) :
    AnalyticAt ℂ (fun y => (M y * N y) i j) x := by
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => (h _ _).mul (h' _ _)
end

theorem analytic_affine (B D : Matrix (Fin g) (Fin g) ℂ) (τ : sym g) (i j) :
    AnalyticAt ℂ (fun τ : sym g => (Matrix.of τ.1 * B + D) i j) τ := by
  have h : AnalyticAt ℂ (fun τ : sym g => τ.1) τ := (sym g).subtypeL.analyticAt τ
  exact (analytic_mul (M := fun τ : sym g => Matrix.of τ.1) (N := fun _ => B)
    (fun k l => analyticAt_pi_iff.1 (analyticAt_pi_iff.1 h k) l) (fun _ _ => analyticAt_const) i j).add analyticAt_const

theorem pol_conj {j s t : Mx g ℝ} (h : Pol (J (Fin g) ℝ) j) (hs : s ∈ Sp g ℝ) (ht : t ∈ Sp g ℝ) (e : t * s = 1) :
    Pol (J (Fin g) ℝ) (s * j * t) := by
  have e' : s * t = 1 := mul_eq_one_comm.1 e
  refine ⟨?_, h.alt, SymplecticGroup.mem_iff'.1 (mul_mem (mul_mem hs (SymplecticGroup.mem_iff'.2 h.inv)) ht), fun a ha => ?_⟩
  · calc _ = s * (j * (t * s) * j) * t := by simp only [mul_assoc]
      _ = _ := by rw [e, mul_one, h.sq, mul_neg_one, neg_mul, e']
  · have e1 : s *ᵥ t *ᵥ a = a := by rw [mulVec_mulVec, e', one_mulVec]
    have := h.pos (t *ᵥ a) fun h0 => ha (by rw [← e1, h0, mulVec_zero])
    rw [← SymplecticGroup.mem_iff'.1 hs, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, e1] at this
    rwa [← mulVec_mulVec, ← mulVec_mulVec]

end SiegelComplexStructures
open SiegelComplexStructures

theorem siegelSpaceComplexStructures_holds : SiegelSpaceComplexStructures := by
  refine fun g => ⟨fun τ hτ => ⟨pos_cx_mulVec hτ, pol hτ⟩, fun j hj => ?_, continuousOn_complexStructure_siegel, fun s hs => ?_⟩
  · obtain ⟨τ, hτ, rfl⟩ := exists_siegel_cx_eq hj
    exact ⟨τ, ⟨hτ, rfl⟩, fun τ' h => complexStructure_injOn_siegel h.1 hτ h.2⟩
  obtain ⟨t, ht, e⟩ : ∃ t ∈ Sp g ℝ, t * s = 1 :=
    ⟨_, ((⟨s, hs⟩ : Sp g ℝ)⁻¹).2, congrArg Subtype.val (inv_mul_cancel (⟨s, hs⟩ : Sp g ℝ))⟩
  obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D, t = fromBlocks A B C D := ⟨_, _, _, _, (fromBlocks_toBlocks t).symm⟩
  obtain ⟨p, hp⟩ := (sym g).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  have key (τ) (hτ : τ ∈ siegel g) : ∃ τ' ∈ siegel g, Rel s τ τ' ∧ IsUnit (Matrix.of τ.1 * cc B + cc D).det ∧
      (Matrix.of τ.1 * cc B + cc D)⁻¹ * (Matrix.of τ.1 * cc A + cc C) = Matrix.of τ'.1 := by
    obtain ⟨τ', h, h'⟩ := exists_siegel_cx_eq (pol_conj (pol hτ) hs ht e)
    exact ⟨τ', h, by rw [Rel, h', mul_assoc, e, mul_one], formula hτ h e (by rw [h', ← mul_assoc, ← mul_assoc, e, one_mul])⟩
  refine ⟨fun τ => p fun i j => ((Matrix.of τ.1 * cc B + cc D)⁻¹ * (Matrix.of τ.1 * cc A + cc C)) i j, fun τ hτ => ?_,
    fun τ hτ => ?_⟩
  · obtain ⟨τ', -, -, u, -⟩ := key τ hτ
    exact ((LinearMap.toContinuousLinearMap p).analyticAt _).comp (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j =>
      analytic_mul (analytic_inv (analytic_affine _ _ τ) u) (analytic_affine _ _ τ) i j)
  · obtain ⟨τ', h, r, -, f⟩ := key τ hτ
    have e1 : p (fun i j => Matrix.of τ'.1 i j) = τ' := LinearMap.congr_fun hp τ'
    simp only [f, e1]
    exact ⟨h, r⟩

end AbelianMotives.ClassicalResults₂.HalfTwist₂
