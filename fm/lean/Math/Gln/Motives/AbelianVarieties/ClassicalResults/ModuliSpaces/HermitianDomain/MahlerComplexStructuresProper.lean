import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.MahlerCompactness

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open ShtukaTheory.Abelian Matrix Filter Topology SymplecticGroup
open SiegelFamily (sym siegel)
open SiegelFamily.MahlerCompactnessTori (form_mul form_ext intMat_mul)

namespace GodementCompactness
variable {g : ℕ}

def B (c : Mx g ℝ) (a b : HomologyBasisIndex g → ℝ) : ℝ := a ⬝ᵥ J (Fin g) ℝ *ᵥ c *ᵥ b

theorem B_move {s c c' : Mx g ℝ} (hs : s ∈ Sp g ℝ) (h : c * s = s * c') (a b) : B c (s *ᵥ a) (s *ᵥ b) = B c' a b := by
  rw [B, B, mulVec_mulVec b c s, h, ← mulVec_mulVec b s c', form_mul, mem_iff'.1 hs]

theorem J_mul_J_mul₂ (x : Mx g ℝ) : J (Fin g) ℝ * (J (Fin g) ℝ * x) = -x := by
  rw [← Matrix.mul_assoc, J_squared, neg_one_mul]

theorem inv_mul {R : Type} [CommRing R] (s : Sp g R) : (s⁻¹).1 * s.1 = 1 := congrArg Subtype.val (inv_mul_cancel s)

theorem mul_inv {R : Type} [CommRing R] (s : Sp g R) : s.1 * (s⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel s)

theorem rel_inv (s : Sp g ℝ) {c c' : Mx g ℝ} (h : c * s.1 = s.1 * c') : c' * (s⁻¹).1 = (s⁻¹).1 * c := by
  calc c' * (s⁻¹).1 = (s⁻¹).1 * (s.1 * c') * (s⁻¹).1 := by rw [← Matrix.mul_assoc, inv_mul, one_mul]
    _ = _ := by rw [← h, Matrix.mul_assoc, Matrix.mul_assoc, mul_inv, mul_one]

def toReal : Sp g ℤ →* Sp g ℝ where
  toFun s := ⟨intMat ℝ s.1, map_mem s.2 (Int.castRingHom ℝ)⟩
  map_one' := Subtype.ext (Matrix.map_one _ Int.cast_zero Int.cast_one)
  map_mul' a b := Subtype.ext (intMat_mul a.1 b.1)

theorem pol_iff {j : Mx g ℝ} : Pol (J (Fin g) ℝ) j ↔
    j * j = -1 ∧ jᵀ * J (Fin g) ℝ * j = J (Fin g) ℝ ∧ (J (Fin g) ℝ * j).PosDef := by
  refine ⟨fun h => ⟨h.sq, h.inv, .of_dotProduct_mulVec_pos ?_ fun x hx => ?_⟩,
    fun h => ⟨h.1, J_transpose _ _, h.2.1, fun a ha => ?_⟩⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, J_transpose]
    calc jᵀ * -J (Fin g) ℝ = jᵀ * J (Fin g) ℝ * (j * j) := by rw [h.sq, mul_neg, mul_neg, mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, h.inv]
  · rw [← mulVec_mulVec]
    exact h.pos x hx
  · rw [mulVec_mulVec]
    exact h.2.2.dotProduct_mulVec_pos ha

theorem metric_inv {j : Mx g ℝ} (h : j * j = -1) : J (Fin g) ℝ * j * (j * J (Fin g) ℝ) = 1 := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc j, h, neg_one_mul, mul_neg, J_squared, neg_neg]

theorem B_nonneg {j : Mx g ℝ} (h : Pol (J (Fin g) ℝ) j) (a) : 0 ≤ B j a a := by
  by_cases e : a = 0
  · simp [B, e]
  · exact (h.pos a e).le

open scoped MatrixOrder in
theorem exists_root {j : Mx g ℝ} (h : Pol (J (Fin g) ℝ) j) : ∃ M : Sp g ℝ, -J (Fin g) ℝ * M.1 = M.1 * j := by
  obtain ⟨sq, -, hQ⟩ := pol_iff.1 h
  obtain ⟨M, hM, MM⟩ : ∃ M : Mx g ℝ, M.PosSemidef ∧ M * M = J (Fin g) ℝ * j :=
    ⟨_, (CFC.sqrt_nonneg _).posSemidef, CFC.sqrt_mul_sqrt_self _ hQ.posSemidef.nonneg⟩
  have Mt : Mᵀ = M := by
    have := hM.1.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have u : IsUnit M.det := by
    have := hQ.isUnit
    rw [← MM, isUnit_iff_isUnit_det, det_mul] at this
    exact isUnit_of_mul_isUnit_left this
  have hA := hM.conjTranspose_mul_mul_same (J (Fin g) ℝ)
  rw [conjTranspose_eq_transpose_of_trivial, J_transpose] at hA
  have e : -J (Fin g) ℝ * M * J (Fin g) ℝ = M⁻¹ := by
    rw [← CFC.mul_self_eq_mul_self_iff _ _ hA.nonneg hM.inv.nonneg, ← Matrix.mul_inv_rev, MM,
      inv_eq_right_inv (metric_inv sq)]
    simp only [Matrix.mul_assoc, neg_mul, mul_neg, neg_neg, J_mul_J_mul₂]
    rw [← Matrix.mul_assoc M, MM, Matrix.mul_assoc, J_mul_J_mul₂, neg_neg]
  have e2 : M * J (Fin g) ℝ * M = J (Fin g) ℝ := by
    have := congrArg (fun x => M * x * J (Fin g) ℝ) e
    simpa only [mul_nonsing_inv _ u, one_mul, Matrix.mul_assoc, neg_mul, mul_neg, neg_neg, J_squared, mul_one,
      mul_nonsing_inv_cancel_left _ _ u] using this
  refine ⟨⟨M, mem_iff.2 (by rw [Mt, e2])⟩, ?_⟩
  have e3 : j = -(J (Fin g) ℝ * (M * M)) := by rw [MM, J_mul_J_mul₂, neg_neg]
  change -J (Fin g) ℝ * M = M * j
  rw [e3, mul_neg, neg_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e2]

theorem B_std (a : HomologyBasisIndex g → ℝ) : B (-J (Fin g) ℝ) a a = ∑ i, a i ^ 2 := by
  rw [B, mulVec_mulVec, mul_neg, J_squared, neg_neg, one_mulVec]
  simp only [dotProduct, sq]

def hs (j f : Mx g ℝ) : ℝ := (j * (J (Fin g) ℝ * fᵀ * J (Fin g) ℝ) * j * f).trace

theorem continuous_hs (f : Mx g ℝ) : Continuous fun j => hs j f :=
  (((continuous_id.matrix_mul continuous_const).matrix_mul continuous_id).matrix_mul continuous_const).matrix_trace

theorem hs_move (s : Sp g ℝ) {j j' f f' : Mx g ℝ} (h : j * s.1 = s.1 * j') (h' : f * s.1 = s.1 * f') : hs j f = hs j' f' := by
  have e1 : J (Fin g) ℝ * s.1 = (s⁻¹).1ᵀ * J (Fin g) ℝ := by
    conv_rhs => rw [← mem_iff'.1 s.2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, mul_inv, transpose_one, one_mul]
  have e2 : s.1 * J (Fin g) ℝ = J (Fin g) ℝ * (s⁻¹).1ᵀ := by
    conv_rhs => rw [← mem_iff.1 s.2, Matrix.mul_assoc, ← transpose_mul, inv_mul, transpose_one, mul_one]
  have e : J (Fin g) ℝ * fᵀ * J (Fin g) ℝ * s.1 = s.1 * (J (Fin g) ℝ * f'ᵀ * J (Fin g) ℝ) := by
    rw [Matrix.mul_assoc, e1, ← Matrix.mul_assoc, Matrix.mul_assoc _ fᵀ, ← transpose_mul, ← rel_inv s h', transpose_mul,
      ← Matrix.mul_assoc, ← e2]
    simp only [Matrix.mul_assoc]
  rw [hs, hs]
  generalize J (Fin g) ℝ * fᵀ * J (Fin g) ℝ = x at e
  generalize J (Fin g) ℝ * f'ᵀ * J (Fin g) ℝ = x' at e
  have e3 : s.1 * (j' * x' * j' * f') = j * x * j * f * s.1 :=
    ((SemiconjBy.mul_right h.symm e.symm).mul_right h.symm).mul_right h'.symm
  rw [← one_mul (j' * x' * j' * f'), ← inv_mul s, Matrix.mul_assoc _ s.1, e3, trace_mul_comm (s⁻¹).1, Matrix.mul_assoc _ s.1,
    mul_inv, mul_one]

theorem B_sq_le {j : Mx g ℝ} (h : Pol (J (Fin g) ℝ) j) (f a b) : B f a b ^ 2 ≤ hs j f * (B j a a * B j b b) := by
  obtain ⟨M, hM⟩ := exists_root h
  have hf : M.1 * f * (M⁻¹).1 * M.1 = M.1 * f := by rw [Matrix.mul_assoc, inv_mul, mul_one]
  rw [← B_move M.2 hf, ← hs_move M hM hf, ← B_move M.2 hM, ← B_move M.2 hM, B_std, B_std]
  generalize M.1 * f * (M⁻¹).1 = k, M.1 *ᵥ a = x, M.1 *ᵥ b = y
  have e : hs (-J (Fin g) ℝ) k = (J (Fin g) ℝ * k * (J (Fin g) ℝ * k)ᵀ).trace := by
    rw [trace_mul_comm, hs, transpose_mul, J_transpose]
    simp only [Matrix.mul_assoc, neg_mul, mul_neg, neg_neg, J_mul_J_mul₂]
  rw [e, B, mulVec_mulVec]
  generalize J (Fin g) ℝ * k = A
  convert Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : HomologyBasisIndex g × HomologyBasisIndex g => A p.1 p.2) (fun p => x p.1 * y p.2) using 2
  · simp only [Fintype.sum_prod_type, dotProduct, mulVec, Finset.mul_sum, mul_left_comm]
  · simp only [Fintype.sum_prod_type, trace, diag, mul_apply, transpose_apply, sq]
  · simp only [Fintype.sum_prod_type, Finset.sum_mul_sum, mul_pow]

theorem isClosed_pol : IsClosed {j : Mx g ℝ | Pol (J (Fin g) ℝ) j} := by
  have e : {j : Mx g ℝ | Pol (J (Fin g) ℝ) j} = {j | j * j = -1} ∩ ({j | jᵀ * J (Fin g) ℝ * j = J (Fin g) ℝ} ∩
      (J (Fin g) ℝ * ·) ⁻¹' {A | A.PosSemidef}) := by
    ext j
    refine pol_iff.trans ⟨fun h => ⟨h.1, h.2.1, h.2.2.posSemidef⟩, fun h => ⟨h.1, h.2.1, ?_⟩⟩
    exact (PosSemidef.posDef_iff_isUnit h.2.2).2 ((isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse (metric_inv h.1)))
  rw [e]
  exact (isClosed_eq (continuous_id.matrix_mul continuous_id) continuous_const).inter ((isClosed_eq
    ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_id) continuous_const).inter
    (posSemidef_is_closed.preimage (continuous_const.matrix_mul continuous_id)))

def periodMatrixOfStructure (j : Mx g ℝ) : Fin g → Fin g → ℂ := fun i k =>
  ((j.toBlocks₁₂⁻¹ * j.toBlocks₁₁) i k : ℝ) + (j.toBlocks₁₂⁻¹ i k : ℝ) * Complex.I

theorem im_unit {τ : sym g} (h : τ ∈ siegel g) : IsUnit (Matrix.of fun i j => (τ.1 i j).im).det := by
  rw [isUnit_iff_ne_zero]
  intro e
  obtain ⟨v, v0, hv⟩ := exists_mulVec_eq_zero_iff.2 e
  refine (h v v0).ne' (Finset.sum_eq_zero fun i _ => ?_)
  have := congrArg (v i * ·) (congrFun hv i)
  simpa [mulVec, dotProduct, Finset.mul_sum, mul_assoc] using this

theorem periodMatrixOfStructure_complexStructure {τ : sym g} (h : τ ∈ siegel g) : periodMatrixOfStructure (cx τ) = τ.1 := by
  ext i k
  simp only [periodMatrixOfStructure, cx, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, nonsing_inv_nonsing_inv _ (im_unit h),
    mul_nonsing_inv_cancel_left _ _ (im_unit h), of_apply, Complex.re_add_im]

theorem continuousAt_periodMatrixOfStructure {τ : sym g} (h : τ ∈ siegel g) : ContinuousAt periodMatrixOfStructure (cx τ) := by
  have c1 : Continuous fun j : Mx g ℝ => j.toBlocks₁₁ := continuous_matrix fun i k => continuous_id.matrix_elem _ _
  have c2 : Continuous fun j : Mx g ℝ => j.toBlocks₁₂ := continuous_matrix fun i k => continuous_id.matrix_elem _ _
  have c3 : ContinuousAt (fun j : Mx g ℝ => j.toBlocks₁₂⁻¹) (cx τ) := by
    refine (continuousAt_matrix_inv _ ?_).comp c2.continuousAt
    obtain ⟨u, hu⟩ := isUnit_nonsing_inv_det _ (im_unit h)
    simp only [cx, toBlocks_fromBlocks₁₂, ← hu]
    exact NormedRing.inverse_continuousAt u
  have c (i k : Fin g) : Continuous fun A : Matrix (Fin g) (Fin g) ℝ => ((A i k : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_id.matrix_elem i k)
  exact continuousAt_pi.2 fun i => continuousAt_pi.2 fun k =>
    ((c i k).continuousAt.comp (c3.mul c1.continuousAt)).add (((c i k).continuousAt.comp c3).mul continuousAt_const)

theorem isCompact_pre (hC : SiegelSpaceComplexStructures) {C : Set (Mx g ℝ)} (h : IsCompact C) : IsCompact {τ : sym g | τ ∈ siegel g ∧ cx τ ∈ C} := by
  obtain ⟨h1, h2, -⟩ := hC g
  rw [Subtype.isCompact_iff]
  convert (h.inter_right isClosed_pol).image_of_continuousOn (f := periodMatrixOfStructure) fun j hj => ?_ using 1
  · ext x
    constructor
    · rintro ⟨τ, ⟨a, b⟩, rfl⟩
      exact ⟨_, ⟨b, (h1 τ a).2⟩, periodMatrixOfStructure_complexStructure a⟩
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨τ, ⟨a, rfl⟩, -⟩ := h2 j hj.2
      exact ⟨τ, ⟨a, hj.1⟩, (periodMatrixOfStructure_complexStructure a).symm⟩
  · obtain ⟨τ, ⟨a, rfl⟩, -⟩ := h2 j hj.2
    exact (continuousAt_periodMatrixOfStructure a).continuousWithinAt

theorem exists_rel (hC : SiegelSpaceComplexStructures) (s : Sp g ℝ) {τ : sym g} (h : τ ∈ siegel g) : ∃ τ' ∈ siegel g, Rel s.1 τ τ' := by
  obtain ⟨f, -, hf⟩ := (hC g).2.2.2 s.1 s.2
  exact ⟨_, hf τ h⟩

end GodementCompactness
end AbelianMotives.ClassicalResults₂.HalfTwist₂
