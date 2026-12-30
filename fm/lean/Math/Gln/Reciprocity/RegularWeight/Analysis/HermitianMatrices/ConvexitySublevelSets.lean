import Mathlib
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.Rank
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.ReversedPolynomial
import Gln.Reciprocity.RegularWeight.Analysis.HermitianMatrices.MatrixInequalities
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.DiscDecay
import Gln.Reciprocity.RegularWeight.Analysis.HermitianMatrices.HermitianProjector
section
open Matrix
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps.InverseQuadraticConcavity
variable {n : ℕ}

abbrev Msq (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℂ

def invQuadraticValue (x : Fin n → ℂ) (Y : Msq n) : ℝ := (star x ⬝ᵥ (Y⁻¹ *ᵥ x)).re

theorem conv_prod {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℝ V] {C : Set V} (f : ι → V → ℝ)
    (hf : ∀ i, ∀ p ∈ C, 0 < f i p) (hc : ∀ i, ConcaveOn ℝ C fun p => (f i p)⁻¹) (hC : Convex ℝ C)
    {c : ℝ} (c0 : 0 < c) : Convex ℝ {p | p ∈ C ∧ ∏ i, f i p < c} := by
  have hl : ∀ i, ConcaveOn ℝ C fun p => Real.log (f i p)⁻¹ := fun i => by
    refine ⟨hC, fun p hp q hq a b ha hb hab => ?_⟩
    have hp' : 0 < (f i p)⁻¹ := inv_pos.2 (hf i p hp)
    have hq' : 0 < (f i q)⁻¹ := inv_pos.2 (hf i q hq)
    have h1 := (hc i).2 hp hq ha hb hab
    have h2 := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 hp') (Set.mem_Ioi.2 hq') ha hb hab
    have hm : 0 < a • (f i p)⁻¹ + b • (f i q)⁻¹ :=
      convex_Ioi (0 : ℝ) (Set.mem_Ioi.2 hp') (Set.mem_Ioi.2 hq') ha hb hab
    exact h2.trans (Real.log_le_log hm h1)
  have hL : ConcaveOn ℝ C fun p => ∑ i, Real.log (f i p)⁻¹ := by
    refine ⟨hC, fun p hp q hq a b ha hb hab => ?_⟩
    simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => (hl i).2 hp hq ha hb hab
  convert hL.convex_gt (-Real.log c) using 1
  ext p
  show (p ∈ C ∧ _) ↔ (p ∈ C ∧ _)
  refine and_congr_right fun hp => ?_
  have e : ∑ i, Real.log (f i p)⁻¹ = -Real.log (∏ i, f i p) := by
    rw [Real.log_prod fun i _ => (hf i p hp).ne', ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => Real.log_inv _
  rw [e, neg_lt_neg_iff, Real.log_lt_log_iff (Finset.prod_pos fun i _ => hf i p hp) c0]

theorem star_dot (x a : Fin n → ℂ) : star (star x ⬝ᵥ a) = star a ⬝ᵥ x := by
  rw [star_dotProduct, star_star, dotProduct_comm]

theorem ge_inv {Y : Msq n} (hY : Y.PosDef) {x y a : Fin n → ℂ} (hy : Y *ᵥ y = x)
    (hr : 0 < (star x ⬝ᵥ y).re) (ha : star x ⬝ᵥ a = 1) :
    ((star x ⬝ᵥ y).re)⁻¹ ≤ (star a ⬝ᵥ (Y *ᵥ a)).re := by
  have hH : Yᴴ = Y := hY.isHermitian
  set r := (star x ⬝ᵥ y).re with hrdef
  have hs : star y ᵥ* Y = star x := by rw [← hy, star_mulVec, hH]
  have e1 : star y ⬝ᵥ (Y *ᵥ a) = 1 := by rw [dotProduct_mulVec, hs, ha]
  have e2 : star a ⬝ᵥ (Y *ᵥ y) = 1 := by rw [hy, ← star_dot, ha, star_one]
  have e3 : (star y ⬝ᵥ (Y *ᵥ y)).re = r := by rw [dotProduct_mulVec, hs]
  have h0 := hY.posSemidef.dotProduct_mulVec_nonneg (a - ((r⁻¹ : ℝ) : ℂ) • y)
  have h1 := (Complex.le_def.1 h0).1
  have hexp : star (a - ((r⁻¹ : ℝ) : ℂ) • y) ⬝ᵥ (Y *ᵥ (a - ((r⁻¹ : ℝ) : ℂ) • y)) =
      star a ⬝ᵥ (Y *ᵥ a) - ((r⁻¹ : ℝ) : ℂ) * (star a ⬝ᵥ (Y *ᵥ y)) - ((r⁻¹ : ℝ) : ℂ) * (star y ⬝ᵥ (Y *ᵥ a))
        + ((r⁻¹ : ℝ) : ℂ) * ((r⁻¹ : ℝ) : ℂ) * (star y ⬝ᵥ (Y *ᵥ y)) := by
    simp only [star_sub, star_smul, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  rw [hexp, e1, e2] at h1
  simp only [Complex.zero_re, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.one_im, Complex.mul_im, e3] at h1
  have hri : r⁻¹ * r = 1 := inv_mul_cancel₀ hr.ne'
  nlinarith [h1, hri]

theorem posDef_comb {Y Z : Msq n} (hY : Y.PosDef) (hZ : Z.PosDef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : (a • Y + b • Z).PosDef := by
  have key : ∀ (t : ℝ) (W : Msq n), t • W = (t : ℂ) • W := fun t W => by ext i j; simp
  rcases ha.eq_or_lt with rfl | ha'
  · have : b = 1 := by linarith
    simpa [this] using hZ
  rcases hb.eq_or_lt with rfl | hb'
  · have : a = 1 := by linarith
    simpa [this] using hY
  rw [key, key]
  exact (hY.smul (Complex.zero_lt_real.2 ha')).add (hZ.smul (Complex.zero_lt_real.2 hb'))

theorem qvalue_eq {Y : Msq n} (hY : Y.PosDef) {x : Fin n → ℂ} : (invQuadraticValue x Y : ℂ) = star x ⬝ᵥ (Y⁻¹ *ᵥ x) := by
  have h := Complex.le_def.1 (hY.inv.posSemidef.dotProduct_mulVec_nonneg x)
  exact Complex.ext (by simp [invQuadraticValue]) (by simpa using h.2)

theorem qvalue_pos {Y : Msq n} (hY : Y.PosDef) {x : Fin n → ℂ} (hx : x ≠ 0) : 0 < invQuadraticValue x Y :=
  (Complex.pos_iff.1 (hY.inv.dotProduct_mulVec_pos hx)).1

theorem inv_invQuadraticValue_le {Y : Msq n} (hY : Y.PosDef) {x a : Fin n → ℂ} (hx : x ≠ 0) (ha : star x ⬝ᵥ a = 1) :
    (invQuadraticValue x Y)⁻¹ ≤ (star a ⬝ᵥ (Y *ᵥ a)).re := by
  have hu : IsUnit Y.det := (isUnit_iff_isUnit_det _).1 hY.isUnit
  exact ge_inv hY (mulVec_mulVec .. |>.trans (by rw [mul_nonsing_inv Y hu, one_mulVec])) (qvalue_pos hY hx) ha

theorem exists_inv_invQuadraticValue_eq {Y : Msq n} (hY : Y.PosDef) {x : Fin n → ℂ} (hx : x ≠ 0) :
    ∃ a, star x ⬝ᵥ a = 1 ∧ (invQuadraticValue x Y)⁻¹ = (star a ⬝ᵥ (Y *ᵥ a)).re := by
  have hu : IsUnit Y.det := (isUnit_iff_isUnit_det _).1 hY.isUnit
  have hr := qvalue_pos hY hx
  have hc := qvalue_eq hY (x := x)
  have hrc : (invQuadraticValue x Y : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hyx : Y *ᵥ (Y⁻¹ *ᵥ x) = x := by rw [mulVec_mulVec, mul_nonsing_inv Y hu, one_mulVec]
  refine ⟨(((invQuadraticValue x Y)⁻¹ : ℝ) : ℂ) • (Y⁻¹ *ᵥ x), ?_, ?_⟩
  · rw [dotProduct_smul, ← hc]
    simp [hrc]
  · have hs : star (Y⁻¹ *ᵥ x) ⬝ᵥ x = (invQuadraticValue x Y : ℂ) := by
      rw [← star_dot, ← hc, Complex.star_def, Complex.conj_ofReal]
    simp only [star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, hyx, hs, smul_eq_mul, Complex.star_def,
      Complex.conj_ofReal]
    have e : (((invQuadraticValue x Y)⁻¹ : ℝ) : ℂ) * ((((invQuadraticValue x Y)⁻¹ : ℝ) : ℂ) * (invQuadraticValue x Y : ℂ)) = (((invQuadraticValue x Y)⁻¹ : ℝ) : ℂ) := by
      rw [Complex.ofReal_inv]
      field_simp
    rw [e, Complex.ofReal_re]

theorem concave_inv_invQuadraticValue {x : Fin n → ℂ} (hx : x ≠ 0) {Y Z : Msq n} (hY : Y.PosDef) (hZ : Z.PosDef) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * (invQuadraticValue x Y)⁻¹ + b * (invQuadraticValue x Z)⁻¹ ≤ (invQuadraticValue x (a • Y + b • Z))⁻¹ := by
  obtain ⟨u, hu, e⟩ := exists_inv_invQuadraticValue_eq (posDef_comb hY hZ ha hb hab) hx
  rw [e]
  have h1 := inv_invQuadraticValue_le hY hx hu
  have h2 := inv_invQuadraticValue_le hZ hx hu
  have : (star u ⬝ᵥ ((a • Y + b • Z) *ᵥ u)).re = a * (star u ⬝ᵥ (Y *ᵥ u)).re + b * (star u ⬝ᵥ (Z *ᵥ u)).re := by
    simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, Complex.add_re, Complex.real_smul,
      Complex.re_ofReal_mul]
  rw [this]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

end UnitaryCusps.InverseQuadraticConcavity
end
end
section
open Matrix
open scoped ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps.PositiveDefiniteChart
open UnitaryCusps.InverseQuadraticConcavity (Msq)
variable {n : ℕ}

abbrev ColumnBlockMatrix (n : ℕ) : Type := Matrix (Fin n) (Fin 1) ℂ

abbrev BorderedBlockMatrix (n : ℕ) : Type := Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℂ

abbrev splitE (n : ℕ) : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv

theorem splitE_inr (i : Fin 1) : splitE n (Sum.inr i) = Fin.last n := by
  rw [Subsingleton.elim i 0]
  ext
  simp

def mkBlk (B : Msq n) (U : ColumnBlockMatrix n) (σ : ℂ) : BorderedBlockMatrix n :=
  fromBlocks 1 0 Uᴴ 1 * fromBlocks B 0 0 (σ • 1) * fromBlocks 1 U 0 1

theorem schurBlock_eq_fromBlocks (B : Msq n) (U : ColumnBlockMatrix n) (σ : ℂ) :
    mkBlk B U σ = fromBlocks B (B * U) (Uᴴ * B) (Uᴴ * B * U + σ • 1) := by
  simp [mkBlk, fromBlocks_multiply, Matrix.mul_assoc]

theorem posDef_diag {B : Msq n} {σ : ℂ} (hB : B.PosDef) (hσ : 0 < σ) :
    (fromBlocks B 0 0 (σ • 1) : BorderedBlockMatrix n).PosDef := by
  have hD : (σ • (1 : Matrix (Fin 1) (Fin 1) ℂ)).PosDef := PosDef.one.smul hσ
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · exact IsHermitian.fromBlocks hB.isHermitian (by simp) hD.isHermitian
  · have key : star x ⬝ᵥ ((fromBlocks B 0 0 (σ • 1) : BorderedBlockMatrix n) *ᵥ x) =
        star (x ∘ Sum.inl) ⬝ᵥ (B *ᵥ (x ∘ Sum.inl)) +
          star (x ∘ Sum.inr) ⬝ᵥ ((σ • (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ (x ∘ Sum.inr)) := by
      rw [fromBlocks_mulVec]
      simp [dotProduct, Fintype.sum_sum_type]
    rw [key]
    by_cases h1 : x ∘ Sum.inl = (0 : Fin n → ℂ)
    · have h2 : x ∘ Sum.inr ≠ (0 : Fin 1 → ℂ) := fun h2 => hx (by
        funext i
        rcases i with i | i
        · exact congrFun h1 i
        · exact congrFun h2 i)
      rw [h1]
      simpa using hD.dotProduct_mulVec_pos h2
    · by_cases h2 : x ∘ Sum.inr = (0 : Fin 1 → ℂ)
      · rw [h2]
        simpa using hB.dotProduct_mulVec_pos h1
      · exact add_pos (hB.dotProduct_mulVec_pos h1) (hD.dotProduct_mulVec_pos h2)

theorem posDef_schurBlock {B : Msq n} (U : ColumnBlockMatrix n) {σ : ℂ} (hB : B.PosDef) (hσ : 0 < σ) : (mkBlk B U σ).PosDef := by
  have hL : Function.Injective (fromBlocks 1 U 0 1 : BorderedBlockMatrix n).mulVec :=
    mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 (by simp))
  have := (posDef_diag hB hσ).conjTranspose_mul_mul_same hL
  have e : mkBlk B U σ = (fromBlocks 1 U 0 1 : BorderedBlockMatrix n)ᴴ * fromBlocks B 0 0 (σ • 1) * fromBlocks 1 U 0 1 := by
    simp [mkBlk, fromBlocks_conjTranspose]
  rw [e]
  exact this

theorem det_schurBlock (B : Msq n) (U : ColumnBlockMatrix n) (σ : ℂ) : (mkBlk B U σ).det = B.det * σ := by
  simp [mkBlk, det_fromBlocks_zero₂₁]

theorem one_by_one (M : Matrix (Fin 1) (Fin 1) ℂ) : M = M 0 0 • 1 := by
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp

theorem blk_eq {R : BorderedBlockMatrix n} (hR : R.IsHermitian) (hB : R.toBlocks₁₁.det ≠ 0) :
    R = mkBlk R.toBlocks₁₁ (R.toBlocks₁₁⁻¹ * R.toBlocks₁₂)
      ((R.toBlocks₂₂ - R.toBlocks₂₁ * R.toBlocks₁₁⁻¹ * R.toBlocks₁₂) 0 0) := by
  have hu : IsUnit R.toBlocks₁₁.det := isUnit_iff_ne_zero.2 hB
  have hBh : R.toBlocks₁₁ᴴ = R.toBlocks₁₁ := by
    ext i j
    exact hR.apply (Sum.inl i) (Sum.inl j)
  have h21 : R.toBlocks₂₁ = R.toBlocks₁₂ᴴ := by
    ext i j
    exact (hR.apply (Sum.inr i) (Sum.inl j)).symm
  have hUB : (R.toBlocks₁₁⁻¹ * R.toBlocks₁₂)ᴴ * R.toBlocks₁₁ = R.toBlocks₂₁ := by
    rw [conjTranspose_mul, conjTranspose_nonsing_inv, hBh, Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one, h21]
  rw [schurBlock_eq_fromBlocks, hUB, ← Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.one_mul,
    ← one_by_one, Matrix.mul_assoc]
  conv_lhs => rw [← fromBlocks_toBlocks R]
  congr 1
  abel

def blkOf (Q : Msq (n + 1)) : BorderedBlockMatrix n := Q.submatrix (splitE n) (splitE n)

def chartA (Q : Msq (n + 1)) : Msq n := (blkOf Q).toBlocks₁₁⁻¹

def chartU (Q : Msq (n + 1)) : ColumnBlockMatrix n := chartA Q * (blkOf Q).toBlocks₁₂

def chartT (Q : Msq (n + 1)) : ℝ := Real.log Q.det.re

def mkMat (A : Msq n) (U : ColumnBlockMatrix n) (t : ℝ) : Msq (n + 1) :=
  (mkBlk A⁻¹ U ((Real.exp t : ℂ) * A.det)).submatrix (splitE n).symm (splitE n).symm

theorem blk_posDef {Q : Msq (n + 1)} (hQ : Q.PosDef) : (blkOf Q).PosDef := hQ.submatrix (splitE n).injective

theorem topLeftBlock_posDef {Q : Msq (n + 1)} (hQ : Q.PosDef) : (blkOf Q).toBlocks₁₁.PosDef :=
  (blk_posDef hQ).submatrix Sum.inl_injective

theorem chartA_posDef {Q : Msq (n + 1)} (hQ : Q.PosDef) : (chartA Q).PosDef := (topLeftBlock_posDef hQ).inv

theorem det_ne {m : ℕ} {M : Msq m} (h : M.PosDef) : M.det ≠ 0 := h.det_pos.ne'

theorem inv_inv_of_posDef {m : ℕ} {M : Msq m} (h : M.PosDef) : M⁻¹⁻¹ = M :=
  nonsing_inv_nonsing_inv M (isUnit_iff_ne_zero.2 (det_ne h))

theorem real_of_pos {z : ℂ} (h : 0 < z) : ((z.re : ℝ) : ℂ) = z ∧ 0 < z.re := by
  obtain ⟨h1, h2⟩ := Complex.pos_iff.1 h
  exact ⟨Complex.ext (by simp) (by simp [h2]), h1⟩

theorem mkQ_posDef {A : Msq n} (U : ColumnBlockMatrix n) (t : ℝ) (hA : A.PosDef) : (mkMat A U t).PosDef :=
  (posDef_schurBlock U hA.inv (mul_pos (Complex.zero_lt_real.2 (Real.exp_pos t)) hA.det_pos)).submatrix
    (splitE n).symm.injective

theorem mkQ_det {A : Msq n} (U : ColumnBlockMatrix n) (t : ℝ) (hA : A.PosDef) : (mkMat A U t).det = (Real.exp t : ℂ) := by
  rw [mkMat, det_submatrix_equiv_self, det_schurBlock, det_nonsing_inv, Ring.inverse_eq_inv']
  have := det_ne hA
  field_simp

theorem blk_mkQ (A : Msq n) (U : ColumnBlockMatrix n) (t : ℝ) : blkOf (mkMat A U t) = mkBlk A⁻¹ U ((Real.exp t : ℂ) * A.det) := by
  simp [blkOf, mkMat]

theorem chart_mkQ {A : Msq n} (U : ColumnBlockMatrix n) (t : ℝ) (hA : A.PosDef) :
    chartA (mkMat A U t) = A ∧ chartU (mkMat A U t) = U ∧ chartT (mkMat A U t) = t := by
  have h1 : chartA (mkMat A U t) = A := by
    rw [chartA, blk_mkQ, schurBlock_eq_fromBlocks, toBlocks_fromBlocks₁₁, inv_inv_of_posDef hA]
  refine ⟨h1, ?_, ?_⟩
  · rw [chartU, h1, blk_mkQ, schurBlock_eq_fromBlocks, toBlocks_fromBlocks₁₂, ← Matrix.mul_assoc,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (det_ne hA)), Matrix.one_mul]
  · rw [chartT, mkQ_det U t hA, Complex.ofReal_re, Real.log_exp]

theorem mkQ_chart {Q : Msq (n + 1)} (hQ : Q.PosDef) : mkMat (chartA Q) (chartU Q) (chartT Q) = Q := by
  have hB := topLeftBlock_posDef hQ
  have hu : IsUnit (blkOf Q).toBlocks₁₁.det := isUnit_iff_ne_zero.2 (det_ne hB)
  have hR := blk_eq (blk_posDef hQ).isHermitian (det_ne hB)
  set s := ((blkOf Q).toBlocks₂₂ - (blkOf Q).toBlocks₂₁ * (blkOf Q).toBlocks₁₁⁻¹ * (blkOf Q).toBlocks₁₂) 0 0 with hs
  have hdet : Q.det = (blkOf Q).toBlocks₁₁.det * s := by
    have := congrArg det hR
    rw [det_schurBlock, blkOf, det_submatrix_equiv_self] at this
    exact this
  obtain ⟨hre, -⟩ := real_of_pos hQ.det_pos
  have hσ : (Real.exp (chartT Q) : ℂ) * (chartA Q).det = s := by
    rw [chartT, Real.exp_log (real_of_pos hQ.det_pos).2, hre, hdet, chartA, det_nonsing_inv, Ring.inverse_eq_inv']
    have := det_ne hB
    field_simp
  have hA : (chartA Q)⁻¹ = (blkOf Q).toBlocks₁₁ := inv_inv_of_posDef hB
  rw [mkMat, hσ, hA, chartU, chartA, ← hR, blkOf]
  simp

theorem quad_last (Q : Msq (n + 1)) {x : Fin (n + 1) → ℂ} (hx : x (Fin.last n) = 0) :
    star x ⬝ᵥ (Q *ᵥ x) = star (fun i => x (splitE n (Sum.inl i))) ⬝ᵥ
      ((blkOf Q).toBlocks₁₁ *ᵥ fun i => x (splitE n (Sum.inl i))) := by
  have hv : x ∘ splitE n = Sum.elim (fun i => x (splitE n (Sum.inl i))) 0 := by
    funext i
    rcases i with i | i
    · rfl
    · show x (splitE n (Sum.inr i)) = 0
      rw [splitE_inr, hx]
  have e1 : star x ⬝ᵥ (Q *ᵥ x) = star (x ∘ splitE n) ⬝ᵥ (blkOf Q *ᵥ (x ∘ splitE n)) := by
    simp only [dotProduct, mulVec, blkOf, submatrix_apply, Function.comp_apply, Pi.star_apply]
    rw [← Equiv.sum_comp (splitE n)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp (splitE n)]
  rw [e1, hv]
  simp [dotProduct, mulVec, Fintype.sum_sum_type, toBlocks₁₁]

theorem cont_inv {Y : Type} [TopologicalSpace Y] {m : ℕ} {f : Y → Msq m} (hf : Continuous f)
    (h : ∀ y, (f y).det ≠ 0) : Continuous fun y => (f y)⁻¹ := by
  simp only [inv_def, Ring.inverse_eq_inv']
  exact (hf.matrix_det.inv₀ h).smul hf.matrix_adjugate

theorem cont_chart {Y : Type} [TopologicalSpace Y] {f : Y → Msq (n + 1)} (hf : Continuous f)
    (h : ∀ y, (f y).PosDef) : Continuous fun y => (chartA (f y), chartU (f y), chartT (f y)) := by
  have hb : Continuous fun y => blkOf (f y) := hf.matrix_submatrix _ _
  have h1 : Continuous fun y => (blkOf (f y)).toBlocks₁₁ :=
    continuous_matrix fun i j => hb.matrix_elem (.inl i) (.inl j)
  have h2 : Continuous fun y => (blkOf (f y)).toBlocks₁₂ :=
    continuous_matrix fun i j => hb.matrix_elem (.inl i) (.inr j)
  have hA : Continuous fun y => chartA (f y) := cont_inv h1 fun y => det_ne (topLeftBlock_posDef (h y))
  have hT : Continuous fun y => chartT (f y) :=
    (Complex.continuous_re.comp hf.matrix_det).log fun y => (real_of_pos (h y).det_pos).2.ne'
  exact hA.prodMk ((hA.matrix_mul h2).prodMk hT)

theorem cont_mkQ {Y : Type} [TopologicalSpace Y] {f : Y → Msq n} {g : Y → ColumnBlockMatrix n} {k : Y → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) (h : ∀ y, (f y).det ≠ 0) :
    Continuous fun y => mkMat (f y) (g y) (k y) := by
  have hs : Continuous fun y => (Real.exp (k y) : ℂ) * (f y).det :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp hk)).mul hf.matrix_det
  refine Continuous.matrix_submatrix ?_ _ _
  refine Continuous.matrix_mul (Continuous.matrix_mul ?_ ?_) ?_
  · exact Continuous.matrix_fromBlocks continuous_const continuous_const hg.matrix_conjTranspose continuous_const
  · exact Continuous.matrix_fromBlocks (cont_inv hf h) continuous_const continuous_const (hs.smul continuous_const)
  · exact Continuous.matrix_fromBlocks continuous_const hg continuous_const continuous_const

end UnitaryCusps.PositiveDefiniteChart
end
end
section
set_option linter.unusedSectionVars false
open MvPolynomial
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification.LocalisationAtInfinity (alg_C variableImages polyAtInfinity isUnit_invertFirstVar_polyAtInfinity map_inv_unit awayInfinityToAway awayInfinityToAway_algebraMap awayToAwayInfinity awayToAwayInfinity_algebraMap invertFirstVar invertFirstVarAtInfinity vU coe_vU_eq_algebraMap_X_zero wU coe_wU_eq_algebraMap_X)
namespace LineChartLocalisation

variable {n : ℕ} {μ : MvPolynomial (Fin (n + 1)) ℂ}

theorem psiI_psiJ (hμ : X 0 ∣ μ) : (awayInfinityToAway hμ).comp (awayToAwayInfinity μ) = RingHom.id _ := by
  refine IsLocalization.ringHom_ext (Submonoid.powers μ) (MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_))
  · simp only [RingHom.comp_apply, RingHom.id_apply, awayToAwayInfinity_algebraMap, invertFirstVarAtInfinity, aeval_C]
    rw [← alg_C (n := n) (S := Localization.Away (polyAtInfinity μ)) a, awayInfinityToAway_algebraMap, invertFirstVar, aeval_C,
      alg_C (n := n) (S := Localization.Away μ)]
  · simp only [RingHom.comp_apply, RingHom.id_apply, awayToAwayInfinity_algebraMap, invertFirstVarAtInfinity, aeval_X]
    by_cases hi : i = 0
    · subst hi
      have h : awayInfinityToAway hμ ↑(wU μ) = ↑(vU hμ)⁻¹ := by rw [coe_wU_eq_algebraMap_X, awayInfinityToAway_algebraMap, invertFirstVar, aeval_X, Function.update_self]
      rw [Function.update_self, map_inv_unit (awayInfinityToAway hμ) (wU μ) (vU hμ)⁻¹ h, inv_inv, coe_vU_eq_algebraMap_X_zero]
    · rw [Function.update_of_ne hi, variableImages, awayInfinityToAway_algebraMap, invertFirstVar, aeval_X, Function.update_of_ne hi, variableImages]

theorem psiJ_psiI (hμ : X 0 ∣ μ) : (awayToAwayInfinity μ).comp (awayInfinityToAway hμ) = RingHom.id _ := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (polyAtInfinity μ))
    (MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_))
  · simp only [RingHom.comp_apply, RingHom.id_apply, awayInfinityToAway_algebraMap, invertFirstVar, aeval_C]
    rw [← alg_C (n := n) (S := Localization.Away μ) a, awayToAwayInfinity_algebraMap, invertFirstVarAtInfinity, aeval_C,
      alg_C (n := n) (S := Localization.Away (polyAtInfinity μ))]
  · simp only [RingHom.comp_apply, RingHom.id_apply, awayInfinityToAway_algebraMap, invertFirstVar, aeval_X]
    by_cases hi : i = 0
    · subst hi
      have h : awayToAwayInfinity μ ↑(vU hμ) = ↑(wU μ)⁻¹ := by rw [coe_vU_eq_algebraMap_X_zero, awayToAwayInfinity_algebraMap, invertFirstVarAtInfinity, aeval_X, Function.update_self]
      rw [Function.update_self, map_inv_unit (awayToAwayInfinity μ) (vU hμ) (wU μ)⁻¹ h, inv_inv, coe_wU_eq_algebraMap_X]
    · rw [Function.update_of_ne hi, variableImages, awayToAwayInfinity_algebraMap, invertFirstVarAtInfinity, aeval_X, Function.update_of_ne hi, variableImages]

theorem psiI_bij (hμ : X 0 ∣ μ) : Function.Bijective (awayInfinityToAway hμ) :=
  ⟨Function.LeftInverse.injective (g := awayToAwayInfinity μ) fun x => RingHom.congr_fun (psiJ_psiI hμ) x,
    Function.RightInverse.surjective (g := awayToAwayInfinity μ) fun x => RingHom.congr_fun (psiI_psiJ hμ) x⟩

theorem awayMap_alg {A S : Type} [CommRing A] [CommRing S] (f : A →+* S) (r x : A) :
    Localization.awayMap f r (algebraMap A _ x) = algebraMap S _ (f x) := by
  simp [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]

section inf
variable {B : Type} [CommRing B] [Algebra ℂ B] (P : MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] B)

def tU (hμ : X 0 ∣ μ) : (Localization.Away (P.toRingHom μ))ˣ :=
  (isUnit_of_dvd_unit (map_dvd (algebraMap B (Localization.Away (P.toRingHom μ))) (map_dvd P.toRingHom hμ))
    (IsLocalization.Away.algebraMap_isUnit (P.toRingHom μ))).unit

theorem coe_coordinate_unit_eq_algebraMap (hμ : X 0 ∣ μ) : ((tU P hμ : (Localization.Away (P.toRingHom μ))ˣ) : Localization.Away (P.toRingHom μ)) =
    algebraMap B (Localization.Away (P.toRingHom μ)) (P.toRingHom (X 0)) := IsUnit.unit_spec _

def ChartAtInfinity₂ (hμ : X 0 ∣ μ) : MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] Localization.Away (P.toRingHom μ) :=
  aeval (Function.update (fun i => algebraMap B (Localization.Away (P.toRingHom μ)) (P.toRingHom (X i))) 0 ↑(tU P hμ)⁻¹)

theorem chartAtInfinity_eq (hμ : X 0 ∣ μ) :
    (ChartAtInfinity₂ P hμ).toRingHom = (Localization.awayMap P.toRingHom μ).comp (invertFirstVar hμ).toRingHom := by
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
  · change ChartAtInfinity₂ P hμ (C a) = Localization.awayMap P.toRingHom μ (invertFirstVar hμ (C a))
    rw [ChartAtInfinity₂, invertFirstVar, aeval_C, aeval_C]
    rw [← alg_C (n := n) (S := Localization.Away μ), awayMap_alg,
      IsScalarTower.algebraMap_apply ℂ B (Localization.Away (P.toRingHom μ))]
    exact congrArg _ (P.commutes a).symm
  · change ChartAtInfinity₂ P hμ (X i) = Localization.awayMap P.toRingHom μ (invertFirstVar hμ (X i))
    rw [ChartAtInfinity₂, invertFirstVar, aeval_X, aeval_X]
    by_cases hi : i = 0
    · subst hi
      have h : Localization.awayMap P.toRingHom μ ↑(vU hμ) = ↑(tU P hμ) := by
        rw [coe_vU_eq_algebraMap_X_zero, awayMap_alg, coe_coordinate_unit_eq_algebraMap]
      rw [Function.update_self, Function.update_self]
      exact (map_inv_unit _ (vU hμ) (tU P hμ) h).symm
    · rw [Function.update_of_ne hi, Function.update_of_ne hi, variableImages, awayMap_alg]

theorem exists_isUnit_chart_at_infinity (hμ : X 0 ∣ μ) (hfin : (Localization.awayMap P.toRingHom μ).Finite)
    (het : (Localization.awayMap P.toRingHom μ).Etale) : ∃ hQ : IsUnit (ChartAtInfinity₂ P hμ (polyAtInfinity μ)),
    (IsLocalization.Away.lift (S := Localization.Away (polyAtInfinity μ)) (polyAtInfinity μ) (g := (ChartAtInfinity₂ P hμ).toRingHom) hQ).Finite ∧
    (IsLocalization.Away.lift (S := Localization.Away (polyAtInfinity μ)) (polyAtInfinity μ) (g := (ChartAtInfinity₂ P hμ).toRingHom) hQ).Etale := by
  have hQ : IsUnit (ChartAtInfinity₂ P hμ (polyAtInfinity μ)) := by
    have : ChartAtInfinity₂ P hμ (polyAtInfinity μ) = Localization.awayMap P.toRingHom μ (invertFirstVar hμ (polyAtInfinity μ)) :=
      RingHom.congr_fun (chartAtInfinity_eq P hμ) (polyAtInfinity μ)
    rw [this]
    exact (isUnit_invertFirstVar_polyAtInfinity hμ).map _
  refine ⟨hQ, ?_⟩
  have e : IsLocalization.Away.lift (S := Localization.Away (polyAtInfinity μ)) (polyAtInfinity μ) (g := (ChartAtInfinity₂ P hμ).toRingHom) hQ =
      (Localization.awayMap P.toRingHom μ).comp (awayInfinityToAway hμ) := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (polyAtInfinity μ)) ?_
    rw [IsLocalization.Away.lift_comp, RingHom.comp_assoc, awayInfinityToAway, IsLocalization.Away.lift_comp, chartAtInfinity_eq]
  rw [e]
  exact ⟨hfin.comp (RingHom.Finite.of_surjective _ (psiI_bij hμ).2),
    RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective (psiI_bij hμ)) het⟩

end inf

end LineChartLocalisation
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open Complex Filter Topology Function Metric Set
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification.DiscMaximumDecay (CuspFunctionPeriodOne norm_q_lt periodic_one_of_add_one)
namespace ArcDecayEstimates

def locInv (z₀ q₀ : ℂ) (q : ℂ) : ℂ := z₀ + log (q / q₀) / (2 * Real.pi * I)

lemma locInv_self (z₀ q₀ : ℂ) (hq₀ : q₀ ≠ 0) : locInv z₀ q₀ q₀ = z₀ := by
  simp [locInv, div_self hq₀]

lemma qParam_locInv {z₀ q₀ q : ℂ} (h0 : Periodic.qParam 1 z₀ = q₀) (hq₀ : q₀ ≠ 0) (hq : q ≠ 0) :
    Periodic.qParam 1 (locInv z₀ q₀ q) = q := by
  have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  unfold Periodic.qParam at *
  have e : 2 * (Real.pi : ℂ) * I * locInv z₀ q₀ q / ((1 : ℝ) : ℂ) =
      2 * Real.pi * I * z₀ / ((1 : ℝ) : ℂ) + log (q / q₀) := by
    simp only [locInv, ofReal_one, div_one]; field_simp
  rw [e, exp_add, h0, exp_log (div_ne_zero hq hq₀)]; field_simp

lemma locInv_cont (z₀ q₀ : ℂ) (hq₀ : q₀ ≠ 0) : ContinuousAt (locInv z₀ q₀) q₀ := by
  unfold locInv
  refine continuousAt_const.add (ContinuousAt.div_const (ContinuousAt.clog ?_ ?_) _)
  · exact (continuous_id.div_const q₀).continuousAt
  · simp [div_self hq₀]

lemma norm_q_le (Y : ℝ) (z : ℂ) : ‖Periodic.qParam 1 z‖ ≤ Real.exp (2 * Real.pi * Y) ↔ -Y ≤ z.im := by
  rw [Periodic.norm_qParam, Real.exp_le_exp, div_one]
  constructor <;> intro h <;> nlinarith [Real.pi_pos]

lemma G_cont {ψ : ℂ → ℂ} {Y : ℝ} (hper : ∀ w, ψ (w + 1) = ψ w) (hc : ContinuousOn ψ {w | -Y ≤ w.im})
    {q : ℂ} (hq : q ≠ 0) (hqR : ‖q‖ ≤ Real.exp (2 * Real.pi * Y)) :
    ContinuousWithinAt (CuspFunctionPeriodOne ψ) (closedBall 0 (Real.exp (2 * Real.pi * Y))) q := by
  set z₀ := Periodic.invQParam 1 q
  have hz₀ : Periodic.qParam 1 z₀ = q := Periodic.qParam_right_inv one_ne_zero hq
  have him : -Y ≤ z₀.im := (norm_q_le Y z₀).1 (hz₀ ▸ hqR)
  have key : ∀ q', q' ≠ 0 → CuspFunctionPeriodOne ψ q' = ψ (locInv z₀ q q') := fun q' h => by
    conv_lhs => rw [← qParam_locInv hz₀ hq h]
    exact Periodic.eq_cuspFunction one_ne_zero (periodic_one_of_add_one hper) _
  have hL : ContinuousWithinAt (ψ ∘ locInv z₀ q) (closedBall 0 (Real.exp (2 * Real.pi * Y))) q := by
    refine ContinuousWithinAt.comp (t := {w | -Y ≤ w.im}) ?_ (locInv_cont z₀ q hq).continuousWithinAt ?_
    · rw [locInv_self z₀ q hq]; exact hc z₀ him
    · intro q' hq'
      by_cases h0 : q' = 0
      · subst h0; simpa [locInv] using him
      · show -Y ≤ (locInv z₀ q q').im
        rw [← norm_q_le Y, qParam_locInv hz₀ hq h0]; simpa using hq'
  refine hL.congr_of_eventuallyEq ?_ (key q hq)
  exact ((eventually_ne_nhds hq).filter_mono nhdsWithin_le_nhds).mono key

lemma G_diff {ψ : ℂ → ℂ} {Y : ℝ} (hper : ∀ w, ψ (w + 1) = ψ w) (hd : DifferentiableOn ℂ ψ {w | -Y < w.im})
    (hlim : Tendsto ψ (comap im atTop) (𝓝 0)) :
    DifferentiableOn ℂ (CuspFunctionPeriodOne ψ) (ball 0 (Real.exp (2 * Real.pi * Y))) := by
  have hopen : IsOpen {w : ℂ | -Y < w.im} := isOpen_lt continuous_const continuous_im
  intro q hq
  rcases eq_or_ne q 0 with rfl | hq0
  · refine (Periodic.differentiableAt_cuspFunction_zero one_pos (periodic_one_of_add_one hper) ?_ ?_).differentiableWithinAt
    · have : ∀ᶠ w in comap im atTop, -Y < w.im := tendsto_comap.eventually (eventually_gt_atTop (-Y))
      exact this.mono fun w hw => hd.differentiableAt (hopen.mem_nhds hw)
    · exact Filter.ZeroAtFilter.boundedAtFilter hlim
  · have hz : Periodic.qParam 1 (Periodic.invQParam 1 q) = q := Periodic.qParam_right_inv one_ne_zero hq0
    have him : -Y < (Periodic.invQParam 1 q).im := by
      rw [← norm_q_lt Y, hz]; simpa using hq
    have := Periodic.differentiableAt_cuspFunction one_ne_zero (periodic_one_of_add_one hper) (hd.differentiableAt (hopen.mem_nhds him))
    rw [hz] at this; exact this.differentiableWithinAt

theorem decayA_aux : TDecay := by
  intro ψ Y M hY hper hd hc hM hlim w hw
  set R := Real.exp (2 * Real.pi * Y) with hR
  have hR0 : 0 < R := Real.exp_pos _
  have hG0 : CuspFunctionPeriodOne ψ 0 = 0 := Periodic.cuspFunction_zero_of_zero_at_inf one_pos hlim
  have hGd := G_diff hper hd hlim
  have hH : DiffContOnCl ℂ (dslope (CuspFunctionPeriodOne ψ) 0) (ball 0 R) := by
    refine ⟨(differentiableOn_dslope (ball_mem_nhds 0 hR0)).2 hGd, ?_⟩
    rw [closure_ball 0 hR0.ne']
    intro q hq
    rcases eq_or_ne q 0 with rfl | hq0
    · exact (continuousAt_dslope_same.2 (hGd.differentiableAt (ball_mem_nhds 0 hR0))).continuousWithinAt
    · exact (continuousWithinAt_dslope_of_ne hq0).2 (G_cont hper hc hq0 (mem_closedBall_zero_iff.1 hq))
  have hfr : ∀ q ∈ frontier (ball (0 : ℂ) R), ‖dslope (CuspFunctionPeriodOne ψ) 0 q‖ ≤ M / R := by
    intro q hq
    rw [frontier_ball 0 hR0.ne', mem_sphere_zero_iff_norm] at hq
    have hq0 : q ≠ 0 := by rintro rfl; simp at hq; linarith
    rw [dslope_of_ne _ hq0, slope_def_field, hG0, sub_zero, sub_zero, norm_div, hq]
    gcongr
    show ‖Periodic.cuspFunction 1 ψ q‖ ≤ M
    rw [Periodic.cuspFunction_eq_of_nonzero _ _ hq0]
    apply hM
    rw [Periodic.im_invQParam, hq, hR, Real.log_exp]; field_simp
  set q := Periodic.qParam 1 w with hqdef
  have hqc : q ∈ closure (ball 0 R) := by
    rw [closure_ball 0 hR0.ne', mem_closedBall_zero_iff]; exact (norm_q_le Y w).2 hw
  have hb := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hH hfr hqc
  have e1 : ψ w = q * dslope (CuspFunctionPeriodOne ψ) 0 q := by
    rw [← Periodic.eq_cuspFunction one_ne_zero (periodic_one_of_add_one hper) w]
    have := sub_smul_dslope (CuspFunctionPeriodOne ψ) 0 q
    rw [hG0, sub_zero, sub_zero, smul_eq_mul] at this; exact this.symm
  have e2 : Real.exp (-2 * Real.pi * (w.im + Y)) = Real.exp (-2 * Real.pi * w.im) / R := by
    rw [hR, ← Real.exp_sub]; ring_nf
  rw [e1, norm_mul, hqdef, Periodic.norm_qParam, div_one, e2]
  calc _ ≤ Real.exp (-2 * Real.pi * w.im) * (M / R) := by gcongr
    _ = _ := by ring

end ArcDecayEstimates

theorem decayA : TDecay := ArcDecayEstimates.decayA_aux

end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
namespace ArcDecayEstimates

def arcFr (E a : Matrix BlockIndex₅ BlockIndex₅ F) (Zf : ℂ → InfiniteFrame F) (u w : ℂ) : InfiniteFrame F :=
  complexFrameAction (placewiseUnipotent E w) (actF a (Zf u))

lemma arcFr_zero (E a : Matrix BlockIndex₅ BlockIndex₅ F) (Zf : ℂ → InfiniteFrame F) (u : ℂ) : arcFr E a Zf u 0 = actF a (Zf u) := by
  funext pl; simp [arcFr, complexFrameAction, placewiseUnipotent]

lemma arcFr_eq (E a : Matrix BlockIndex₅ BlockIndex₅ F) (Zf : ℂ → InfiniteFrame F) (u w : ℂ) :
    arcFr E a Zf u w = actF a (Zf u) + w • fun pl => E.map pl.embedding * actF a (Zf u) pl := by
  funext pl; simp only [arcFr, complexFrameAction, placewiseUnipotent, Pi.add_apply, Pi.smul_apply]; rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]

lemma arcFr_succ (E a : Matrix BlockIndex₅ BlockIndex₅ F) (hE : E * E = 0) (Zf : ℂ → InfiniteFrame F) (u w : ℂ) :
    arcFr E a Zf u (w + 1) = actF (1 + E) (arcFr E a Zf u w) := by
  funext pl
  have h2 : E.map pl.embedding * E.map pl.embedding = 0 := by
    rw [← Matrix.map_mul, hE, Matrix.map_zero _ (map_zero _)]
  have h1 : (1 + E).map pl.embedding = 1 + E.map pl.embedding := by
    rw [Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _)]
  simp only [arcFr, complexFrameAction, placewiseUnipotent, actF, h1, ← Matrix.mul_assoc]
  congr 1
  simp only [add_mul, mul_add, one_mul, mul_one, Matrix.mul_smul, h2, smul_zero, add_smul, one_smul, add_zero]
  abel

lemma peterssonFactor_pos {Z : InfiniteFrame F} (h : IsNeg Z) : 0 < petF Z := by
  unfold petF
  refine Finset.prod_pos fun pl _ => ?_
  have := (h pl).det_pos
  simpa using (Complex.lt_def.1 this).1

end ArcDecayEstimates

def ArcDiscEstimates (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∃ κ > 0, ∀ (Γ : Subgroup (GL BlockIndex₅ F)) Λ n, Arith Γ Λ n → ∀ k f, IsUnitaryModularForm Γ k f → HasLatticeModerateGrowth Λ k f → VanishesAlongUnipotents Γ k f →
    ∀ (Zf : ℂ → InfiniteFrame F) (c : ℝ) (γ : Γ), IsArc Zf c γ.1.val → γ ≠ 1 →
    ∀ (g : GL BlockIndex₅ F) (one : Fin IwahoriModel.Rank.r) (T : ℕ), IsUni g → 1 ≤ T →
      (∀ v, (γ.1.val - 1) *ᵥ v ∈ cuspSubspace g one) →
      ∃ b C c' y₀ : ℝ, ∀ u : ℂ, y₀ ≤ u.im → |u.re| ≤ 1 →
        0 < κ * (T : ℝ) ^ 2 * u.im - b ∧
        (∀ w : ℂ, -(κ * (T : ℝ) ^ 2 * u.im - b) ≤ w.im →
          IsNeg (ArcDecayEstimates.arcFr (γ.1.val - 1) (cuspLeviMatrix g one T) Zf u w)) ∧
        (∀ w : ℂ, w.im = -(κ * (T : ℝ) ^ 2 * u.im - b) →
          ‖f (ArcDecayEstimates.arcFr (γ.1.val - 1) (cuspLeviMatrix g one T) Zf u w)‖ ^ 2 * petF (Zf u) ^ k ≤ C * u.im ^ c') ∧
        Tendsto (fun w => f (ArcDecayEstimates.arcFr (γ.1.val - 1) (cuspLeviMatrix g one T) Zf u w)) (comap Complex.im atTop) (𝓝 0)

end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
namespace ArcDecayEstimates

lemma comp_aff (f : InfiniteFrame F → ℂ) (hf : DifferentiableOn ℂ f {Z | IsNeg Z}) (P Q : InfiniteFrame F) (s : Set ℂ)
    (hs : ∀ w ∈ s, IsNeg (P + w • Q)) : DifferentiableOn ℂ (fun w => f (P + w • Q)) s := by
  letI : NormedAddCommGroup (Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) := Matrix.normedAddCommGroup
  letI : NormedSpace ℂ (Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) := Matrix.normedSpace
  have hL : Differentiable ℂ fun w : ℂ => P + w • Q := (differentiable_id.smul_const Q).const_add P
  intro w hw
  exact DifferentiableWithinAt.comp (t := {Z | IsNeg Z}) w (hf _ (hs w hw)) (hL w).differentiableWithinAt
    fun w' hw' => hs w' hw'

lemma cont_aff (f : InfiniteFrame F → ℂ) (hf : DifferentiableOn ℂ f {Z | IsNeg Z}) (P Q : InfiniteFrame F) (s : Set ℂ)
    (hs : ∀ w ∈ s, IsNeg (P + w • Q)) : ContinuousOn (fun w => f (P + w • Q)) s := by
  refine hf.continuousOn.comp (Continuous.continuousOn ?_) fun w hw => hs w hw
  exact continuous_const.add (continuous_id.smul continuous_const)

end ArcDecayEstimates
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology Complex
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace NegativeStandardFrames
variable {F : Type} [Field F] [NumberField F]

lemma norm_cayley_lt_one₂ {f : ℂ} (hf : f.re < 0) : ‖(1 + f) / (1 - f)‖ < 1 := by
  have hne : 1 - f ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  rw [norm_div, div_lt_one (norm_pos_iff.2 hne), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
    Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp; nlinarith

lemma cayley_inv_cayley {f : ℂ} (hf : f.re < 0) : ((1 + f) / (1 - f) - 1) / ((1 + f) / (1 - f) + 1) = f := by
  have hne : 1 - f ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  field_simp; ring

lemma cayley_inv_re_neg {G : ℂ} (hG : ‖G‖ < 1) : ((G - 1) / (G + 1)).re < 0 := by
  have h2 : G.re * G.re + G.im * G.im < 1 := by
    have := (sq_lt_one_iff₀ (norm_nonneg G)).2 hG
    rwa [Complex.sq_norm, Complex.normSq_apply] at this
  have hn : 0 < Complex.normSq (G + 1) := by
    rw [Complex.normSq_pos]; intro h
    have := congrArg (‖·‖) (eq_neg_of_add_eq_zero_left h); simp at this; linarith
  rw [Complex.div_re, ← add_div]
  apply div_neg_of_neg_of_pos _ hn
  simp; nlinarith

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace in
lemma ent_diff {Zf : ℂ → InfiniteFrame F} {s : Set ℂ} (hd : DifferentiableOn ℂ Zf s) (w : InfinitePlace F)
    (i : BlockIndex₅) (j : Fin IwahoriModel.Rank.r) : DifferentiableOn ℂ (fun u => Zf u w i j) s := by
  let L : InfiniteFrame F →L[ℂ] ℂ :=
    { toFun := fun Z => Z w i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
      cont := (continuous_apply w).matrix_elem i j }
  exact L.differentiable.comp_differentiableOn hd

lemma det_diff {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℂ → Matrix ι ι ℂ} {s : Set ℂ}
    (hM : ∀ i j, DifferentiableOn ℂ (fun u => M u i j) s) : DifferentiableOn ℂ (fun u => (M u).det) s := by
  simp only [Matrix.det_apply']
  refine DifferentiableOn.fun_sum fun σ _ => ?_
  exact (differentiableOn_const _).mul (DifferentiableOn.fun_finset_prod fun i _ => hM _ _)

lemma inv_diff {M : ℂ → Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ} {s : Set ℂ}
    (hM : ∀ i j, DifferentiableOn ℂ (fun u => M u i j) s) (hd : ∀ u ∈ s, (M u).det ≠ 0) (i j : Fin IwahoriModel.Rank.r) :
    DifferentiableOn ℂ (fun u => (M u)⁻¹ i j) s := by
  have e : ∀ u, (M u)⁻¹ i j = ((M u).det)⁻¹ * (adjugate (M u)) i j := fun u => by
    simp [Matrix.inv_def, Ring.inverse_eq_inv']
  simp only [e]
  have hdet : DifferentiableOn ℂ (fun u => ((M u).det)⁻¹) s := DifferentiableOn.inv (det_diff hM) hd
  refine hdet.mul ?_
  simp only [Matrix.adjugate_apply]
  refine det_diff fun a b => ?_
  simp only [Matrix.updateRow_apply]
  by_cases h : a = j
  · simp only [h, if_true]; exact differentiableOn_const _
  · simp only [h, if_false]; exact hM a b

end NegativeStandardFrames
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology Complex
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification.NormalisedCoordinateLimit (cusp_lt)
namespace NegativeStandardFrames
variable {F : Type} [Field F] [NumberField F]

def arcHermitianValue (Zf : ℂ → InfiniteFrame F) (c : ℝ) (w : InfinitePlace F) (x : Fin IwahoriModel.Rank.r → ℂ) (u : ℂ) : ℂ :=
  if c < u.im then star x ⬝ᵥ (normalisedCoord (Zf u w) *ᵥ x) else 0

lemma normalisedCoord_periodic {Zf : ℂ → InfiniteFrame F} {c : ℝ} (harc : IsArc Zf c 1) (w : InfinitePlace F) {u : ℂ}
    (hu : c < u.im) : normalisedCoord (Zf (u + 1) w) = normalisedCoord (Zf u w) := by
  obtain ⟨h, hh, he⟩ := harc.mon u hu
  have hw : (h w).det ≠ 0 := fun h0 => hh (Finset.prod_eq_zero (Finset.mem_univ w) h0)
  have e : Zf (u + 1) w = Zf u w * h w := by
    rw [he]; simp [changeFrame₂, actF, Matrix.map_one]
  rw [e]; unfold normalisedCoord
  have e1 : frameUpperBlock₂ (Zf u w * h w) = frameUpperBlock₂ (Zf u w) * h w := by ext i j; rfl
  have e2 : frameLowerBlock₂ (Zf u w * h w) = frameLowerBlock₂ (Zf u w) * h w := by ext i j; rfl
  rw [e1, e2, Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc (h w),
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hw), Matrix.one_mul]

lemma differentiableOn_normalisedCoord {Zf : ℂ → InfiniteFrame F} {c : ℝ} (harc : IsArc Zf c 1) (w : InfinitePlace F) (i j : Fin IwahoriModel.Rank.r) :
    DifferentiableOn ℂ (fun u => normalisedCoord (Zf u w) i j) {u | c < u.im} := by
  have ht : ∀ i j, DifferentiableOn ℂ (fun u => frameUpperBlock₂ (Zf u w) i j) {u | c < u.im} :=
    fun i j => ent_diff harc.hol w (Sum.inl i) j
  have hb : ∀ i j, DifferentiableOn ℂ (fun u => frameLowerBlock₂ (Zf u w) i j) {u | c < u.im} :=
    fun i j => ent_diff harc.hol w (Sum.inr i) j
  have hi := inv_diff hb (fun u hu => bot_det (harc.neg u hu w))
  simp only [normalisedCoord, Matrix.mul_apply]
  exact DifferentiableOn.fun_sum fun k _ => (ht i k).mul (hi k j)

lemma arcHermitianValue_periodic {Zf : ℂ → InfiniteFrame F} {c : ℝ} (harc : IsArc Zf c 1) (w : InfinitePlace F) (x : Fin IwahoriModel.Rank.r → ℂ)
    (u : ℂ) : arcHermitianValue Zf c w x (u + 1) = arcHermitianValue Zf c w x u := by
  unfold arcHermitianValue
  have him : (u + 1).im = u.im := by simp
  rw [him]
  split_ifs with hu
  · rw [normalisedCoord_periodic harc w hu]
  · rfl

lemma differentiableOn_arcHermitianValue {Zf : ℂ → InfiniteFrame F} {c : ℝ} (harc : IsArc Zf c 1) (w : InfinitePlace F) (x : Fin IwahoriModel.Rank.r → ℂ) :
    DifferentiableOn ℂ (arcHermitianValue Zf c w x) {u | c < u.im} := by
  have hraw : DifferentiableOn ℂ (fun u => star x ⬝ᵥ (normalisedCoord (Zf u w) *ᵥ x)) {u | c < u.im} := by
    simp only [dotProduct, Matrix.mulVec]
    exact DifferentiableOn.fun_sum fun a _ => (differentiableOn_const _).mul
      (DifferentiableOn.fun_sum fun b _ => (differentiableOn_normalisedCoord harc w a b).mul (differentiableOn_const _))
  exact hraw.congr fun u hu => if_pos hu

theorem exists_tendsto_arcHermitianValue {Zf : ℂ → InfiniteFrame F} {c : ℝ} (harc : IsArc Zf c 1) (w : InfinitePlace F) (x : Fin IwahoriModel.Rank.r → ℂ) :
    ∃ L : ℂ, Tendsto (arcHermitianValue Zf c w x) (comap im atTop) (𝓝 L) ∧ (x ≠ 0 → L.re < 0) := by
  rcases eq_or_ne x 0 with rfl | hx
  · refine ⟨0, ?_, fun h => absurd rfl h⟩
    have : arcHermitianValue Zf c w 0 = fun _ => 0 := funext fun u => by unfold arcHermitianValue; split_ifs <;> simp
    rw [this]; exact tendsto_const_nhds
  have hre : ∀ u, c < u.im → (arcHermitianValue Zf c w x u).re < 0 := fun u hu => by
    unfold arcHermitianValue; rw [if_pos hu]; exact re_normalisedCoord_form_neg (harc.neg u hu w) hx
  set g : ℂ → ℂ := fun u => (1 + arcHermitianValue Zf c w x u) / (1 - arcHermitianValue Zf c w x u) with hg
  have hper : ∀ u, g (u + 1) = g u := fun u => by simp only [hg, arcHermitianValue_periodic harc w x u]
  have hne : ∀ u, c < u.im → 1 - arcHermitianValue Zf c w x u ≠ 0 := fun u hu h => by
    have := congrArg Complex.re h; simp at this; linarith [hre u hu]
  have hd : DifferentiableOn ℂ g {u | c < u.im} :=
    ((differentiableOn_const 1).add (differentiableOn_arcHermitianValue harc w x)).div
      ((differentiableOn_const 1).sub (differentiableOn_arcHermitianValue harc w x)) hne
  obtain ⟨ht, hG⟩ := cusp_lt hper hd (fun u hu => norm_cayley_lt_one₂ (hre u hu))
  set G0 := UniformisedCompactification.DiscMaximumDecay.CuspFunctionPeriodOne g 0
  have hG1 : G0 + 1 ≠ 0 := by
    intro h; have := congrArg (‖·‖) (eq_neg_of_add_eq_zero_left h); simp at this; linarith
  refine ⟨(G0 - 1) / (G0 + 1), ?_, fun _ => cayley_inv_re_neg hG⟩
  have hev : ∀ᶠ u in comap im atTop, c < u.im := tendsto_comap.eventually (eventually_gt_atTop c)
  refine ((ht.sub_const 1).div (ht.add_const 1) hG1).congr' (hev.mono fun u hu => ?_)
  exact cayley_inv_cayley (hre u hu)

end NegativeStandardFrames
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology Complex
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace NegativeStandardFrames
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

omit [IsCMField F] in
lemma polar (M : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) (x y : Fin IwahoriModel.Rank.r → ℂ) :
    star x ⬝ᵥ (M *ᵥ y) = (star (x + y) ⬝ᵥ (M *ᵥ (x + y)) - star (x - y) ⬝ᵥ (M *ᵥ (x - y))
      - I * (star (x + I • y) ⬝ᵥ (M *ᵥ (x + I • y)) - star (x - I • y) ⬝ᵥ (M *ᵥ (x - I • y)))) / 4 := by
  simp only [star_add, star_sub, star_smul, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
    add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, Complex.star_def, Complex.conj_I]
  linear_combination ((star x ⬝ᵥ (M *ᵥ y)) - (star y ⬝ᵥ (M *ᵥ x))) / 2 * Complex.I_sq

omit [IsCMField F] in
lemma ent_eq (M : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) (i j : Fin IwahoriModel.Rank.r) :
    star (Pi.single i 1 : Fin IwahoriModel.Rank.r → ℂ) ⬝ᵥ (M *ᵥ Pi.single j 1) = M i j := by
  simp [Matrix.mulVec_single, dotProduct, Pi.single_apply]

theorem trivial_monodromy_limit_frame_aux : MonodromySchwarzBound.TrivialMonodromyRemovable F := by
  intro Zf c harc
  choose L hL hLog_rpow_neg_natCast using fun (w : InfinitePlace F) (x : Fin IwahoriModel.Rank.r → ℂ) => exists_tendsto_arcHermitianValue harc w x
  let e : Fin IwahoriModel.Rank.r → Fin IwahoriModel.Rank.r → ℂ := fun i => Pi.single i 1
  let ζ₀ : PlacewiseMatrix F := fun w i j => (L w (e i + e j) - L w (e i - e j) -
    I * (L w (e i + I • e j) - L w (e i - I • e j))) / 4
  have hev : ∀ᶠ u in comap im atTop, c < u.im := tendsto_comap.eventually (eventually_gt_atTop c)
  have hent : ∀ w i j, Tendsto (fun u => normalisedCoord (Zf u w) i j) (comap im atTop) (𝓝 (ζ₀ w i j)) := by
    intro w i j
    have key : ∀ u, c < u.im → (arcHermitianValue Zf c w (e i + e j) u - arcHermitianValue Zf c w (e i - e j) u -
        I * (arcHermitianValue Zf c w (e i + I • e j) u - arcHermitianValue Zf c w (e i - I • e j) u)) / 4 = normalisedCoord (Zf u w) i j := by
      intro u hu
      simp only [arcHermitianValue, if_pos hu]
      rw [← polar, ent_eq]
    refine Tendsto.congr' (hev.mono key) ?_
    exact (((hL w _).sub (hL w _)).sub (((hL w _).sub (hL w _)).const_mul I)).div_const 4
  have hmat : ∀ w, Tendsto (fun u => normalisedCoord (Zf u w)) (comap im atTop) (𝓝 (ζ₀ w)) := fun w =>
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => hent w i j
  have hNB : (comap im atTop : Filter ℂ).NeBot := atTop_neBot.comap_of_surj (fun y => ⟨⟨0, y⟩, rfl⟩)
  have hneg : ∀ w (x : Fin IwahoriModel.Rank.r → ℂ), x ≠ 0 → (star x ⬝ᵥ (ζ₀ w *ᵥ x)).re < 0 := by
    intro w x hx
    have hc : Continuous fun M : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ => star x ⬝ᵥ (M *ᵥ x) :=
      continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
    have h1 := (hc.tendsto (ζ₀ w)).comp (hmat w)
    have h2 : Tendsto (fun u => star x ⬝ᵥ (normalisedCoord (Zf u w) *ᵥ x)) (comap im atTop) (𝓝 (L w x)) :=
      (hL w x).congr' (hev.mono fun u hu => if_pos hu)
    rw [tendsto_nhds_unique h1 h2]; exact hLog_rpow_neg_natCast w x hx
  refine ⟨fun w => standardFrameMatrix (ζ₀ w), fun u w => if c < u.im then (frameLowerBlock₂ (Zf u w))⁻¹ else 1,
    fun w => neg_std (ζ₀ w) (hneg w), ?_, ?_⟩
  · intro u; unfold placeDetProduct; rw [Finset.prod_ne_zero_iff]; intro w _
    dsimp only
    split_ifs with hu
    · rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero (bot_det (harc.neg u hu w))
    · simp
  · rw [tendsto_pi_nhds]; intro w
    have hstd : Tendsto (fun u => standardFrameMatrix (normalisedCoord (Zf u w))) (comap im atTop) (𝓝 (standardFrameMatrix (ζ₀ w))) := by
      refine tendsto_pi_nhds.2 fun r => tendsto_pi_nhds.2 fun j => ?_
      rcases r with i | i
      · exact hent w i j
      · show Tendsto (fun _ => (1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) i j) _ (𝓝 ((1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) i j))
        exact tendsto_const_nhds
    refine hstd.congr' (hev.mono fun u hu => ?_)
    show standardFrameMatrix (normalisedCoord (Zf u w)) = Zf u w * (if c < u.im then (frameLowerBlock₂ (Zf u w))⁻¹ else 1)
    rw [if_pos hu, mul_bot (bot_det (harc.neg u hu w))]

end NegativeStandardFrames

theorem trivial_monodromy_limit_frame (F : Type) [Field F] [NumberField F] [IsCMField F] : MonodromySchwarzBound.TrivialMonodromyRemovable F := NegativeStandardFrames.trivial_monodromy_limit_frame_aux

end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
namespace ArcDecayEstimates

def dualIndex : BlockIndex₅ → BlockIndex₅
  | Sum.inl a => Sum.inr a
  | Sum.inr a => Sum.inl a

lemma dualIndex_dualIndex₂ (i : BlockIndex₅) : dualIndex (dualIndex i) = i := by cases i <;> rfl

lemma splitForm_apply (k j : BlockIndex₅) : Sfm F k j = if k = dualIndex j then 1 else 0 := by
  rcases k with k | k <;> rcases j with j | j <;> simp [Sfm, dualIndex, Matrix.one_apply]

lemma skew_of_uni (G : Matrix BlockIndex₅ BlockIndex₅ F) (hG : (G.map (cmConjugation F))ᵀ * Sfm F * G = Sfm F)
    (hE : (G - 1) * (G - 1) = 0) : ((G - 1).map (cmConjugation F))ᵀ * Sfm F = -(Sfm F * (G - 1)) := by
  set E := G - 1 with hEd
  have hGE : G = 1 + E := by rw [hEd]; abel
  have hc : (G.map (cmConjugation F))ᵀ = 1 + (E.map (cmConjugation F))ᵀ := by
    rw [hGE, Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _), transpose_add, transpose_one]
  rw [hc, hGE] at hG
  have h1 : (E.map (cmConjugation F))ᵀ * Sfm F * (1 + E) = -(Sfm F * E) := by
    have e : (1 + (E.map (cmConjugation F))ᵀ) * Sfm F * (1 + E) =
        (Sfm F + Sfm F * E) + (E.map (cmConjugation F))ᵀ * Sfm F * (1 + E) := by noncomm_ring
    rw [e] at hG
    calc _ = Sfm F - (Sfm F + Sfm F * E) := eq_sub_of_add_eq' hG
      _ = -(Sfm F * E) := by abel
  have h2 : (1 + E) * (1 - E) = 1 := by
    rw [show (1 + E) * (1 - E) = 1 - E * E by noncomm_ring, hE, sub_zero]
  calc (E.map (cmConjugation F))ᵀ * Sfm F = (E.map (cmConjugation F))ᵀ * Sfm F * ((1 + E) * (1 - E)) := by
        rw [h2, Matrix.mul_one]
    _ = ((E.map (cmConjugation F))ᵀ * Sfm F * (1 + E)) * (1 - E) := by simp only [Matrix.mul_assoc]
    _ = -(Sfm F * E) := by
        rw [h1, show -(Sfm F * E) * (1 - E) = -(Sfm F * E) + Sfm F * (E * E) by noncomm_ring, hE,
          Matrix.mul_zero, add_zero]

lemma skew_conj (g : GL BlockIndex₅ F) (hg : IsUni g) (E : Matrix BlockIndex₅ BlockIndex₅ F)
    (hsk : (E.map (cmConjugation F))ᵀ * Sfm F = -(Sfm F * E)) :
    ((g⁻¹.val * E * g.val).map (cmConjugation F))ᵀ * Sfm F = -(Sfm F * (g⁻¹.val * E * g.val)) := by
  have hg' : (g.val.map (cmConjugation F))ᵀ * Sfm F * g.val = Sfm F := hg
  have hinv : ((g⁻¹.val).map (cmConjugation F))ᵀ * (g.val.map (cmConjugation F))ᵀ = 1 := by
    rw [← transpose_mul, ← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.map_one _ (map_zero _) (map_one _), transpose_one]
  have hgi : ((g⁻¹.val).map (cmConjugation F))ᵀ * Sfm F = Sfm F * g.val := by
    calc ((g⁻¹.val).map (cmConjugation F))ᵀ * Sfm F
        = ((g⁻¹.val).map (cmConjugation F))ᵀ * ((g.val.map (cmConjugation F))ᵀ * Sfm F * g.val) := by rw [hg']
      _ = (((g⁻¹.val).map (cmConjugation F))ᵀ * (g.val.map (cmConjugation F))ᵀ) * Sfm F * g.val := by
          simp only [Matrix.mul_assoc]
      _ = Sfm F * g.val := by rw [hinv, Matrix.one_mul]
  have hgs : (g.val.map (cmConjugation F))ᵀ * Sfm F = Sfm F * g⁻¹.val := by
    calc (g.val.map (cmConjugation F))ᵀ * Sfm F = (g.val.map (cmConjugation F))ᵀ * Sfm F * (g.val * g⁻¹.val) := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
      _ = Sfm F * g⁻¹.val := by rw [← Matrix.mul_assoc, hg']
  rw [Matrix.map_mul, Matrix.map_mul, transpose_mul, transpose_mul]
  calc (g.val.map (cmConjugation F))ᵀ * ((E.map (cmConjugation F))ᵀ * ((g⁻¹.val).map (cmConjugation F))ᵀ) * Sfm F
      = (g.val.map (cmConjugation F))ᵀ * ((E.map (cmConjugation F))ᵀ * (((g⁻¹.val).map (cmConjugation F))ᵀ * Sfm F)) := by
        simp only [Matrix.mul_assoc]
    _ = (g.val.map (cmConjugation F))ᵀ * (((E.map (cmConjugation F))ᵀ * Sfm F) * g.val) := by
        rw [hgi, Matrix.mul_assoc]
    _ = -(((g.val.map (cmConjugation F))ᵀ * Sfm F) * E * g.val) := by
        rw [hsk]; simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    _ = _ := by rw [hgs]; simp only [Matrix.mul_assoc]


lemma splitForm_apply_right (i k : BlockIndex₅) : Sfm F i k = if k = dualIndex i then 1 else 0 := by
  rcases k with k | k <;> rcases i with i | i <;> simp [Sfm, dualIndex, Matrix.one_apply, eq_comm]

lemma eq_opp_iff (i k : BlockIndex₅) : i = dualIndex k ↔ k = dualIndex i := by
  constructor <;> rintro rfl <;> rw [dualIndex_dualIndex₂]

lemma wt_opp (one : Fin IwahoriModel.Rank.r) (j : BlockIndex₅) : wtW one (dualIndex j) = -wtW one j := by
  rcases j with j | j <;> by_cases h : j ≤ one <;> simp [wtW, dualIndex, h]

lemma apply_eq_zero_of_mem_standardIsotropicSubspace (one : Fin IwahoriModel.Rank.r) {v : BlockIndex₅ → F} (hv : v ∈ standardIsotropicSubspace F one) (i : BlockIndex₅) (hi : wtW one i ≠ 1) : v i = 0 := by
  unfold standardIsotropicSubspace at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    have hne : i ≠ Sum.inl a := by
      rintro rfl
      simp [wtW, ha] at hi
    simp [hne]
  | zero => rfl
  | add x y _ _ hx hy => simp [hx, hy]
  | smul a x _ hx => simp [hx]

lemma ent_wt (one : Fin IwahoriModel.Rank.r) (E' : Matrix BlockIndex₅ BlockIndex₅ F) (hsk : (E'.map (cmConjugation F))ᵀ * Sfm F = -(Sfm F * E'))
    (hW : ∀ v, E' *ᵥ v ∈ standardIsotropicSubspace F one) (i j : BlockIndex₅) (h : E' i j ≠ 0) : wtW one i = 1 ∧ wtW one j = -1 := by
  have hrow : ∀ i j, E' i j ≠ 0 → wtW one i = 1 := by
    intro i j h; by_contra hc
    have := apply_eq_zero_of_mem_standardIsotropicSubspace one (hW (Pi.single j 1)) i hc
    simp [Matrix.mulVec, dotProduct, Pi.single_apply] at this
    exact h this
  have hskE : ∀ i j, cmConjugation F (E' (dualIndex j) i) = -(E' (dualIndex i) j) := by
    intro i j
    have := congrFun (congrFun hsk i) j
    simpa [Matrix.mul_apply, splitForm_apply, eq_opp_iff, Finset.sum_ite_eq', Matrix.neg_apply] using this
  refine ⟨hrow i j h, ?_⟩
  have e := hskE (dualIndex i) j
  rw [dualIndex_dualIndex₂] at e
  have hne : E' (dualIndex j) (dualIndex i) ≠ 0 := by
    intro h0; rw [h0, map_zero] at e; exact h (neg_eq_zero.1 e.symm)
  have := hrow _ _ hne
  rw [wt_opp] at this; omega

lemma diag_E (one : Fin IwahoriModel.Rank.r) (T : ℕ) (hT : 1 ≤ T) (E' : Matrix BlockIndex₅ BlockIndex₅ F)
    (hsk : (E'.map (cmConjugation F))ᵀ * Sfm F = -(Sfm F * E')) (hW : ∀ v, E' *ᵥ v ∈ standardIsotropicSubspace F one) :
    diagonal (fun i => (T : F) ^ wtW one i) * E' = ((T : F) ^ 2) • (E' * diagonal (fun i => (T : F) ^ wtW one i)) := by
  have hT0 : (T : F) ≠ 0 := by exact_mod_cast (by omega : T ≠ 0)
  ext i j
  simp only [diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  by_cases h : E' i j = 0
  · simp [h]
  · obtain ⟨hi, hj⟩ := ent_wt one E' hsk hW i j h
    rw [hi, hj, zpow_one, _root_.zpow_neg, zpow_one]; field_simp

theorem lev_mul_E (g : GL BlockIndex₅ F) (hg : IsUni g) (one : Fin IwahoriModel.Rank.r) (T : ℕ) (hT : 1 ≤ T) (E : Matrix BlockIndex₅ BlockIndex₅ F)
    (hsk : (E.map (cmConjugation F))ᵀ * Sfm F = -(Sfm F * E)) (hW : ∀ v, E *ᵥ v ∈ cuspSubspace g one) :
    cuspLeviMatrix g one T * E = ((T : F) ^ 2) • (E * cuspLeviMatrix g one T) := by
  set E' := g⁻¹.val * E * g.val with hE'
  have hgg : g⁻¹.val * g.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hgg' : g.val * g⁻¹.val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hE : E = g.val * E' * g⁻¹.val := by
    rw [hE', show g.val * (g⁻¹.val * E * g.val) * g⁻¹.val = (g.val * g⁻¹.val) * E * (g.val * g⁻¹.val) by
      simp only [Matrix.mul_assoc], hgg', Matrix.one_mul, Matrix.mul_one]
  have hW' : ∀ v, E' *ᵥ v ∈ standardIsotropicSubspace F one := by
    intro v
    obtain ⟨x, hx, hxv⟩ := Submodule.mem_map.1 (hW (g.val *ᵥ v))
    simp only [Matrix.mulVecLin_apply] at hxv
    have : E' *ᵥ v = x := by
      rw [hE', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hxv, Matrix.mulVec_mulVec, hgg, Matrix.one_mulVec]
    rw [this]; exact hx
  have hD := diag_E one T hT E' (skew_conj g hg E hsk) hW'
  have key : ∀ X : Matrix BlockIndex₅ BlockIndex₅ F, g⁻¹.val * (g.val * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hgg, Matrix.one_mul]
  calc cuspLeviMatrix g one T * E = g.val * (diagonal (fun i => (T : F) ^ wtW one i) * E') * g⁻¹.val := by
        rw [cuspLeviMatrix, hE]; simp only [Matrix.mul_assoc, key]
    _ = ((T : F) ^ 2) • (g.val * (E' * diagonal (fun i => (T : F) ^ wtW one i)) * g⁻¹.val) := by
        rw [hD, Matrix.mul_smul, Matrix.smul_mul]
    _ = ((T : F) ^ 2) • (E * cuspLeviMatrix g one T) := by
        rw [cuspLeviMatrix, hE]; simp only [Matrix.mul_assoc, key]

end ArcDecayEstimates
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem decArc_of (hD : TDecay) (hMon : DiscMonodromyDichotomy F) (hP : ArcDiscEstimates F) : TDecArcU F := by
  obtain ⟨C₀, -, hMo⟩ := hMon
  obtain ⟨κ, hκ, hP'⟩ := hP
  refine ⟨4 * Real.pi * κ, by positivity, ?_⟩
  intro Γ Λ n hA k f hf hG hV Zf c γ harc hγ g one T hg hT hW
  obtain ⟨b, C, c', y₀, hu⟩ := hP' Γ Λ n hA k f hf hG hV Zf c γ harc hγ g one T hg hT hW
  have hE : (γ.1.val - 1) * (γ.1.val - 1) = 0 := ((hMo Γ Λ n hA Zf c γ harc).2 hγ).1.2.1
  refine ⟨max C 0 * Real.exp (4 * Real.pi * b), c', max y₀ (max (c + 1) 1), fun u hu1 hu2 => ?_⟩
  have hy₀ : y₀ ≤ u.im := le_trans (le_max_left _ _) hu1
  have hyc : c < u.im := by linarith [le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hu1)]
  have hy1 : 1 ≤ u.im := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hu1)
  obtain ⟨hY, hneg, hbd, hlim⟩ := hu u hy₀ hu2
  set Y := κ * (T : ℝ) ^ 2 * u.im - b with hYdef
  set Φ := ArcDecayEstimates.arcFr (γ.1.val - 1) (cuspLeviMatrix g one T) Zf u with hΦ
  have hp : 0 < petF (Zf u) ^ k := pow_pos (ArcDecayEstimates.peterssonFactor_pos (harc.neg u hyc)) k
  set M := Real.sqrt (max C 0 * u.im ^ c' / petF (Zf u) ^ k) with hM
  let ψ : ℂ → ℂ := fun w => if -Y ≤ w.im then f (Φ w) else 0
  have hψ : ∀ w, -Y ≤ w.im → ψ w = f (Φ w) := fun w h => if_pos h
  set P := actF (cuspLeviMatrix g one T) (Zf u) with hP
  set Q : InfiniteFrame F := fun pl => (γ.1.val - 1).map pl.embedding * actF (cuspLeviMatrix g one T) (Zf u) pl with hQ
  have hΦe : ∀ w, Φ w = P + w • Q := fun w => ArcDecayEstimates.arcFr_eq _ _ _ _ _
  have hcomp : ContinuousOn (fun w => f (Φ w)) {w : ℂ | -Y ≤ w.im} :=
    (ArcDecayEstimates.cont_aff f hf.hol P Q _ fun w hw => by rw [← hΦe]; exact hneg w hw).congr fun w _ => by rw [hΦe]
  have hdec := hD ψ Y M hY
    (fun w => by
      by_cases h : -Y ≤ w.im
      · have h' : -Y ≤ (w + 1).im := by simpa using h
        rw [hψ w h, hψ _ h', hΦ, ArcDecayEstimates.arcFr_succ _ _ hE]
        have e1 : (1 : Matrix BlockIndex₅ BlockIndex₅ F) + (γ.1.val - 1) = (γ : GL BlockIndex₅ F).val := by abel
        rw [e1]; exact hf.inv _ γ.2 _ (hneg w h)
      · have h' : ¬ -Y ≤ (w + 1).im := by simpa using h
        simp only [ψ, if_neg h, if_neg h'])
    (by
      refine DifferentiableOn.congr (f := fun w => f (Φ w)) ?_ fun w hw => hψ w (le_of_lt hw)
      exact (ArcDecayEstimates.comp_aff f hf.hol P Q _ fun w hw => by rw [← hΦe]; exact hneg w (le_of_lt hw)).congr
        fun w _ => by rw [hΦe])
    (hcomp.congr fun w hw => hψ w hw)
    (fun w hw => by
      rw [hψ w hw.ge, hM]
      apply Real.le_sqrt_of_sq_le
      rw [le_div_iff₀ hp]
      exact le_trans (hbd w hw) (by gcongr; exact le_max_left _ _))
    (by
      refine hlim.congr' ?_
      have : ∀ᶠ w in comap Complex.im atTop, -Y ≤ w.im := tendsto_comap.eventually (eventually_ge_atTop (-Y))
      exact this.mono fun w hw => (hψ w hw).symm)
    0 (by simp; linarith)
  rw [hψ 0 (by simp; linarith), hΦ, ArcDecayEstimates.arcFr_zero] at hdec
  simp only [Complex.zero_im, zero_add] at hdec
  have hM2 : M ^ 2 = max C 0 * u.im ^ c' / petF (Zf u) ^ k :=
    Real.sq_sqrt (div_nonneg (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (by linarith) _)) hp.le)
  have hsq : ‖f (actF (cuspLeviMatrix g one T) (Zf u))‖ ^ 2 ≤ (M * Real.exp (-2 * Real.pi * Y)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hdec 2
  have hexp : Real.exp (-2 * Real.pi * Y) ^ 2 =
      Real.exp (4 * Real.pi * b) * Real.exp (-(4 * Real.pi * κ) * (T : ℝ) ^ 2 * u.im) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, hYdef]; ring_nf
  calc ‖f (actF (cuspLeviMatrix g one T) (Zf u))‖ ^ 2 * petF (Zf u) ^ k
      ≤ (M * Real.exp (-2 * Real.pi * Y)) ^ 2 * petF (Zf u) ^ k := by gcongr
    _ = M ^ 2 * petF (Zf u) ^ k * Real.exp (-2 * Real.pi * Y) ^ 2 := by ring
    _ = _ := by rw [hM2, div_mul_cancel₀ _ hp.ne', hexp]; ring

theorem uniformArcDecay_of_arcEstimates (_hDisc : DiscMajorantPolynomialGrowth F) (hMon : DiscMonodromyDichotomy F) (_hWitt : WittIsotropicSubspaceIsCusp F) (_hHt : THtInf F) (_hSieg : TSiegA F)
    (hP : ArcDiscEstimates F) : TDecArcU F :=
  decArc_of decayA hMon hP

theorem decArcA (hDisc : DiscMajorantPolynomialGrowth F) (hMon : DiscMonodromyDichotomy F) (hWitt : WittIsotropicSubspaceIsCusp F) (hHt : THtInf F) (hSieg : TSiegA F)
    (hP : ArcDiscEstimates F) : TDecArc F := by
  obtain ⟨c₁, hc₁, h⟩ := uniformArcDecay_of_arcEstimates hDisc hMon hWitt hHt hSieg hP
  exact fun Γ Λ n hA => ⟨c₁, hc₁, h Γ Λ n hA⟩

end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open Complex Filter Topology Function Metric Set Asymptotics
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification.DiscMaximumDecay (CuspFunctionPeriodOne norm_q_lt periodic_one_of_add_one)
namespace ArcDecayEstimates

lemma growth_lim (C : ℝ) (N : ℕ) :
    Tendsto (fun y : ℝ => C * y ^ N * Real.exp (-2 * Real.pi * y)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => 2 * Real.pi * y) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).comp h1
  have h3 := h2.const_mul (C * ((2 * Real.pi) ^ N)⁻¹)
  rw [mul_zero] at h3
  refine Tendsto.congr (fun y => ?_) h3
  simp only [comp_apply]
  rw [mul_pow, show -(2 * Real.pi * y) = -2 * Real.pi * y by ring]
  field_simp
  ring

theorem ray_van (ψ : ℂ → ℂ) (hper : ∀ w, ψ (w + 1) = ψ w) (hd : DifferentiableOn ℂ ψ {w | 0 < w.im})
    (C : ℝ) (N : ℕ) (hg : ∀ w, 1 ≤ w.im → ‖ψ w‖ ≤ C * w.im ^ N)
    (hray : Tendsto (fun y : ℝ => ψ (y * I)) atTop (𝓝 0)) : Tendsto ψ (comap im atTop) (𝓝 0) := by
  have hopen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const continuous_im
  set G := CuspFunctionPeriodOne ψ with hG
  have hGd : DifferentiableOn ℂ G (ball 0 1 \ {0}) := by
    intro q hq
    have hq0 : q ≠ 0 := hq.2
    have hz : Periodic.qParam 1 (Periodic.invQParam 1 q) = q := Periodic.qParam_right_inv one_ne_zero hq0
    have him : 0 < (Periodic.invQParam 1 q).im := by
      have := (norm_q_lt 0 (Periodic.invQParam 1 q)).1
      simp only [mul_zero, Real.exp_zero, neg_zero] at this
      apply this; rw [hz]; simpa using hq.1
    have := Periodic.differentiableAt_cuspFunction one_ne_zero (periodic_one_of_add_one hper) (hd.differentiableAt (hopen.mem_nhds him))
    rw [hz] at this; exact this.differentiableWithinAt
  have hy : Tendsto (fun q => (Periodic.invQParam 1 q).im) (𝓝[≠] 0) atTop :=
    tendsto_comap_iff.1 (Periodic.invQParam_tendsto one_pos)
  have hbd : ∀ᶠ q in 𝓝[≠] (0 : ℂ), ‖G q * q‖ ≤ C * (Periodic.invQParam 1 q).im ^ N *
      Real.exp (-2 * Real.pi * (Periodic.invQParam 1 q).im) := by
    filter_upwards [self_mem_nhdsWithin, hy.eventually (eventually_ge_atTop 1)] with q hq0 hq1
    have hz : Periodic.qParam 1 (Periodic.invQParam 1 q) = q := Periodic.qParam_right_inv one_ne_zero hq0
    rw [norm_mul, show G q = ψ (Periodic.invQParam 1 q) from Periodic.cuspFunction_eq_of_nonzero _ _ hq0]
    have hqn : ‖q‖ = Real.exp (-2 * Real.pi * (Periodic.invQParam 1 q).im) := by
      conv_lhs => rw [← hz]
      rw [Periodic.norm_qParam, div_one]
    rw [hqn]
    exact mul_le_mul_of_nonneg_right (hg _ hq1) (Real.exp_pos _).le
  have hlim1 : Tendsto (fun q => G q * q) (𝓝[≠] 0) (𝓝 0) :=
    squeeze_zero_norm' hbd ((growth_lim C N).comp hy)
  have hlim2 : Tendsto (fun q : ℂ => G 0 * q) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun q : ℂ => G 0 * q) (𝓝 0) (𝓝 (G 0 * 0)) := (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this; exact tendsto_nhdsWithin_of_tendsto_nhds this
  have ho : (fun q => G q - G 0) =o[𝓝[≠] (0 : ℂ)] fun q => (q - 0)⁻¹ := by
    rw [isLittleO_iff_tendsto']
    · refine ((hlim1.sub hlim2).congr' ?_).trans (by rw [sub_zero])
      filter_upwards [self_mem_nhdsWithin] with q hq
      simp only [sub_zero, div_inv_eq_mul]; ring
    · filter_upwards [self_mem_nhdsWithin] with q hq h
      simp at h; exact absurd h hq
  have hGd' := differentiableOn_update_limUnder_of_isLittleO (ball_mem_nhds 0 one_pos) hGd ho
  rw [hG, ← Periodic.cuspFunction_zero_eq_limUnder_nhds_ne, update_eq_self] at hGd'
  have hcont : ContinuousAt G 0 := (hGd'.differentiableAt (ball_mem_nhds 0 one_pos)).continuousAt
  have hq : Tendsto (Periodic.qParam 1) (comap im atTop) (𝓝 0) :=
    (Periodic.qParam_tendsto one_pos).mono_right nhdsWithin_le_nhds
  have hψG : ∀ w, ψ w = G (Periodic.qParam 1 w) := fun w => (Periodic.eq_cuspFunction one_ne_zero (periodic_one_of_add_one hper) w).symm
  have hyI : Tendsto (fun y : ℝ => (y : ℂ) * I) atTop (comap im atTop) :=
    tendsto_comap_iff.2 (tendsto_id.congr fun y => by simp)
  have hG0 : G 0 = 0 := by
    have h1 : Tendsto (fun y : ℝ => ψ (y * I)) atTop (𝓝 (G 0)) := by
      simp only [hψG]; exact hcont.tendsto.comp (hq.comp hyI)
    exact tendsto_nhds_unique h1 hray
  have := hcont.tendsto.comp hq
  rw [hG0] at this
  exact this.congr fun w => (hψG w).symm

end ArcDecayEstimates
end UnitaryCusps
end
end
