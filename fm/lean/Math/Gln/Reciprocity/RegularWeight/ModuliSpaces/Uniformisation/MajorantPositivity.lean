import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCusps.StabiliserUnit
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.Defs
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.Rank
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.PELDatum
import Gln.Reciprocity.RegularWeight.Lattices.GeometryOfNumbers.ShortVectorsTheorem
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.MajorantNorms
import Gln.Reciprocity.RegularWeight.RealGroups.UnitaryDomain.BorelElements
import Gln.Functoriality.SmallRank.Lattices.Minkowski.CovolumeNoShortVectors
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace IwahoriModel.UnIff
open _root_.UnitaryCusps _root_.UnitaryCusps.FrameStability

def matrixRealQuadForm (M : Matrix BlockIndex₅ BlockIndex₅ ℂ) (x : BlockIndex₅ → ℂ) : ℝ := (star x ⬝ᵥ (M *ᵥ x)).re

theorem majorant_eq_matrixRealQuadForm (z : Matrix BlockIndex₅ (Fin Rank.r) ℂ) (x : BlockIndex₅ → ℂ) : majorantNormSq z x = matrixRealQuadForm (majorantMatrix z) x := rfl

theorem majorantMatrix_mul_right (z : Matrix BlockIndex₅ (Fin Rank.r) ℂ) (h : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) (hd : h.det ≠ 0) :
    majorantMatrix (z * h) = majorantMatrix z := by
  have hu : IsUnit h.det := isUnit_iff_ne_zero.mpr hd
  have hu' : IsUnit hᴴ.det := by
    rw [det_conjTranspose]; exact isUnit_iff_ne_zero.mpr (by simpa using hd)
  have e : (z * h)ᴴ * Sfm ℂ * (z * h) = hᴴ * (zᴴ * Sfm ℂ * z) * h := by
    rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
  unfold majorantMatrix
  rw [e, Matrix.mul_inv_rev, Matrix.mul_inv_rev, conjTranspose_mul]
  congr 2
  simp only [Matrix.mul_assoc]
  rw [Matrix.mul_nonsing_inv_cancel_left _ _ hu, Matrix.nonsing_inv_mul_cancel_left _ _ hu']

theorem majorantMatrix_isometry_congr (g : Matrix BlockIndex₅ BlockIndex₅ ℂ) (z : Matrix BlockIndex₅ (Fin Rank.r) ℂ) (hg : gᴴ * Sfm ℂ * g = Sfm ℂ) :
    gᴴ * majorantMatrix (g * z) * g = majorantMatrix z := by
  have e : (g * z)ᴴ * Sfm ℂ * (g * z) = zᴴ * Sfm ℂ * z := by
    rw [conjTranspose_mul]
    calc zᴴ * gᴴ * Sfm ℂ * (g * z) = zᴴ * (gᴴ * Sfm ℂ * g) * z := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hg]
  unfold majorantMatrix
  rw [e, Matrix.mul_sub, Matrix.sub_mul, hg, Matrix.mul_smul, Matrix.smul_mul]
  congr 2
  rw [conjTranspose_mul]
  calc gᴴ * (Sfm ℂ * (g * z) * (zᴴ * Sfm ℂ * z)⁻¹ * (zᴴ * gᴴ) * Sfm ℂ) * g
      = (gᴴ * Sfm ℂ * g) * z * (zᴴ * Sfm ℂ * z)⁻¹ * zᴴ * (gᴴ * Sfm ℂ * g) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hg]

theorem matrixRealQuadForm_mulVec (M : Matrix BlockIndex₅ BlockIndex₅ ℂ) (g : Matrix BlockIndex₅ BlockIndex₅ ℂ) (x : BlockIndex₅ → ℂ) :
    matrixRealQuadForm M (g *ᵥ x) = matrixRealQuadForm (gᴴ * M * g) x := by
  unfold matrixRealQuadForm
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (star x) gᴴ, star_mulVec]

theorem matrixRealQuadForm_parallelogram (M : Matrix BlockIndex₅ BlockIndex₅ ℂ) (a b : BlockIndex₅ → ℂ) :
    matrixRealQuadForm M (a + b) + matrixRealQuadForm M (a - b) = 2 * matrixRealQuadForm M a + 2 * matrixRealQuadForm M b := by
  unfold matrixRealQuadForm
  simp only [star_add, star_sub, mulVec_add, mulVec_sub, dotProduct_add, dotProduct_sub,
    add_dotProduct, sub_dotProduct, Complex.add_re, Complex.sub_re]
  ring

theorem matrixRealQuadForm_smul (M : Matrix BlockIndex₅ BlockIndex₅ ℂ) (t : ℝ) (x : BlockIndex₅ → ℂ) :
    matrixRealQuadForm M ((t : ℂ) • x) = t ^ 2 * matrixRealQuadForm M x := by
  unfold matrixRealQuadForm
  simp only [star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, Complex.star_def,
    Complex.conj_ofReal, Complex.re_ofReal_mul]
  ring

theorem majorant_standardFrame_eq_add (ζ : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) (hQ : (-(ζ + ζᴴ)).PosDef) (b u : Fin Rank.r → ℂ) :
    majorantNormSq (fromRows ζ (1 : Matrix (Fin Rank.r) (Fin Rank.r) ℂ)) (Sum.elim ((-(ζ + ζᴴ)) *ᵥ u - ζᴴ *ᵥ b) b) =
      matrixQuadForm (-(ζ + ζᴴ)) (b + u) + matrixQuadForm (-(ζ + ζᴴ)) u := by
  rw [majorantNormSq_fromRows_expand ζ hQ]
  set Y := -(ζ + ζᴴ) with hY
  have hh : Yᴴ = Y := hQ.isHermitian
  have hu : IsUnit Y.det := (Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit
  have e1 : Y *ᵥ u - ζᴴ *ᵥ b + ζᴴ *ᵥ b = Y *ᵥ u := by abel
  have e2 : matrixQuadForm Y⁻¹ (Y *ᵥ u) = matrixQuadForm Y u := by
    unfold matrixQuadForm
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, one_mulVec, star_mulVec, hh, ← dotProduct_mulVec]
  have e3 : star b ⬝ᵥ (ζᴴ *ᵥ b) + star (ζᴴ *ᵥ b) ⬝ᵥ b = -(star b ⬝ᵥ (Y *ᵥ b)) := by
    rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, hY, neg_mulVec, dotProduct_neg,
      neg_neg, add_mulVec, dotProduct_add, add_comm]
  have e4 : star (Y *ᵥ u) ⬝ᵥ b = star u ⬝ᵥ (Y *ᵥ b) := by
    rw [star_mulVec, hh, ← dotProduct_mulVec]
  rw [e1, e2]
  unfold matrixQuadForm
  simp only [star_sub, sub_dotProduct, dotProduct_sub, star_add, add_dotProduct, dotProduct_add,
    mulVec_add, e4, Complex.add_re, Complex.sub_re]
  have e5 := congrArg Complex.re e3
  simp only [Complex.add_re, Complex.neg_re] at e5
  linarith

theorem hermitianQuadForm_nonneg {Y : Matrix (Fin Rank.r) (Fin Rank.r) ℂ} (hY : Y.PosDef) (x : Fin Rank.r → ℂ) : 0 ≤ matrixQuadForm Y x := by
  by_cases hx : x = 0
  · simp [hx, matrixQuadForm]
  · exact (Complex.pos_iff.mp (hY.dotProduct_mulVec_pos hx)).1.le

theorem hermitianQuadForm_pos {Y : Matrix (Fin Rank.r) (Fin Rank.r) ℂ} (hY : Y.PosDef) {x : Fin Rank.r → ℂ} (hx : x ≠ 0) :
    0 < matrixQuadForm Y x := (Complex.pos_iff.mp (hY.dotProduct_mulVec_pos hx)).1

theorem majorant_pos₂ (z : Matrix BlockIndex₅ (Fin Rank.r) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) {x : BlockIndex₅ → ℂ} (hx : x ≠ 0) :
    0 < majorantNormSq z x := by
  obtain ⟨e1, hY⟩ := frame_split z hz
  have hd := neg_low_det z hz
  set ζ := z.toRows₁ * z.toRows₂⁻¹ with hζ
  have hm : majorantNormSq z x = majorantNormSq (fromRows ζ (1 : Matrix (Fin Rank.r) (Fin Rank.r) ℂ)) x := by
    unfold majorantNormSq
    rw [show majorantMatrix z = majorantMatrix (fromRows ζ (1 : Matrix (Fin Rank.r) (Fin Rank.r) ℂ)) by
      conv_lhs => rw [e1]
      exact majorantMatrix_mul_right _ _ hd]
  set Y := -(ζ + ζᴴ) with hYd
  have hu : IsUnit Y.det := (Matrix.isUnit_iff_isUnit_det _).mp hY.isUnit
  set a : Fin Rank.r → ℂ := fun i => x (Sum.inl i) with ha
  set b : Fin Rank.r → ℂ := fun i => x (Sum.inr i) with hb
  have hxe : x = Sum.elim a b := by
    funext i; cases i <;> rfl
  set u := Y⁻¹ *ᵥ (a + ζᴴ *ᵥ b) with hu'
  have hau : a = Y *ᵥ u - ζᴴ *ᵥ b := by
    rw [hu', mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, one_mulVec]; abel
  rw [hm, hxe, hau, hYd, majorant_standardFrame_eq_add ζ hY b u, ← hYd]
  by_cases h0 : u = 0
  · have hb0 : b ≠ 0 := by
      intro hb0
      apply hx
      have : a = 0 := by rw [hau, h0, hb0]; simp
      rw [hxe, this, hb0]
      funext i; cases i <;> rfl
    have := hermitianQuadForm_pos hY (x := b + u) (by simpa [h0] using hb0)
    have := hermitianQuadForm_nonneg hY u
    linarith
  · have := hermitianQuadForm_pos hY h0
    have := hermitianQuadForm_nonneg hY (b + u)
    linarith

theorem majorant_nonneg₃ (z : Matrix BlockIndex₅ (Fin Rank.r) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) (x : BlockIndex₅ → ℂ) :
    0 ≤ majorantNormSq z x := by
  by_cases hx : x = 0
  · simp [hx, majorantNormSq]
  · exact (majorant_pos₂ z hz hx).le


end IwahoriModel.UnIff
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Complex
open scoped ComplexOrder
noncomputable section
namespace IwahoriModel.UnIff
open _root_.UnitaryCusps
variable (z : Matrix BlockIndex₅ (Fin Rank.r) ℂ)
def frameOrthogonalProjection : Matrix BlockIndex₅ BlockIndex₅ ℂ := z * (zᴴ * Sfm ℂ * z)⁻¹ * zᴴ * Sfm ℂ
def planeComplexStructure : Matrix BlockIndex₅ BlockIndex₅ ℂ := I • ((2 : ℂ) • frameOrthogonalProjection z - 1)
theorem frameComplexStructure_eq_plane {F : Type} [Field F] [NumberField F] [IsCMField F] (Z : InfiniteFrame F) (w : InfinitePlace F) :
    FrameComplexStructure₂ Z w = planeComplexStructure (Z w) := rfl
theorem Sfm_herm : (Sfm ℂ)ᴴ = Sfm ℂ := by
  rw [Sfm, fromBlocks_conjTranspose]; simp
variable {z}
theorem frameOrthogonalProjection_mul_self (hN : IsUnit (zᴴ * Sfm ℂ * z).det) : frameOrthogonalProjection z * frameOrthogonalProjection z = frameOrthogonalProjection z := by
  unfold frameOrthogonalProjection
  calc z * (zᴴ * Sfm ℂ * z)⁻¹ * zᴴ * Sfm ℂ * (z * (zᴴ * Sfm ℂ * z)⁻¹ * zᴴ * Sfm ℂ)
      = z * ((zᴴ * Sfm ℂ * z)⁻¹ * (zᴴ * Sfm ℂ * z)) * (zᴴ * Sfm ℂ * z)⁻¹ * zᴴ * Sfm ℂ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.nonsing_inv_mul _ hN, Matrix.mul_one]
theorem frameOrthogonalProjection_selfAdjoint : (frameOrthogonalProjection z)ᴴ * Sfm ℂ = Sfm ℂ * frameOrthogonalProjection z := by
  have hN : (zᴴ * Sfm ℂ * z)ᴴ = zᴴ * Sfm ℂ * z := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Sfm_herm, Matrix.mul_assoc]
  have hinv : ((zᴴ * Sfm ℂ * z)⁻¹)ᴴ = (zᴴ * Sfm ℂ * z)⁻¹ := by rw [conjTranspose_nonsing_inv, hN]
  unfold frameOrthogonalProjection
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Sfm_herm]
  rw [hinv]
  simp only [Matrix.mul_assoc]
theorem two_sub_sq (hN : IsUnit (zᴴ * Sfm ℂ * z).det) :
    ((2 : ℂ) • frameOrthogonalProjection z - 1) * ((2 : ℂ) • frameOrthogonalProjection z - 1) = 1 := by
  have h := frameOrthogonalProjection_mul_self hN
  rw [sub_mul, mul_sub, mul_sub, smul_mul_smul_comm, h, Matrix.mul_one, Matrix.one_mul, mul_one]
  module
theorem planeComplexStructure_sq (hN : IsUnit (zᴴ * Sfm ℂ * z).det) : planeComplexStructure z * planeComplexStructure z = -1 := by
  unfold planeComplexStructure
  rw [smul_mul_smul_comm, two_sub_sq hN, I_mul_I, neg_one_smul]
theorem planeComplexStructure_adj : (planeComplexStructure z)ᴴ * Sfm ℂ = I • majorantMatrix z := by
  unfold planeComplexStructure majorantMatrix
  have e : Sfm ℂ * frameOrthogonalProjection z = Sfm ℂ * z * (zᴴ * Sfm ℂ * z)⁻¹ * zᴴ * Sfm ℂ := by
    unfold frameOrthogonalProjection; simp only [Matrix.mul_assoc]
  have s1 : star I = -I := by simp
  have s2 : star (2 : ℂ) = 2 := by simp
  rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.sub_mul,
    Matrix.smul_mul, frameOrthogonalProjection_selfAdjoint, Matrix.one_mul, e, s1, s2]
  module
theorem planeComplexStructure_isom (hN : IsUnit (zᴴ * Sfm ℂ * z).det) : (planeComplexStructure z)ᴴ * Sfm ℂ * planeComplexStructure z = Sfm ℂ := by
  rw [planeComplexStructure_adj]
  unfold planeComplexStructure majorantMatrix
  have e : Sfm ℂ * z * (zᴴ * Sfm ℂ * z)⁻¹ * zᴴ * Sfm ℂ = Sfm ℂ * frameOrthogonalProjection z := by
    unfold frameOrthogonalProjection; simp only [Matrix.mul_assoc]
  have hP := frameOrthogonalProjection_mul_self hN
  rw [e, smul_mul_smul_comm, I_mul_I, neg_one_smul]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc, hP]
  module
theorem det_unit (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) : IsUnit (zᴴ * Sfm ℂ * z).det := by
  have := (Matrix.isUnit_iff_isUnit_det _).mp hz.isUnit
  rwa [det_neg, IsUnit.mul_iff, and_iff_right (by simp [isUnit_iff_ne_zero])] at this
theorem form_J (y y' : BlockIndex₅ → ℂ) : star (planeComplexStructure z *ᵥ y) ⬝ᵥ (Sfm ℂ *ᵥ y') = I * (star y ⬝ᵥ (majorantMatrix z *ᵥ y')) := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, planeComplexStructure_adj, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
theorem splitForm_planeComplexStructure (hN : IsUnit (zᴴ * Sfm ℂ * z).det) (y y' : BlockIndex₅ → ℂ) :
    star (planeComplexStructure z *ᵥ y) ⬝ᵥ (Sfm ℂ *ᵥ (planeComplexStructure z *ᵥ y')) = star y ⬝ᵥ (Sfm ℂ *ᵥ y') := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, planeComplexStructure_isom hN]
end IwahoriModel.UnIff
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Complex Module
open scoped ComplexConjugate
noncomputable section
namespace IwahoriModel.UnIff
open _root_.UnitaryCusps
variable {z : Matrix BlockIndex₅ (Fin Rank.r) ℂ}
theorem trace_frameOrthogonalProjection (hN : IsUnit (zᴴ * Sfm ℂ * z).det) : (frameOrthogonalProjection z).trace = (Rank.r : ℂ) := by
  unfold frameOrthogonalProjection
  rw [show z * (zᴴ * Sfm ℂ * z)⁻¹ * zᴴ * Sfm ℂ = z * ((zᴴ * Sfm ℂ * z)⁻¹ * zᴴ * Sfm ℂ) by
    simp only [Matrix.mul_assoc], Matrix.trace_mul_comm, show (zᴴ * Sfm ℂ * z)⁻¹ * zᴴ * Sfm ℂ * z =
    (zᴴ * Sfm ℂ * z)⁻¹ * (zᴴ * Sfm ℂ * z) by simp only [Matrix.mul_assoc], Matrix.nonsing_inv_mul _ hN,
    Matrix.trace_one]
  simp
theorem finrank_range_idem (f : Matrix BlockIndex₅ BlockIndex₅ ℂ) (hf : f * f = f) (ht : f.trace = (Rank.r : ℂ)) :
    finrank ℂ (LinearMap.range f.toLin') = Rank.r := by
  have hi : IsIdempotentElem f.toLin' := by
    change f.toLin' * f.toLin' = f.toLin'
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hf]
  have h := ((LinearMap.isProj_range_iff_isIdempotentElem _).2 hi).trace
  rw [Matrix.trace_toLin'_eq, ht] at h
  exact_mod_cast h.symm
theorem J_mulVec (y : BlockIndex₅ → ℂ) : planeComplexStructure z *ᵥ y = I • ((2 : ℂ) • (frameOrthogonalProjection z *ᵥ y) - y) := by
  rw [planeComplexStructure, smul_mulVec, sub_mulVec, smul_mulVec, one_mulVec]
theorem char_iff (hN : IsUnit (zᴴ * Sfm ℂ * z).det) (e l : ℂ) (y : BlockIndex₅ → ℂ) :
    e • y = l.re • y - l.im • (planeComplexStructure z *ᵥ y) ↔
      (e - conj l) • (frameOrthogonalProjection z *ᵥ y) = 0 ∧ (e - l) • (y - frameOrthogonalProjection z *ᵥ y) = 0 := by
  set p := frameOrthogonalProjection z *ᵥ y with hp
  have hpp : frameOrthogonalProjection z *ᵥ p = p := by rw [hp, mulVec_mulVec, frameOrthogonalProjection_mul_self hN]
  have hR : l.re • y - l.im • (planeComplexStructure z *ᵥ y) = l • y + (conj l - l) • p := by
    rw [J_mulVec]
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
    apply Complex.ext <;> simp <;> ring
  rw [hR]
  constructor
  · intro h
    have h2 := congrArg (frameOrthogonalProjection z *ᵥ ·) h
    simp only [mulVec_add, mulVec_smul, hpp] at h2
    rw [← hp] at h2
    constructor
    · linear_combination (norm := module) h2
    · linear_combination (norm := module) h - h2
  · rintro ⟨h1, h2⟩
    rw [sub_smul, sub_eq_zero] at h1
    rw [smul_sub, sub_smul, sub_smul, h1] at h2
    linear_combination (norm := module) h2
end IwahoriModel.UnIff
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Complex
open scoped Classical ComplexOrder
noncomputable section
namespace IwahoriModel
namespace «un-hol»
section
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {g : ℕ}
def ComplexificationAtPlace (jR : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) →ₗ[ℝ] (Fin g → ℂ)) (w : InfinitePlace F) (u : UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) :
    Fin g → ℂ :=
  jR (Pi.single w u) - I • jR (Pi.single w (I • u))
variable (jR : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) →ₗ[ℝ] (Fin g → ℂ)) (w : InfinitePlace F)
theorem placeProjection_add (u v : UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) : ComplexificationAtPlace jR w (u + v) = ComplexificationAtPlace jR w u + ComplexificationAtPlace jR w v := by
  simp only [ComplexificationAtPlace, smul_add, Pi.single_add, map_add]; abel
theorem singleSmul (a : ℂ) (v : UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) :
    jR (Pi.single w (a • v)) = (a.re : ℂ) • jR (Pi.single w v) + (a.im : ℂ) • jR (Pi.single w (I • v)) := by
  have e : a • v = a.re • v + a.im • (I • v) := by
    ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    conv_lhs => rw [← Complex.re_add_im a]
    ring
  rw [e, Pi.single_add, Pi.single_smul, Pi.single_smul, map_add, map_smul, map_smul, Complex.coe_smul,
    Complex.coe_smul]
theorem placeProjection_smul (a : ℂ) (u : UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) : ComplexificationAtPlace jR w (a • u) = a • ComplexificationAtPlace jR w u := by
  simp only [ComplexificationAtPlace]
  rw [smul_comm I a u, singleSmul jR w a u, singleSmul jR w a (I • u), smul_smul I I, I_mul_I, neg_one_smul,
    Pi.single_neg, map_neg]
  ext r
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  linear_combination (jR (Pi.single w u) r - I * jR (Pi.single w (I • u)) r) * Complex.re_add_im a +
    (↑a.im * jR (Pi.single w (I • u)) r) * I_sq
theorem singleJ (Z : UnitaryCusps.InfiniteFrame F) (u : UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) :
    (fun w' => FrameComplexStructure₂ Z w' *ᵥ (Pi.single w u : InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) w') = Pi.single w (FrameComplexStructure₂ Z w *ᵥ u) := by
  ext w' k
  by_cases h : w' = w
  · subst h; simp
  · simp [h]
theorem complexStructure_mul_frame (Z : UnitaryCusps.InfiniteFrame F) (hM : IsUnit ((Z w)ᴴ * UnitaryCusps.Sfm ℂ * Z w).det) : FrameComplexStructure₂ Z w * Z w = I • Z w := by
  simp only [FrameComplexStructure₂]
  rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    show Z w * ((Z w)ᴴ * UnitaryCusps.Sfm ℂ * Z w)⁻¹ * (Z w)ᴴ * UnitaryCusps.Sfm ℂ * Z w =
      Z w * (((Z w)ᴴ * UnitaryCusps.Sfm ℂ * Z w)⁻¹ * ((Z w)ᴴ * UnitaryCusps.Sfm ℂ * Z w)) by simp only [Matrix.mul_assoc],
    Matrix.nonsing_inv_mul _ hM, Matrix.mul_one, two_smul, add_sub_cancel_right]
theorem complexStructure_mul_self₄ (Z : UnitaryCusps.InfiniteFrame F) (hM : IsUnit ((Z w)ᴴ * UnitaryCusps.Sfm ℂ * Z w).det) : FrameComplexStructure₂ Z w * FrameComplexStructure₂ Z w = -1 := by
  set Pj := Z w * ((Z w)ᴴ * UnitaryCusps.Sfm ℂ * Z w)⁻¹ * (Z w)ᴴ * UnitaryCusps.Sfm ℂ
  have hP : Pj * Pj = Pj := by
    rw [show Pj * Pj = Z w * (((Z w)ᴴ * UnitaryCusps.Sfm ℂ * Z w)⁻¹ * ((Z w)ᴴ * UnitaryCusps.Sfm ℂ * Z w)) *
      ((Z w)ᴴ * UnitaryCusps.Sfm ℂ * Z w)⁻¹ * (Z w)ᴴ * UnitaryCusps.Sfm ℂ by simp only [Pj, Matrix.mul_assoc],
      Matrix.nonsing_inv_mul _ hM, Matrix.mul_one]
  show I • ((2 : ℂ) • Pj - 1) * (I • ((2 : ℂ) • Pj - 1)) = -1
  rw [smul_mul_smul_comm, I_mul_I]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hP, Matrix.one_mul,
    Matrix.mul_one]
  module
variable {jR w}
theorem kerFwd {Z : UnitaryCusps.InfiniteFrame F} (cx : ∀ u, jR (fun w => FrameComplexStructure₂ Z w *ᵥ u w) = -(I • jR u)) {u : UnitaryLift.EvenUnitaryIndex Rank.r → ℂ}
    (h : FrameComplexStructure₂ Z w *ᵥ u = I • u) : ComplexificationAtPlace jR w u = 0 := by
  have e := cx (Pi.single w u)
  rw [singleJ, h] at e
  simp only [ComplexificationAtPlace]
  rw [e, smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_neg, sub_self]
theorem complexStructure_mulVec_of_placeProjection_eq_zero {Z : UnitaryCusps.InfiniteFrame F} (cx : ∀ u, jR (fun w => FrameComplexStructure₂ Z w *ᵥ u w) = -(I • jR u)) (inj : Function.Injective jR)
    (hM : IsUnit ((Z w)ᴴ * UnitaryCusps.Sfm ℂ * Z w).det) {u : UnitaryLift.EvenUnitaryIndex Rank.r → ℂ} (h : ComplexificationAtPlace jR w u = 0) : FrameComplexStructure₂ Z w *ᵥ u = I • u := by
  set J := FrameComplexStructure₂ Z w
  have hJ2 : ∀ v, J *ᵥ (J *ᵥ v) = -v := fun v => by rw [mulVec_mulVec, complexStructure_mul_self₄ w Z hM, neg_mulVec, one_mulVec]
  have cxs : ∀ v, jR (Pi.single w (J *ᵥ v)) = -(I • jR (Pi.single w v)) := fun v => by rw [← singleJ]; exact cx _
  have hPJ : ComplexificationAtPlace jR w (J *ᵥ u) = -(I • ComplexificationAtPlace jR w u) := by
    simp only [ComplexificationAtPlace]
    rw [cxs, ← Matrix.mulVec_smul, cxs]
    simp only [smul_sub, smul_neg, smul_smul, I_mul_I, neg_one_smul]; abel
  set um := u + I • (J *ᵥ u)
  have hPm : ComplexificationAtPlace jR w um = 0 := by rw [placeProjection_add, placeProjection_smul, hPJ, h]; simp
  have hJm : J *ᵥ um = -(I • um) := by
    rw [mulVec_add, mulVec_smul, hJ2]
    simp only [um, smul_add, smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_add, neg_neg]; abel
  have e : I • um = -(J *ᵥ um) := by rw [hJm, neg_neg]
  simp only [ComplexificationAtPlace] at hPm
  rw [e, Pi.single_neg, map_neg, cxs, neg_neg, smul_smul, I_mul_I, neg_one_smul, sub_neg_eq_add,
    ← two_smul ℂ, smul_eq_zero] at hPm
  have h1 := hPm.resolve_left two_ne_zero
  rw [← map_zero jR] at h1
  have h0 : um = 0 := by simpa using congrFun (inj h1) w
  have hu : u = -(I • (J *ᵥ u)) := by rw [← add_eq_zero_iff_eq_neg]; exact h0
  conv_lhs => rw [hu]
  rw [mulVec_neg, mulVec_smul, hJ2, smul_neg, neg_neg]
theorem mem_range_frame_of_complexStructure_eigen {Z : UnitaryCusps.InfiniteFrame F} {u : UnitaryLift.EvenUnitaryIndex Rank.r → ℂ}
    (h : FrameComplexStructure₂ Z w *ᵥ u = I • u) : ∃ a, u = Z w *ᵥ a := by
  refine ⟨(((Z w)ᴴ * UnitaryCusps.Sfm ℂ * Z w)⁻¹ * (Z w)ᴴ * UnitaryCusps.Sfm ℂ) *ᵥ u, ?_⟩
  simp only [FrameComplexStructure₂, smul_mulVec, sub_mulVec, one_mulVec] at h
  have h2 := smul_right_injective _ I_ne_zero h
  have h3 : (2 : ℂ) • ((Z w * ((Z w)ᴴ * UnitaryCusps.Sfm ℂ * Z w)⁻¹ * (Z w)ᴴ * UnitaryCusps.Sfm ℂ) *ᵥ u) = (2 : ℂ) • u := by
    rw [two_smul (R := ℂ) u]; exact sub_eq_iff_eq_add.1 h2
  refine (smul_right_injective _ two_ne_zero h3).symm.trans ?_
  rw [mulVec_mulVec]; simp only [Matrix.mul_assoc]
end
section
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {g : ℕ}
def frameTopBlock (Z : UnitaryCusps.InfiniteFrame F) (w : InfinitePlace F) : Matrix (Fin Rank.r) (Fin Rank.r) ℂ := Matrix.of fun a b => Z w (Sum.inl a) b
def frameBottomBlock (Z : UnitaryCusps.InfiniteFrame F) (w : InfinitePlace F) : Matrix (Fin Rank.r) (Fin Rank.r) ℂ := Matrix.of fun a b => Z w (Sum.inr a) b
theorem formZero (v : UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) (hv : ∀ a, v (Sum.inr a) = 0) : star v ⬝ᵥ (UnitaryCusps.Sfm ℂ *ᵥ v) = 0 := by
  simp [dotProduct, mulVec, UnitaryCusps.Sfm, Fintype.sum_sum_type, hv]
theorem isoZero {Z : UnitaryCusps.InfiniteFrame F} (hZ : UnitaryCusps.IsNeg Z) (w : InfinitePlace F) {b : Fin Rank.r → ℂ}
    (hb : ∀ a, (Z w *ᵥ b) (Sum.inr a) = 0) : b = 0 := by
  by_contra hb0
  have h1 := (hZ w).dotProduct_mulVec_pos hb0
  rw [neg_mulVec, dotProduct_neg, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec,
    formZero _ hb, neg_zero] at h1
  exact lt_irrefl _ h1
theorem botUnit {Z : UnitaryCusps.InfiniteFrame F} (hZ : UnitaryCusps.IsNeg Z) (w : InfinitePlace F) : IsUnit (frameBottomBlock Z w).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  change Function.Injective (frameBottomBlock Z w).mulVecLin
  refine (injective_iff_map_eq_zero _).2 fun b hb => isoZero hZ w fun a => ?_
  have := congrFun hb a
  simpa [frameBottomBlock, mulVec, dotProduct] using this
theorem chgBot {Z : UnitaryCusps.InfiniteFrame F} (hZ : UnitaryCusps.IsNeg Z) (w : InfinitePlace F) :
    UnitaryCusps.changeFrame₂ Z (fun w => (frameBottomBlock Z w)⁻¹) w = fromRows (frameTopBlock Z w * (frameBottomBlock Z w)⁻¹) 1 := by
  have e : Z w = fromRows (frameTopBlock Z w) (frameBottomBlock Z w) := by ext (a | a) b <;> rfl
  simp only [UnitaryCusps.changeFrame₂]
  rw [e, fromRows_mul, Matrix.mul_nonsing_inv _ (botUnit hZ w)]
def PwM (jR : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) →ₗ[ℝ] (Fin g → ℂ)) (w : InfinitePlace F) : Matrix (Fin g) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ :=
  Matrix.of fun r k => ComplexificationAtPlace jR w (Pi.single k 1) r
variable (jR : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) →ₗ[ℝ] (Fin g → ℂ)) (w : InfinitePlace F)
theorem pwM (v : UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) : ComplexificationAtPlace jR w v = PwM jR w *ᵥ v := by
  let L : (UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) →ₗ[ℂ] (Fin g → ℂ) := ⟨⟨ComplexificationAtPlace jR w, placeProjection_add jR w⟩, placeProjection_smul jR w⟩
  have hs : ∀ k, L (Pi.single k (v k)) = v k • ComplexificationAtPlace jR w (Pi.single k 1) := fun k => by
    show ComplexificationAtPlace jR w _ = _
    rw [← placeProjection_smul]; congr 1; ext j; by_cases hj : j = k <;> simp [hj]
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [show ComplexificationAtPlace jR w (∑ k, Pi.single k (v k)) = L (∑ k, Pi.single k (v k)) from rfl, map_sum]
  ext r
  simp only [Finset.sum_apply, hs, mulVec, dotProduct, PwM, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
def LeftColumnBlock : Matrix (Fin g) (Fin Rank.r) ℂ := Matrix.of fun r j => PwM jR w r (Sum.inl j)
def RightColumnBlock : Matrix (Fin g) (Fin Rank.r) ℂ := Matrix.of fun r j => PwM jR w r (Sum.inr j)
variable {jR w}
theorem graphEq {Z : UnitaryCusps.InfiniteFrame F} (hZ : UnitaryCusps.IsNeg Z) (cx : ∀ u, jR (fun w => FrameComplexStructure₂ Z w *ᵥ u w) = -(I • jR u)) :
    LeftColumnBlock jR w * (frameTopBlock Z w * (frameBottomBlock Z w)⁻¹) + RightColumnBlock jR w = 0 := by
  have key : ∀ k, PwM jR w *ᵥ (fromRows (frameTopBlock Z w * (frameBottomBlock Z w)⁻¹) 1 *ᵥ Pi.single k 1) = 0 := fun k => by
    rw [← chgBot hZ w, ← pwM]
    apply kerFwd cx
    simp only [UnitaryCusps.changeFrame₂]
    rw [← mulVec_mulVec, mulVec_mulVec _ (FrameComplexStructure₂ Z w), complexStructure_mul_frame w Z (isUnitForm hZ w), smul_mulVec]
  have hM0 : PwM jR w * fromRows (frameTopBlock Z w * (frameBottomBlock Z w)⁻¹) (1 : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) = 0 := by
    ext r k
    have := congrFun (key k) r
    rw [mulVec_mulVec, mulVec_single_one] at this
    exact this
  rwa [show PwM jR w = fromCols (LeftColumnBlock jR w) (RightColumnBlock jR w) by ext r (j | j) <;> rfl, fromCols_mul_fromRows,
    Matrix.mul_one] at hM0
theorem mulVec_injective_of_negative_frame {Z : UnitaryCusps.InfiniteFrame F} (hZ : UnitaryCusps.IsNeg Z) (cx : ∀ u, jR (fun w => FrameComplexStructure₂ Z w *ᵥ u w) = -(I • jR u))
    (inj : Function.Injective jR) : Function.Injective (LeftColumnBlock jR w).mulVec := by
  change Function.Injective (LeftColumnBlock jR w).mulVecLin
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  let v : UnitaryLift.EvenUnitaryIndex Rank.r → ℂ := Sum.elim a 0
  have e : PwM jR w *ᵥ v = LeftColumnBlock jR w *ᵥ a := by
    ext r; simp [v, mulVec, dotProduct, Fintype.sum_sum_type, LeftColumnBlock]
  have h1 : ComplexificationAtPlace jR w v = 0 := by rw [pwM, e]; exact ha
  obtain ⟨b, hb⟩ := mem_range_frame_of_complexStructure_eigen (complexStructure_mulVec_of_placeProjection_eq_zero cx inj (isUnitForm hZ w) h1)
  have hb0 : b = 0 := isoZero hZ w fun k => by rw [← hb]; rfl
  have hv : v = 0 := by rw [hb, hb0, mulVec_zero]
  ext j; simpa [v] using congrFun hv (Sum.inl j)
theorem graphSolve {Ml Mr : Matrix (Fin g) (Fin Rank.r) ℂ} {A : Matrix (Fin Rank.r) (Fin Rank.r) ℂ} (R : Matrix (Fin Rank.r) (Fin g) ℂ)
    (h : Ml * A + Mr = 0) (hu : IsUnit (R * Ml).det) : A = -((R * Ml)⁻¹ * (R * Mr)) := by
  rw [show Mr = -(Ml * A) from (neg_eq_of_add_eq_zero_right h).symm, Matrix.mul_neg, Matrix.mul_neg, neg_neg,
    ← Matrix.mul_assoc R Ml A, ← Matrix.mul_assoc (R * Ml)⁻¹ (R * Ml) A, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
theorem gramUnit {M : Matrix (Fin g) (Fin Rank.r) ℂ} (h : Function.Injective M.mulVec) : IsUnit (Mᴴ * M).det :=
  isUnit_iff_ne_zero.2 (Matrix.PosDef.conjTranspose_mul_self M h).det_pos.ne'
end
section
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {g n : ℕ}
theorem differentiableOn_placeProjectionMatrix {s : Set (Fin n → ℂ)} {jR : (Fin n → ℂ) → (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) →ₗ[ℝ] (Fin g → ℂ)}
    (hol : ∀ u, DifferentiableOn ℂ (fun z => jR z u) s) (w : InfinitePlace F) (a : Fin g) (b : UnitaryLift.EvenUnitaryIndex Rank.r) :
    DifferentiableOn ℂ (fun z => PwM (jR z) w a b) s := by
  simp only [PwM, Matrix.of_apply, ComplexificationAtPlace, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  exact ((differentiableOn_pi.1 (hol _)) a).sub (((differentiableOn_pi.1 (hol _)) a).const_mul I)
theorem detHol {s : Set (Fin n → ℂ)} {M : (Fin n → ℂ) → Matrix (Fin Rank.r) (Fin Rank.r) ℂ}
    (hM : ∀ a b, DifferentiableOn ℂ (fun z => M z a b) s) : DifferentiableOn ℂ (fun z => (M z).det) s := by
  have hp : ∀ (σ : Equiv.Perm (Fin Rank.r)) (u : Finset (Fin Rank.r)),
      DifferentiableOn ℂ (fun z => ∏ i ∈ u, M z (σ i) i) s := fun σ u => by
    induction u using Finset.induction_on with
    | empty => simp
    | insert a u ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hM _ _).mul ih
  simp only [Matrix.det_apply']
  exact DifferentiableOn.fun_sum fun σ _ => (hp σ _).const_mul _
theorem invHol {s : Set (Fin n → ℂ)} {M : (Fin n → ℂ) → Matrix (Fin Rank.r) (Fin Rank.r) ℂ}
    (hM : ∀ a b, DifferentiableOn ℂ (fun z => M z a b) s) (hu : ∀ z ∈ s, (M z).det ≠ 0) (a b : Fin Rank.r) :
    DifferentiableOn ℂ (fun z => (M z)⁻¹ a b) s := by
  have hd := (detHol hM).inv hu
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  refine hd.mul (detHol fun c e => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact differentiableOn_const _
  · exact hM c e
theorem frameHol {r : ℝ} (hr : 0 < r) {jR : (Fin n → ℂ) → (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) →ₗ[ℝ] (Fin g → ℂ)}
    (hol : ∀ u, DifferentiableOn ℂ (fun z => jR z u) (Metric.ball 0 r))
    (inj : ∀ z ∈ Metric.ball 0 r, Function.Injective (jR z)) {Zf : (Fin n → ℂ) → UnitaryCusps.InfiniteFrame F}
    (neg : ∀ z ∈ Metric.ball 0 r, UnitaryCusps.IsNeg (Zf z))
    (cx : ∀ z ∈ Metric.ball 0 r, ∀ u, jR z (fun w => FrameComplexStructure₂ (Zf z) w *ᵥ u w) = -(I • jR z u)) :
    ∃ r', 0 < r' ∧ r' ≤ r ∧
      DifferentiableOn ℂ (fun z => UnitaryCusps.changeFrame₂ (Zf z) fun w => (frameBottomBlock (Zf z) w)⁻¹) (Metric.ball 0 r') := by
  have h0 : (0 : Fin n → ℂ) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
  let R : InfinitePlace F → Matrix (Fin Rank.r) (Fin g) ℂ := fun w => (LeftColumnBlock (jR 0) w)ᴴ
  let Q : (Fin n → ℂ) → InfinitePlace F → Matrix (Fin Rank.r) (Fin Rank.r) ℂ := fun z w => R w * LeftColumnBlock (jR z) w
  have hQ : ∀ w a b, DifferentiableOn ℂ (fun z => Q z w a b) (Metric.ball 0 r) := fun w a b => by
    simp only [Q, Matrix.mul_apply, LeftColumnBlock, Matrix.of_apply]
    exact DifferentiableOn.fun_sum fun k _ => (differentiableOn_placeProjectionMatrix hol w k _).const_mul _
  have hf : ContinuousOn (fun z => ∏ w, (Q z w).det) (Metric.ball 0 r) :=
    continuousOn_finsetProd _ fun w _ => (detHol (hQ w)).continuousOn
  have hf0 : ∏ w, (Q 0 w).det ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun w _ => (gramUnit (mulVec_injective_of_negative_frame (neg 0 h0) (cx 0 h0) (inj 0 h0))).ne_zero
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    (hf.isOpen_inter_preimage Metric.isOpen_ball isOpen_compl_singleton) 0 ⟨h0, hf0⟩
  refine ⟨min ε r, lt_min hε hr, min_le_right _ _, ?_⟩
  have hsub : Metric.ball (0 : Fin n → ℂ) (min ε r) ⊆ Metric.ball 0 r := Metric.ball_subset_ball (min_le_right _ _)
  have hu : ∀ z ∈ Metric.ball 0 (min ε r), ∀ w, (Q z w).det ≠ 0 := fun z hz w =>
    Finset.prod_ne_zero_iff.1 (hball (Metric.ball_subset_ball (min_le_left _ _) hz)).2 w (Finset.mem_univ _)
  let Af : (Fin n → ℂ) → InfinitePlace F → Matrix (Fin Rank.r) (Fin Rank.r) ℂ := fun z w => -((Q z w)⁻¹ * (R w * RightColumnBlock (jR z) w))
  have hA : ∀ w a b, DifferentiableOn ℂ (fun z => Af z w a b) (Metric.ball 0 (min ε r)) := fun w a b => by
    simp only [Af, Matrix.neg_apply, Matrix.mul_apply]
    refine (DifferentiableOn.fun_sum fun k _ => ?_).neg
    refine (invHol (fun a b => (hQ w a b).mono hsub) (fun z hz => hu z hz w) a k).mul ?_
    exact (DifferentiableOn.fun_sum fun l _ => ((differentiableOn_placeProjectionMatrix hol w l _).const_mul _).mono hsub)
  have hB : DifferentiableOn ℂ (fun z => (fun w => fromRows (Af z w) (1 : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) : UnitaryCusps.InfiniteFrame F))
      (Metric.ball 0 (min ε r)) := by
    letI : NormedAddCommGroup (Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (Fin Rank.r) ℂ) := Matrix.normedAddCommGroup
    letI : NormedSpace ℂ (Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (Fin Rank.r) ℂ) := Matrix.normedSpace
    let L : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → Fin Rank.r → ℂ) →L[ℂ] UnitaryCusps.InfiniteFrame F := LinearMap.toContinuousLinearMap
      (LinearMap.pi fun w => (Matrix.ofLinearEquiv ℂ).toLinearMap ∘ₗ LinearMap.proj w)
    let gf : (Fin n → ℂ) → InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → Fin Rank.r → ℂ :=
      fun z w i j => fromRows (Af z w) (1 : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) i j
    have hpi : DifferentiableOn ℂ gf (Metric.ball 0 (min ε r)) := by
      refine differentiableOn_pi.2 fun w => differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun j => ?_
      rcases i with a | a
      · exact hA w a j
      · exact differentiableOn_const _
    exact (L.differentiable.comp_differentiableOn hpi).congr fun z _ => rfl
  refine hB.congr fun z hz => ?_
  funext w
  rw [chgBot (neg z (hsub hz)) w, graphSolve (R w) (graphEq (neg z (hsub hz)) (cx z (hsub hz)))
    (isUnit_iff_ne_zero.2 (hu z hz w))]
end
end «un-hol»
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix CategoryTheory AlgebraicGeometry
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
noncomputable section
namespace IwahoriModel
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def complexPointOfFrame (c : UnitaryPELSetting F) {i : IwahoriModel.SG.Lev c.D} {R : Type} [CommRing R] {s₀ : 𝓞 c.k →+* R} (S : IwahoriModel.SG.Sh i s₀) (ψ : R →+* ℂ)
    {XC : EtaleCohomologyTheory.SmallScheme₂} (gC : XC ⟶ Sp ℂ) (b' : XC ⟶ S.X) {J : Type} (x : J → GUa F) (d : Sp ℂ ⟶ XC) (j : J)
    (Z : UnitaryCusps.InfiniteFrame F) : Sp ℂ ⟶ XC :=
  UniformizedPointChoice.pick (fun t => t ≫ gC = 𝟙 _ ∧ IsUniformisedPoint c S ψ Z (x j) (t ≫ b')) d
namespace ComplexPointUniformization
open UniformizedPointChoice
variable {c : UnitaryPELSetting F} {i : IwahoriModel.SG.Lev c.D} {R : Type} [CommRing R] {s₀ : 𝓞 c.k →+* R} {S : IwahoriModel.SG.Sh i s₀}
  {ψ : R →+* ℂ} {XC : EtaleCohomologyTheory.SmallScheme₂} {gC : XC ⟶ Sp ℂ} {b' : XC ⟶ S.X} {J : Type} {x : J → GUa F} (d : Sp ℂ ⟶ XC)
theorem lift_pt (hP : IsPullback b' gC S.f (specMapOfRingHom₂ ψ)) {y : Sp ℂ ⟶ S.X} (hy : y ≫ S.f = specMapOfRingHom₂ ψ) :
    ∃ t : Sp ℂ ⟶ XC, t ≫ gC = 𝟙 _ ∧ t ≫ b' = y :=
  ⟨hP.lift y (𝟙 _) (by rw [hy, Category.id_comp]), hP.lift_snd _ _ _, hP.lift_fst _ _ _⟩
theorem complexPointOfFrame_spec (us : UniformisationSurjective) (en : IwahoriModel.SG.Entry) (lc : IwahoriModel.SG.LevelStructureCalculus) (hψ : ψ.comp s₀ = c.sC)
    (hi : Function.Injective ψ) (hd : IsUnit (c.sC c.D.dis)) (hP : IsPullback b' gC S.f (specMapOfRingHom₂ ψ)) (j : J)
    {Z : UnitaryCusps.InfiniteFrame F} (hZ : UnitaryCusps.IsNeg Z) :
    complexPointOfFrame c S ψ gC b' x d j Z ≫ gC = 𝟙 _ ∧ IsUniformisedPoint c S ψ Z (x j) (complexPointOfFrame c S ψ gC b' x d j Z ≫ b') := by
  refine pick_spec (P := fun t => t ≫ gC = 𝟙 _ ∧ IsUniformisedPoint c S ψ Z (x j) (t ≫ b')) d ?_
  obtain ⟨y, hy⟩ := pt_ex (S := S) us en lc hψ hi hd (x j) hZ
  obtain ⟨t, ht, htb⟩ := lift_pt hP hy.1
  exact ⟨t, ht, by rw [htb]; exact hy⟩
theorem pt_ext (hP : IsPullback b' gC S.f (specMapOfRingHom₂ ψ)) {t t' : Sp ℂ ⟶ XC} (h : t ≫ gC = 𝟙 _) (h' : t' ≫ gC = 𝟙 _)
    (e : t ≫ b' = t' ≫ b') : t = t' :=
  hP.hom_ext e (h.trans h'.symm)
theorem inv_rep {γ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F} {a b k : GL (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)} (h : a = rationalToAdelicGL₂ γ * b * k) :
    b = rationalToAdelicGL₂ γ⁻¹ * a * k⁻¹ := by
  rw [h, show rationalToAdelicGL₂ γ⁻¹ = (rationalToAdelicGL₂ γ)⁻¹ from map_inv _ γ]; group
theorem complexPointOfFrame_eq_iff (ui : UnIff) (us : UniformisationSurjective) (en : IwahoriModel.SG.Entry) (lc : IwahoriModel.SG.LevelStructureCalculus) (hψ : ψ.comp s₀ = c.sC)
    (hi : Function.Injective ψ) (hd : IsUnit (c.sC c.D.dis)) (hP : IsPullback b' gC S.f (specMapOfRingHom₂ ψ))
    (hx : IsReps c i x) (j j' : J) {Z Z' : UnitaryCusps.InfiniteFrame F} (hZ : UnitaryCusps.IsNeg Z) (hZ' : UnitaryCusps.IsNeg Z') :
    complexPointOfFrame c S ψ gC b' x d j Z = complexPointOfFrame c S ψ gC b' x d j' Z' ↔
      j = j' ∧ ∃ γ ∈ arithmeticStabilizer c i (x j), ∃ h, UnitaryCusps.placeDetProduct h ≠ 0 ∧ Z' = UnitaryCusps.changeFrame₂ (UnitaryCusps.actF γ.val Z) h := by
  have s := complexPointOfFrame_spec d us en lc hψ hi hd hP (x := x) j hZ
  have s' := complexPointOfFrame_spec d us en lc hψ hi hd hP (x := x) j' hZ'
  constructor
  · intro e
    rw [e] at s
    obtain ⟨γ, hγ, hZh, k, hk, h⟩ := rel_of_pt ui lc hd hZ hZ' s.2 s'.2
    obtain rfl := hx.2 j' j γ hγ k hk h
    refine ⟨rfl, γ, ⟨hγ, k⁻¹, (Kof c i).inv_mem hk, ?_⟩, hZh⟩
    rw [Subgroup.coe_inv, eq_mul_inv_iff_mul_eq]; exact h.symm
  · rintro ⟨rfl, γ, ⟨hγ, k, hk, e⟩, hZh⟩
    refine pt_ext hP s.1 s'.1 (pt_eq ui lc hd hZ hZ' s.2 s'.2 ⟨γ, hγ, hZh, k⁻¹, (Kof c i).inv_mem hk, ?_⟩)
    rw [Subgroup.coe_inv, e, mul_inv_cancel_right]
theorem complexPointOfFrame_surjective (ui : UnIff) (us : UniformisationSurjective) (ue : ComplexPointsUniformised) (en : IwahoriModel.SG.Entry) (lc : IwahoriModel.SG.LevelStructureCalculus) (hU : UnitaryLift.Unr F)
    (hψ : ψ.comp s₀ = c.sC) (hi : Function.Injective ψ) (hd : IsUnit (c.sC c.D.dis))
    (hP : IsPullback b' gC S.f (specMapOfRingHom₂ ψ)) (hx : IsReps c i x) (t : Sp ℂ ⟶ XC) (ht : t ≫ gC = 𝟙 _) :
    ∃ j Z, UnitaryCusps.IsNeg Z ∧ complexPointOfFrame c S ψ gC b' x d j Z = t := by
  have hf : t ≫ b' ≫ S.f = specMapOfRingHom₂ ψ := by rw [hP.w, ← Category.assoc, ht, Category.id_comp]
  obtain ⟨u, hu⟩ := S.pt_surj ψ (t ≫ b' ≫ S.c) (by simpa only [Category.assoc] using hf)
  have ha := (S.adm ψ u hi).1 ⟨t ≫ b', by rw [Category.assoc, hu]⟩
  rw [hψ] at ha
  obtain ⟨p, hl⟩ := ((lc _ c.D ℂ c.sC i hd).1 u).1 ha
  obtain ⟨Z, x₀, hZ, hun⟩ := ue F c p hU
  obtain ⟨j, γ, hγ, k, hk, h0⟩ := hx.1 x₀
  have hZ₁ : UnitaryCusps.IsNeg (UnitaryCusps.changeFrame₂ (UnitaryCusps.actF (γ⁻¹).val Z) fun _ => 1) := «un-hol».negAct hZ ((GUq F).inv_mem hγ) fun _ => by simp
  refine ⟨j, _, hZ₁, ?_⟩
  have s := complexPointOfFrame_spec d us en lc hψ hi hd hP (x := x) j hZ₁
  exact (pt_ext hP ht s.1 (pt_eq ui lc hd hZ hZ₁ ⟨by rw [Category.assoc]; exact hf, p, u, hl, hun,
    by rw [Category.assoc, hu]⟩ s.2 ⟨γ⁻¹, (GUq F).inv_mem hγ, ⟨fun _ => 1, by simp [UnitaryCusps.placeDetProduct], rfl⟩, k⁻¹,
      (Kof c i).inv_mem hk, by rw [Subgroup.coe_inv]; exact inv_rep h0⟩)).symm
end ComplexPointUniformization
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix CategoryTheory AlgebraicGeometry
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
open scoped ComplexOrder
noncomputable section
namespace IwahoriModel
namespace NegativeStandardFrame
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem neg_std : UnitaryCusps.IsNeg (UnitaryCusps.standardFrame (fun _ => -1 : UnitaryCusps.PlacewiseMatrix F)) := by
  refine UnitaryCusps.FrameStability.std_neg fun _ => ?_
  have h : -((-1 : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) + (-1)ᴴ) = 1 + 1 := by
    rw [conjTranspose_neg, conjTranspose_one, ← neg_add, neg_neg]
  rw [h]; exact PosDef.one.add PosDef.one
end NegativeStandardFrame
theorem coverUniformisation_of_levelStructure (ui : UnIff) (us : UniformisationSurjective) (ue : ComplexPointsUniformised) (en : IwahoriModel.SG.Entry) (lc : IwahoriModel.SG.LevelStructureCalculus) (ar : StabiliserIsCongruenceTorsion)
    (ph : PhiIn) : CoverUniformisation := by
  intro F _ _ _ c i i' R _ _ _ s₀ S S' p ω o XC gC b' J _ x ε hU hs hi hψ ok ok' hn hn' hr hle hk hP hx
  have hd := UniformizedPointChoice.isUnit_discriminant_of_comp hψ ok'
  obtain ⟨j₀, -⟩ := hx.1 1
  obtain ⟨y₀, hy₀⟩ := UniformizedPointChoice.pt_ex (S := S') us en lc hψ hi hd (x j₀) NegativeStandardFrame.neg_std
  obtain ⟨d, -, -⟩ := ComplexPointUniformization.lift_pt hP hy₀.1
  have hsp := fun j Z (hZ : UnitaryCusps.IsNeg Z) => ComplexPointUniformization.complexPointOfFrame_spec d us en lc hψ hi hd hP (x := x) j hZ
  have heq := fun j j' Z Z' (hZ : UnitaryCusps.IsNeg Z) (hZ' : UnitaryCusps.IsNeg Z') =>
    ComplexPointUniformization.complexPointOfFrame_eq_iff d ui us en lc hψ hi hd hP hx j j' hZ hZ'
  obtain ⟨φ, hAt, h0, hne, hhom, hinv, hchg, hhol, hhb⟩ :=
    ph F c i i' R s₀ S S' p ω o XC gC b' J x ε (complexPointOfFrame c S' (algebraMap R ℂ) gC b' x d) hU hs hi hψ ok ok' hn hn' hr
      hle hk hP hx hsp heq
  let u : UnitaryCusps.Unif F gC ω (b' ≫ p) :=
    { J := J
      Γ := fun j => arithmeticStabilizer c i' (x j)
      Λ := fun j => rationalLatticeModule c (x j)
      n := i'.n
      ari := fun j => ar F c i' (x j) hU hn'
      π := complexPointOfFrame c S' (algebraMap R ℂ) gC b' x d
      ovr := fun j Z hZ => (hsp j Z hZ).1
      surj := fun t ht => ComplexPointUniformization.complexPointOfFrame_surjective d ui us ue en lc hU hψ hi hd hP hx t ht
      eq_iff := heq
      φ := φ
      φ_ne := hne
      φ_hom := hhom
      φ_inv := hinv
      φ_chg := hchg
      hol := hhol
      hb := hhb }
  exact ⟨u, Equiv.refl J, fun j Z hZ => (hsp j Z hZ).2, fun _ _ => Iff.rfl, hAt, h0⟩
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
open NeronModelInfra (SchemeHomOver)
noncomputable section
namespace IwahoriModel
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
structure PhiDat (c : UnitaryPELSetting F) (ε : Fin c.D.g ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex Rank.r) {i : IwahoriModel.SG.Lev c.D} {R : Type} [CommRing R]
    {s₀ : 𝓞 c.k →+* R} {S : IwahoriModel.SG.Sh i s₀} {ω : UnitaryShimuraModels.Coc S.X} (o : IwahoriModel.SG.HodgeBundleLieFrames S ω) (a : ω.I) (y : Sp ℂ ⟶ S.X)
    (Z : UnitaryCusps.InfiniteFrame F) (x : GUa F) : Type 1 where
  χ : Γ(S.X, ω.U a) →+* ℂ
  v : IwahoriModel.SG.NaiveModuliObject i ℂ
  e₁ : v.X.Lie
  g : v.X.A ⟶ (o.u a).X.A
  bs : Fin c.D.g → e₁.V
  p : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC
  t : UnitaryShimuraModels.AbS.Hom p.X v.X
  Γ : Submodule ℤ (Fin c.D.g → ℂ)
  e : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) p.X.f ≃ ((Fin c.D.g → ℂ) ⧸ Γ.toAddSubgroup)
  jR : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) ≃ₗ[ℝ] (Fin c.D.g → ℂ)
  d : p.X.Lie
  ℓ : d.V ≃ₗ[ℂ] (Fin c.D.g → ℂ)
  Dt : d.V →ₗ[ℂ] e₁.V
  bs' : Fin c.D.g → d.V
  hy : y = specMapOfRingHom₂ χ ≫ (ω.aff a).fromSpec
  hbc : (o.u a).IsNaiveObjectBaseChange χ v g
  htan : UnitaryShimuraModels.IsTangentBaseChange χ (o.d a) e₁ g (o.f a) bs
  hlv : IwahoriModel.SG.IsLevelImageBy i p v t
  hun : UnitarySimilitudeShimura.Unif p.X.f p.X.L c.D.g Γ e
  hJ : ∀ z, jR (fun w => FrameComplexStructure₂ Z w *ᵥ z w) = -(I • jR z)
  hη : ∀ z, (p.μ.η (c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector z))).1 =
    (e.symm (jR (archimedeanEmbeddingVector z) : (Fin c.D.g → ℂ) ⧸ Γ.toAddSubgroup)).1
  hℓ : UnitaryShimuraModels.IsLieDifferentialOfUniformization d Γ e ℓ
  hD : UnitaryShimuraModels.AbS.Lie.IsDifferentialOf d e₁ t Dt
  hb : ∀ r, Dt (bs' r) = bs r
variable {c : UnitaryPELSetting F} {ε : Fin c.D.g ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex Rank.r} {i : IwahoriModel.SG.Lev c.D} {R : Type} [CommRing R]
  {s₀ : 𝓞 c.k →+* R} {S : IwahoriModel.SG.Sh i s₀} {ω : UnitaryShimuraModels.Coc S.X} {o : IwahoriModel.SG.HodgeBundleLieFrames S ω} {a : ω.I} {y : Sp ℂ ⟶ S.X}
  {Z : UnitaryCusps.InfiniteFrame F} {x : GUa F}
def PhiDat.val (D : PhiDat c ε o a y Z x) : ℂ :=
  (∏ w, ((Z w).toRows₂).det) * (Matrix.of fun r r' => coFr Z (D.jR.symm (D.ℓ (D.bs' r))) (ε r')).det
theorem phiAt_iff {φ : ℂ} : PhiAt c ε o a y Z x φ ↔ ∀ D : PhiDat c ε o a y Z x, φ = D.val := by
  constructor
  · intro h D
    exact h D.χ D.v D.e₁ D.g D.bs D.p D.t D.Γ D.e D.jR D.d D.ℓ D.Dt D.bs' D.hy D.hbc D.htan D.hlv D.hun D.hJ D.hη D.hℓ
      D.hD D.hb
  · intro h χ v e₁ g bs p t Γ e jR d ℓ Dt bs' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    exact h ⟨χ, v, e₁, g, bs, p, t, Γ, e, jR, d, ℓ, Dt, bs', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Complex
open scoped ComplexOrder
noncomputable section
namespace IwahoriModel
namespace CoframeInjectivity
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem coFr_eq (Z : UnitaryCusps.InfiniteFrame F) (v : InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) (q : InfinitePlace F × UnitaryLift.EvenUnitaryIndex Rank.r) :
    coFr Z v q = UnitaryCusps.holomorphicCoframe Z v q := by
  obtain ⟨w, i⟩ := q; cases i <;> rfl
theorem planeComplexStructure_mulVec (z : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (Fin Rank.r) ℂ) (u : UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) :
    (I • ((2 : ℂ) • (z * (zᴴ * UnitaryCusps.Sfm ℂ * z)⁻¹ * zᴴ * UnitaryCusps.Sfm ℂ) - 1)) *ᵥ u =
      I • ((2 : ℂ) • (z *ᵥ ((zᴴ * UnitaryCusps.Sfm ℂ * z)⁻¹ *ᵥ ((zᴴ * UnitaryCusps.Sfm ℂ) *ᵥ u))) - u) := by
  simp only [smul_mulVec, sub_mulVec, one_mulVec, mulVec_mulVec, Matrix.mul_assoc]
def CoframeCoordinateMap (z : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (Fin Rank.r) ℂ) : (UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) →ₗ[ℂ] (Fin Rank.r → ℂ) :=
  LinearMap.funLeft ℂ ℂ Sum.inl - (Matrix.mulVecLin (z.toRows₁ * z.toRows₂⁻¹)) ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inr
theorem Lm_frame {z : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (Fin Rank.r) ℂ} (h : IsUnit z.toRows₂.det) (a : Fin Rank.r → ℂ) : CoframeCoordinateMap z (z *ᵥ a) = 0 := by
  have h1 : (LinearMap.funLeft ℂ ℂ Sum.inl : (UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) →ₗ[ℂ] (Fin Rank.r → ℂ)) (z *ᵥ a) = z.toRows₁ *ᵥ a := by
    ext s; simp [LinearMap.funLeft_apply, mulVec, dotProduct, toRows₁]
  have h2 : (LinearMap.funLeft ℂ ℂ Sum.inr : (UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) →ₗ[ℂ] (Fin Rank.r → ℂ)) (z *ᵥ a) = z.toRows₂ *ᵥ a := by
    ext s; simp [LinearMap.funLeft_apply, mulVec, dotProduct, toRows₂]
  simp only [CoframeCoordinateMap, LinearMap.sub_apply, LinearMap.comp_apply, h1, h2, mulVecLin_apply, mulVec_mulVec, Matrix.mul_assoc,
    nonsing_inv_mul _ h, Matrix.mul_one, sub_self]
theorem star_form (z : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (Fin Rank.r) ℂ) (u : UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) :
    zᵀ *ᵥ (UnitaryCusps.Sfm ℂ *ᵥ star u) = star ((zᴴ * UnitaryCusps.Sfm ℂ) *ᵥ u) := by
  have hS : (UnitaryCusps.Sfm ℂ)ᴴ = UnitaryCusps.Sfm ℂ := by simp [UnitaryCusps.Sfm, fromBlocks_conjTranspose]
  have hT : (UnitaryCusps.Sfm ℂ)ᵀ = UnitaryCusps.Sfm ℂ := by simp [UnitaryCusps.Sfm, fromBlocks_transpose]
  rw [star_mulVec, conjTranspose_mul, conjTranspose_conjTranspose, hS, ← mulVec_transpose, transpose_mul, hT,
    mulVec_mulVec]
theorem form_J {z : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (Fin Rank.r) ℂ} (hM : IsUnit (zᴴ * UnitaryCusps.Sfm ℂ * z).det) (u : UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) :
    (zᴴ * UnitaryCusps.Sfm ℂ) *ᵥ (I • ((2 : ℂ) • (z *ᵥ ((zᴴ * UnitaryCusps.Sfm ℂ * z)⁻¹ *ᵥ ((zᴴ * UnitaryCusps.Sfm ℂ) *ᵥ u))) - u)) =
      I • ((zᴴ * UnitaryCusps.Sfm ℂ) *ᵥ u) := by
  have e : (zᴴ * UnitaryCusps.Sfm ℂ) *ᵥ (z *ᵥ ((zᴴ * UnitaryCusps.Sfm ℂ * z)⁻¹ *ᵥ ((zᴴ * UnitaryCusps.Sfm ℂ) *ᵥ u))) = (zᴴ * UnitaryCusps.Sfm ℂ) *ᵥ u := by
    rw [mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ hM, one_mulVec]
  rw [mulVec_smul, mulVec_sub, mulVec_smul, e, two_smul, add_sub_cancel_right]
theorem coFr_J {Z : UnitaryCusps.InfiniteFrame F} (hZ : UnitaryCusps.IsNeg Z) (v : InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) (q : InfinitePlace F × UnitaryLift.EvenUnitaryIndex Rank.r) :
    coFr Z (fun w => FrameComplexStructure₂ Z w *ᵥ v w) q = -I * coFr Z v q := by
  obtain ⟨w, r⟩ := q
  have h2 : IsUnit ((Z w).toRows₂).det := isUnit_iff_ne_zero.2 (UnitaryCusps.HermitianBlockCoordinates.det_toRows_two_ne_zero_of_posDef _ (hZ w))
  have hM := «un-hol».isUnitForm hZ w
  cases r with
  | inl s =>
    show CoframeCoordinateMap (Z w) (FrameComplexStructure₂ Z w *ᵥ v w) s = -I * CoframeCoordinateMap (Z w) (v w) s
    rw [FrameComplexStructure₂, planeComplexStructure_mulVec, map_smul, map_sub, map_smul, Lm_frame h2]
    simp
  | inr s =>
    show ((Z w)ᵀ *ᵥ (UnitaryCusps.Sfm ℂ *ᵥ star (FrameComplexStructure₂ Z w *ᵥ v w))) s = -I * ((Z w)ᵀ *ᵥ (UnitaryCusps.Sfm ℂ *ᵥ star (v w))) s
    rw [star_form, star_form, FrameComplexStructure₂, planeComplexStructure_mulVec, form_J hM]
    simp
theorem coLin_inj {Z : UnitaryCusps.InfiniteFrame F} (hZ : UnitaryCusps.IsNeg Z) : Function.Injective (UnitaryCusps.HermitianBlockCoordinates.coLin Z) := by
  have hp := UnitaryCusps.HermitianBlockCoordinates.norm_blk_mul Z hZ
  have h0 := UnitaryCusps.HermitianBlockCoordinates.peterssonFactor_pos₃ Z hZ
  have h1 : ‖∏ w, (UnitaryCusps.HermitianBlockCoordinates.blockAt (Z w)).det‖ ≠ 0 := fun e => by
    rw [e, zero_mul] at hp; exact h0.ne hp
  have hd : LinearMap.det (UnitaryCusps.HermitianBlockCoordinates.coLin Z) ≠ 0 := fun e => by
    have := UnitaryCusps.HermitianBlockCoordinates.abs_det_coLin Z
    rw [e, abs_zero] at this
    exact h1 (pow_eq_zero_iff (two_ne_zero) |>.1 this.symm)
  exact (LinearMap.equivOfDetNeZero _ hd).injective
variable {c : UnitaryPELSetting F} {ε : Fin c.D.g ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex Rank.r} {i : IwahoriModel.SG.Lev c.D} {R : Type} [CommRing R]
  {s₀ : 𝓞 c.k →+* R} {S : IwahoriModel.SG.Sh i s₀} {ω : UnitaryShimuraModels.Coc S.X} {o : IwahoriModel.SG.HodgeBundleLieFrames S ω} {a : ω.I} {y : EtaleCohomologyTheory.Sp ℂ ⟶ S.X}
  {Z : UnitaryCusps.InfiniteFrame F} {x : GUa F}
theorem val_ne (hZ : UnitaryCusps.IsNeg Z) (D : PhiDat c ε o a y Z x) (hli : LinearIndependent ℂ D.bs') : D.val ≠ 0 := by
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun w _ => UnitaryCusps.HermitianBlockCoordinates.det_toRows_two_ne_zero_of_posDef _ (hZ w)) ?_
  let TL : (Fin c.D.g → ℂ) →ₗ[ℝ] (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) :=
    UnitaryCusps.HermitianBlockCoordinates.coLin Z ∘ₗ (D.jR.symm : (Fin c.D.g → ℂ) →ₗ[ℝ] (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ))
  have hTL : ∀ u w r, TL u w r = coFr Z (D.jR.symm u) (w, r) := fun u w r => by
    rw [coFr_eq]; exact UnitaryCusps.HermitianBlockCoordinates.coLin_apply Z _ w r
  have hI : ∀ u, TL (I • u) = I • TL u := fun u => by
    have e : D.jR.symm (I • u) = -(fun w => FrameComplexStructure₂ Z w *ᵥ D.jR.symm u w) := by
      rw [LinearEquiv.symm_apply_eq, map_neg, D.hJ, neg_neg, LinearEquiv.apply_symm_apply]
    funext w r
    have e2 : TL (I • u) = -UnitaryCusps.HermitianBlockCoordinates.coLin Z (fun w => FrameComplexStructure₂ Z w *ᵥ D.jR.symm u w) := by
      show UnitaryCusps.HermitianBlockCoordinates.coLin Z (D.jR.symm (I • u)) = _
      rw [e, map_neg]
    rw [e2, Pi.neg_apply, Pi.neg_apply, UnitaryCusps.HermitianBlockCoordinates.coLin_apply, ← coFr_eq, coFr_J hZ, Pi.smul_apply, Pi.smul_apply, hTL]
    simp
  let TC : (Fin c.D.g → ℂ) →ₗ[ℂ] (Fin c.D.g → ℂ) :=
    { toFun := fun u r' => TL u (ε r').1 (ε r').2
      map_add' := fun u v => by funext r'; simp
      map_smul' := fun t u => by
        have e : t • u = t.re • u + t.im • (I • u) := by
          ext k
          simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
          nth_rw 1 [← Complex.re_add_im t]; ring
        funext r'
        rw [e, map_add, map_smul, map_smul, hI]
        simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul, RingHom.id_apply]
        nth_rw 3 [← Complex.re_add_im t]; ring }
  have hinj : Function.Injective TC := fun u v h => by
    have : TL u = TL v := by
      funext w r
      have := congrFun h (ε.symm (w, r))
      simpa [TC] using this
    exact D.jR.symm.injective (coLin_inj hZ this)
  have hrow : (Matrix.of fun r r' => coFr Z (D.jR.symm (D.ℓ (D.bs' r))) (ε r')) = Matrix.of fun r => TC (D.ℓ (D.bs' r)) := by
    ext r r'
    simp only [Matrix.of_apply, TC, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hTL]
  rw [hrow]
  have hind : LinearIndependent ℂ (Matrix.of fun r => TC (D.ℓ (D.bs' r))).row :=
    (hli.map' D.ℓ.toLinearMap (LinearEquiv.ker _)).map' TC (LinearMap.ker_eq_bot.2 hinj)
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 hind)).ne_zero
end CoframeInjectivity
end IwahoriModel
end
end
