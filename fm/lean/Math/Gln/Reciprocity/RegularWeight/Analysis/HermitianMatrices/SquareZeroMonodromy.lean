import Gln.Reciprocity.RegularWeight.Analysis.HermitianMatrices.HermitianProjector
import Gln.Reciprocity.RegularWeight.Lattices.GeometryOfNumbers.ShortVectorsTheorem
import Gln.Reciprocity.RegularWeight.Analysis.HermitianMatrices.MatrixInequalities
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace SquareZeroMonodromy
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem chain_zero {a b C K : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hC : 0 < C)
    (h : ∀ t : ℝ, 1 ≤ t → C⁻¹ * t⁻¹ * a ≤ (K / t) ^ 2 * ((K / t) ^ 2 * (C * t * b))) : False := by
  set L : ℝ := C ^ 2 * K ^ 4 * b with hL
  have hL0 : 0 ≤ L := by positivity
  set t : ℝ := 1 + L / a with ht
  have hLa : 0 ≤ L / a := div_nonneg hL0 ha.le
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have h1 := h t ht1
  have e1 : (K / t) ^ 2 * ((K / t) ^ 2 * (C * t * b)) = C⁻¹ * t⁻¹ * (L / t ^ 2) := by
    rw [hL]; field_simp
  rw [e1] at h1
  have hp : 0 < C⁻¹ * t⁻¹ := by positivity
  have h2 : a ≤ L / t ^ 2 := le_of_mul_le_mul_left h1 hp
  rw [le_div_iff₀ (by positivity)] at h2
  have h3 : a * t = a + L := by rw [ht]; field_simp
  have h4 : a * t ≤ a * t ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ ha.le
    nlinarith
  linarith

end SquareZeroMonodromy

variable {F : Type} [Field F] [NumberField F] [IsCMField F]

open SquareZeroMonodromy MajorantFreeAction MonodromySchwarzBound in
theorem squareZeroLogMonodromy_of_sharp_disc (hD : TDiscS F) : SquareZeroLogMonodromy F := by
  intro Zf c T _ hA C₁ hb
  set u₀ : ℂ := ⟨0, c + 1⟩ with hu₀
  obtain ⟨C, hC, hd⟩ := hD Zf c hA.hol hA.neg u₀ (by simp [hu₀])
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  set E : Matrix BlockIndex₅ BlockIndex₅ ℂ := (T - 1).map w.embedding with hE
  have hz : (-((Zf u₀ w)ᴴ * Sfm ℂ * Zf u₀ w)).PosDef := hA.neg u₀ (by simp [hu₀]) w
  have key : ∀ v : BlockIndex₅ → ℂ, E *ᵥ (E *ᵥ v) = 0 := by
    intro v
    by_contra hx
    refine chain_zero (majorantNormSq_pos _ hz hx) (majorantNormSq_nonneg_of_negative_frame _ hz v) hC (K := C₁) fun t ht => ?_
    set u : ℂ := ⟨0, c + t⟩ with hu
    have hui : u.im = c + t := rfl
    have hy : u.im - c = t := by rw [hui]; ring
    have hu1 : c + 1 ≤ u.im := by rw [hui]; linarith
    have hle : u₀.im ≤ u.im := by simpa [hu₀] using hu1
    have hre : |u.re - u₀.re| ≤ 1 := by simp [hu, hu₀]
    have h1 := (hd u hle hre w (E *ᵥ (E *ᵥ v))).1
    have h4 := (hd u hle hre w v).2
    have h2 := hb u hu1 w (E *ᵥ v)
    have h3 := hb u hu1 w v
    rw [hy] at h1 h2 h3 h4
    calc _ ≤ _ := h1
      _ ≤ _ := h2
      _ ≤ (C₁ / t) ^ 2 * ((C₁ / t) ^ 2 * majorantNormSq (Zf u w) v) :=
        mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (sq_nonneg _)) (sq_nonneg _)
  have hEE : E * E = 0 := by
    apply Matrix.mulVec_injective
    funext v
    rw [← Matrix.mulVec_mulVec, key v, Matrix.zero_mulVec]
  have hmap : ((T - 1) * (T - 1)).map w.embedding = 0 := by
    rw [Matrix.map_mul]; exact hEE
  ext i j
  have := congrFun (congrFun hmap i) j
  exact w.embedding.injective (by simpa using this)

end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace MajorantSplitting
open MonodromySchwarzBound

def hS (x y : BlockIndex₅ → ℂ) : ℂ := star x ⬝ᵥ (Sfm ℂ *ᵥ y)

def gN (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ := zᴴ * Sfm ℂ * z

theorem star_conjTranspose_mul_splitForm_mulVec (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (v : BlockIndex₅ → ℂ) :
    star ((zᴴ * Sfm ℂ) *ᵥ v) = star v ᵥ* (Sfm ℂ * z) := by
  rw [Matrix.star_mulVec, Matrix.conjTranspose_mul, hermitian_conjTranspose_splitForm, Matrix.conjTranspose_conjTranspose]

theorem majorantNormSq_eq_form_sub_gram_inv (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (v : BlockIndex₅ → ℂ) :
    majorantNormSq z v = (hS v v).re -
      2 * (star ((zᴴ * Sfm ℂ) *ᵥ v) ⬝ᵥ ((gN z)⁻¹ *ᵥ ((zᴴ * Sfm ℂ) *ᵥ v))).re := by
  rw [star_conjTranspose_mul_splitForm_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have e : Sfm ℂ * z * (gN z)⁻¹ * (zᴴ * Sfm ℂ) = Sfm ℂ * z * (zᴴ * Sfm ℂ * z)⁻¹ * zᴴ * Sfm ℂ := by
    simp only [gN, Matrix.mul_assoc]
  rw [e]
  simp only [majorantNormSq, majorantMatrix, hS, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    Complex.sub_re, smul_eq_mul]
  simp [Complex.mul_re]

theorem form_mulVec_eq_gram (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (x : Fin IwahoriModel.Rank.r → ℂ) :
    hS (z *ᵥ x) (z *ᵥ x) = star x ⬝ᵥ (gN z *ᵥ x) := splitForm_dotProduct_frame_mulVec z x

theorem re_form_mulVec_nonpos (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) (x : Fin IwahoriModel.Rank.r → ℂ) :
    (hS (z *ᵥ x) (z *ᵥ x)).re ≤ 0 := by
  have h := hz.posSemidef.re_dotProduct_nonneg x
  rw [form_mulVec_eq_gram, gN]
  simp only [Matrix.neg_mulVec, dotProduct_neg, map_neg, RCLike.re_to_complex] at h
  linarith

theorem isUnit_det_gram₂ (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) : IsUnit (gN z).det := by
  have h := hz.isUnit
  rw [IsUnit.neg_iff] at h
  exact (Matrix.isUnit_iff_isUnit_det _).mp h

theorem majorantNormSq_decomposition (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) (v : BlockIndex₅ → ℂ) :
    ∃ x : Fin IwahoriModel.Rank.r → ℂ, x = (gN z)⁻¹ *ᵥ ((zᴴ * Sfm ℂ) *ᵥ v) ∧
      majorantNormSq z v = (hS v v).re - 2 * (hS (z *ᵥ x) (z *ᵥ x)).re ∧
      (hS (z *ᵥ x) (z *ᵥ x)).re = (hS v (z *ᵥ x)).re := by
  set y := (zᴴ * Sfm ℂ) *ᵥ v
  refine ⟨(gN z)⁻¹ *ᵥ y, rfl, ?_⟩
  have hGx : gN z *ᵥ ((gN z)⁻¹ *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_gram₂ z hz), Matrix.one_mulVec]
  have h1 : hS v (z *ᵥ ((gN z)⁻¹ *ᵥ y)) = star y ⬝ᵥ ((gN z)⁻¹ *ᵥ y) := by
    rw [hS, star_conjTranspose_mul_splitForm_mulVec, Matrix.mulVec_mulVec, ← Matrix.dotProduct_mulVec]
  have h2 : hS (z *ᵥ ((gN z)⁻¹ *ᵥ y)) (z *ᵥ ((gN z)⁻¹ *ᵥ y)) = star (star y ⬝ᵥ ((gN z)⁻¹ *ᵥ y)) := by
    rw [form_mulVec_eq_gram, hGx, Matrix.star_dotProduct]
  rw [h1, h2, Complex.star_def, Complex.conj_re]
  exact ⟨majorantNormSq_eq_form_sub_gram_inv z v, rfl⟩

theorem dot_cs (a b : BlockIndex₅ → ℂ) : ‖star a ⬝ᵥ b‖ ^ 2 ≤ (star a ⬝ᵥ a).re * (star b ⬝ᵥ b).re := by
  rw [re_dot, re_dot]
  have h := row_cs (star a) b
  simpa [dotProduct, norm_star] using h

theorem majorantNormSq_eq_of_factor (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (L : Matrix BlockIndex₅ BlockIndex₅ ℂ) (hPL : majorantMatrix z = Lᴴ * L) (u : BlockIndex₅ → ℂ) :
    majorantNormSq z u = (star (L *ᵥ u) ⬝ᵥ (L *ᵥ u)).re := by
  rw [majorantNormSq, hPL, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

theorem hS_cs (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) (x y : BlockIndex₅ → ℂ) :
    ‖hS x y‖ ^ 2 ≤ majorantNormSq z x * majorantNormSq z y := by
  obtain ⟨L, Li, h1, h2, hPL⟩ := exists_majorantMatrix_factor z (majorantPosDef_holds z hz)
  have hp := psp z hz
  set M := majorantMatrix z
  set w := Sfm ℂ *ᵥ (M *ᵥ y)
  have e1 : hS x y = star (L *ᵥ x) ⬝ᵥ (L *ᵥ w) := by
    have : Sfm ℂ *ᵥ y = M *ᵥ w := by
      simp only [w, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hp]
    rw [hS, this, hPL, Matrix.star_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have e2 : majorantNormSq z w = majorantNormSq z y := by
    show (star w ⬝ᵥ (M *ᵥ w)).re = (star y ⬝ᵥ (M *ᵥ y)).re
    have hw : star w = star y ᵥ* (M * Sfm ℂ) := by
      rw [Matrix.star_mulVec, Matrix.star_mulVec, Matrix.vecMul_vecMul, hermitian_majorantMatrix_conjTranspose, hermitian_conjTranspose_splitForm]
    rw [hw, ← Matrix.dotProduct_mulVec]
    simp only [w, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hp]
    rw [Matrix.mul_assoc, splitForm_complex_mul_self, Matrix.mul_one]
  rw [e1, majorantNormSq_eq_of_factor z L hPL x, ← e2, majorantNormSq_eq_of_factor z L hPL w]
  exact dot_cs _ _

theorem majorantNormSq_splitForm_majorantMatrix (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) (y : BlockIndex₅ → ℂ) :
    majorantNormSq z (Sfm ℂ *ᵥ (majorantMatrix z *ᵥ y)) = majorantNormSq z y := by
  have hp := psp z hz
  set M := majorantMatrix z
  show (star (Sfm ℂ *ᵥ (M *ᵥ y)) ⬝ᵥ (M *ᵥ (Sfm ℂ *ᵥ (M *ᵥ y)))).re = (star y ⬝ᵥ (M *ᵥ y)).re
  have hw : star (Sfm ℂ *ᵥ (M *ᵥ y)) = star y ᵥ* (M * Sfm ℂ) := by
    rw [Matrix.star_mulVec, Matrix.star_mulVec, Matrix.vecMul_vecMul, hermitian_majorantMatrix_conjTranspose, hermitian_conjTranspose_splitForm]
  rw [hw, ← Matrix.dotProduct_mulVec]
  simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hp]
  rw [Matrix.mul_assoc, splitForm_complex_mul_self, Matrix.mul_one]

theorem re_sq_le (a : ℂ) : a.re ^ 2 ≤ ‖a‖ ^ 2 := by
  have h := Complex.abs_re_le_norm a
  nlinarith [abs_nonneg a.re, sq_abs a.re]

theorem re_form_le_majorantNormSq (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) (v : BlockIndex₅ → ℂ) :
    (hS v v).re ≤ majorantNormSq z v := by
  obtain ⟨x, -, e1, -⟩ := majorantNormSq_decomposition z hz v
  have := re_form_mulVec_nonpos z hz x
  linarith

theorem q_le {q m K : ℝ} (hm : 0 ≤ m) (hK : 0 ≤ K) (h : q ^ 2 ≤ m * (K * q)) : q ≤ K * m := by
  by_contra hc
  rw [not_le] at hc
  have hq' : 0 < q := lt_of_le_of_lt (mul_nonneg hK hm) hc
  nlinarith [mul_lt_mul_of_pos_left hc hq']

theorem cmp_up (z₀ z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (hz₀ : (-(z₀ᴴ * Sfm ℂ * z₀)).PosDef)
    (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ x, majorantNormSq z₀ (z *ᵥ x) ≤ K * -(hS (z *ᵥ x) (z *ᵥ x)).re) (v : BlockIndex₅ → ℂ) :
    majorantNormSq z v ≤ (1 + 2 * K) * majorantNormSq z₀ v := by
  obtain ⟨x, -, e1, e2⟩ := majorantNormSq_decomposition z hz v
  have hq := re_form_mulVec_nonpos z hz x
  have hcs := hS_cs z₀ hz₀ v (z *ᵥ x)
  have hre := re_sq_le (hS v (z *ᵥ x))
  have hm := majorantNormSq_nonneg z₀ (majorantPosDef_holds z₀ hz₀) v
  have hx := h x
  have hl := re_form_le_majorantNormSq z₀ hz₀ v
  set q := -(hS (z *ᵥ x) (z *ᵥ x)).re
  have hq2 : q ^ 2 ≤ majorantNormSq z₀ v * (K * q) := by
    have : q ^ 2 = (hS v (z *ᵥ x)).re ^ 2 := by rw [← e2]; ring
    rw [this]
    calc _ ≤ _ := hre
      _ ≤ _ := hcs
      _ ≤ _ := mul_le_mul_of_nonneg_left hx hm
  have := q_le hm hK hq2
  rw [e1]
  nlinarith

theorem cmp_low (z₀ z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (hz₀ : (-(z₀ᴴ * Sfm ℂ * z₀)).PosDef)
    (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ v, majorantNormSq z v ≤ K * majorantNormSq z₀ v) (v : BlockIndex₅ → ℂ) : majorantNormSq z₀ v ≤ K * majorantNormSq z v := by
  set y := Sfm ℂ *ᵥ (majorantMatrix z₀ *ᵥ v)
  have e1 : (hS v y).re = majorantNormSq z₀ v := by
    simp only [hS, y, majorantNormSq, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, splitForm_complex_mul_self, Matrix.one_mul]
  have hcs := hS_cs z hz v y
  have hre := re_sq_le (hS v y)
  have hy := h y
  rw [majorantNormSq_splitForm_majorantMatrix z₀ hz₀] at hy
  have hm := majorantNormSq_nonneg z₀ (majorantPosDef_holds z₀ hz₀) v
  have hmz := majorantNormSq_nonneg z (majorantPosDef_holds z hz) v
  rw [e1] at hre
  apply q_le hmz hK
  calc _ ≤ _ := hre
    _ ≤ _ := hcs
    _ ≤ _ := mul_le_mul_of_nonneg_left hy hmz

end MajorantSplitting
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology Metric
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace MajorantSplitting

def refl (c : ℝ) (u₀ : ℂ) : ℂ := ⟨u₀.re, 2 * c - u₀.im⟩

def cay (c : ℝ) (u₀ q : ℂ) : ℂ := (u₀.re : ℂ) + c * Complex.I + (u₀.im - c : ℝ) * Complex.I * ((1 + q) / (1 - q))

theorem lt_im_cayley (c : ℝ) (u₀ q : ℂ) (hc : c < u₀.im) (hq : ‖q‖ < 1) : c < (cay c u₀ q).im := by
  have hn : Complex.normSq q < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg q]
  have h1 : (1 - q) ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; rw [← h] at hq; simp at hq
  have hN : 0 < Complex.normSq (1 - q) := Complex.normSq_pos.mpr h1
  have hre : 0 < ((1 + q) / (1 - q)).re := by
    rw [Complex.div_re]
    rw [Complex.normSq_apply] at hn
    have : (1 + q).re * (1 - q).re / Complex.normSq (1 - q) + (1 + q).im * (1 - q).im / Complex.normSq (1 - q)
        = (1 - (q.re * q.re + q.im * q.im)) / Complex.normSq (1 - q) := by
      simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
        Complex.sub_im]
      field_simp; ring
    rw [this]; apply div_pos <;> linarith
  simp only [cay, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
    Complex.I_im, Complex.mul_re]
  nlinarith [mul_pos (sub_pos.mpr hc) hre]

theorem cayley_div_sub_refl (c : ℝ) (u₀ u : ℂ) (hc : c < u₀.im) (hu : c < u.im) :
    cay c u₀ ((u - u₀) / (u - refl c u₀)) = u := by
  have hr : u - refl c u₀ ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp [refl] at this; linarith
  have e1 : u₀ - refl c u₀ = 2 * ((u₀.im - c : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [refl] <;> ring
  have e2 : u₀ + refl c u₀ = 2 * (u₀.re : ℂ) + 2 * (c : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [refl] <;> ring
  have ha : ((u₀.im - c : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; linarith
  have h1 : 1 - (u - u₀) / (u - refl c u₀) = 2 * ((u₀.im - c : ℝ) : ℂ) * Complex.I / (u - refl c u₀) := by
    rw [← e1]; field_simp; ring
  have h2 : 1 + (u - u₀) / (u - refl c u₀) = (2 * u - (u₀ + refl c u₀)) / (u - refl c u₀) := by
    field_simp; ring
  rw [cay, h1, h2, e2]
  field_simp
  ring

theorem refl_lt (c : ℝ) (u₀ u : ℂ) (hc : c < u₀.im) (hu : c < u.im) : ‖u - u₀‖ < ‖u - refl c u₀‖ := by
  have h : ‖u - u₀‖ ^ 2 < ‖u - refl c u₀‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp [refl]
    nlinarith [mul_pos (sub_pos.mpr hc) (sub_pos.mpr hu)]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h

theorem schwarz_halfPlane (f : ℂ → ℂ) (c : ℝ) (u₀ : ℂ) (hc : c < u₀.im) (hf : DifferentiableOn ℂ f {u | c < u.im})
    (hb : ∀ u, c < u.im → ‖f u‖ ≤ 1) (h0 : f u₀ = 0) (u : ℂ) (hu : c < u.im) :
    ‖f u‖ * ‖u - refl c u₀‖ ≤ ‖u - u₀‖ := by
  have hO : IsOpen {u : ℂ | c < u.im} := isOpen_lt continuous_const Complex.continuous_im
  have hmaps : Set.MapsTo (cay c u₀) (ball 0 1) {u | c < u.im} := fun q hq =>
    lt_im_cayley c u₀ q hc (by simpa using hq)
  have hd : DifferentiableOn ℂ (f ∘ cay c u₀) (ball 0 1) := by
    apply hf.comp _ hmaps
    intro q hq
    have hq' : ‖q‖ < 1 := by simpa using hq
    have h1 : (1 - q) ≠ 0 := by
      intro h; rw [sub_eq_zero] at h; rw [← h] at hq'; simp at hq'
    apply DifferentiableAt.differentiableWithinAt
    unfold cay
    fun_prop (disch := exact h1)
  have hm : Set.MapsTo (f ∘ cay c u₀) (ball 0 1) (closedBall 0 1) := fun q hq => by
    simpa using hb _ (hmaps hq)
  have hz : (f ∘ cay c u₀) 0 = 0 := by
    have : cay c u₀ 0 = u₀ := by
      apply Complex.ext <;> simp [cay]
    simp [this, h0]
  set q := (u - u₀) / (u - refl c u₀)
  have hr : 0 < ‖u - refl c u₀‖ := lt_of_le_of_lt (norm_nonneg _) (refl_lt c u₀ u hc hu)
  have hq : ‖q‖ < 1 := by
    rw [norm_div, div_lt_one hr]; exact refl_lt c u₀ u hc hu
  have hs := Complex.norm_le_norm_of_mapsTo_ball hd hm hz hq
  rw [Function.comp_apply, cayley_div_sub_refl c u₀ u hc hu, norm_div, le_div_iff₀ hr] at hs
  exact hs

end MajorantSplitting
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace MajorantSplitting
open MonodromySchwarzBound

section diff
variable {s : Set ℂ} {l m n : Type} [Fintype m] [Fintype n]

def EDf (s : Set ℂ) (A : ℂ → Matrix l m ℂ) : Prop := ∀ i j, DifferentiableOn ℂ (fun u => A u i j) s

def VDf (s : Set ℂ) (v : ℂ → m → ℂ) : Prop := ∀ i, DifferentiableOn ℂ (fun u => v u i) s

theorem entrywiseDifferentiable_mul {A : ℂ → Matrix l m ℂ} {B : ℂ → Matrix m n ℂ} (hA : EDf s A) (hB : EDf s B) :
    EDf s (fun u => A u * B u) := fun i j => by
  simp only [Matrix.mul_apply]
  exact DifferentiableOn.fun_sum fun k _ => (hA i k).fun_mul (hB k j)

theorem entrywiseDifferentiable_const (A : Matrix l m ℂ) : EDf s (fun _ => A) := fun _ _ => differentiableOn_const _

theorem vecDifferentiable_mulVec {A : ℂ → Matrix l n ℂ} {v : ℂ → n → ℂ} (hA : EDf s A) (hv : VDf s v) :
    VDf s (fun u => A u *ᵥ v u) := fun i => by
  simp only [Matrix.mulVec, dotProduct]
  exact DifferentiableOn.fun_sum fun k _ => (hA i k).fun_mul (hv k)

theorem vecDifferentiable_const (v : m → ℂ) : VDf s (fun _ => v) := fun _ => differentiableOn_const _

theorem differentiableOn_det_of_entrywise {A : ℂ → Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ} (hA : EDf s A) :
    DifferentiableOn ℂ (fun u => (A u).det) s := by
  simp only [Matrix.det_apply']
  exact DifferentiableOn.fun_sum fun σ _ =>
    (DifferentiableOn.fun_finsetProd fun i _ => hA _ _).const_mul _

theorem entrywiseDifferentiable_inv {A : ℂ → Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ} (hA : EDf s A) (hdet : ∀ u ∈ s, (A u).det ≠ 0) :
    EDf s (fun u => (A u)⁻¹) := by
  intro i j
  have hi : DifferentiableOn ℂ (fun u => ((A u).det)⁻¹) s := (differentiableOn_det_of_entrywise hA).inv hdet
  have e : ∀ u, (A u)⁻¹ i j = ((A u).det)⁻¹ * (A u).adjugate i j := fun u => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']; rfl
  simp only [e, Matrix.adjugate_apply]
  refine hi.fun_mul (differentiableOn_det_of_entrywise fun a b => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact differentiableOn_const _
  · exact hA a b

theorem hS_diff {v : ℂ → BlockIndex₅ → ℂ} (hv : VDf s v) (b : BlockIndex₅ → ℂ) :
    DifferentiableOn ℂ (fun u => hS b (v u)) s := by
  simp only [hS, dotProduct, Matrix.mulVec]
  exact DifferentiableOn.fun_sum fun i _ => (differentiableOn_const _).fun_mul
    (DifferentiableOn.fun_sum fun k _ => (differentiableOn_const _).fun_mul (hv k))

end diff

section proj
variable (z₀ : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ)

theorem hS_add_left (x y w : BlockIndex₅ → ℂ) : hS (x + y) w = hS x w + hS y w := by
  simp [hS, star_add, add_dotProduct]

theorem hS_add_right (x y w : BlockIndex₅ → ℂ) : hS w (x + y) = hS w x + hS w y := by
  simp [hS, Matrix.mulVec_add, dotProduct_add]

theorem conjTranspose_splitForm_mulVec_frame (x : Fin IwahoriModel.Rank.r → ℂ) : (z₀ᴴ * Sfm ℂ) *ᵥ (z₀ *ᵥ x) = gN z₀ *ᵥ x := by
  rw [Matrix.mulVec_mulVec, gN]

def prj (n : BlockIndex₅ → ℂ) : BlockIndex₅ → ℂ := z₀ *ᵥ ((gN z₀)⁻¹ *ᵥ ((z₀ᴴ * Sfm ℂ) *ᵥ n))

variable (hz₀ : (-(z₀ᴴ * Sfm ℂ * z₀)).PosDef)
include hz₀

theorem conjTranspose_splitForm_mulVec_proj (n : BlockIndex₅ → ℂ) : (z₀ᴴ * Sfm ℂ) *ᵥ prj z₀ n = (z₀ᴴ * Sfm ℂ) *ᵥ n := by
  rw [prj, conjTranspose_splitForm_mulVec_frame, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_gram₂ z₀ hz₀), Matrix.one_mulVec]

theorem conjTranspose_splitForm_mulVec_sub_proj (n : BlockIndex₅ → ℂ) : (z₀ᴴ * Sfm ℂ) *ᵥ (n - prj z₀ n) = 0 := by
  rw [Matrix.mulVec_sub, conjTranspose_splitForm_mulVec_proj z₀ hz₀, sub_self]

theorem majorantNormSq_eq_form_of_orthogonal (b : BlockIndex₅ → ℂ) (hb : (z₀ᴴ * Sfm ℂ) *ᵥ b = 0) : majorantNormSq z₀ b = (hS b b).re := by
  rw [majorantNormSq_eq_form_sub_gram_inv, hb]; simp

theorem majorantNormSq_and_form_orthogonal_split (n : BlockIndex₅ → ℂ) :
    majorantNormSq z₀ n = (hS (n - prj z₀ n) (n - prj z₀ n)).re - (hS (prj z₀ n) (prj z₀ n)).re ∧
    (hS n n).re = (hS (n - prj z₀ n) (n - prj z₀ n)).re + (hS (prj z₀ n) (prj z₀ n)).re := by
  set a := prj z₀ n
  set b := n - a
  have hb := conjTranspose_splitForm_mulVec_sub_proj z₀ hz₀ n
  have c1 := cross0 z₀ ((gN z₀)⁻¹ *ᵥ ((z₀ᴴ * Sfm ℂ) *ᵥ n)) b hb
  have hab : hS a b = 0 := c1.2
  have hba : hS b a = 0 := c1.1
  have hn : n = a + b := by simp [b]
  have hnn : hS n n = hS a a + hS b b := by
    rw [hn, hS_add_left, hS_add_right, hS_add_right, hab, hba]; ring
  obtain ⟨x, rfl, e1, -⟩ := majorantNormSq_decomposition z₀ hz₀ n
  refine ⟨?_, by rw [hnn, Complex.add_re]; ring⟩
  have hx : z₀ *ᵥ ((gN z₀)⁻¹ *ᵥ ((z₀ᴴ * Sfm ℂ) *ᵥ n)) = a := rfl
  rw [e1, hx, hnn, Complex.add_re]; ring

end proj

end MajorantSplitting
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace MajorantSplitting
open MonodromySchwarzBound

theorem x_det (z₀ z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (hz₀ : (-(z₀ᴴ * Sfm ℂ * z₀)).PosDef)
    (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) : (z₀ᴴ * Sfm ℂ * z).det ≠ 0 := by
  intro h
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have hn : (z₀ᴴ * Sfm ℂ) *ᵥ (z *ᵥ x) = 0 := by rw [Matrix.mulVec_mulVec]; exact hx
  have hneg := re_form_mulVec_nonpos z hz x
  have hzero : z *ᵥ x = 0 := by
    by_contra hne
    have := orth_pos z₀ hz₀ _ hn hne
    exact absurd hneg (not_le.mpr this)
  have hp := hz.re_dotProduct_pos hx0
  have e : (star x ⬝ᵥ (zᴴ * Sfm ℂ * z) *ᵥ x) = 0 := by
    have := form_mulVec_eq_gram z x
    rw [hzero] at this
    rw [gN] at this
    rw [← this]; simp [hS]
  simp only [Matrix.neg_mulVec, dotProduct_neg, e] at hp
  simp at hp

section
variable (z : ℂ → Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (c : ℝ) (u₀ : ℂ) (hc : c < u₀.im)
  (hd : EDf {u | c < u.im} z) (hn : ∀ u, c < u.im → (-((z u)ᴴ * Sfm ℂ * z u)).PosDef)

def nfP (c₁ : Fin IwahoriModel.Rank.r → ℂ) (u : ℂ) : BlockIndex₅ → ℂ := z u *ᵥ ((((z u₀)ᴴ * Sfm ℂ) * z u)⁻¹ *ᵥ c₁)

include hc hn in
theorem conjTranspose_splitForm_mulVec_normalisedPoint (c₁ : Fin IwahoriModel.Rank.r → ℂ) (u : ℂ) (hu : c < u.im) :
    ((z u₀)ᴴ * Sfm ℂ) *ᵥ nfP z u₀ c₁ u = c₁ := by
  have hdet := x_det (z u₀) (z u) (hn u₀ hc) (hn u hu)
  rw [nfP, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]

include hc hd hn in
theorem vecDifferentiable_normalisedPoint (c₁ : Fin IwahoriModel.Rank.r → ℂ) : VDf {u | c < u.im} (nfP z u₀ c₁) :=
  vecDifferentiable_mulVec hd (vecDifferentiable_mulVec (entrywiseDifferentiable_inv (entrywiseDifferentiable_mul (entrywiseDifferentiable_const _) hd)
    fun u hu => x_det (z u₀) (z u) (hn u₀ hc) (hn u hu)) (vecDifferentiable_const c₁))

include hc hn in
theorem normalisedPoint_orthogonal_part_bound (n : BlockIndex₅ → ℂ) (u : ℂ) (hu : c < u.im) :
    ‖hS (n - prj (z u₀) n) (nfP z u₀ (((z u₀)ᴴ * Sfm ℂ) *ᵥ n) u)‖ ^ 2 ≤
      (hS (n - prj (z u₀) n) (n - prj (z u₀) n)).re * -(hS (prj (z u₀) n) (prj (z u₀) n)).re := by
  have hz₀ := hn u₀ hc
  set z₀ := z u₀
  set a := prj z₀ n
  set b := n - a
  set m := nfP z u₀ ((z₀ᴴ * Sfm ℂ) *ᵥ n) u
  have hb : (z₀ᴴ * Sfm ℂ) *ᵥ b = 0 := conjTranspose_splitForm_mulVec_sub_proj z₀ hz₀ n
  have hm : (z₀ᴴ * Sfm ℂ) *ᵥ m = (z₀ᴴ * Sfm ℂ) *ᵥ n := conjTranspose_splitForm_mulVec_normalisedPoint z c u₀ hc hn _ u hu
  have hpm : prj z₀ m = a := by simp only [a, prj, hm]
  have hbm : (z₀ᴴ * Sfm ℂ) *ᵥ (m - a) = 0 := by rw [← hpm]; exact conjTranspose_splitForm_mulVec_sub_proj z₀ hz₀ m
  have hba : hS b a = 0 := (cross0 z₀ _ b hb).1
  have e1 : hS b m = hS b (m - a) := by
    have : m = a + (m - a) := by simp
    conv_lhs => rw [this]
    rw [hS_add_right, hba, zero_add]
  have hcs := hS_cs z₀ hz₀ b (m - a)
  rw [majorantNormSq_eq_form_of_orthogonal z₀ hz₀ b hb, majorantNormSq_eq_form_of_orthogonal z₀ hz₀ _ hbm] at hcs
  have h2 := (majorantNormSq_and_form_orthogonal_split z₀ hz₀ m).2
  rw [hpm] at h2
  have h3 := re_form_mulVec_nonpos (z u) (hn u hu) ((((z₀ᴴ * Sfm ℂ) * z u)⁻¹ *ᵥ ((z₀ᴴ * Sfm ℂ) *ᵥ n)))
  have h4 : (hS m m).re ≤ 0 := h3
  have hbn : 0 ≤ (hS b b).re := by
    rw [← majorantNormSq_eq_form_of_orthogonal z₀ hz₀ b hb]; exact majorantNormSq_nonneg z₀ (majorantPosDef_holds z₀ hz₀) b
  rw [e1]
  refine hcs.trans (mul_le_mul_of_nonneg_left ?_ hbn)
  linarith

include hc hd hn in
theorem schwarz_ball_coordinate_plane (u₁ : ℂ) (hu₁ : c < u₁.im) (x₁ : Fin IwahoriModel.Rank.r → ℂ) :
    (hS (z u₁ *ᵥ x₁ - prj (z u₀) (z u₁ *ᵥ x₁)) (z u₁ *ᵥ x₁ - prj (z u₀) (z u₁ *ᵥ x₁))).re *
        ‖u₁ - refl c u₀‖ ^ 2 ≤
      -(hS (prj (z u₀) (z u₁ *ᵥ x₁)) (prj (z u₀) (z u₁ *ᵥ x₁))).re * ‖u₁ - u₀‖ ^ 2 := by
  have hz₀ := hn u₀ hc
  have hbd := fun u hu => normalisedPoint_orthogonal_part_bound z c u₀ hc hn (z u₁ *ᵥ x₁) u hu
  have hdf := vecDifferentiable_normalisedPoint z c u₀ hc hd hn (((z u₀)ᴴ * Sfm ℂ) *ᵥ (z u₁ *ᵥ x₁))
  have hm₁ : nfP z u₀ (((z u₀)ᴴ * Sfm ℂ) *ᵥ (z u₁ *ᵥ x₁)) u₁ = z u₁ *ᵥ x₁ := by
    have hdet := x_det (z u₀) (z u₁) hz₀ (hn u₁ hu₁)
    have e : ((z u₀)ᴴ * Sfm ℂ) *ᵥ (z u₁ *ᵥ x₁) = ((z u₀)ᴴ * Sfm ℂ * z u₁) *ᵥ x₁ := Matrix.mulVec_mulVec _ _ _
    rw [nfP, e, Matrix.mulVec_mulVec x₁ ((z u₀)ᴴ * Sfm ℂ * z u₁)⁻¹,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  set z₀ := z u₀
  set n := z u₁ *ᵥ x₁
  set a := prj z₀ n
  set b := n - a
  set mf := nfP z u₀ ((z₀ᴴ * Sfm ℂ) *ᵥ n)
  set β := (hS b b).re
  set α := -(hS a a).re
  have hb : (z₀ᴴ * Sfm ℂ) *ᵥ b = 0 := conjTranspose_splitForm_mulVec_sub_proj z₀ hz₀ n
  have hβ0 : 0 ≤ β := by
    show 0 ≤ (hS b b).re
    rw [← majorantNormSq_eq_form_of_orthogonal z₀ hz₀ b hb]; exact majorantNormSq_nonneg z₀ (majorantPosDef_holds z₀ hz₀) b
  have hnn : (hS n n).re ≤ 0 := re_form_mulVec_nonpos (z u₁) (hn u₁ hu₁) x₁
  have hsp := (majorantNormSq_and_form_orthogonal_split z₀ hz₀ n).2
  have hαβ : β ≤ α := by simp only [β, α, a, b] at *; linarith
  rcases hβ0.eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]; exact mul_nonneg (by linarith) (by positivity)
  have hαp : 0 < α := by linarith
  set R := Real.sqrt (β * α)
  have hR : 0 < R := Real.sqrt_pos.mpr (mul_pos hpos hαp)
  have hR2 : R ^ 2 = β * α := Real.sq_sqrt (mul_pos hpos hαp).le
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hdiff : DifferentiableOn ℂ (fun u => hS b (mf u) / (R : ℂ)) {u | c < u.im} :=
    (hS_diff hdf b).div_const _
  have hbound : ∀ u, c < u.im → ‖hS b (mf u) / (R : ℂ)‖ ≤ 1 := fun u hu => by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_le_one hR,
      ← pow_le_pow_iff_left₀ (norm_nonneg _) hR.le two_ne_zero, hR2]
    exact hbd u hu
  have hzero : hS b (mf u₀) / (R : ℂ) = 0 := by
    have : hS b (mf u₀) = 0 := (cross0 z₀ _ b hb).1
    rw [this, zero_div]
  have sw := schwarz_halfPlane _ c u₀ hc hdiff hbound hzero u₁ hu₁
  have hba : hS b a = 0 := (cross0 z₀ _ b hb).1
  have e1 : hS b (mf u₁) = hS b b := by
    have : mf u₁ = a + b := by
      rw [hm₁]; simp [b]
    rw [this, hS_add_right, hba, zero_add]
  simp only [e1] at sw
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le] at sw
  have hle : β ≤ ‖hS b b‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have h5 : β * ‖u₁ - refl c u₀‖ ≤ R * ‖u₁ - u₀‖ := by
    have h6 : ‖hS b b‖ * ‖u₁ - refl c u₀‖ ≤ R * ‖u₁ - u₀‖ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hR] at sw
      linarith
    exact (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans h6
  have h7 := pow_le_pow_left₀ (by positivity) h5 2
  rw [mul_pow, mul_pow, hR2] at h7
  have h8 : β * (β * ‖u₁ - refl c u₀‖ ^ 2) ≤ β * (α * ‖u₁ - u₀‖ ^ 2) := by nlinarith
  exact le_of_mul_le_mul_left h8 hpos

include hc hd hn in
theorem schwarz_majorant_bound_on_plane (u₁ : ℂ) (hu₁ : c < u₁.im) (x₁ : Fin IwahoriModel.Rank.r → ℂ) :
    majorantNormSq (z u₀) (z u₁ *ᵥ x₁) * (‖u₁ - refl c u₀‖ ^ 2 - ‖u₁ - u₀‖ ^ 2) ≤
      (‖u₁ - refl c u₀‖ ^ 2 + ‖u₁ - u₀‖ ^ 2) * -(hS (z u₁ *ᵥ x₁) (z u₁ *ᵥ x₁)).re := by
  have h := schwarz_ball_coordinate_plane z c u₀ hc hd hn u₁ hu₁ x₁
  obtain ⟨e1, e2⟩ := majorantNormSq_and_form_orthogonal_split (z u₀) (hn u₀ hc) (z u₁ *ᵥ x₁)
  rw [e1, e2]
  nlinarith

end

end MajorantSplitting
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace MajorantSplitting
open MonodromySchwarzBound

section ent
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem ent_diff {F : Type} [Field F] [NumberField F] [IsCMField F] (Zf : ℂ → InfiniteFrame F) (s : Set ℂ)
    (h : DifferentiableOn ℂ Zf s) (w : InfinitePlace F) : EDf s (fun u => Zf u w) := fun i j => by
  have h1 : DifferentiableOn ℂ (fun u => Zf u w) s := differentiableOn_pi.1 h w
  have h2 : DifferentiableOn ℂ (fun u => Zf u w i) s := differentiableOn_pi.1 h1 i
  exact differentiableOn_pi.1 h2 j

end ent

theorem norm_refl (c : ℝ) (u₀ u : ℂ) :
    ‖u - refl c u₀‖ ^ 2 = (u.re - u₀.re) ^ 2 + (u.im + u₀.im - 2 * c) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [refl]
  ring

theorem norm_diff (u₀ u : ℂ) : ‖u - u₀‖ ^ 2 = (u.re - u₀.re) ^ 2 + (u.im - u₀.im) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

section
variable (z : ℂ → Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (c : ℝ) (u₀ : ℂ) (hc : c < u₀.im)
  (hd : EDf {u | c < u.im} z) (hn : ∀ u, c < u.im → (-((z u)ᴴ * Sfm ℂ * z u)).PosDef)

include hc hd hn in
theorem cmp_pair (u : ℂ) (hu : c < u.im) (v : BlockIndex₅ → ℂ) :
    majorantNormSq (z u) v ≤ (1 + 2 * ((‖u - refl c u₀‖ ^ 2 + ‖u - u₀‖ ^ 2) / (‖u - refl c u₀‖ ^ 2 - ‖u - u₀‖ ^ 2))) *
      majorantNormSq (z u₀) v := by
  have hlt := refl_lt c u₀ u hc hu
  have hpos : 0 < ‖u - refl c u₀‖ ^ 2 - ‖u - u₀‖ ^ 2 := by
    have := pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
    linarith
  refine cmp_up (z u₀) (z u) (hn u₀ hc) (hn u hu) _ (by positivity) (fun x => ?_) v
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  exact schwarz_majorant_bound_on_plane z c u₀ hc hd hn u hu x

end

end MajorantSplitting

open MajorantSplitting in
theorem majorant_disc_sharp_bound (F : Type) [Field F] [NumberField F] [IsCMField F] : TDiscS F := by
  intro Zf c hd hneg u₀ hc
  set a := u₀.im - c with ha
  have ha0 : 0 < a := sub_pos.mpr hc
  set C := 3 / a + 1 / a ^ 3 with hC
  have hC0 : 0 < C := by positivity
  have hCa : C * a = 3 + (1 / a) ^ 2 := by rw [hC]; field_simp
  refine ⟨C, hC0, fun u hu hre w v => ?_⟩
  have hcu : c < u.im := by linarith
  set Y := u.im - c with hY
  have hYa : a ≤ Y := by rw [ha, hY]; linarith
  have hY0 : 0 < Y := by linarith
  have hdz := ent_diff Zf _ hd w
  have hnz : ∀ u, c < u.im → (-((Zf u w)ᴴ * Sfm ℂ * Zf u w)).PosDef := fun u hu => hneg u hu w
  have hcmp := fun v => cmp_pair (fun u => Zf u w) c u₀ hc hdz hnz u hcu v
  have hA := norm_refl c u₀ u
  have hB := norm_diff u₀ u
  set A := ‖u - refl c u₀‖ ^ 2
  set B := ‖u - u₀‖ ^ 2
  set d := u.re - u₀.re
  have hd2 : d ^ 2 ≤ 1 := by
    have := abs_le.mp hre
    nlinarith
  have hAB : A - B = 4 * a * Y := by rw [hA, hB, ha, hY]; ring
  have hAB' : A + B = 2 * d ^ 2 + 2 * Y ^ 2 + 2 * a ^ 2 := by rw [hA, hB, ha, hY]; ring
  have hr : 1 ≤ (Y * (1 / a)) ^ 2 := by
    have : 1 ≤ Y * (1 / a) := by rw [mul_one_div, le_div_iff₀ ha0]; linarith
    nlinarith
  have hK : 1 + 2 * ((A + B) / (A - B)) ≤ C * Y := by
    have hpos : 0 < A - B := by rw [hAB]; positivity
    have h1 : (A + B) / (A - B) ≤ (C * Y - 1) / 2 := by
      rw [div_le_iff₀ hpos, hAB, hAB']
      have e : (C * Y - 1) / 2 * (4 * a * Y) = 2 * (C * a) * Y ^ 2 - 2 * a * Y := by ring
      rw [e, hCa]
      nlinarith [mul_nonneg ha0.le (sub_nonneg.mpr hYa), mul_nonneg hY0.le (sub_nonneg.mpr hYa)]
    linarith
  have hup : ∀ v, majorantNormSq (Zf u w) v ≤ C * Y * majorantNormSq (Zf u₀ w) v := fun v =>
    (hcmp v).trans (mul_le_mul_of_nonneg_right hK
      (MonodromySchwarzBound.majorantNormSq_nonneg _ (MonodromySchwarzBound.majorantPosDef_holds _ (hnz u₀ hc)) v))
  refine ⟨?_, hup v⟩
  have hlow := cmp_low (Zf u₀ w) (Zf u w) (hnz u₀ hc) (hnz u hcu) (C * Y) (by positivity) hup v
  have e : C⁻¹ * Y⁻¹ * majorantNormSq (Zf u₀ w) v = majorantNormSq (Zf u₀ w) v / (C * Y) := by field_simp
  rw [e, div_le_iff₀ (by positivity)]
  linarith

end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace MajorantSplitting
open MonodromySchwarzBound

theorem frobeniusForm_le_of_opNorm_bound (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) (Y : Matrix BlockIndex₅ BlockIndex₅ ℂ) (l : ℝ)
    (h : ∀ v, majorantNormSq z (Y *ᵥ v) ≤ l * majorantNormSq z v) : (frb z Y).re ≤ 2 * (IwahoriModel.Rank.r : ℝ) * l := by
  obtain ⟨L, Li, h1, h2, hPL⟩ := exists_majorantMatrix_factor z (majorantPosDef_holds z hz)
  rw [frobeniusForm_eq_trace z L Li h1 h2 hPL, re_tr]
  have col : ∀ j, ∑ i, ‖(L * Y * Li) i j‖ ^ 2 ≤ l := fun j => by
    have hj := h (Li *ᵥ Pi.single j 1)
    rw [majorantNormSq_eq_of_factor z L hPL, majorantNormSq_eq_of_factor z L hPL, re_dot, re_dot, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, h1, Matrix.one_mulVec] at hj
    have e1 : ∑ i, ‖(Pi.single j 1 : BlockIndex₅ → ℂ) i‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single j] <;> simp +contextual
    rw [e1, mul_one] at hj
    simpa [← Matrix.mul_assoc] using hj
  calc ∑ j, ∑ i, ‖(L * Y * Li) i j‖ ^ 2 ≤ ∑ _j : BlockIndex₅, l := Finset.sum_le_sum fun j _ => col j
    _ = 2 * (IwahoriModel.Rank.r : ℝ) * l := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring

theorem planeReflection_mulVec (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (v : BlockIndex₅ → ℂ) : negativePlaneReflection z *ᵥ v = v - (2 : ℂ) • prj z v := by
  have e : negativePlaneReflection z = 1 - (2 : ℂ) • (z * ((gN z)⁻¹ * (zᴴ * Sfm ℂ))) := by
    rw [negativePlaneReflection, majorantMatrix, Matrix.mul_sub, splitForm_complex_mul_self, Matrix.mul_smul]
    simp only [gN, ← Matrix.mul_assoc, splitForm_complex_mul_self, Matrix.one_mul]
  rw [e, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, prj, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec]
  simp only [Matrix.mul_assoc]

theorem prj_sub (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (x y : BlockIndex₅ → ℂ) : prj z (x - y) = prj z x - prj z y := by
  simp only [prj, Matrix.mulVec_sub]

theorem prj_smul (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (l : ℂ) (x : BlockIndex₅ → ℂ) : prj z (l • x) = l • prj z x := by
  simp only [prj, Matrix.mulVec_smul]

theorem off_apply (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (X : Matrix BlockIndex₅ BlockIndex₅ ℂ) (v : BlockIndex₅ → ℂ) :
    twiceOffDiagonalPart z X *ᵥ v = (2 : ℂ) • ((X *ᵥ prj z v - prj z (X *ᵥ prj z v)) + prj z (X *ᵥ (v - prj z v))) := by
  have e : (negativePlaneReflection z * X * negativePlaneReflection z) *ᵥ v = negativePlaneReflection z *ᵥ (X *ᵥ (negativePlaneReflection z *ᵥ v)) := by
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [twiceOffDiagonalPart, Matrix.sub_mulVec, e, planeReflection_mulVec z v, planeReflection_mulVec z]
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, prj_sub, prj_smul]
  module

end MajorantSplitting
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace MajorantSplitting
open MonodromySchwarzBound

theorem hS_uni (X : Matrix BlockIndex₅ BlockIndex₅ ℂ) (hX : Xᴴ * Sfm ℂ * X = Sfm ℂ) (a b : BlockIndex₅ → ℂ) :
    hS (X *ᵥ a) (X *ᵥ b) = hS a b := by
  rw [hS, hS, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hX]

theorem off_bound (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) (X : Matrix BlockIndex₅ BlockIndex₅ ℂ)
    (Y : ℝ) (hY : 0 < Y)
    (hC : ∀ x, 4 * Y ^ 2 * (hS (X *ᵥ (z *ᵥ x) - prj z (X *ᵥ (z *ᵥ x)))
      (X *ᵥ (z *ᵥ x) - prj z (X *ᵥ (z *ᵥ x)))).re ≤ -(hS (z *ᵥ x) (z *ᵥ x)).re)
    (hB : ∀ p, (zᴴ * Sfm ℂ) *ᵥ p = 0 →
      4 * Y ^ 2 * -(hS (prj z (X *ᵥ p)) (prj z (X *ᵥ p))).re ≤ (hS p p).re) (v : BlockIndex₅ → ℂ) :
    majorantNormSq z (twiceOffDiagonalPart z X *ᵥ v) ≤ 1 / Y ^ 2 * majorantNormSq z v := by
  set a := prj z v
  set p := v - a
  have hp : (zᴴ * Sfm ℂ) *ᵥ p = 0 := conjTranspose_splitForm_mulVec_sub_proj z hz v
  set b := X *ᵥ a - prj z (X *ᵥ a)
  set n := prj z (X *ᵥ p)
  have hb : (zᴴ * Sfm ℂ) *ᵥ b = 0 := conjTranspose_splitForm_mulVec_sub_proj z hz _
  have hpn : prj z n = n := by
    have : (zᴴ * Sfm ℂ) *ᵥ n = (zᴴ * Sfm ℂ) *ᵥ (X *ᵥ p) := conjTranspose_splitForm_mulVec_proj z hz _
    show z *ᵥ ((gN z)⁻¹ *ᵥ ((zᴴ * Sfm ℂ) *ᵥ n)) = n
    rw [this]
    rfl
  have hpb : prj z b = 0 := by simp only [prj, hb]; simp
  have hs : majorantNormSq z (b + n) = (hS b b).re - (hS n n).re := by
    have h1 := (majorantNormSq_and_form_orthogonal_split z hz (b + n)).1
    have h2 : prj z (b + n) = n := by
      have : b + n = b - ((-1 : ℂ) • n) := by simp
      rw [this, prj_sub, prj_smul, hpb, hpn]; simp
    rw [h2] at h1
    simpa using h1
  have h2 : majorantNormSq z ((2 : ℂ) • (b + n)) = 4 * majorantNormSq z (b + n) := by
    simp only [majorantNormSq, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul]
    simp [Complex.mul_re]
    ring
  have hv := (majorantNormSq_and_form_orthogonal_split z hz v).1
  have hC' := hC ((gN z)⁻¹ *ᵥ ((zᴴ * Sfm ℂ) *ᵥ v))
  have hB' := hB p hp
  change 4 * Y ^ 2 * (hS b b).re ≤ -(hS a a).re at hC'
  change 4 * Y ^ 2 * -(hS n n).re ≤ (hS p p).re at hB'
  rw [off_apply, h2, hs, hv]
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  linarith

section
variable (z : ℂ → Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (c : ℝ) (u : ℂ) (hc : c < u.im)
  (hd : EDf {u | c < u.im} z) (hn : ∀ u, c < u.im → (-((z u)ᴴ * Sfm ℂ * z u)).PosDef)

include hc hd hn in
theorem schwarz_translate_one (x : Fin IwahoriModel.Rank.r → ℂ) :
    (1 + 4 * (u.im - c) ^ 2) * (hS (z (u + 1) *ᵥ x - prj (z u) (z (u + 1) *ᵥ x))
      (z (u + 1) *ᵥ x - prj (z u) (z (u + 1) *ᵥ x))).re ≤
      -(hS (prj (z u) (z (u + 1) *ᵥ x)) (prj (z u) (z (u + 1) *ᵥ x))).re := by
  have hu1 : c < (u + 1).im := by simpa using hc
  have h := schwarz_ball_coordinate_plane z c u hc hd hn (u + 1) hu1 x
  have hA : ‖u + 1 - refl c u‖ ^ 2 = 1 + 4 * (u.im - c) ^ 2 := by
    rw [norm_refl]; simp; ring
  have hB : ‖u + 1 - u‖ ^ 2 = 1 := by simp
  rw [hA, hB, mul_one, mul_comm] at h
  exact h

variable (X : Matrix BlockIndex₅ BlockIndex₅ ℂ) (hX : Xᴴ * Sfm ℂ * X = Sfm ℂ) (H : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ)
  (hH : H.det ≠ 0) (hm : z (u + 1) = X * z u * H)

include hc hd hn hX hH hm in
theorem blk_C (x : Fin IwahoriModel.Rank.r → ℂ) :
    4 * (u.im - c) ^ 2 * (hS (X *ᵥ (z u *ᵥ x) - prj (z u) (X *ᵥ (z u *ᵥ x)))
      (X *ᵥ (z u *ᵥ x) - prj (z u) (X *ᵥ (z u *ᵥ x)))).re ≤ -(hS (z u *ᵥ x) (z u *ᵥ x)).re := by
  have e : z (u + 1) *ᵥ (H⁻¹ *ᵥ x) = X *ᵥ (z u *ᵥ x) := by
    rw [hm, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hH), Matrix.mul_one, Matrix.mulVec_mulVec]
  have h := schwarz_translate_one z c u hc hd hn (H⁻¹ *ᵥ x)
  rw [e] at h
  have h2 := (majorantNormSq_and_form_orthogonal_split (z u) (hn u hc) (X *ᵥ (z u *ᵥ x))).2
  rw [hS_uni X hX] at h2
  linarith

include hc hd hn hX hH hm in
theorem blk_B (p : BlockIndex₅ → ℂ) (hp : ((z u)ᴴ * Sfm ℂ) *ᵥ p = 0) :
    4 * (u.im - c) ^ 2 * -(hS (prj (z u) (X *ᵥ p)) (prj (z u) (X *ᵥ p))).re ≤ (hS p p).re := by
  have hz := hn u hc
  have hu1 : c < (u + 1).im := by simpa using hc
  set m := X *ᵥ p
  set c₁ := ((z u)ᴴ * Sfm ℂ) *ᵥ m
  set x₁ := (((z u)ᴴ * Sfm ℂ) * z (u + 1))⁻¹ *ᵥ c₁
  set n₂ := z (u + 1) *ᵥ x₁
  have hn₂ : ((z u)ᴴ * Sfm ℂ) *ᵥ n₂ = c₁ := conjTranspose_splitForm_mulVec_normalisedPoint z c u hc hn c₁ (u + 1) hu1
  have hP : prj (z u) n₂ = prj (z u) m := by simp only [prj, hn₂, c₁]
  have h := schwarz_translate_one z c u hc hd hn x₁
  change (1 + 4 * (u.im - c) ^ 2) * (hS (n₂ - prj (z u) n₂) (n₂ - prj (z u) n₂)).re ≤
    -(hS (prj (z u) n₂) (prj (z u) n₂)).re at h
  rw [hP] at h
  set a := prj (z u) m
  set b := n₂ - a
  set q := m - a
  have hq : ((z u)ᴴ * Sfm ℂ) *ᵥ q = 0 := conjTranspose_splitForm_mulVec_sub_proj (z u) hz m
  have hb : ((z u)ᴴ * Sfm ℂ) *ᵥ b = 0 := by
    have := conjTranspose_splitForm_mulVec_sub_proj (z u) hz n₂
    rwa [hP] at this
  have h0 : hS n₂ m = 0 := by
    have e : n₂ = X *ᵥ (z u *ᵥ (H *ᵥ x₁)) := by
      simp only [n₂, hm, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [e, hS_uni X hX]
    exact (cross0 (z u) _ p hp).2
  have hex : hS n₂ m = hS a a + hS b q := by
    have e1 : a + b = n₂ := by simp [b]
    have e2 : a + q = m := by simp [q]
    have c1 : hS a q = 0 := (cross0 (z u) _ q hq).2
    have c2 : hS b a = 0 := (cross0 (z u) _ b hb).1
    rw [← e1, ← e2, hS_add_left, hS_add_right, hS_add_right, c1, c2]
    ring
  have hbq : (hS b q).re = -(hS a a).re := by
    have : hS b q = -hS a a := by rw [h0] at hex; linear_combination -hex
    rw [this, Complex.neg_re]
  have hcs := hS_cs (z u) hz b q
  rw [majorantNormSq_eq_form_of_orthogonal (z u) hz b hb, majorantNormSq_eq_form_of_orthogonal (z u) hz q hq] at hcs
  have hre := re_sq_le (hS b q)
  rw [hbq] at hre
  have hsp := (majorantNormSq_and_form_orthogonal_split (z u) hz m).2
  rw [show hS m m = hS p p from hS_uni X hX p p] at hsp
  have hα : 0 ≤ -(hS a a).re := by
    have := re_form_mulVec_nonpos (z u) hz ((gN (z u))⁻¹ *ᵥ (((z u)ᴴ * Sfm ℂ) *ᵥ m))
    change (hS a a).re ≤ 0 at this
    linarith
  have hβ : 0 ≤ (hS b b).re := by
    rw [← majorantNormSq_eq_form_of_orthogonal (z u) hz b hb]; exact majorantNormSq_nonneg _ (majorantPosDef_holds _ hz) b
  have hγ : 0 ≤ (hS q q).re := by
    rw [← majorantNormSq_eq_form_of_orthogonal (z u) hz q hq]; exact majorantNormSq_nonneg _ (majorantPosDef_holds _ hz) q
  have hπ : 0 ≤ (hS p p).re := by
    rw [← majorantNormSq_eq_form_of_orthogonal (z u) hz p hp]; exact majorantNormSq_nonneg _ (majorantPosDef_holds _ hz) p
  change (hS p p).re = (hS q q).re + (hS a a).re at hsp
  set α := -(hS a a).re
  set β := (hS b b).re
  set γ := (hS q q).re
  set K := 4 * (u.im - c) ^ 2
  have hK : 0 ≤ K := by positivity
  have h1 : α ^ 2 ≤ β * γ := hre.trans hcs
  have h2 : (1 + K) * α ^ 2 ≤ α * γ := by
    calc (1 + K) * α ^ 2 ≤ (1 + K) * (β * γ) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((1 + K) * β) * γ := by ring
      _ ≤ α * γ := mul_le_mul_of_nonneg_right h hγ
  rcases hα.eq_or_lt with h3 | h3
  · rw [← h3, mul_zero]; exact hπ
  have h4 : (1 + K) * α ≤ γ := by
    have : α * ((1 + K) * α) ≤ α * γ := by nlinarith
    exact le_of_mul_le_mul_left this h3
  have h5 : (hS a a).re = -α := by simp [α]
  rw [h5] at hsp
  linarith

end

end MajorantSplitting

open MajorantSplitting MonodromySchwarzBound in
theorem schwarzOffDiagonal_holds (F : Type) [Field F] [NumberField F] [IsCMField F] : MonodromySchwarzBound.SchwarzOffDiagonal F := by
  have hr : (1 : ℝ) ≤ (IwahoriModel.Rank.r : ℝ) := by exact_mod_cast IwahoriModel.Rank.pos
  refine ⟨2 * (IwahoriModel.Rank.r : ℝ), by positivity, fun Zf c T hU harc u hu w => ?_⟩
  have hc : c < u.im := by linarith
  have hY : 0 < u.im - c := by linarith
  obtain ⟨h, hdet, hmon⟩ := harc.mon u hc
  have hH : (h w).det ≠ 0 := Finset.prod_ne_zero_iff.mp hdet w (Finset.mem_univ w)
  have hm : Zf (u + 1) w = T.map w.embedding * Zf u w * h w := congrFun hmon w
  have hd := ent_diff Zf _ harc.hol w
  have hn : ∀ u, c < u.im → (-((Zf u w)ᴴ * Sfm ℂ * Zf u w)).PosDef := fun u hu => harc.neg u hu w
  have hX := uni_map hU w
  have hb := frobeniusForm_le_of_opNorm_bound (Zf u w) (hn u hc) (twiceOffDiagonalPart (Zf u w) (T.map w.embedding)) (1 / (u.im - c) ^ 2)
    (off_bound (Zf u w) (hn u hc) _ (u.im - c) hY
      (blk_C (fun u => Zf u w) c u hc hd hn _ hX (h w) hH hm)
      (blk_B (fun u => Zf u w) c u hc hd hn _ hX (h w) hH hm))
  refine hb.trans ?_
  rw [div_pow, div_eq_mul_one_div ((2 * (IwahoriModel.Rank.r : ℝ)) ^ 2)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  nlinarith

end UnitaryCusps
end
end
