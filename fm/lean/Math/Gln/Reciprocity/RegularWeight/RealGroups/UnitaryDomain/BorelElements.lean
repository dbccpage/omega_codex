import Gln.Reciprocity.RegularWeight.Analysis.HermitianMatrices.MatrixInequalities
import Gln.Functoriality.SmallRank.Lattices.Minkowski.CovolumeNoShortVectors
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace AdelicSiegelSets

def baseFrame₂ : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ := fromRows (-1) 1

def zetaPt (M : Matrix BlockIndex₅ BlockIndex₅ ℂ) (s : Fin IwahoriModel.Rank.r → ℝ) : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ :=
  (-(M.toBlocks₁₁ * diagonal (fun i => (Real.exp (s i) : ℂ))) + M.toBlocks₁₂) * M.toBlocks₁₁ᴴ

theorem sqrtEx (Y : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) (h : Y.PosDef) :
    ∃ P : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ, P * Pᴴ = Y ∧ P.det ≠ 0 := by
  have h0 : 0 ≤ Y := h.posSemidef.nonneg
  refine ⟨CFC.sqrt Y, ?_, ?_⟩
  · have hs : IsSelfAdjoint (CFC.sqrt Y) := (CFC.sqrt_nonneg Y).isSelfAdjoint
    rw [show (CFC.sqrt Y)ᴴ = CFC.sqrt Y from hs]
    exact CFC.sqrt_mul_sqrt_self Y h0
  · intro hd
    have e := congrArg Matrix.det (CFC.sqrt_mul_sqrt_self Y h0)
    rw [Matrix.det_mul, hd, zero_mul] at e
    exact h.det_pos.ne' (by rw [← e])

theorem split_form_eq_fromBlocks : Sfm ℂ = fromBlocks 0 1 1 0 := rfl

theorem blk_rel (P Q R : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ)
    (hM : fromBlocks P Q 0 R * Sfm ℂ * (fromBlocks P Q 0 R)ᴴ = Sfm ℂ) :
    P * Rᴴ = 1 ∧ Q * Pᴴ + P * Qᴴ = 0 := by
  rw [split_form_eq_fromBlocks, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply] at hM
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add, conjTranspose_zero] at hM
  rw [fromBlocks_inj] at hM
  exact ⟨hM.2.1, hM.1⟩

theorem blk_eq (M : Matrix BlockIndex₅ BlockIndex₅ ℂ) (h : M.toBlocks₂₁ = 0) :
    M = fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ 0 M.toBlocks₂₂ := by
  rw [← h, fromBlocks_toBlocks]

theorem diag_split (f : BlockIndex₅ → ℂ) :
    diagonal f = fromBlocks (diagonal fun i => f (Sum.inl i)) 0 0 (diagonal fun i => f (Sum.inr i)) := by
  rw [fromBlocks_diagonal]; congr 1; funext i; rcases i with i | i <;> rfl

theorem conjTranspose_mul_eq_one_of_mul_conjTranspose {P R : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ} (h : P * Rᴴ = 1) : Pᴴ * R = 1 := by
  have h' : Rᴴ * P = 1 := mul_eq_one_comm.1 h
  have := congrArg conjTranspose h'
  rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_one] at this

theorem det_ne_of_mul {P R : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ} (h : P * R = 1) : P.det ≠ 0 := by
  intro hd; have := congrArg det h; rw [det_mul, hd, zero_mul, det_one] at this; exact zero_ne_one this

theorem borel_mul_diagonal_mul_baseFrame (M : Matrix BlockIndex₅ BlockIndex₅ ℂ) (h21 : M.toBlocks₂₁ = 0) (hM : M * Sfm ℂ * Mᴴ = Sfm ℂ) (t : BlockIndex₅ → ℝ) :
    ∃ h : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ, h.det ≠ 0 ∧ M * diagonal (fun i => (Real.exp (t i) : ℂ)) * baseFrame₂ =
      fromRows (zetaPt M (fun i => t (Sum.inl i) - t (Sum.inr i))) 1 * h := by
  have hMe := blk_eq M h21
  obtain ⟨h1, -⟩ := blk_rel M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₂ (hMe ▸ hM)
  have h3 := conjTranspose_mul_eq_one_of_mul_conjTranspose h1
  set P := M.toBlocks₁₁
  set Q := M.toBlocks₁₂
  set R := M.toBlocks₂₂
  refine ⟨R * diagonal (fun i => (Real.exp (t (Sum.inr i)) : ℂ)), ?_, ?_⟩
  · rw [det_mul, det_diagonal]
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.2 fun i _ => by exact_mod_cast (Real.exp_pos _).ne')
    exact det_ne_of_mul (mul_eq_one_comm.1 h3)
  have hD : diagonal (fun i => (Real.exp (t (Sum.inl i) - t (Sum.inr i)) : ℂ)) *
      diagonal (fun i => (Real.exp (t (Sum.inr i)) : ℂ)) = diagonal (fun i => (Real.exp (t (Sum.inl i)) : ℂ)) := by
    rw [diagonal_mul_diagonal]; congr 1; funext i
    rw [← Complex.ofReal_mul, ← Real.exp_add, sub_add_cancel]
  conv_lhs => rw [hMe, diag_split, fromBlocks_multiply, baseFrame₂, fromBlocks_mul_fromRows]
  rw [zetaPt, fromRows_mul, Matrix.one_mul]
  congr 1
  · simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg, Matrix.mul_one]
    rw [Matrix.mul_assoc _ Pᴴ, ← Matrix.mul_assoc Pᴴ, h3, Matrix.one_mul, Matrix.add_mul, Matrix.neg_mul,
      Matrix.mul_assoc P, hD]
  · simp

theorem neg_zetaPt_add_conjTranspose (M : Matrix BlockIndex₅ BlockIndex₅ ℂ) (h21 : M.toBlocks₂₁ = 0) (hM : M * Sfm ℂ * Mᴴ = Sfm ℂ) (s : Fin IwahoriModel.Rank.r → ℝ) :
    -(zetaPt M s + (zetaPt M s)ᴴ) = M.toBlocks₁₁ * diagonal (fun i => ((2 * Real.exp (s i) : ℝ) : ℂ)) * M.toBlocks₁₁ᴴ := by
  have hMe := blk_eq M h21
  obtain ⟨-, h2⟩ := blk_rel M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₂ (hMe ▸ hM)
  set P := M.toBlocks₁₁
  set Q := M.toBlocks₁₂
  have hd : (diagonal fun i => (Real.exp (s i) : ℂ))ᴴ = diagonal fun i => (Real.exp (s i) : ℂ) := by
    rw [diagonal_conjTranspose]; congr 1; funext i; exact Complex.conj_ofReal _
  have h2' : Q * Pᴴ = -(P * Qᴴ) := eq_neg_of_add_eq_zero_left h2
  have hd2 : diagonal (fun i => ((2 * Real.exp (s i) : ℝ) : ℂ)) = diagonal (fun i => (Real.exp (s i) : ℂ)) +
      diagonal (fun i => (Real.exp (s i) : ℂ)) := by
    rw [diagonal_add]; congr 1; funext i; push_cast; ring
  rw [zetaPt, conjTranspose_mul, conjTranspose_add, conjTranspose_neg, conjTranspose_mul, hd,
    conjTranspose_conjTranspose, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_add, Matrix.mul_neg, h2', hd2,
    Matrix.mul_add, Matrix.add_mul]
  simp only [Matrix.mul_assoc]; abel

theorem posDef_neg_zetaPt_add_conjTranspose (M : Matrix BlockIndex₅ BlockIndex₅ ℂ) (h21 : M.toBlocks₂₁ = 0) (hM : M * Sfm ℂ * Mᴴ = Sfm ℂ) (s : Fin IwahoriModel.Rank.r → ℝ) :
    (-(zetaPt M s + (zetaPt M s)ᴴ)).PosDef := by
  have hMe := blk_eq M h21
  obtain ⟨h1, -⟩ := blk_rel M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₂ (hMe ▸ hM)
  have hP : M.toBlocks₁₁.det ≠ 0 := det_ne_of_mul h1
  rw [neg_zetaPt_add_conjTranspose M h21 hM s]
  refine PosDef.mul_mul_conjTranspose_same (posDef_diagonal_iff.2 fun i => ?_) ?_
  · exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.exp (s i))
  · exact vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hP))

theorem split_form_mul_baseFrame : Sfm ℂ * baseFrame₂ = -baseFrame₂ := by
  rw [split_form_eq_fromBlocks, baseFrame₂, fromBlocks_mul_fromRows, fromRows_neg]; simp

theorem k_base (k : Matrix BlockIndex₅ BlockIndex₅ ℂ) (hk : k * kᴴ = 1) (hS : k * Sfm ℂ * kᴴ = Sfm ℂ) :
    ∃ h : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ, h.det ≠ 0 ∧ k * baseFrame₂ = baseFrame₂ * h := by
  have hk' : kᴴ * k = 1 := mul_eq_one_comm.1 hk
  have hc : k * Sfm ℂ = Sfm ℂ * k := by
    calc k * Sfm ℂ = k * Sfm ℂ * (kᴴ * k) := by rw [hk', Matrix.mul_one]
      _ = (k * Sfm ℂ * kᴴ) * k := by simp only [Matrix.mul_assoc]
      _ = Sfm ℂ * k := by rw [hS]
  have e : k * baseFrame₂ = fromRows (k * baseFrame₂).toRows₁ (k * baseFrame₂).toRows₂ := (fromRows_toRows _).symm
  have h4 : Sfm ℂ * (k * baseFrame₂) = -(k * baseFrame₂) := by
    rw [← Matrix.mul_assoc, ← hc, Matrix.mul_assoc, split_form_mul_baseFrame, Matrix.mul_neg]
  rw [e, split_form_eq_fromBlocks, fromBlocks_mul_fromRows, fromRows_neg, fromRows_ext_iff] at h4
  simp only [Matrix.zero_mul, Matrix.one_mul, zero_add, add_zero] at h4
  set A := (k * baseFrame₂).toRows₁
  set B := (k * baseFrame₂).toRows₂
  refine ⟨B, ?_, ?_⟩
  · intro hd
    obtain ⟨v, hv, hBv⟩ := exists_mulVec_eq_zero_iff.2 hd
    have h5 : (k * baseFrame₂) *ᵥ v = 0 := by
      rw [e, fromRows_mulVec, hBv, h4.2, neg_mulVec, hBv, neg_zero]; funext i; rcases i with i | i <;> rfl
    have h6 : baseFrame₂ *ᵥ v = 0 := by
      rw [← Matrix.one_mul baseFrame₂, ← hk', Matrix.mul_assoc, ← mulVec_mulVec, h5, mulVec_zero]
    apply hv; funext i
    have := congrFun h6 (Sum.inr i)
    simpa [baseFrame₂, fromRows_mulVec] using this
  · rw [e, baseFrame₂, fromRows_mul, h4.2]; simp

theorem frameForm (A B : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) :
    (fromRows A B)ᴴ * Sfm ℂ * fromRows A B = Aᴴ * B + Bᴴ * A := by
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, split_form_eq_fromBlocks, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp [add_comm]

theorem low_det (Z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (hZ : (-(Zᴴ * Sfm ℂ * Z)).PosDef) : Z.toRows₂.det ≠ 0 := by
  intro h0
  obtain ⟨x, hx, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have h1 := hZ.dotProduct_mulVec_pos hx
  have hZe : Z = fromRows Z.toRows₁ Z.toRows₂ := (fromRows_toRows Z).symm
  have hf : (fromRows Z.toRows₁ Z.toRows₂)ᴴ * Sfm ℂ * fromRows Z.toRows₁ Z.toRows₂ =
      Z.toRows₁ᴴ * Z.toRows₂ + Z.toRows₂ᴴ * Z.toRows₁ := by
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, split_form_eq_fromBlocks, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
    simp [add_comm]
  have h2 : star x ⬝ᵥ ((Z.toRows₁ᴴ * Z.toRows₂ + Z.toRows₂ᴴ * Z.toRows₁) *ᵥ x) =
      star (Z.toRows₁ *ᵥ x) ⬝ᵥ (Z.toRows₂ *ᵥ x) + star (Z.toRows₂ *ᵥ x) ⬝ᵥ (Z.toRows₁ *ᵥ x) := by
    rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (star x) Z.toRows₁ᴴ,
      dotProduct_mulVec (star x) Z.toRows₂ᴴ, star_mulVec, star_mulVec]
  rw [hZe, hf, neg_mulVec, dotProduct_neg, h2, hz] at h1
  simp at h1

theorem secFrame (Z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (hZ : (-(Zᴴ * Sfm ℂ * Z)).PosDef) :
    ∃ g : Matrix BlockIndex₅ BlockIndex₅ ℂ, g.det ≠ 0 ∧ g * Sfm ℂ * gᴴ = Sfm ℂ ∧
      ∃ h : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ, h.det ≠ 0 ∧ g * baseFrame₂ = Z * h := by
  have hd := low_det Z hZ
  have hu : IsUnit Z.toRows₂.det := isUnit_iff_ne_zero.2 hd
  set ζ := Z.toRows₁ * Z.toRows₂⁻¹ with hζ
  have e0 : Z = fromRows Z.toRows₁ Z.toRows₂ := (fromRows_toRows Z).symm
  have e1 : Z * Z.toRows₂⁻¹ = fromRows ζ 1 := by
    calc Z * Z.toRows₂⁻¹ = fromRows Z.toRows₁ Z.toRows₂ * Z.toRows₂⁻¹ := by rw [← e0]
      _ = _ := by rw [fromRows_mul, Matrix.mul_nonsing_inv _ hu]
  have hY : (-(ζ + ζᴴ)).PosDef := by
    have hi : IsUnit (Z.toRows₂⁻¹).det := isUnit_nonsing_inv_det _ hu
    have h1 := hZ.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 hi))
    have h2 : (Z.toRows₂⁻¹)ᴴ * -(Zᴴ * Sfm ℂ * Z) * Z.toRows₂⁻¹ =
        -((Z * Z.toRows₂⁻¹)ᴴ * Sfm ℂ * (Z * Z.toRows₂⁻¹)) := by
      rw [conjTranspose_mul]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    rw [h2, e1, frameForm] at h1
    simpa [add_comm] using h1
  have hc : (0 : ℂ) < ((1 / 2 : ℝ) : ℂ) := Complex.zero_lt_real.2 (by norm_num)
  obtain ⟨P, hP, hPd⟩ := sqrtEx _ (hY.smul hc)
  have hPu : IsUnit P.det := isUnit_iff_ne_zero.2 hPd
  have hPHu : IsUnit Pᴴ.det := by rw [det_conjTranspose]; exact hPu.star
  set B : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ := ((1 / 2 : ℝ) : ℂ) • (ζ - ζᴴ) with hBd
  have hPR : P * ((Pᴴ)⁻¹)ᴴ = 1 := by
    rw [conjTranspose_nonsing_inv, conjTranspose_conjTranspose, mul_nonsing_inv _ hPu]
  have hRP : (Pᴴ)⁻¹ * Pᴴ = 1 := nonsing_inv_mul _ hPHu
  have hPR' : Pᴴ * (Pᴴ)⁻¹ = 1 := mul_nonsing_inv _ hPHu
  have hB : B * (Pᴴ)⁻¹ * Pᴴ + P * (B * (Pᴴ)⁻¹)ᴴ = 0 := by
    rw [Matrix.mul_assoc, hRP, Matrix.mul_one, conjTranspose_mul, ← Matrix.mul_assoc, hPR, Matrix.one_mul, hBd]
    ext i j; simp [Matrix.sub_apply]; ring
  refine ⟨fromBlocks P (B * (Pᴴ)⁻¹) 0 (Pᴴ)⁻¹, ?_, ?_, Z.toRows₂⁻¹ * (Pᴴ)⁻¹, ?_, ?_⟩
  · rw [det_fromBlocks_zero₂₁]
    exact mul_ne_zero hPd (isUnit_nonsing_inv_det _ hPHu).ne_zero
  · rw [split_form_eq_fromBlocks, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add, conjTranspose_zero]
    exact ⟨hB, hPR, hRP, trivial⟩
  · rw [det_mul]
    exact mul_ne_zero (isUnit_nonsing_inv_det _ hu).ne_zero (isUnit_nonsing_inv_det _ hPHu).ne_zero
  · rw [baseFrame₂, fromBlocks_mul_fromRows, ← Matrix.mul_assoc, e1, fromRows_mul]
    simp only [Matrix.mul_neg, Matrix.mul_one, zero_add, neg_zero, Matrix.one_mul]
    congr 1
    have hz : ζ = -(P * Pᴴ) + B := by
      rw [hP, hBd]; ext i j; simp [Matrix.sub_apply]; ring
    rw [hz, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc, hPR', Matrix.mul_one]

end AdelicSiegelSets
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
namespace AdelicSiegelSets

theorem exists_subseq_tendsto_or_tendsto_atTop (x : ℕ → ℝ) (a : ℝ) (ha : ∀ m, a ≤ x m) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ((∃ L, Tendsto (x ∘ φ) atTop (𝓝 L)) ∨ Tendsto (x ∘ φ) atTop atTop) := by
  by_cases h : ∃ B, ∃ᶠ m in atTop, x m ≤ B
  · obtain ⟨B, hB⟩ := h
    obtain ⟨φ, hφ, hφB⟩ := extraction_of_frequently_atTop hB
    obtain ⟨L, -, ψ, hψ, hL⟩ := tendsto_subseq_of_bounded (Metric.isBounded_Icc a B) (x := x ∘ φ)
      fun n => ⟨ha _, hφB n⟩
    exact ⟨φ ∘ ψ, hφ.comp hψ, Or.inl ⟨L, hL⟩⟩
  · simp only [not_exists, Filter.not_frequently, not_le] at h
    exact ⟨id, strictMono_id, Or.inr (tendsto_atTop.2 fun B => (h B).mono fun m hm => hm.le)⟩

def ConvergesOrTendsAtTop (y : ℕ → ℝ) : Prop := (∃ L, Tendsto y atTop (𝓝 L)) ∨ Tendsto y atTop atTop

theorem convergesOrTendsAtTop_comp {y : ℕ → ℝ} (h : ConvergesOrTendsAtTop y) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) : ConvergesOrTendsAtTop (y ∘ ψ) := by
  rcases h with ⟨L, hL⟩ | h
  · exact Or.inl ⟨L, hL.comp hψ.tendsto_atTop⟩
  · exact Or.inr (h.comp hψ.tendsto_atTop)

theorem subFin {ι : Type} [Fintype ι] (x : ℕ → ι → ℝ) (a : ℝ) (ha : ∀ m i, a ≤ x m i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, ConvergesOrTendsAtTop (fun n => x (φ n) i) := by
  classical
  suffices h : ∀ S : Finset ι, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i ∈ S, ConvergesOrTendsAtTop (fun n => x (φ n) i) by
    obtain ⟨φ, hφ, h⟩ := h Finset.univ
    exact ⟨φ, hφ, fun i => h i (Finset.mem_univ i)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert j S hj ih =>
    obtain ⟨φ, hφ, hS⟩ := ih
    obtain ⟨ψ, hψ, hc⟩ := exists_subseq_tendsto_or_tendsto_atTop (fun n => x (φ n) j) a (fun n => ha _ _)
    refine ⟨φ ∘ ψ, hφ.comp hψ, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hc
    · exact convergesOrTendsAtTop_comp (hS i hi) hψ

theorem zetaPt_apply (M : Matrix BlockIndex₅ BlockIndex₅ ℂ) (s : Fin IwahoriModel.Rank.r → ℝ) (i j : Fin IwahoriModel.Rank.r) :
    zetaPt M s i j = ∑ k, (-(M (Sum.inl i) (Sum.inl k) * (Real.exp (s k) : ℂ)) + M (Sum.inl i) (Sum.inr k)) *
      star (M (Sum.inl j) (Sum.inl k)) := by
  simp [zetaPt, mul_apply, toBlocks₁₁, toBlocks₁₂, conjTranspose_apply, diagonal_apply]

def sCut (c : Fin IwahoriModel.Rank.r) (s : Fin IwahoriModel.Rank.r → ℝ) : Fin IwahoriModel.Rank.r → ℝ := fun k => if k ≤ c then 0 else s k

theorem zetaPt_apply_eq_sCut (M : Matrix BlockIndex₅ BlockIndex₅ ℂ) (hT : ∀ i j : Fin IwahoriModel.Rank.r, j < i → M (Sum.inl i) (Sum.inl j) = 0)
    (c : Fin IwahoriModel.Rank.r) (s : Fin IwahoriModel.Rank.r → ℝ) (i j : Fin IwahoriModel.Rank.r) (hij : c < i ∨ c < j) :
    zetaPt M s i j = zetaPt M (sCut c s) i j := by
  rw [zetaPt_apply, zetaPt_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k ≤ c
  · rcases hij with h | h
    · rw [hT i k (lt_of_le_of_lt hk h)]; simp
    · rw [hT j k (lt_of_le_of_lt hk h)]; simp
  · simp [sCut, hk]

theorem corner_projection_mul_self (c : Fin IwahoriModel.Rank.r) : initialProjector c * initialProjector c = initialProjector c := by
  rw [initialProjector, diagonal_mul_diagonal]; congr 1; funext i; by_cases h : i ≤ c <;> simp [h]

theorem conjTranspose_corner_projection (c : Fin IwahoriModel.Rank.r) : (initialProjector c)ᴴ = initialProjector c := by
  rw [initialProjector, diagonal_conjTranspose]; congr 1; funext i; by_cases h : i ≤ c <;> simp [h]

theorem posSemidef_corner_projection (c : Fin IwahoriModel.Rank.r) : (initialProjector c).PosSemidef := by
  refine PosSemidef.diagonal fun i => ?_
  split_ifs <;> simp

theorem corner_projection_mul_of_blockTriangular {N : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ} (hN : N.BlockTriangular id) (c : Fin IwahoriModel.Rank.r) :
    initialProjector c * (N * initialProjector c) = N * initialProjector c := by
  ext k i
  simp only [initialProjector, diagonal_mul, mul_diagonal]
  by_cases hi : i ≤ c
  · by_cases hk : k ≤ c
    · simp [hi, hk]
    · simp [hi, hk, hN (lt_of_le_of_lt hi (lt_of_not_ge hk))]
  · simp [hi]

end AdelicSiegelSets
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
namespace AdelicSiegelSets

theorem continuous_zetaPt : Continuous (fun p : Matrix BlockIndex₅ BlockIndex₅ ℂ × (Fin IwahoriModel.Rank.r → ℝ) => zetaPt p.1 p.2) := by
  have e : (fun p : Matrix BlockIndex₅ BlockIndex₅ ℂ × (Fin IwahoriModel.Rank.r → ℝ) => zetaPt p.1 p.2) = fun p => fun i j =>
      ∑ k, (-(p.1 (Sum.inl i) (Sum.inl k) * (Real.exp (p.2 k) : ℂ)) + p.1 (Sum.inl i) (Sum.inr k)) *
        star (p.1 (Sum.inl j) (Sum.inl k)) := by
    funext p; funext i j; exact zetaPt_apply p.1 p.2 i j
  rw [e]
  refine continuous_pi fun i => continuous_pi fun j => continuous_finsetSum _ fun k _ => ?_
  have h1 : ∀ a b : BlockIndex₅, Continuous fun p : Matrix BlockIndex₅ BlockIndex₅ ℂ × (Fin IwahoriModel.Rank.r → ℝ) => p.1 a b := fun a b =>
    (continuous_apply b).comp ((continuous_apply a).comp continuous_fst)
  have h2 : Continuous fun p : Matrix BlockIndex₅ BlockIndex₅ ℂ × (Fin IwahoriModel.Rank.r → ℝ) => (Real.exp (p.2 k) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp ((continuous_apply k).comp continuous_snd))
  exact (((h1 _ _).mul h2).neg.add (h1 _ _)).mul (h1 _ _).star

theorem tendsto_zetaPt {Mq : ℕ → Matrix BlockIndex₅ BlockIndex₅ ℂ} {Ml : Matrix BlockIndex₅ BlockIndex₅ ℂ} {sq : ℕ → Fin IwahoriModel.Rank.r → ℝ}
    {sl : Fin IwahoriModel.Rank.r → ℝ} (hM : Tendsto Mq atTop (𝓝 Ml)) (hs : Tendsto sq atTop (𝓝 sl)) :
    Tendsto (fun n => zetaPt (Mq n) (sq n)) atTop (𝓝 (zetaPt Ml sl)) := by
  have h : Tendsto (fun p : Matrix BlockIndex₅ BlockIndex₅ ℂ × (Fin IwahoriModel.Rank.r → ℝ) => zetaPt p.1 p.2) (𝓝 (Ml, sl))
      (𝓝 (zetaPt Ml sl)) := continuous_zetaPt.tendsto _
  have h2 := h.comp (hM.prodMk_nhds hs)
  exact h2

theorem ent_tend {ι κ : Type} {f : ℕ → Matrix ι κ ℂ} {l : Matrix ι κ ℂ} (h : Tendsto f atTop (𝓝 l))
    (i : ι) (j : κ) : Tendsto (fun n => f n i j) atTop (𝓝 (l i j)) :=
  ((continuous_apply j).tendsto _).comp (((continuous_apply i).tendsto _).comp h)

theorem zetaPt_sub_conjTranspose (M : Matrix BlockIndex₅ BlockIndex₅ ℂ) (s : Fin IwahoriModel.Rank.r → ℝ) :
    zetaPt M s - (zetaPt M s)ᴴ = M.toBlocks₁₂ * M.toBlocks₁₁ᴴ - M.toBlocks₁₁ * M.toBlocks₁₂ᴴ := by
  have hd : (diagonal fun i => (Real.exp (s i) : ℂ))ᴴ = diagonal fun i => (Real.exp (s i) : ℂ) := by
    rw [diagonal_conjTranspose]; congr 1; funext i; exact Complex.conj_ofReal _
  rw [zetaPt, conjTranspose_mul, conjTranspose_add, conjTranspose_neg, conjTranspose_mul, hd,
    conjTranspose_conjTranspose, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_add, Matrix.mul_neg]
  simp only [Matrix.mul_assoc]; abel

theorem zetaPt_sub_conjTranspose_indep (M : Matrix BlockIndex₅ BlockIndex₅ ℂ) (s t : Fin IwahoriModel.Rank.r → ℝ) :
    zetaPt M s - (zetaPt M s)ᴴ = zetaPt M t - (zetaPt M t)ᴴ := by rw [zetaPt_sub_conjTranspose, zetaPt_sub_conjTranspose]

theorem bdd_of_tendsto {ι : Type} [Fintype ι] (f : ℕ → ι → ℂ) (L : ι → ℂ)
    (h : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 (L i))) : ∃ C : ℝ, ∀ n i, ‖f n i‖ ≤ C := by
  classical
  have hb : ∀ i, ∃ C : ℝ, ∀ n, ‖f n i‖ ≤ C := fun i => by
    obtain ⟨C, hC⟩ := (isBounded_iff_forall_norm_le).1 (Metric.isBounded_range_of_tendsto _ (h i))
    exact ⟨C, fun n => hC _ ⟨n, rfl⟩⟩
  choose C hC using hb
  refine ⟨∑ i, max (C i) 0, fun n i => (hC i n).trans ((le_max_left (C i) 0).trans ?_)⟩
  exact Finset.single_le_sum (f := fun i => max (C i) 0) (fun j _ => le_max_right _ _) (Finset.mem_univ i)

theorem tri_inv {P N : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ} (h : P * N = 1) (hP : P.BlockTriangular id) :
    N.BlockTriangular id := by
  let _ := invertibleOfRightInverse P N h
  rw [← inv_eq_right_inv h]; exact blockTriangular_inv_of_blockTriangular hP

theorem proj_G {N : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ} (hN : N.BlockTriangular id) (c : Fin IwahoriModel.Rank.r) :
    initialProjector c * ((N * initialProjector c) * (N * initialProjector c)ᴴ) * (initialProjector c)ᴴ = (N * initialProjector c) * (N * initialProjector c)ᴴ := by
  have e : initialProjector c * ((N * initialProjector c) * (N * initialProjector c)ᴴ) * (initialProjector c)ᴴ =
      (initialProjector c * (N * initialProjector c)) * (initialProjector c * (N * initialProjector c))ᴴ := by
    rw [conjTranspose_mul (initialProjector c) (N * initialProjector c)]; simp only [Matrix.mul_assoc]
  rw [e, corner_projection_mul_of_blockTriangular hN]

theorem top_gen {P N : ℕ → Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ} {Nl : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ}
    (hPN : ∀ n, P n * N n = 1) (hN : Tendsto N atTop (𝓝 Nl)) (hT : ∀ n, (P n).BlockTriangular id)
    (d : ℕ → Fin IwahoriModel.Rank.r → ℝ) (hd : ∀ n k, 0 < d n k) (c : Fin IwahoriModel.Rank.r)
    (hinf : ∀ k ≤ c, Tendsto (fun n => d n k) atTop atTop) (R : ℝ) :
    ∀ᶠ n in atTop, (P n * diagonal (fun k => (d n k : ℂ)) * (P n)ᴴ - (R : ℂ) • initialProjector c).PosDef := by
  have hAt : Tendsto (fun n => (N n * initialProjector c) * (N n * initialProjector c)ᴴ) atTop
      (𝓝 ((Nl * initialProjector c) * (Nl * initialProjector c)ᴴ)) := by
    have h1 : Tendsto (fun n => N n * initialProjector c) atTop (𝓝 (Nl * initialProjector c)) := hN.mul_const _
    exact h1.mul ((continuous_id.matrix_conjTranspose.tendsto _).comp h1)
  obtain ⟨C, hC⟩ := bdd_of_tendsto (ι := Fin IwahoriModel.Rank.r × Fin IwahoriModel.Rank.r)
    (fun n p => ((N n * initialProjector c) * (N n * initialProjector c)ᴴ) p.1 p.2) _ (fun p => ent_tend hAt p.1 p.2)
  have hle : ∀ n, (((Fintype.card (Fin IwahoriModel.Rank.r) * C : ℝ) : ℂ) • initialProjector c -
      (N n * initialProjector c) * (N n * initialProjector c)ᴴ).PosSemidef := fun n => by
    have h1 := (ComplexMatrixInequalities.le_of_entry_le (isHermitian_mul_conjTranspose_self (N n * initialProjector c))
      (fun i j => hC n (i, j))).mul_mul_conjTranspose_same (initialProjector c)
    rw [Matrix.mul_sub, Matrix.sub_mul, proj_G (tri_inv (hPN n) (hT n)), Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, conjTranspose_corner_projection, corner_projection_mul_self] at h1
    exact h1
  have hev : ∀ᶠ n in atTop, ∀ k, k ≤ c → |R| * (Fintype.card (Fin IwahoriModel.Rank.r) * C) + 1 ≤ d n k := by
    rw [Filter.eventually_all]; intro k
    by_cases hk : k ≤ c
    · exact (tendsto_atTop.1 (hinf k hk) _).mono fun n hn _ => hn
    · exact Filter.Eventually.of_forall fun n h => absurd h hk
  filter_upwards [hev] with n hn
  have hU : IsUnit (P n) := ⟨⟨P n, N n, hPN n, mul_eq_one_comm.1 (hPN n)⟩, rfl⟩
  have hD : (diagonal (fun k => (d n k : ℂ)) -
      ((|R| * (Fintype.card (Fin IwahoriModel.Rank.r) * C) : ℝ) : ℂ) • initialProjector c).PosDef := by
    have e : diagonal (fun k => (d n k : ℂ)) - ((|R| * (Fintype.card (Fin IwahoriModel.Rank.r) * C) : ℝ) : ℂ) • initialProjector c =
        diagonal (fun k => ((d n k - if k ≤ c then |R| * (Fintype.card (Fin IwahoriModel.Rank.r) * C) else 0 : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; by_cases hi : i ≤ c <;> simp [initialProjector, hi]
      · simp [initialProjector, diagonal_apply_ne _ hij]
    rw [e]
    refine posDef_diagonal_iff.2 fun k => ?_
    have : 0 < d n k - if k ≤ c then |R| * (Fintype.card (Fin IwahoriModel.Rank.r) * C) else 0 := by
      split_ifs with hk
      · linarith [hn k hk]
      · simpa using hd n k
    exact_mod_cast this
  have hE : (diagonal (fun k => (d n k : ℂ)) - ((|R| : ℝ) : ℂ) • ((N n * initialProjector c) * (N n * initialProjector c)ᴴ)).PosDef := by
    have h2 := hD.add_posSemidef ((hle n).smul (show (0 : ℂ) ≤ ((|R| : ℝ) : ℂ) by exact_mod_cast abs_nonneg R))
    convert h2 using 1
    push_cast; module
  have hPE := hE.mul_mul_conjTranspose_same (vecMul_injective_of_isUnit hU)
  have hPA : P n * ((N n * initialProjector c) * (N n * initialProjector c)ᴴ) * (P n)ᴴ = initialProjector c := by
    have h4 : P n * (N n * initialProjector c) = initialProjector c := by rw [← Matrix.mul_assoc, hPN n, Matrix.one_mul]
    calc _ = (P n * (N n * initialProjector c)) * (P n * (N n * initialProjector c))ᴴ := by
          rw [conjTranspose_mul (P n) (N n * initialProjector c)]; simp only [Matrix.mul_assoc]
      _ = initialProjector c := by rw [h4, conjTranspose_corner_projection, corner_projection_mul_self]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hPA] at hPE
  have h3 := hPE.add_posSemidef ((posSemidef_corner_projection c).smul
    (show (0 : ℂ) ≤ ((|R| - R : ℝ) : ℂ) by exact_mod_cast sub_nonneg.2 (le_abs_self R)))
  convert h3 using 1
  push_cast; module

end AdelicSiegelSets
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def holomorphicCoframe (Z : InfiniteFrame F) (v : InfinitePlace F → BlockIndex₅ → ℂ) : InfinitePlace F × BlockIndex₅ → ℂ
  | (w, Sum.inl r) => ((fun s => v w (Sum.inl s)) -
      ((Z w).toRows₁ * ((Z w).toRows₂)⁻¹) *ᵥ fun s => v w (Sum.inr s)) r
  | (w, Sum.inr r) => ((Z w)ᵀ *ᵥ (Sfm ℂ *ᵥ star (v w))) r
def PhiBd : Prop := ∀ (g : ℕ) (ε : Fin g ≃ InfinitePlace F × BlockIndex₅) (bL : Module.Basis (Fin g × Fin 2) ℝ (InfinitePlace F → BlockIndex₅ → ℂ)),
  ∃ κ : ℝ, 0 < κ ∧ ∀ (Z : InfiniteFrame F) (M : Matrix (Fin g) (Fin g) ℂ) (ρ : ℝ), IsNeg Z → IsUnit M.det → 0 < ρ →
    (∀ c : Fin g × Fin 2 → ℤ, c ≠ 0 →
      ρ ≤ ‖(Mᵀ)⁻¹ *ᵥ fun r => holomorphicCoframe Z (∑ k, (c k : ℝ) • bL k) (ε r)‖) →
    ‖(∏ w, ((Z w).toRows₂).det) * M.det‖ ≤ κ * ρ⁻¹ ^ g * petF Z
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace HermitianBlockCoordinates
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def blockAt (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) : Matrix BlockIndex₅ BlockIndex₅ ℂ :=
  fromBlocks 1 (-(z.toRows₁ * z.toRows₂⁻¹)) z.toRows₂ᴴ z.toRows₁ᴴ

theorem herm_eq (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) :
    zᴴ * Sfm ℂ * z = z.toRows₁ᴴ * z.toRows₂ + z.toRows₂ᴴ * z.toRows₁ := by
  conv_lhs => rw [← fromRows_toRows z]
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, Sfm, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp [add_comm]

theorem det_toRows_two_ne_zero_of_posDef (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) : z.toRows₂.det ≠ 0 := by
  intro h
  obtain ⟨x, hx0, hx⟩ := (exists_mulVec_eq_zero_iff).2 h
  have h1 := hz.dotProduct_mulVec_pos hx0
  rw [herm_eq] at h1
  have h2 : star x ⬝ᵥ (z.toRows₂ᴴ *ᵥ (z.toRows₁ *ᵥ x)) = 0 := by
    rw [dotProduct_mulVec, ← star_mulVec, hx, star_zero, zero_dotProduct]
  simp only [neg_mulVec, add_mulVec, ← mulVec_mulVec, hx, mulVec_zero, zero_add, dotProduct_neg, h2, neg_zero] at h1
  exact lt_irrefl _ h1

theorem det_blockAt_mul (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (h : z.toRows₂.det ≠ 0) :
    (blockAt z).det * z.toRows₂.det = (zᴴ * Sfm ℂ * z).det := by
  rw [blockAt, det_fromBlocks_one₁₁, ← det_mul, herm_eq]
  congr 1
  rw [mul_neg, sub_neg_eq_add, add_mul]
  simp [Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h)]

theorem norm_det_herm (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) :
    ‖(zᴴ * Sfm ℂ * z).det‖ = (-(zᴴ * Sfm ℂ * z)).det.re := by
  have hn : ‖(-(zᴴ * Sfm ℂ * z)).det‖ = ‖(zᴴ * Sfm ℂ * z).det‖ := by
    rw [det_neg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  rw [← hn]
  obtain ⟨h1, h2⟩ := Complex.lt_def.1 hz.det_pos
  have he : (-(zᴴ * Sfm ℂ * z)).det = (((-(zᴴ * Sfm ℂ * z)).det.re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simpa using h2.symm)
  rw [he, Complex.norm_real, Real.norm_of_nonneg (by simpa using h1.le)]
  simp

end HermitianBlockCoordinates
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace HermitianBlockCoordinates
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def conjHalf : (InfinitePlace F → BlockIndex₅ → ℂ) →ₗ[ℝ] (InfinitePlace F → BlockIndex₅ → ℂ) where
  toFun v w i := Sum.elim (fun s => v w (Sum.inl s)) (fun s => star (v w (Sum.inr s))) i
  map_add' x y := by funext w i; cases i <;> simp
  map_smul' c x := by funext w i; cases i <;> simp [Complex.real_smul]

theorem conjHalf_conjHalf : (conjHalf (F := F)) ∘ₗ conjHalf = LinearMap.id := by
  refine LinearMap.ext fun v => ?_
  funext w i; cases i <;> simp [conjHalf]

theorem abs_det_conjHalf : |LinearMap.det (conjHalf (F := F))| = 1 := by
  have h := congrArg LinearMap.det (conjHalf_conjHalf (F := F))
  rw [LinearMap.det_comp, LinearMap.det_id] at h
  have h2 : |LinearMap.det (conjHalf (F := F))| * |LinearMap.det (conjHalf (F := F))| = 1 := by
    rw [← abs_mul, h, abs_one]
  rcases mul_self_eq_one_iff.1 h2 with h3 | h3
  · exact h3
  · exact absurd h3 (by linarith [abs_nonneg (LinearMap.det (conjHalf (F := F)))])

def blkMap (Z : InfiniteFrame F) : (InfinitePlace F → BlockIndex₅ → ℂ) →ₗ[ℂ] (InfinitePlace F → BlockIndex₅ → ℂ) :=
  LinearMap.pi fun w => (Matrix.toLin' (blockAt (Z w)) : (BlockIndex₅ → ℂ) →ₗ[ℂ] (BlockIndex₅ → ℂ)) ∘ₗ LinearMap.proj w

theorem det_blkMap (Z : InfiniteFrame F) : LinearMap.det (blkMap Z) = ∏ w, (blockAt (Z w)).det := by
  rw [blkMap, LinearMap.det_pi]
  simp only [LinearMap.det_toLin']

def coLin (Z : InfiniteFrame F) : (InfinitePlace F → BlockIndex₅ → ℂ) →ₗ[ℝ] (InfinitePlace F → BlockIndex₅ → ℂ) :=
  conjHalf ∘ₗ (blkMap Z).restrictScalars ℝ

theorem coLin_apply (Z : InfiniteFrame F) (v : InfinitePlace F → BlockIndex₅ → ℂ) (w : InfinitePlace F) (i : BlockIndex₅) :
    coLin Z v w i = holomorphicCoframe Z v (w, i) := by
  cases i with
  | inl s =>
    simp [coLin, conjHalf, blkMap, blockAt, holomorphicCoframe, fromBlocks_mulVec, sub_eq_add_neg, Function.comp_def,
      neg_mulVec]
  | inr s =>
    simp [coLin, conjHalf, blkMap, blockAt, holomorphicCoframe, Sfm, mulVec, dotProduct,
      Fintype.sum_sum_type, mul_comm, add_comm, one_apply]

end HermitianBlockCoordinates
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace HermitianBlockCoordinates
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem abs_det_coLin (Z : InfiniteFrame F) :
    |LinearMap.det (coLin Z)| = ‖∏ w, (blockAt (Z w)).det‖ ^ 2 := by
  rw [coLin, LinearMap.det_comp, LinearMap.det_restrictScalars, Algebra.norm_complex_apply, det_blkMap,
    abs_mul, abs_det_conjHalf, one_mul, Complex.normSq_eq_norm_sq, abs_of_nonneg (by positivity)]

theorem norm_blk_mul (Z : InfiniteFrame F) (hZ : IsNeg Z) :
    ‖∏ w, (blockAt (Z w)).det‖ * ‖∏ w, (Z w).toRows₂.det‖ = petF Z := by
  rw [← norm_mul, ← Finset.prod_mul_distrib, norm_prod, petF]
  exact Finset.prod_congr rfl fun w _ => by
    rw [det_blockAt_mul _ (det_toRows_two_ne_zero_of_posDef _ (hZ w)), norm_det_herm _ (hZ w)]

theorem peterssonFactor_pos₃ (Z : InfiniteFrame F) (hZ : IsNeg Z) : 0 < petF Z :=
  Finset.prod_pos fun w _ => (Complex.lt_def.1 (hZ w).det_pos).1

def flattenPlaceCoordinates {g : ℕ} (ε : Fin g ≃ InfinitePlace F × BlockIndex₅) : (InfinitePlace F → BlockIndex₅ → ℂ) ≃ₗ[ℝ] (Fin g → ℂ) where
  toFun v r := v (ε r).1 (ε r).2
  invFun u w i := u (ε.symm (w, i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by funext w i; simp
  right_inv u := by funext r; simp

def invMap {g : ℕ} (M : Matrix (Fin g) (Fin g) ℂ) : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) :=
  ((Matrix.toLin' (Mᵀ)⁻¹ : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ))).restrictScalars ℝ

theorem abs_det_invMap {g : ℕ} (M : Matrix (Fin g) (Fin g) ℂ) :
    |LinearMap.det (invMap M)| = (‖M.det‖ ^ 2)⁻¹ := by
  rw [invMap, LinearMap.det_restrictScalars, Algebra.norm_complex_apply, LinearMap.det_toLin',
    det_nonsing_inv, det_transpose, Ring.inverse_eq_inv', Complex.normSq_inv, Complex.normSq_eq_norm_sq,
    abs_of_nonneg (by positivity)]

def tMap {g : ℕ} (ε : Fin g ≃ InfinitePlace F × BlockIndex₅) (M : Matrix (Fin g) (Fin g) ℂ) (Z : InfiniteFrame F) :
    (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) :=
  invMap M ∘ₗ ((flattenPlaceCoordinates ε : (InfinitePlace F → BlockIndex₅ → ℂ) →ₗ[ℝ] (Fin g → ℂ)) ∘ₗ coLin Z ∘ₗ
    ((flattenPlaceCoordinates ε).symm : (Fin g → ℂ) →ₗ[ℝ] (InfinitePlace F → BlockIndex₅ → ℂ)))

theorem tMap_flat {g : ℕ} (ε : Fin g ≃ InfinitePlace F × BlockIndex₅) (M : Matrix (Fin g) (Fin g) ℂ) (Z : InfiniteFrame F)
    (v : InfinitePlace F → BlockIndex₅ → ℂ) : tMap ε M Z (flattenPlaceCoordinates ε v) = (Mᵀ)⁻¹ *ᵥ fun r => holomorphicCoframe Z v (ε r) := by
  simp [tMap, invMap, flattenPlaceCoordinates, coLin_apply]

theorem abs_det_tMap {g : ℕ} (ε : Fin g ≃ InfinitePlace F × BlockIndex₅) (M : Matrix (Fin g) (Fin g) ℂ) (Z : InfiniteFrame F) :
    |LinearMap.det (tMap ε M Z)| = (‖M.det‖ ^ 2)⁻¹ * ‖∏ w, (blockAt (Z w)).det‖ ^ 2 := by
  rw [tMap, LinearMap.det_comp, LinearMap.det_conj, abs_mul, abs_det_invMap M, abs_det_coLin]

end HermitianBlockCoordinates
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification (minkCov realBasis)
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
open HermitianBlockCoordinates in
theorem phiBd : PhiBd (F := F) := by
  intro g ε bL
  obtain ⟨κ, hκ, hMk⟩ := minkCov g
  set c := (realBasis g).det (fun k => flattenPlaceCoordinates ε (bL k)) with hc
  have hc0 : c ≠ 0 := by
    have hu := ((realBasis g).is_basis_iff_det (v := ⇑(bL.map (flattenPlaceCoordinates ε)))).1
      ⟨(bL.map (flattenPlaceCoordinates ε)).linearIndependent, (bL.map (flattenPlaceCoordinates ε)).span_eq⟩
    have he : ⇑(bL.map (flattenPlaceCoordinates ε)) = fun k => flattenPlaceCoordinates ε (bL k) := by funext k; simp
    rw [he] at hu
    exact hu.ne_zero
  refine ⟨Real.sqrt (|c| / κ), Real.sqrt_pos.2 (div_pos (abs_pos.2 hc0) hκ), ?_⟩
  intro Z M ρ hZ hMu hρ hmin
  set w : Fin g × Fin 2 → (Fin g → ℂ) := fun k => tMap ε M Z (flattenPlaceCoordinates ε (bL k)) with hw
  have hdet : |(realBasis g).det w| = (‖M.det‖ ^ 2)⁻¹ * ‖∏ v, (blockAt (Z v)).det‖ ^ 2 * |c| := by
    have := (realBasis g).det_comp (tMap ε M Z) (fun k => flattenPlaceCoordinates ε (bL k))
    rw [hw]
    change |(realBasis g).det (tMap ε M Z ∘ fun k => flattenPlaceCoordinates ε (bL k))| = _
    rw [this, abs_mul, abs_det_tMap]
  have hd0 : ‖∏ v, (blockAt (Z v)).det‖ ≠ 0 := by
    intro h0
    have := norm_blk_mul Z hZ
    rw [h0, zero_mul] at this
    exact (peterssonFactor_pos₃ Z hZ).ne this
  have ha : 0 < ‖M.det‖ := norm_pos_iff.2 hMu.ne_zero
  have hli : LinearIndependent ℝ w := by
    have hu : IsUnit ((realBasis g).det w) := by
      refine isUnit_iff_ne_zero.2 fun h0 => ?_
      rw [h0, abs_zero] at hdet
      have : 0 < (‖M.det‖ ^ 2)⁻¹ * ‖∏ v, (blockAt (Z v)).det‖ ^ 2 * |c| := by
        have := abs_pos.2 hc0
        have := pow_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0)) 2
        positivity
      linarith
    exact (((realBasis g).is_basis_iff_det).2 hu).1
  have hmin' : ∀ c' : Fin g × Fin 2 → ℤ, c' ≠ 0 → ρ ≤ ‖∑ k, (c' k : ℂ) • w k‖ := by
    intro c' hc'
    have h1 := hmin c' hc'
    have h2 : ∑ k, (c' k : ℂ) • w k = tMap ε M Z (flattenPlaceCoordinates ε (∑ k, (c' k : ℝ) • bL k)) := by
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, map_smul, hw]
      funext r
      simp
    rw [h2, tMap_flat]
    exact h1
  have hK := hMk w ρ hli hρ hmin'
  rw [hdet] at hK
  have hp := norm_blk_mul Z hZ
  have hpet := peterssonFactor_pos₃ Z hZ
  have hcpos : 0 < |c| := abs_pos.2 hc0
  have hr : 0 < ρ ^ g := pow_pos hρ g
  rw [pow_mul'] at hK
  set d := ‖∏ v, (blockAt (Z v)).det‖
  set b := ‖∏ v, (Z v).toRows₂.det‖
  set a := ‖M.det‖
  rw [norm_mul]
  have h1 : κ * (ρ ^ g) ^ 2 * a ^ 2 ≤ d ^ 2 * |c| := by
    have ha2 : 0 < a ^ 2 := by positivity
    calc κ * (ρ ^ g) ^ 2 * a ^ 2 ≤ (a ^ 2)⁻¹ * d ^ 2 * |c| * a ^ 2 := mul_le_mul_of_nonneg_right hK ha2.le
      _ = d ^ 2 * |c| := by field_simp
  have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg b)
  have hY : 0 ≤ √(|c| / κ) * ρ⁻¹ ^ g * petF Z := by positivity
  refine (sq_le_sq₀ (by positivity) hY).1 ?_
  have key : (√(|c| / κ) * ρ⁻¹ ^ g * petF Z) ^ 2 = |c| * d ^ 2 * b ^ 2 / (κ * (ρ ^ g) ^ 2) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hcpos.le hκ.le), inv_pow, ← hp]
    field_simp
  rw [key, le_div_iff₀ (by positivity)]
  nlinarith [h2]
end UnitaryCusps
end
end
