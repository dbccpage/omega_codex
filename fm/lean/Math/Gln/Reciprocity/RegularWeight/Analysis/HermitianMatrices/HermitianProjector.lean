import Gln.Reciprocity.RegularWeight.Analysis.HermitianMatrices.MatrixInequalities
import Gln.ForMathlib.Compatibility.ShortNames
section
set_option linter.unusedSectionVars false
open Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps
namespace SeriesBoundaryLimits
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem posSemidef_real_smul {A : Matrix ι ι ℂ} (h : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t) : ((t : ℂ) • A).PosSemidef :=
  h.smul (by exact_mod_cast ht)

theorem posSemidef_conj_of_hermitian {A P : Matrix ι ι ℂ} (h : A.PosSemidef) (hP : Pᴴ = P) : (P * A * P).PosSemidef := by
  have := h.conjTranspose_mul_mul_same P
  rwa [hP] at this

theorem block_low {Y P Q : Matrix ι ι ℂ} (hY : Yᴴ = Y) (hP : Pᴴ = P) (hQ : Qᴴ = Q) (hPQ : P + Q = 1)
    (hPP : P * P = P) (hQQ : Q * Q = Q) {c D R : ℝ} (hc : 0 < c)
    (h1 : (Y - ((R + c + D / c : ℝ) : ℂ) • P).PosSemidef)
    (h2 : (Q * Y * Q - ((2 * c : ℝ) : ℂ) • Q).PosSemidef)
    (h3 : ((D : ℂ) • (1 : Matrix ι ι ℂ) - (P * Y * Q) * (P * Y * Q)ᴴ).PosSemidef) :
    (Y - (R : ℂ) • P - (c : ℂ) • 1).PosSemidef := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hXH : (P * Y * Q)ᴴ = Q * Y * P := by
    rw [conjTranspose_mul, conjTranspose_mul, hY, hP, hQ, Matrix.mul_assoc]
  have eY : Y = P * Y * P + P * Y * Q + (P * Y * Q)ᴴ + Q * Y * Q := by
    rw [hXH]
    calc Y = (P + Q) * Y * (P + Q) := by rw [hPQ]; simp
      _ = _ := by noncomm_ring
  have hXQ : P * Y * Q * Q = P * Y * Q := by rw [Matrix.mul_assoc, hQQ]
  have hPX : P * (P * Y * Q) = P * Y * Q := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP]
  generalize P * Y * Q = X at h3 eY hXQ hPX
  have hQX : Q * Xᴴ = Xᴴ := by
    have := congrArg conjTranspose hXQ
    rwa [conjTranspose_mul, hQ] at this
  have hXP : Xᴴ * P = Xᴴ := by
    have := congrArg conjTranspose hPX
    rwa [conjTranspose_mul, hP] at this
  have a1 := posSemidef_conj_of_hermitian h1 hP
  have a3 := posSemidef_real_smul (posSemidef_conj_of_hermitian h3 hP) (inv_pos.2 hc).le
  have a4 := posSemidef_real_smul (posSemidef_conjTranspose_mul_self ((c : ℂ) • Q + Xᴴ)) (inv_pos.2 hc).le
  have e1 : P * (Y - ((R + c + D / c : ℝ) : ℂ) • P) * P = P * Y * P - ((R + c + D / c : ℝ) : ℂ) • P := by
    simp [Matrix.mul_sub, Matrix.sub_mul, hPP]
  have e3 : P * ((D : ℂ) • (1 : Matrix ι ι ℂ) - X * Xᴴ) * P = (D : ℂ) • P - X * Xᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, hPX, Matrix.mul_assoc X, hXP]
    simp [hPP]
  have e4 : ((c : ℂ) • Q + Xᴴ)ᴴ * ((c : ℂ) • Q + Xᴴ) =
      (c : ℂ) • (c : ℂ) • Q + (c : ℂ) • Xᴴ + (c : ℂ) • X + X * Xᴴ := by
    rw [conjTranspose_add, conjTranspose_smul, hQ, conjTranspose_conjTranspose]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hQQ, hQX, hXQ,
      Complex.star_def, Complex.conj_ofReal, smul_add]
    abel
  rw [e1] at a1
  rw [e3] at a3
  rw [e4] at a4
  have a := ((a1.add h2).add a3).add a4
  convert a using 1
  generalize P * Y * P = U at eY
  generalize Q * Y * Q = V at eY
  rw [eY, ← hPQ]
  push_cast
  match_scalars <;> field_simp <;> ring

theorem eq_zero_of_neg {A : Matrix ι ι ℂ} (h : (-(Aᴴ * A)).PosSemidef) : A = 0 := by
  have h0 := posSemidef_conjTranspose_mul_self A
  have ht := h0.trace_nonneg
  have ht' := h.trace_nonneg
  rw [trace_neg] at ht'
  have : (Aᴴ * A).trace = 0 := le_antisymm (neg_nonneg.1 ht') ht
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 this

theorem hermitian_posSemidef_add_conjTranspose_of_sub {N : Matrix ι ι ℂ} (h : (N + Nᴴ - (2 : ℂ) • (Nᴴ * N)).PosSemidef) : (N + Nᴴ).PosSemidef := by
  have := h.add (posSemidef_real_smul (posSemidef_conjTranspose_mul_self N) (t := 2) (by norm_num))
  simpa using this

theorem det_grow {N P : Matrix ι ι ℂ} (hP : Pᴴ = P) (hPP : P * P = P)
    (h : (N + Nᴴ - (2 : ℂ) • (Nᴴ * N)).PosSemidef) (hN : N * P ≠ 0) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ t : ℝ, 0 ≤ t → 1 + t * τ ≤ ‖(1 + (t : ℂ) • (P * N)).det‖ := by
  have hH := posSemidef_conj_of_hermitian (hermitian_posSemidef_add_conjTranspose_of_sub h) hP
  set G := P * (N + Nᴴ) * P with hG
  have hτ : 0 < G.trace.re := by
    by_contra hle
    have hG0 : G = 0 := by
      ext i j
      have := ComplexMatrixInequalities.entry_le_trace hH i j
      exact norm_le_zero_iff.1 (this.trans (not_lt.1 hle))
    apply hN
    apply eq_zero_of_neg
    have a := posSemidef_real_smul (posSemidef_conj_of_hermitian h hP) (t := 2⁻¹) (by norm_num)
    rw [Matrix.mul_sub, Matrix.sub_mul, ← hG, hG0] at a
    convert a using 1
    rw [conjTranspose_mul, hP]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, zero_sub, smul_neg, smul_smul]
    norm_num
  refine ⟨G.trace.re / 2, by positivity, fun t ht => ?_⟩
  have e0 : (1 + (t : ℂ) • (P * N)).det = (1 + (t : ℂ) • (P * N * P)).det := by
    have a := Matrix.det_one_add_mul_comm P ((t : ℂ) • (P * N))
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, hPP, Matrix.smul_mul] at a
    exact a
  have e1 : (1 + (t : ℂ) • (P * N * P)) + (1 + (t : ℂ) • (P * N * P))ᴴ = (2 : ℂ) • (1 + ((t / 2 : ℝ) : ℂ) • G) := by
    simp only [conjTranspose_add, conjTranspose_one, conjTranspose_smul, conjTranspose_mul, hP, hG,
      Complex.star_def, Complex.conj_ofReal, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    push_cast
    match_scalars <;> ring
  have hp := posSemidef_real_smul hH (t := t / 2) (by positivity)
  have a1 := ComplexMatrixInequalities.det_herm_le (A := 1 + (t : ℂ) • (P * N * P)) (by
    rw [e1]; exact_mod_cast posSemidef_real_smul (PosSemidef.one.add hp) (t := 2) (by norm_num))
  have a2 := ComplexMatrixInequalities.one_add_trace hp
  rw [e1, smul_smul] at a1
  rw [trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at a2
  rw [e0]
  norm_num at a1 a2 ⊢
  linarith

theorem left_zero {N P : Matrix ι ι ℂ} (hP : Pᴴ = P)
    (h : (N + Nᴴ).PosSemidef) (hN : N * P = 0) : P * N = 0 := by
  have hN' : P * Nᴴ = 0 := by
    have := congrArg conjTranspose hN
    rwa [conjTranspose_mul, hP, conjTranspose_zero] at this
  have h0 : Pᴴ * (N + Nᴴ) * P = 0 := by
    rw [hP, Matrix.mul_add, hN', add_zero, Matrix.mul_assoc, hN, Matrix.mul_zero]
  have h1 : (N + Nᴴ) * P = 0 := by
    ext i j
    have hq : star (fun a => P a j) ⬝ᵥ ((N + Nᴴ) *ᵥ fun a => P a j) = 0 := by
      have := congrFun (congrFun h0 j) j
      rw [Matrix.mul_assoc] at this
      simpa [Matrix.mul_apply, dotProduct, mulVec] using this
    have := congrFun ((h.dotProduct_mulVec_zero_iff).1 hq) i
    simpa [Matrix.mul_apply, dotProduct, mulVec] using this
  rw [Matrix.add_mul, hN, zero_add] at h1
  have := congrArg conjTranspose h1
  rwa [conjTranspose_mul, hP, conjTranspose_zero, conjTranspose_conjTranspose] at this

theorem det_block {N Q : Matrix ι ι ℂ} (h1 : N * Q = N) (h2 : Q * N = N) (ζ : Matrix ι ι ℂ) :
    (1 - N - ζ * N).det = (1 - N - (Q * ζ * Q) * N).det := by
  have a := Matrix.det_one_sub_mul_comm ((1 + ζ) * N) Q
  rw [Matrix.mul_assoc, h1] at a
  have e1 : 1 - N - ζ * N = 1 - (1 + ζ) * N := by noncomm_ring
  have e2 : 1 - N - (Q * ζ * Q) * N = 1 - Q * ((1 + ζ) * N) := by
    rw [Matrix.mul_assoc, h2, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, h2, Matrix.mul_assoc]
    abel
  rw [e1, e2, a]

end SeriesBoundaryLimits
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
namespace SeriesBoundaryLimits
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def upperCoordInclusion (c : Fin IwahoriModel.Rank.r) : Matrix (Fin IwahoriModel.Rank.r) (BIx c) ℂ :=
  (1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ).submatrix id Subtype.val

theorem inc_sub (c : Fin IwahoriModel.Rank.r) (A : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) :
    (upperCoordInclusion c)ᴴ * A * upperCoordInclusion c = A.submatrix Subtype.val Subtype.val := by
  ext i j
  simp [upperCoordInclusion, Matrix.mul_apply, one_apply, apply_ite]

theorem inc_mul (c : Fin IwahoriModel.Rank.r) : upperCoordInclusion c * (upperCoordInclusion c)ᴴ = 1 - initialProjector c := by
  ext i j
  simp only [upperCoordInclusion, Matrix.mul_apply, submatrix_apply, conjTranspose_apply, initialProjector, Matrix.sub_apply,
    diagonal_apply]
  by_cases h : c < i
  · rw [Finset.sum_eq_single (⟨i, h⟩ : BIx c)]
    · by_cases hij : i = j
      · subst hij; simp [one_apply, not_le.2 h]
      · simp [one_apply, hij, Ne.symm hij]
    · intro b _ hb
      have : i ≠ b.1 := fun e => hb (Subtype.ext e.symm)
      simp [one_apply, this]
    · simp
  · rw [Finset.sum_eq_zero]
    · by_cases hij : i = j
      · subst hij; simp [not_lt.1 h]
      · simp [one_apply, hij]
    · intro b _
      have : i ≠ b.1 := fun e => h (e ▸ b.2)
      simp [one_apply, this]

theorem proj_herm (c : Fin IwahoriModel.Rank.r) : (initialProjector c)ᴴ = initialProjector c := by
  unfold initialProjector
  rw [diagonal_conjTranspose]
  congr 1
  funext i
  simp [apply_ite]

theorem proj_idem (c : Fin IwahoriModel.Rank.r) : initialProjector c * initialProjector c = initialProjector c := by
  unfold initialProjector
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  split_ifs <;> simp

theorem projC_posSemidef_hermitian (c : Fin IwahoriModel.Rank.r) : (initialProjector c).PosSemidef := by
  have := posSemidef_conjTranspose_mul_self (initialProjector c)
  rwa [proj_herm, proj_idem] at this

theorem one_sub_projC_conj_eq_submatrix (c : Fin IwahoriModel.Rank.r) (A : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) :
    (1 - initialProjector c) * A * (1 - initialProjector c) =
      upperCoordInclusion c * (A.submatrix Subtype.val Subtype.val : Matrix (BIx c) (BIx c) ℂ) * (upperCoordInclusion c)ᴴ := by
  rw [← inc_mul, ← inc_sub]
  simp only [Matrix.mul_assoc]

theorem mixed_entry (c : Fin IwahoriModel.Rank.r) (A : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i j, c < j → ‖A i j‖ ≤ C) (i j) : ‖(initialProjector c * A * (1 - initialProjector c)) i j‖ ≤ C := by
  have e : 1 - initialProjector c = diagonal fun i => if i ≤ c then 0 else 1 := by
    unfold initialProjector
    rw [← diagonal_one, diagonal_sub]
    congr 1
    funext i
    split_ifs <;> simp
  rw [e, initialProjector, mul_diagonal, diagonal_mul]
  by_cases hj : j ≤ c
  · simpa [hj] using hC
  · by_cases hi : i ≤ c
    · simpa [hi, hj] using h i j (not_le.1 hj)
    · simpa [hi] using hC

theorem reg_place {ζ : ℕ → PlacewiseMatrix F} {δ : CuspBoundaryDatum F} (h : IsStandardBoundarySequence ζ δ) (w : InfinitePlace F) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℝ, ∀ᶠ m in atTop,
      (-(ζ m w + (ζ m w)ᴴ) - (R : ℂ) • initialProjector δ.1 - (c : ℂ) • 1).PosSemidef := by
  obtain ⟨C, hC⟩ := h.bdd
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 w δ.1 δ.1).1
  obtain ⟨c, hc, hev⟩ := ComplexMatrixInequalities.eventually_low (l := atTop)
    (A := fun m => (-(ζ m w + (ζ m w)ᴴ)).submatrix (Subtype.val : BIx δ.1 → _) Subtype.val) (h.neg w)
    (fun m => (h.dom m w).1.submatrix _) (fun i j => by
      simp only [submatrix_apply, Matrix.neg_apply, Matrix.add_apply, conjTranspose_apply]
      exact ((h.lim w i j).add (h.lim w j i).star).neg)
  set n : ℝ := (Fintype.card (Fin IwahoriModel.Rank.r) : ℝ)
  refine ⟨c / 2, by positivity, fun R => ?_⟩
  filter_upwards [hev, h.top w (R + c / 2 + (n * (n * ((2 * C) * (2 * C)))) / (c / 2))] with m h2 h1
  have hP := proj_herm δ.1
  have hPP := proj_idem δ.1
  refine block_low (Q := 1 - initialProjector δ.1) (h.dom m w).1 hP (by rw [conjTranspose_sub, hP, conjTranspose_one])
    (by abel) hPP (by simp [Matrix.mul_sub, Matrix.sub_mul, hPP]) (by positivity) h1.posSemidef ?_ ?_
  · have a := h2.posSemidef.mul_mul_conjTranspose_same (upperCoordInclusion δ.1)
    rw [Matrix.mul_sub, Matrix.sub_mul, ← one_sub_projC_conj_eq_submatrix, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      inc_mul] at a
    rw [show 2 * (c / 2) = c by ring]
    exact a
  · refine ComplexMatrixInequalities.le_of_entry_le (isHermitian_mul_conjTranspose_self _) fun i j => ?_
    have hX := mixed_entry δ.1 (-(ζ m w + (ζ m w)ᴴ)) (C := 2 * C) (by positivity) (fun i j hj => by
      simp only [Matrix.neg_apply, Matrix.add_apply, conjTranspose_apply, norm_neg]
      refine (norm_add_le _ _).trans ?_
      rw [norm_star]
      linarith [(hC m w i j).2 (Or.inr hj), (hC m w j i).2 (Or.inl hj)])
    generalize initialProjector δ.1 * -(ζ m w + (ζ m w)ᴴ) * (1 - initialProjector δ.1) = X at hX
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ ((2 * C) * (2 * C)) fun a _ => ?_).trans ?_
    · rw [norm_mul, conjTranspose_apply, norm_star]
      exact mul_le_mul (hX _ _) (hX _ _) (norm_nonneg _) (by positivity)
    · simp [n]

theorem eventually_posSemidef_of_std_boundary_seq {ζ : ℕ → PlacewiseMatrix F} {δ : CuspBoundaryDatum F} (h : IsStandardBoundarySequence ζ δ) : ∃ c C : ℝ, 0 < c ∧ ∀ R : ℝ, ∀ᶠ m in atTop, ∀ w,
    (-(ζ m w + (ζ m w)ᴴ) - (R : ℂ) • initialProjector δ.1 - (c : ℂ) • 1).PosSemidef ∧
      ∀ i j, ‖(ζ m w - (ζ m w)ᴴ) i j‖ ≤ C := by
  choose c hc hev using reg_place h
  obtain ⟨w₀, hw₀⟩ := Finite.exists_min c
  obtain ⟨C, hC⟩ := h.bdd
  refine ⟨c w₀, C, hc w₀, fun R => ?_⟩
  filter_upwards [Filter.eventually_all.2 fun w => hev w R] with m hm w
  refine ⟨?_, fun i j => (hC m w i j).1⟩
  have a := (hm w).add (posSemidef_real_smul PosSemidef.one (sub_nonneg.2 (hw₀ w)))
  convert a using 1
  push_cast
  module

theorem std_reg {ζ : ℕ → PlacewiseMatrix F} {δ : CuspBoundaryDatum F} (h : IsStandardBoundarySequence ζ δ) : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ m in atTop, ∀ w,
    (-(ζ m w + (ζ m w)ᴴ) - (c : ℂ) • 1).PosSemidef ∧ ∀ i j, ‖(ζ m w - (ζ m w)ᴴ) i j‖ ≤ C := by
  obtain ⟨c, C, hc, hev⟩ := eventually_posSemidef_of_std_boundary_seq h
  refine ⟨c, C, hc, ?_⟩
  filter_upwards [hev 0] with m hm w
  simpa using hm w

end SeriesBoundaryLimits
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
namespace MonodromySchwarzBound
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def IsUniM (T : Matrix BlockIndex₅ BlockIndex₅ F) : Prop := (T.map (cmConjugation F))ᵀ * Sfm F * T = Sfm F

theorem int_small (x : 𝓞 F) (h : ∀ w : InfinitePlace F, w (x : F) < 1) : x = 0 := by
  by_contra hx
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  have := NumberField.InfinitePlace.one_le_of_lt_one (w := w) hx (fun z _ => h z)
  exact absurd (h w) (not_lt.mpr this)

def SchwarzMatrixBall (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (Zf : ℂ → InfiniteFrame F) (c : ℝ) (T : Matrix BlockIndex₅ BlockIndex₅ F), IsUniM T → IsArc Zf c T →
    ∀ u : ℂ, c + 1 ≤ u.im → ∀ w : InfinitePlace F,
      ‖w.embedding (trace T) - ((2 * IwahoriModel.Rank.r : ℕ) : ℂ)‖ ≤ 4 * IwahoriModel.Rank.r + (C₁ / (u.im - c)) ^ 2 ∧
      (trace T = ((2 * IwahoriModel.Rank.r : ℕ) : F) → ∀ v : BlockIndex₅ → ℂ,
        majorantNormSq (Zf u w) ((T - 1).map w.embedding *ᵥ v) ≤ (C₁ / (u.im - c)) ^ 2 * majorantNormSq (Zf u w) v)

def PTrInt (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Λ : Submodule (𝓞 F) (BlockIndex₅ → F)) (M : Matrix BlockIndex₅ BlockIndex₅ F), Λ.FG →
    Submodule.span F (Λ : Set (BlockIndex₅ → F)) = ⊤ → (∀ v ∈ Λ, M *ᵥ v ∈ Λ) → IsIntegral ℤ (trace M)

def SquareZeroLogMonodromy (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Zf : ℂ → InfiniteFrame F) (c : ℝ) (T : Matrix BlockIndex₅ BlockIndex₅ F), IsUniM T → IsArc Zf c T → ∀ C₁ : ℝ,
    (∀ u : ℂ, c + 1 ≤ u.im → ∀ (w : InfinitePlace F) (v : BlockIndex₅ → ℂ),
      majorantNormSq (Zf u w) ((T - 1).map w.embedding *ᵥ v) ≤ (C₁ / (u.im - c)) ^ 2 * majorantNormSq (Zf u w) v) →
    (T - 1) * (T - 1) = 0

def UnipotentMonodromyPositivity (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Zf : ℂ → InfiniteFrame F) (c : ℝ) (T : Matrix BlockIndex₅ BlockIndex₅ F), IsUniM T → IsArc Zf c T → T ≠ 1 →
    (T - 1) * (T - 1) = 0 → ∀ s : ℂ, 0 ≤ s.im → ∀ Z, IsNeg Z → IsNeg (complexFrameAction (placewiseUnipotent (T - 1) s) Z)

def TrivialMonodromyRemovable (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Zf : ℂ → InfiniteFrame F) (c : ℝ), IsArc Zf c 1 → ∃ (Z₀ : InfiniteFrame F) (h : ℂ → PlacewiseMatrix F), IsNeg Z₀ ∧
    (∀ u, placeDetProduct (h u) ≠ 0) ∧ Tendsto (fun u => changeFrame₂ (Zf u) (h u)) (Filter.comap Complex.im atTop) (𝓝 Z₀)

theorem tr_four (hI : PTrInt F) {Γ : Subgroup (GL BlockIndex₅ F)} {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)} {n : ℕ}
    (hA : Arith Γ Λ n) (γ : Γ) (hsm : ∀ w : InfinitePlace F, ‖w.embedding (trace γ.1.val) - ((2 * IwahoriModel.Rank.r : ℕ) : ℂ)‖ < n) :
    trace γ.1.val = ((2 * IwahoriModel.Rank.r : ℕ) : F) := by
  have hn : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hA.ten; omega)
  set M : Matrix BlockIndex₅ BlockIndex₅ F := (n : F)⁻¹ • (γ.1.val - 1) with hM
  have hmap : ∀ v ∈ Λ, M *ᵥ v ∈ Λ := by
    intro v hv
    obtain ⟨v', hv', he⟩ := hA.lev γ.1 γ.2 v hv
    have : M *ᵥ v = v' := by
      rw [hM, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, he,
        ← Nat.cast_smul_eq_nsmul F, inv_smul_smul₀ hn]
    rw [this]; exact hv'
  have hint := hI Λ M hA.fg hA.span hmap
  have htr : trace M = (n : F)⁻¹ * (trace γ.1.val - ((2 * IwahoriModel.Rank.r : ℕ) : F)) := by
    rw [hM, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one]
    simp [two_mul]
  let x : 𝓞 F := ⟨trace M, (mem_integralClosure_iff ℤ F).mpr hint⟩
  have hx : x = 0 := by
    apply int_small
    intro w
    rw [← NumberField.InfinitePlace.norm_embedding_eq]
    show ‖w.embedding (trace M)‖ < 1
    rw [htr, map_mul, map_inv₀, map_natCast, norm_mul, norm_inv, Complex.norm_natCast]
    have hnpos : (0 : ℝ) < n := by have := hA.ten; exact_mod_cast (show 0 < n by omega)
    rw [inv_mul_lt_iff₀ hnpos, mul_one, map_sub, map_natCast]
    exact hsm w
  have h0 : trace M = 0 := by
    have := congrArg (fun y : 𝓞 F => (y : F)) hx
    simpa [x] using this
  rw [htr] at h0
  have := (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hn)
  exact sub_eq_zero.mp this

theorem disc_monodromy_of_positivity (hS : SchwarzMatrixBall F) (hI : PTrInt F) (hN : SquareZeroLogMonodromy F) (hP : UnipotentMonodromyPositivity F) (hT : TrivialMonodromyRemovable F) : DiscMonodromyDichotomy F := by
  obtain ⟨C₁, hC₁, hS⟩ := hS
  refine ⟨C₁, hC₁, fun Γ Λ n hA Zf c γ harc => ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
  · have h1' : γ.1.val = 1 := by rw [h1]; rfl
    rw [h1'] at harc
    exact hT Zf c harc
  · have hU : IsUniM γ.1.val := hA.uni γ.1 γ.2
    have hne : γ.1.val ≠ 1 := by
      intro h; apply h1; apply Subtype.ext; exact Units.ext h
    set u : ℂ := ((c + 1 + C₁ : ℝ) : ℂ) * Complex.I with hu
    have huim : u.im = c + 1 + C₁ := by simp [hu]
    have hsm : ∀ w : InfinitePlace F, ‖w.embedding (trace γ.1.val) - ((2 * IwahoriModel.Rank.r : ℕ) : ℂ)‖ < n := by
      intro w
      have h := (hS Zf c _ hU harc u (by rw [huim]; linarith) w).1
      have hr : (C₁ / (u.im - c)) ^ 2 < 1 := by
        rw [huim, show c + 1 + C₁ - c = 1 + C₁ by ring]
        have : C₁ / (1 + C₁) < 1 := by rw [div_lt_one (by linarith)]; linarith
        have h0 : 0 ≤ C₁ / (1 + C₁) := div_nonneg hC₁.le (by linarith)
        nlinarith
      have hn : 4 * (IwahoriModel.Rank.r : ℝ) + 2 ≤ n := by exact_mod_cast hA.big
      linarith
    have htr := tr_four hI hA γ hsm
    have hb := fun u hu w v => (hS Zf c _ hU harc u hu w).2 htr v
    have hnil := hN Zf c _ hU harc C₁ hb
    exact ⟨⟨sub_ne_zero.mpr hne, hnil, hP Zf c _ hU harc hne hnil⟩, hb⟩

end MonodromySchwarzBound
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology Polynomial
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace MonodromySchwarzBound
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem aeval_mulVec_eig {K : Type} [Field K] (A : Matrix BlockIndex₅ BlockIndex₅ K) (v : BlockIndex₅ → K) (μ : K)
    (h : A *ᵥ v = μ • v) (q : ℤ[X]) : aeval A q *ᵥ v = aeval μ q • v := by
  induction q using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [Matrix.add_mulVec, hp, hq, add_smul]
  | monomial k a ih =>
    have e : (C a * X ^ (k + 1) : ℤ[X]) = (C a * X ^ k) * X := by ring
    rw [e, map_mul (aeval A) (C a * X ^ k) X, map_mul (aeval μ) (C a * X ^ k) X, aeval_X, aeval_X,
      ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, mul_comm]

omit [NumberField F] [IsCMField F] in
theorem aeval_restrict (Λ : Submodule ℤ (BlockIndex₅ → F)) (M : Matrix BlockIndex₅ BlockIndex₅ F) (hM : ∀ v ∈ Λ, M *ᵥ v ∈ Λ)
    (q : ℤ[X]) (v : Λ) :
    ((aeval (((M.mulVecLin.restrictScalars ℤ).restrict hM : Λ →ₗ[ℤ] Λ)) q v : Λ) : BlockIndex₅ → F) =
      aeval M q *ᵥ (v : BlockIndex₅ → F) := by
  induction q using Polynomial.induction_on generalizing v with
  | C a => ext i; simp [zsmul_eq_mul]
  | add p q hp hq => simp [Matrix.add_mulVec, hp, hq]
  | monomial k a ih =>
    have e : (C a * X ^ (k + 1) : ℤ[X]) = (C a * X ^ k) * X := by ring
    rw [e, map_mul (aeval _) (C a * X ^ k) X, map_mul (aeval M) (C a * X ^ k) X, aeval_X, aeval_X,
      Module.End.mul_apply, ih, ← Matrix.mulVec_mulVec]
    rfl

theorem trInt (F : Type) [Field F] [NumberField F] [IsCMField F] : PTrInt F := by
  intro Λ M hfg hspan hmap
  set Λz : Submodule ℤ (BlockIndex₅ → F) := Λ.restrictScalars ℤ
  have hfz : Λz.FG := Submodule.FG.restrictScalars hfg
  have : Module.Finite ℤ Λz := Module.Finite.iff_fg.mpr hfz
  have hmz : ∀ v ∈ Λz, M *ᵥ v ∈ Λz := hmap
  obtain ⟨p, hpm, hp⟩ := LinearMap.exists_monic_and_aeval_eq_zero ℤ
    (((M.mulVecLin.restrictScalars ℤ).restrict hmz : Λz →ₗ[ℤ] Λz))
  have hzero : aeval M p = 0 := by
    have hker : Submodule.span F (Λ : Set (BlockIndex₅ → F)) ≤ LinearMap.ker (aeval M p).mulVecLin := by
      rw [Submodule.span_le]
      intro v hv
      have := aeval_restrict Λz M hmz p ⟨v, hv⟩
      rw [hp] at this
      simp only [LinearMap.zero_apply, ZeroMemClass.coe_zero] at this
      simp [← this]
    rw [hspan, top_le_iff, LinearMap.ker_eq_top] at hker
    ext i j
    have := congrArg (fun f : (BlockIndex₅ → F) →ₗ[F] (BlockIndex₅ → F) => f (Pi.single j 1) i) hker
    simpa [Matrix.mulVec_single_one] using this
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  set φ : F →+* ℂ := w.embedding
  set M' := M.map φ
  have hzero' : aeval M' p = 0 := by
    have := Polynomial.aeval_algHom_apply (RingHom.toIntAlgHom (RingHom.mapMatrix φ (m := BlockIndex₅))) M p
    simp only [RingHom.toIntAlgHom_coe] at this
    rw [hzero, map_zero] at this
    exact this
  have heig : ∀ μ ∈ M'.charpoly.roots, IsIntegral ℤ μ := by
    intro μ hμ
    have hr := (Polynomial.mem_roots (Matrix.charpoly_monic M').ne_zero).mp hμ
    rw [Polynomial.IsRoot, Matrix.eval_charpoly] at hr
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hr
    have hMv : M' *ᵥ v = μ • v := by
      rw [Matrix.sub_mulVec, sub_eq_zero] at hv
      rw [← hv]; simp [Matrix.scalar_apply]
    have := aeval_mulVec_eig M' v μ hMv p
    rw [hzero', Matrix.zero_mulVec] at this
    have hμp : aeval μ p = 0 := by
      by_contra hne
      exact hv0 (smul_eq_zero.mp this.symm |>.resolve_left hne)
    exact ⟨p, hpm, by rwa [← Polynomial.aeval_def]⟩
  have htr : IsIntegral ℤ (M'.trace) := by
    rw [Matrix.trace_eq_sum_roots_charpoly]
    exact IsIntegral.multiset_sum heig
  have hmap' : M'.trace = φ M.trace := by simp [M', Matrix.trace]
  rw [hmap'] at htr
  exact (isIntegral_algHom_iff (RingHom.toIntAlgHom φ) φ.injective).mp htr

end MonodromySchwarzBound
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
namespace MonodromySchwarzBound
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def MonodromySignPosSemidef (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Zf : ℂ → InfiniteFrame F) (c : ℝ) (T : Matrix BlockIndex₅ BlockIndex₅ F), IsUniM T → IsArc Zf c T → T ≠ 1 →
    (T - 1) * (T - 1) = 0 → ∀ w : InfinitePlace F,
      ((-Complex.I) • (Sfm ℂ * (T - 1).map w.embedding)).PosSemidef

omit [NumberField F] in
theorem splitForm_map_embedding (w : InfinitePlace F) : (Sfm F).map w.embedding = Sfm ℂ := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Sfm, Matrix.one_apply]

theorem uni_map {T : Matrix BlockIndex₅ BlockIndex₅ F} (hT : IsUniM T) (w : InfinitePlace F) :
    (T.map w.embedding)ᴴ * Sfm ℂ * T.map w.embedding = Sfm ℂ := by
  have h := congrArg (fun X => X.map w.embedding) hT
  simp only [Matrix.map_mul, splitForm_map_embedding] at h
  convert h using 3
  ext i j
  simp [Matrix.conjTranspose_apply, cmConjugation, IsCMField.complexEmbedding_complexConj]

theorem neg_step (S E : Matrix BlockIndex₅ BlockIndex₅ ℂ) (Z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (hU : (1 + E)ᴴ * S * (1 + E) = S) (hsq : E * E = 0) (s : ℂ)
    (hs : 0 ≤ s.im) (hZ : (-(Zᴴ * S * Z)).PosDef)
    (hB : ((-Complex.I) • (S * E)).PosSemidef) :
    (-(((1 + s • E) * Z)ᴴ * S * ((1 + s • E) * Z))).PosDef := by
  have h1 : Eᴴ * S + S * E + Eᴴ * S * E = 0 := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one] at hU
    have e : Eᴴ * S + S * E + Eᴴ * S * E = (1 + Eᴴ) * S * (1 + E) - S := by noncomm_ring
    rw [e, hU, sub_self]
  have h2 : Eᴴ * S * E = 0 := by
    have e : Eᴴ * S * E = (Eᴴ * S + S * E + Eᴴ * S * E) * E - S * (E * E) - Eᴴ * S * (E * E) := by
      noncomm_ring
    rw [e, h1, hsq]; simp
  have h3 : Eᴴ * S = -(S * E) := by
    have e : Eᴴ * S = (Eᴴ * S + S * E + Eᴴ * S * E) - S * E - Eᴴ * S * E := by abel
    rw [e, h1, h2]; abel
  have h4 : S * E * E = 0 := by rw [Matrix.mul_assoc, hsq, Matrix.mul_zero]
  have inner : (1 + star s • Eᴴ) * S * (1 + s • E) = S + (s - star s) • (S * E) := by
    simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, h3, neg_mul, h4,
      neg_zero, smul_zero, add_zero, smul_neg]
    rw [sub_smul]; abel
  have hc : ((1 + s • E) * Z)ᴴ * S * ((1 + s • E) * Z) = Zᴴ * ((1 + star s • Eᴴ) * S * (1 + s • E)) * Z := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, Matrix.mul_assoc]
  have hsc : s - star s = -(((2 * s.im : ℝ) : ℂ) * (-Complex.I)) := by
    apply Complex.ext <;> simp <;> ring
  have hfin : -(Zᴴ * (S + (s - star s) • (S * E)) * Z) =
      -(Zᴴ * S * Z) + ((2 * s.im : ℝ) : ℂ) • (Zᴴ * ((-Complex.I) • (S * E)) * Z) := by
    have ea : Zᴴ * (S + (s - star s) • (S * E)) * Z = Zᴴ * S * Z + (s - star s) • (Zᴴ * (S * E) * Z) := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    have eb : Zᴴ * ((-Complex.I) • (S * E)) * Z = (-Complex.I) • (Zᴴ * (S * E) * Z) := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [ea, eb, smul_smul, neg_add, ← neg_smul]
    congr 2
    rw [hsc, neg_neg]
  rw [hc, inner, hfin]
  refine hZ.add_posSemidef ((hB.conjTranspose_mul_mul_same Z).smul ?_)
  exact_mod_cast (by positivity : (0 : ℝ) ≤ 2 * s.im)

theorem pos_of_sign (hB : MonodromySignPosSemidef F) : UnipotentMonodromyPositivity F := by
  intro Zf c T hU harc hne hnil s hs Z hZ w
  have hT' : T.map w.embedding = 1 + (T - 1).map w.embedding := by
    ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hU' := uni_map hU w
  rw [hT'] at hU'
  have hsq : (T - 1).map w.embedding * (T - 1).map w.embedding = 0 := by
    rw [← Matrix.map_mul, hnil]; simp
  exact neg_step (Sfm ℂ) _ (Z w) hU' hsq s hs (hZ w) (hB Zf c T hU harc hne hnil w)

end MonodromySchwarzBound

open MonodromySchwarzBound in
theorem MonodromySchwarzBound.disc_monodromy_of_schwarzMatrixBall (F : Type) [Field F] [NumberField F] [IsCMField F] (hS : SchwarzMatrixBall F) (hN : SquareZeroLogMonodromy F)
    (hB : MonodromySignPosSemidef F) (hT : TrivialMonodromyRemovable F) : DiscMonodromyDichotomy F :=
  disc_monodromy_of_positivity hS (trInt F) hN (pos_of_sign hB) hT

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
namespace MonodromySchwarzBound

theorem splitForm_complex_mul_self : Sfm ℂ * Sfm ℂ = 1 := by
  simp [Sfm, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]

theorem hermitian_conjTranspose_splitForm : (Sfm ℂ)ᴴ = Sfm ℂ := by
  simp [Sfm, Matrix.fromBlocks_conjTranspose]

theorem hermitian_majorantMatrix_conjTranspose (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) : (majorantMatrix z)ᴴ = majorantMatrix z := by
  have hG : (zᴴ * Sfm ℂ * z)ᴴ = zᴴ * Sfm ℂ * z := by
    simp [Matrix.conjTranspose_mul, hermitian_conjTranspose_splitForm, Matrix.mul_assoc]
  simp [majorantMatrix, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hermitian_conjTranspose_splitForm,
    Matrix.conjTranspose_nonsing_inv, Matrix.mul_assoc]

theorem sig_sq (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) :
    Sfm ℂ * majorantMatrix z * (Sfm ℂ * majorantMatrix z) = 1 := by
  set S := Sfm ℂ
  set G := zᴴ * S * z with hGdef
  have hdet : IsUnit G.det := by
    have h := hz.det_pos
    rw [Matrix.det_neg] at h
    refine isUnit_iff_ne_zero.mpr fun h0 => ?_
    rw [h0, mul_zero] at h
    exact lt_irrefl _ h
  have hG : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G hdet
  set K := z * G⁻¹ * zᴴ * S with hK
  have hKK : K * K = K := by
    have : K * K = z * (G⁻¹ * G) * G⁻¹ * zᴴ * S := by simp only [hK, hGdef, Matrix.mul_assoc]
    rw [this, hG, Matrix.mul_one]
  have hsig : S * majorantMatrix z = 1 - (K + K) := by
    have h2 : S * (S * z * G⁻¹ * zᴴ * S) = K := by
      simp only [hK, ← Matrix.mul_assoc, splitForm_complex_mul_self, S, Matrix.one_mul]
    rw [majorantMatrix, Matrix.mul_sub, Matrix.mul_smul, ← hGdef, h2, splitForm_complex_mul_self, two_smul]
  rw [hsig]
  have e : (1 - (K + K)) * (1 - (K + K)) = 1 + 4 • (K * K - K) := by noncomm_ring
  rw [e, hKK, sub_self, smul_zero, add_zero]


def negativePlaneReflection (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) : Matrix BlockIndex₅ BlockIndex₅ ℂ := Sfm ℂ * majorantMatrix z
def twiceOffDiagonalPart (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (X : Matrix BlockIndex₅ BlockIndex₅ ℂ) : Matrix BlockIndex₅ BlockIndex₅ ℂ := X - negativePlaneReflection z * X * negativePlaneReflection z
def frb (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (Y : Matrix BlockIndex₅ BlockIndex₅ ℂ) : ℂ := trace ((majorantMatrix z)⁻¹ * Yᴴ * majorantMatrix z * Y)

section
variable (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef)
include hz

theorem psp : majorantMatrix z * Sfm ℂ * majorantMatrix z = Sfm ℂ := by
  have h := sig_sq z hz
  have : majorantMatrix z * Sfm ℂ * majorantMatrix z = Sfm ℂ * (Sfm ℂ * majorantMatrix z * (Sfm ℂ * majorantMatrix z)) := by
    simp only [← Matrix.mul_assoc, splitForm_complex_mul_self, Matrix.one_mul]
  rw [this, h, Matrix.mul_one]

theorem majorantMatrix_inv : (majorantMatrix z)⁻¹ = Sfm ℂ * majorantMatrix z * Sfm ℂ := by
  apply Matrix.inv_eq_left_inv
  have h := sig_sq z hz
  simpa only [Matrix.mul_assoc] using h

theorem frobeniusForm_twiceOffDiagonalPart (X : Matrix BlockIndex₅ BlockIndex₅ ℂ) (hX : Xᴴ * Sfm ℂ * X = Sfm ℂ) :
    frb z (twiceOffDiagonalPart z X) = 2 * trace ((majorantMatrix z)⁻¹ * Xᴴ * majorantMatrix z * X) - ((4 * IwahoriModel.Rank.r : ℕ) : ℂ) := by
  unfold frb twiceOffDiagonalPart negativePlaneReflection
  rw [majorantMatrix_inv z hz]
  set S := Sfm ℂ
  set P := majorantMatrix z
  have hpsp : P * S * P = S := psp z hz
  have hprojSandwichMul : ∀ W : Matrix BlockIndex₅ BlockIndex₅ ℂ, P * (S * (P * W)) = S * W := fun W => by
    simp only [← Matrix.mul_assoc, hpsp]
  have hprojSandwich : P * (S * P) = S := by rw [← Matrix.mul_assoc, hpsp]
  have rU : ∀ W : Matrix BlockIndex₅ BlockIndex₅ ℂ, Xᴴ * (S * (X * W)) = S * W := fun W => by
    simp only [← Matrix.mul_assoc, hX]
  have rSS : ∀ W : Matrix BlockIndex₅ BlockIndex₅ ℂ, S * (S * W) = W := fun W => by
    rw [← Matrix.mul_assoc, splitForm_complex_mul_self, Matrix.one_mul]
  have tSP : S * (P * (S * P)) = 1 := by
    have := sig_sq z hz; simpa only [Matrix.mul_assoc] using this
  have hPh : Pᴴ = P := hermitian_majorantMatrix_conjTranspose z
  have hSh : Sᴴ = S := hermitian_conjTranspose_splitForm
  have hcyc : trace (S * (Xᴴ * (P * (X * (S * P))))) = trace (S * (P * (S * (Xᴴ * (P * X))))) := by
    rw [← Matrix.mul_assoc S P, Matrix.trace_mul_comm (S * P)]
    simp only [Matrix.mul_assoc]
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hPh, hSh, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_assoc, hprojSandwichMul, hprojSandwich, rU, rSS, Matrix.trace_sub]
  have tU : Xᴴ * (S * X) = S := by rw [← Matrix.mul_assoc, hX]
  have tSS : S * S = 1 := splitForm_complex_mul_self
  rw [tU, tSS, hcyc, Matrix.trace_one]
  simp
  ring

theorem frobeniusForm_sub_smul_one (X : Matrix BlockIndex₅ BlockIndex₅ ℂ) (l : ℂ) :
    frb z (X - l • 1) = trace ((majorantMatrix z)⁻¹ * Xᴴ * majorantMatrix z * X) - l * star (trace X) - star l * trace X +
      ((2 * IwahoriModel.Rank.r : ℕ) : ℂ) * (star l * l) := by
  have h1 : (majorantMatrix z)⁻¹ * majorantMatrix z = 1 := by
    rw [majorantMatrix_inv z hz]; have := sig_sq z hz; simpa only [Matrix.mul_assoc] using this
  have h2 : majorantMatrix z * (majorantMatrix z)⁻¹ = 1 := by
    rw [majorantMatrix_inv z hz]; simp only [← Matrix.mul_assoc]; rw [psp z hz, splitForm_complex_mul_self]
  have e1 : trace ((majorantMatrix z)⁻¹ * Xᴴ * majorantMatrix z) = star (trace X) := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h2, Matrix.one_mul, Matrix.trace_conjTranspose]
  unfold frb
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
    e1, h1, Matrix.trace_one]
  simp
  ring

end

end MonodromySchwarzBound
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
namespace SeriesBoundaryLimits
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem rows_form (A B : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) :
    (fromRows A B)ᴴ * Sfm ℂ * fromRows A B = Aᴴ * B + Bᴴ * A := by
  have e : Sfm ℂ * fromRows A B = fromRows B A := by
    unfold Sfm
    rw [fromBlocks_mul_fromRows]
    simp
  rw [Matrix.mul_assoc, e, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]

theorem rows_map (A B : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F) (w : InfinitePlace F) :
    (fromRows A B).map w.embedding = fromRows (A.map w.embedding) (B.map w.embedding) := by
  ext (i | i) j <;> rfl

theorem pair_rows (A B : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F) (ζ : PlacewiseMatrix F) :
    planeFramePairing (fromRows A B) (standardFrame ζ) = ∏ w, (A.map w.embedding - ζ w * B.map w.embedding).det := by
  refine Finset.prod_congr rfl fun w _ => ?_
  have e : fromCols ((fromRows A B).map w.embedding) (standardFrame ζ w) =
      fromBlocks (A.map w.embedding) (ζ w) (B.map w.embedding) 1 := by
    ext (i | i) (j | j) <;> rfl
  rw [e, det_fromBlocks_one₂₂]

theorem form_rows {A B : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F} (h : IsSemi (fromRows A B))
    (w : InfinitePlace F) :
    ((A.map w.embedding)ᴴ * B.map w.embedding + (B.map w.embedding)ᴴ * A.map w.embedding).PosSemidef := by
  have := h.2 w
  rwa [rows_map, rows_form] at this

theorem sum_det {A B : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F} (h : IsSemi (fromRows A B)) :
    (A + B).det ≠ 0 := by
  intro h0
  obtain ⟨x, hx, hAx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  set w := Classical.arbitrary (InfinitePlace F)
  have hv : ∀ M : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F,
      M.map w.embedding *ᵥ (fun i => w.embedding (x i)) = fun i => w.embedding ((M *ᵥ x) i) := fun M =>
    funext fun i => (RingHom.map_mulVec w.embedding M x i).symm
  rw [add_mulVec, add_eq_zero_iff_eq_neg] at hAx
  have hq := (form_rows h w).dotProduct_mulVec_nonneg fun i => w.embedding (x i)
  rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec _ (A.map w.embedding)ᴴ,
    dotProduct_mulVec _ (B.map w.embedding)ᴴ, ← star_mulVec, ← star_mulVec, hv, hv, hAx] at hq
  have e : (fun i => w.embedding ((-(B *ᵥ x)) i)) = -fun i => w.embedding ((B *ᵥ x) i) := by
    funext i; simp
  rw [e] at hq
  have hb : (fun i => w.embedding ((B *ᵥ x) i)) = 0 := by
    generalize (fun i => w.embedding ((B *ᵥ x) i)) = b at hq
    by_contra hb
    have hp := Matrix.dotProduct_star_self_pos_iff.2 hb
    rw [star_neg, neg_dotProduct, dotProduct_neg, ← neg_add] at hq
    exact absurd (neg_nonneg.1 hq) (not_le_of_gt (add_pos hp hp))
  have hB : B *ᵥ x = 0 := funext fun i => (map_eq_zero_iff _ w.embedding.injective).1 (congrFun hb i)
  apply hx
  refine h.1 ?_
  rw [fromRows_mulVec, hAx, hB, mulVec_zero]
  funext i; rcases i with i | i <;> simp

def IsAccretiveNormalForm (N : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F) : Prop := ∀ w : InfinitePlace F,
  (N.map w.embedding + (N.map w.embedding)ᴴ - (2 : ℂ) • ((N.map w.embedding)ᴴ * N.map w.embedding)).PosSemidef

theorem normal_form {L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F} (hL : IsSemi L) :
    ∃ N a : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F, a.det ≠ 0 ∧ L = fromRows (1 - N) N * a ∧ IsAccretiveNormalForm N := by
  rw [← fromRows_toRows L] at hL ⊢
  generalize L.toRows₁ = A at hL ⊢
  generalize L.toRows₂ = B at hL ⊢
  have hd := sum_det hL
  have hu : IsUnit (A + B).det := isUnit_iff_ne_zero.2 hd
  have e1 : 1 - B * (A + B)⁻¹ = A * (A + B)⁻¹ := by
    rw [← Matrix.mul_nonsing_inv _ hu, Matrix.add_mul]; abel
  refine ⟨B * (A + B)⁻¹, A + B, hd, ?_, fun w => ?_⟩
  · rw [e1, fromRows_mul, Matrix.nonsing_inv_mul_cancel_right _ _ hu, Matrix.nonsing_inv_mul_cancel_right _ _ hu]
  · have a := (form_rows hL w).conjTranspose_mul_mul_same ((A + B)⁻¹.map w.embedding)
    have e2 := congrArg (fun M => M.map w.embedding) e1
    simp only [Matrix.map_sub _ (map_sub w.embedding), Matrix.map_mul,
      Matrix.map_one _ (map_zero w.embedding) (map_one w.embedding)] at e2
    rw [Matrix.map_mul]
    rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← conjTranspose_mul,
      ← conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← e2] at a
    generalize B.map w.embedding * (A + B)⁻¹.map w.embedding = N at a
    convert a using 1
    simp only [conjTranspose_sub, conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one]
    module

def rationalProjector (F : Type) [Field F] (c : Fin IwahoriModel.Rank.r) : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F :=
  diagonal fun i => if i ≤ c then 1 else 0

theorem rationalProjector_map_embedding (c : Fin IwahoriModel.Rank.r) (w : InfinitePlace F) : (rationalProjector F c).map w.embedding = initialProjector c := by
  unfold rationalProjector initialProjector
  rw [diagonal_map (map_zero _)]
  congr 1
  funext i
  split_ifs <;> simp

theorem shift_map (N : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F) (c : Fin IwahoriModel.Rank.r) (t : ℕ)
    (w : InfinitePlace F) : (1 - N + (t : F) • (rationalProjector F c * N)).map w.embedding =
      1 - N.map w.embedding + ((t : ℝ) : ℂ) • (initialProjector c * N.map w.embedding) := by
  rw [← rationalProjector_map_embedding c w, ← Matrix.map_mul]
  generalize rationalProjector F c * N = X
  ext i j
  simp [one_apply, apply_ite]

theorem shift_semi {N : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F} (hN : IsAccretiveNormalForm N) (c : Fin IwahoriModel.Rank.r) (t : ℕ) :
    IsSemi (fromRows (1 - N + (t : F) • (rationalProjector F c * N)) N) := by
  refine ⟨fun x y h => ?_, fun w => ?_⟩
  · rw [fromRows_mulVec, fromRows_mulVec] at h
    have h1 : (1 - N + (t : F) • (rationalProjector F c * N)) *ᵥ x = (1 - N + (t : F) • (rationalProjector F c * N)) *ᵥ y :=
      funext fun i => congrFun h (Sum.inl i)
    have h2 : N *ᵥ x = N *ᵥ y := funext fun i => congrFun h (Sum.inr i)
    simp only [add_mulVec, sub_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, h2] at h1
    simpa using h1
  · rw [rows_map, rows_form, shift_map]
    have a := (hN w).add (posSemidef_real_smul ((projC_posSemidef_hermitian c).conjTranspose_mul_mul_same (N.map w.embedding))
      (t := 2 * (t : ℝ)) (by positivity))
    convert a using 1
    simp only [conjTranspose_add, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, conjTranspose_mul,
      proj_herm, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, Complex.star_def, Complex.conj_ofReal]
    push_cast
    module

end SeriesBoundaryLimits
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
namespace SeriesBoundaryLimits
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem low_term (h4 : TermDominationOnRegion F) {N : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F} (hN : IsAccretiveNormalForm N)
    {ζ : ℕ → PlacewiseMatrix F} {δ : CuspBoundaryDatum F} (h : IsStandardBoundarySequence ζ δ) : ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℕ, ∀ᶠ m in atTop,
      κ * ∏ w : InfinitePlace F, ‖(1 + ((t : ℝ) : ℂ) • (initialProjector δ.1 * N.map w.embedding)).det‖ ≤
        ‖planeFramePairing (fromRows (1 - N) N) (standardFrame (ζ m))‖ := by
  obtain ⟨c, C, hc, hev⟩ := eventually_posSemidef_of_std_boundary_seq h
  obtain ⟨κ, hκ, hb⟩ := h4 c C hc
  refine ⟨κ, hκ, fun t => ?_⟩
  filter_upwards [hev (2 * t)] with m hm
  have e1 : ∀ w, -((ζ m w + ((t : ℝ) : ℂ) • initialProjector δ.1) + (ζ m w + ((t : ℝ) : ℂ) • initialProjector δ.1)ᴴ) =
      -(ζ m w + (ζ m w)ᴴ) - ((2 * t : ℝ) : ℂ) • initialProjector δ.1 := fun w => by
    simp only [conjTranspose_add, conjTranspose_smul, proj_herm, Complex.star_def, Complex.conj_ofReal]
    push_cast
    module
  have e2 : ∀ w, (ζ m w + ((t : ℝ) : ℂ) • initialProjector δ.1) - (ζ m w + ((t : ℝ) : ℂ) • initialProjector δ.1)ᴴ =
      ζ m w - (ζ m w)ᴴ := fun w => by
    simp only [conjTranspose_add, conjTranspose_smul, proj_herm, Complex.star_def, Complex.conj_ofReal]
    abel
  have a := hb (fun w => ζ m w + ((t : ℝ) : ℂ) • initialProjector δ.1) (fun w => by
      have h1 : ((c : ℂ) • (1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ)).PosDef :=
        PosDef.one.smul (by exact_mod_cast hc)
      have := h1.posSemidef_add (hm w).1
      rw [sub_add_cancel] at this
      simpa only [e1] using this)
    (fun w => by simpa only [e1, e2] using hm w) _ (shift_semi hN δ.1 t)
  rw [pair_rows, pair_rows, norm_prod] at a
  have f1 : ∀ w : InfinitePlace F, (1 - N + (t : F) • (rationalProjector F δ.1 * N)).map w.embedding -
      -1 * N.map w.embedding = 1 + ((t : ℝ) : ℂ) • (initialProjector δ.1 * N.map w.embedding) := fun w => by
    rw [shift_map]
    simp only [Matrix.neg_mul, Matrix.one_mul]
    abel
  have f2 : ∀ w : InfinitePlace F, (1 - N + (t : F) • (rationalProjector F δ.1 * N)).map w.embedding -
      (ζ m w + ((t : ℝ) : ℂ) • initialProjector δ.1) * N.map w.embedding =
      (1 - N).map w.embedding - ζ m w * N.map w.embedding := fun w => by
    rw [shift_map, Matrix.map_sub _ (map_sub w.embedding),
      Matrix.map_one _ (map_zero w.embedding) (map_one w.embedding), Matrix.add_mul, Matrix.smul_mul]
    abel
  rw [pair_rows]
  simpa only [f1, f2] using a

theorem prod_top {ι : Type} (s : Finset ι) (hs : s.Nonempty) {f : ι → ℕ → ℝ}
    (h : ∀ i ∈ s, Tendsto (f i) atTop atTop) : Tendsto (fun m => ∏ i ∈ s, f i m) atTop atTop := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using h a (by simp)
  | cons a s ha hs ih =>
    simp only [Finset.prod_cons]
    exact (h a (by simp)).atTop_mul_atTop₀ (ih fun i hi => h i (by simp [hi]))

theorem grow_term (h4 : TermDominationOnRegion F) {N : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F} (hN : IsAccretiveNormalForm N)
    {ζ : ℕ → PlacewiseMatrix F} {δ : CuspBoundaryDatum F} (h : IsStandardBoundarySequence ζ δ) (hne : N * rationalProjector F δ.1 ≠ 0) :
    Tendsto (fun m => ‖planeFramePairing (fromRows (1 - N) N) (standardFrame (ζ m))‖) atTop atTop := by
  obtain ⟨κ, hκ, hb⟩ := low_term h4 hN h
  have hg : Tendsto (fun t : ℕ => κ * ∏ w : InfinitePlace F,
      ‖(1 + ((t : ℝ) : ℂ) • (initialProjector δ.1 * N.map w.embedding)).det‖) atTop atTop := by
    refine Tendsto.const_mul_atTop hκ (prod_top _ Finset.univ_nonempty fun w _ => ?_)
    have hw : N.map w.embedding * initialProjector δ.1 ≠ 0 := by
      rw [← rationalProjector_map_embedding δ.1 w, ← Matrix.map_mul]
      intro h0
      apply hne
      ext i j
      exact (map_eq_zero_iff _ w.embedding.injective).1 (congrFun (congrFun h0 i) j)
    obtain ⟨τ, hτ, hτb⟩ := det_grow (proj_herm δ.1) (proj_idem δ.1) (hN w) hw
    refine tendsto_atTop_mono (fun t => hτb t (Nat.cast_nonneg t)) ?_
    exact tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hτ)
  refine tendsto_atTop.2 fun R => ?_
  obtain ⟨t, ht⟩ := (tendsto_atTop.1 hg R).exists
  filter_upwards [hb t] with m hm
  exact ht.trans hm

end SeriesBoundaryLimits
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
namespace SeriesBoundaryLimits
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem term_zero {k : ℕ} (hk : 0 < k) {p : ℕ → ℂ} (h : Tendsto (fun m => ‖p m‖) atTop atTop) :
    Tendsto (fun m => ((p m) ^ k)⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_inv, norm_pow]
  exact tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop hk.ne').comp h)

def limP (N : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F) (δ : CuspBoundaryDatum F) : ℂ :=
  ∏ w : InfinitePlace F, (1 - N.map w.embedding - upperCoordInclusion δ.1 * δ.2 w * (upperCoordInclusion δ.1)ᴴ * N.map w.embedding).det

theorem conv_pair {N : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F} (hN : IsAccretiveNormalForm N)
    {ζ : ℕ → PlacewiseMatrix F} {δ : CuspBoundaryDatum F} (h : IsStandardBoundarySequence ζ δ) (h0 : N * rationalProjector F δ.1 = 0) :
    Tendsto (fun m => planeFramePairing (fromRows (1 - N) N) (standardFrame (ζ m))) atTop (𝓝 (limP N δ)) := by
  simp only [pair_rows]
  refine tendsto_finsetProd _ fun w _ => ?_
  have hw : N.map w.embedding * initialProjector δ.1 = 0 := by
    rw [← rationalProjector_map_embedding δ.1 w, ← Matrix.map_mul, h0, Matrix.map_zero _ (map_zero _)]
  have hw' := left_zero (proj_herm δ.1) (hermitian_posSemidef_add_conjTranspose_of_sub (hN w)) hw
  have e : ∀ m, ((1 - N).map w.embedding - ζ m w * N.map w.embedding).det =
      (1 - N.map w.embedding - upperCoordInclusion δ.1 *
        ((ζ m w).submatrix Subtype.val Subtype.val : Matrix (BIx δ.1) (BIx δ.1) ℂ) * (upperCoordInclusion δ.1)ᴴ *
          N.map w.embedding).det := fun m => by
    rw [Matrix.map_sub _ (map_sub w.embedding), Matrix.map_one _ (map_zero w.embedding) (map_one w.embedding),
      ← one_sub_projC_conj_eq_submatrix]
    exact det_block (by rw [Matrix.mul_sub, hw]; simp) (by rw [Matrix.sub_mul, hw']; simp) _
  simp only [e]
  have hc : Continuous fun z : Matrix (BIx δ.1) (BIx δ.1) ℂ =>
      (1 - N.map w.embedding - upperCoordInclusion δ.1 * z * (upperCoordInclusion δ.1)ᴴ * N.map w.embedding).det :=
    (continuous_const.sub (((continuous_const.matrix_mul continuous_id).matrix_mul
      continuous_const).matrix_mul continuous_const)).matrix_det
  exact (hc.tendsto _).comp (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => h.lim w i j)

theorem limP_ne (h4 : TermDominationOnRegion F) {N : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F} (hN : IsAccretiveNormalForm N)
    {ζ : ℕ → PlacewiseMatrix F} {δ : CuspBoundaryDatum F} (h : IsStandardBoundarySequence ζ δ) (h0 : N * rationalProjector F δ.1 = 0) : limP N δ ≠ 0 := by
  obtain ⟨κ, hκ, hb⟩ := low_term h4 hN h
  have h1 := ge_of_tendsto (conv_pair hN h h0).norm (hb 0)
  simp only [Nat.cast_zero, Complex.ofReal_zero, zero_smul, add_zero, det_one, norm_one,
    Finset.prod_const_one, mul_one] at h1
  exact norm_pos_iff.1 (hκ.trans_le h1)

theorem std_le_span {N : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F} {c : Fin IwahoriModel.Rank.r}
    (h0 : N * rationalProjector F c = 0) : standardIsotropicSubspace F c ≤ spanL (fromRows (1 - N) N) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨i, hi, rfl⟩
  have hNi : N *ᵥ Pi.single i 1 = 0 := by
    funext j
    have := congrFun (congrFun h0 j) i
    rw [rationalProjector, mul_diagonal] at this
    simpa [hi] using this
  refine ⟨Pi.single i 1, ?_⟩
  rw [Matrix.mulVecLin_apply, fromRows_mulVec, sub_mulVec, hNi, one_mulVec]
  funext j
  rcases j with j | j <;> simp [Pi.single_apply]

theorem std_term (h4 : TermDominationOnRegion F) {L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F} (hL : IsSemi L) {k : ℕ} (hk : 0 < k) :
    ∃ ℓ : CuspBoundaryDatum F → ℂ, (∀ ζ δ, IsStandardBoundarySequence ζ δ →
      Tendsto (fun m => ((planeFramePairing L (standardFrame (ζ m))) ^ k)⁻¹) atTop (𝓝 (ℓ δ))) ∧
      ∀ δ, ℓ δ ≠ 0 → standardIsotropicSubspace F δ.1 ≤ spanL L := by
  classical
  obtain ⟨N, a, ha, rfl, hN⟩ := normal_form hL
  refine ⟨fun δ => (StabiliserUnitReal.embeddingProduct a.det ^ k)⁻¹ * if N * rationalProjector F δ.1 = 0 then (limP N δ ^ k)⁻¹ else 0,
    fun ζ δ h => ?_, fun δ hδ => ?_⟩
  · simp only [StabiliserUnitReal.planeFramePairing_mul_right, mul_pow, mul_inv]
    refine Tendsto.const_mul _ ?_
    split_ifs with h0
    · exact ((conv_pair hN h h0).pow k).inv₀ (pow_ne_zero _ (limP_ne h4 hN h h0))
    · exact term_zero hk (grow_term h4 hN h h0)
  · have hδ' := right_ne_zero_of_mul hδ
    have h0 : N * rationalProjector F δ.1 = 0 := by
      by_contra h0
      exact hδ' (if_neg h0)
    refine (std_le_span h0).trans ?_
    rintro _ ⟨x, rfl⟩
    refine ⟨a⁻¹ *ᵥ x, ?_⟩
    simp only [Matrix.mulVecLin_apply]
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.2 ha)]

end SeriesBoundaryLimits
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
namespace MonodromySchwarzBound

def MajorantPosDef : Prop := ∀ z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ, (-(zᴴ * Sfm ℂ * z)).PosDef → (majorantMatrix z).PosDef

def SchwarzOffDiagonal (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (Zf : ℂ → InfiniteFrame F) (c : ℝ) (T : Matrix BlockIndex₅ BlockIndex₅ F), IsUniM T → IsArc Zf c T →
    ∀ u : ℂ, c + 1 ≤ u.im → ∀ w : InfinitePlace F,
      (frb (Zf u w) (twiceOffDiagonalPart (Zf u w) (T.map w.embedding))).re ≤ (C₁ / (u.im - c)) ^ 2


theorem re_dot (y : BlockIndex₅ → ℂ) : (star y ⬝ᵥ y).re = ∑ i, ‖y i‖ ^ 2 := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.conj_mul']
  simp [← Complex.ofReal_pow]

theorem re_tr (M : Matrix BlockIndex₅ BlockIndex₅ ℂ) : (trace (Mᴴ * M)).re = ∑ j, ∑ i, ‖M i j‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
    Complex.star_def, Complex.conj_mul']
  simp [← Complex.ofReal_pow]

theorem row_cs (a x : BlockIndex₅ → ℂ) : ‖∑ j, a j * x j‖ ^ 2 ≤ (∑ j, ‖a j‖ ^ 2) * ∑ j, ‖x j‖ ^ 2 := by
  have h1 : ‖∑ j, a j * x j‖ ≤ ∑ j, ‖a j‖ * ‖x j‖ := (norm_sum_le _ _).trans (le_of_eq (by simp [norm_mul]))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖a j‖) (fun j => ‖x j‖)
  calc _ ≤ (∑ j, ‖a j‖ * ‖x j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

theorem op_le_frob (M : Matrix BlockIndex₅ BlockIndex₅ ℂ) (x : BlockIndex₅ → ℂ) :
    (star (M *ᵥ x) ⬝ᵥ (M *ᵥ x)).re ≤ (trace (Mᴴ * M)).re * (star x ⬝ᵥ x).re := by
  rw [re_dot, re_dot, re_tr]
  calc ∑ i, ‖(M *ᵥ x) i‖ ^ 2 ≤ ∑ i, (∑ j, ‖M i j‖ ^ 2) * ∑ j, ‖x j‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => row_cs (M i) x
    _ = _ := by rw [← Finset.sum_mul, Finset.sum_comm]

open scoped MatrixOrder in
theorem exists_majorantMatrix_factor (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (hP : (majorantMatrix z).PosDef) :
    ∃ L Li : Matrix BlockIndex₅ BlockIndex₅ ℂ, L * Li = 1 ∧ Li * L = 1 ∧ majorantMatrix z = Lᴴ * L := by
  obtain ⟨L, hLu, hPL⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hP.isStrictlyPositive
  have hd := (Matrix.isUnit_iff_isUnit_det L).mp hLu
  exact ⟨L, L⁻¹, Matrix.mul_nonsing_inv L hd, Matrix.nonsing_inv_mul L hd, hPL⟩

theorem frobeniusForm_eq_trace (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (L Li : Matrix BlockIndex₅ BlockIndex₅ ℂ) (h1 : L * Li = 1) (h2 : Li * L = 1)
    (hPL : majorantMatrix z = Lᴴ * L) (Y : Matrix BlockIndex₅ BlockIndex₅ ℂ) : frb z Y = trace ((L * Y * Li)ᴴ * (L * Y * Li)) := by
  have hinv : (majorantMatrix z)⁻¹ = Li * Liᴴ := by
    apply Matrix.inv_eq_left_inv
    have : (L * Li)ᴴ = 1 := by rw [h1, Matrix.conjTranspose_one]
    rw [Matrix.conjTranspose_mul] at this
    rw [hPL, show Li * Liᴴ * (Lᴴ * L) = Li * (Liᴴ * Lᴴ) * L by simp only [Matrix.mul_assoc], this,
      Matrix.mul_one, h2]
  unfold frb
  rw [hinv, hPL, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  rw [show Li * Liᴴ * Yᴴ * (Lᴴ * L) * Y = Li * (Liᴴ * Yᴴ * Lᴴ * L * Y) by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

section
variable (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (hP : (majorantMatrix z).PosDef)
include hP

theorem re_frobeniusForm_nonneg (Y : Matrix BlockIndex₅ BlockIndex₅ ℂ) : 0 ≤ (frb z Y).re := by
  obtain ⟨L, Li, h1, h2, hPL⟩ := exists_majorantMatrix_factor z hP
  rw [frobeniusForm_eq_trace z L Li h1 h2 hPL, re_tr]
  positivity

theorem majorantNormSq_mulVec_le_frobeniusForm (Y : Matrix BlockIndex₅ BlockIndex₅ ℂ) (v : BlockIndex₅ → ℂ) : majorantNormSq z (Y *ᵥ v) ≤ (frb z Y).re * majorantNormSq z v := by
  obtain ⟨L, Li, h1, h2, hPL⟩ := exists_majorantMatrix_factor z hP
  have hm : ∀ u : BlockIndex₅ → ℂ, majorantNormSq z u = (star (L *ᵥ u) ⬝ᵥ (L *ᵥ u)).re := fun u => by
    rw [majorantNormSq, hPL, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  have hx : L *ᵥ (Y *ᵥ v) = (L * Y * Li) *ᵥ (L *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      show L * Y * Li * L = L * Y * (Li * L) by simp only [Matrix.mul_assoc], h2, Matrix.mul_one]
  rw [hm, hm, hx, frobeniusForm_eq_trace z L Li h1 h2 hPL]
  exact op_le_frob _ _

theorem majorantNormSq_nonneg (v : BlockIndex₅ → ℂ) : 0 ≤ majorantNormSq z v := hP.posSemidef.re_dotProduct_nonneg v

end

theorem re_frobeniusForm_sub_smul_one (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) (X : Matrix BlockIndex₅ BlockIndex₅ ℂ)
    (hX : Xᴴ * Sfm ℂ * X = Sfm ℂ) (l : ℂ) :
    (frb z (X - l • 1)).re = ((frb z (twiceOffDiagonalPart z X)).re + ((4 * IwahoriModel.Rank.r : ℕ) : ℝ)) / 2 - 2 * (star l * trace X).re +
      ((2 * IwahoriModel.Rank.r : ℕ) : ℝ) * Complex.normSq l := by
  have h1 := frobeniusForm_sub_smul_one z hz X l
  have h2 := frobeniusForm_twiceOffDiagonalPart z hz X hX
  have e : trace ((majorantMatrix z)⁻¹ * Xᴴ * majorantMatrix z * X) = (frb z (twiceOffDiagonalPart z X) + ((4 * IwahoriModel.Rank.r : ℕ) : ℂ)) / 2 := by
    rw [h2]; ring
  rw [h1, e]
  have e3 : (l * star (trace X)).re = (star l * trace X).re := by
    rw [← Complex.conj_re, map_mul]; simp [mul_comm]
  simp only [Complex.sub_re, Complex.add_re, e3]
  have e4 : star l * l = (Complex.normSq l : ℂ) := (Complex.normSq_eq_conj_mul_self).symm
  have e5 : ((frb z (twiceOffDiagonalPart z X) + ((4 * IwahoriModel.Rank.r : ℕ) : ℂ)) / 2).re =
      ((frb z (twiceOffDiagonalPart z X)).re + ((4 * IwahoriModel.Rank.r : ℕ) : ℝ)) / 2 := by simp
  have e6 : (((2 * IwahoriModel.Rank.r : ℕ) : ℂ) * (Complex.normSq l : ℂ)).re =
      ((2 * IwahoriModel.Rank.r : ℕ) : ℝ) * Complex.normSq l := by
    rw [show ((2 * IwahoriModel.Rank.r : ℕ) : ℂ) = (((2 * IwahoriModel.Rank.r : ℕ) : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  rw [e4, e5, e6]
  ring

theorem norm_of_bound (t : ℂ) (N Fo : ℝ) (hN : 0 < N) (hFo : 0 ≤ Fo)
    (h : 0 ≤ (Fo + 2 * N) / 2 - 2 * (Complex.normSq t / N) + N * (Complex.normSq t / (N * N))) :
    ‖t‖ ≤ N + Fo / 4 := by
  have e3 : N * (Complex.normSq t / (N * N)) = Complex.normSq t / N := by field_simp
  rw [e3] at h
  have h5 : Complex.normSq t / N ≤ Fo / 2 + N := by linarith
  have h6 : Complex.normSq t ≤ (Fo / 2 + N) * N := (div_le_iff₀ hN).mp h5
  have hsq : ‖t‖ ^ 2 = Complex.normSq t := by rw [Complex.sq_norm]
  refine (sq_le_sq₀ (norm_nonneg t) (by positivity)).mp ?_
  rw [hsq]; nlinarith [sq_nonneg Fo]

theorem schwarzMatrixBall_of_schwarzOffDiagonal {F : Type} [Field F] [NumberField F] [IsCMField F] (hM : MajorantPosDef) (hO : SchwarzOffDiagonal F) :
    SchwarzMatrixBall F := by
  obtain ⟨C₁, hC, hO⟩ := hO
  refine ⟨C₁, hC, fun Zf c T hU harc u hu w => ?_⟩
  have hz : (-((Zf u w)ᴴ * Sfm ℂ * Zf u w)).PosDef := harc.neg u (by linarith) w
  have hP := hM _ hz
  have hX := uni_map hU w
  have hoff := hO Zf c T hU harc u hu w
  have hFo : 0 ≤ (frb (Zf u w) (twiceOffDiagonalPart (Zf u w) (T.map w.embedding))).re := re_frobeniusForm_nonneg _ hP _
  have htr : trace (T.map w.embedding) = w.embedding (trace T) := by simp [Matrix.trace]
  set z := Zf u w
  set X := T.map w.embedding
  set rr := (C₁ / (u.im - c)) ^ 2
  set Fo := (frb z (twiceOffDiagonalPart z X)).re
  have hpos : (0 : ℝ) < IwahoriModel.Rank.r := by exact_mod_cast IwahoriModel.Rank.pos
  have hN4 : ((4 * IwahoriModel.Rank.r : ℕ) : ℝ) = 4 * (IwahoriModel.Rank.r : ℝ) := by push_cast; ring
  have hN2 : ((2 * IwahoriModel.Rank.r : ℕ) : ℝ) = 2 * (IwahoriModel.Rank.r : ℝ) := by push_cast; ring
  constructor
  · set t := trace X
    set N : ℝ := 2 * (IwahoriModel.Rank.r : ℝ) with hN
    have hNp : 0 < N := by positivity
    have h := re_frobeniusForm_sub_smul_one z hz X hX (t / (N : ℂ))
    have hn := re_frobeniusForm_nonneg z hP (X - (t / (N : ℂ)) • 1)
    have e1 : (star (t / (N : ℂ)) * t).re = Complex.normSq t / N := by
      have : star (t / (N : ℂ)) * t = ((Complex.normSq t / N : ℝ) : ℂ) := by
        rw [Complex.star_def, map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div,
          ← Complex.normSq_eq_conj_mul_self]
        push_cast; rfl
      rw [this, Complex.ofReal_re]
    have e2 : Complex.normSq (t / (N : ℂ)) = Complex.normSq t / (N * N) := by
      rw [Complex.normSq_div, Complex.normSq_ofReal]
    rw [h, e1, e2, hN4, hN2] at hn
    have e4 : 4 * (IwahoriModel.Rank.r : ℝ) = 2 * N := by rw [hN]; ring
    rw [e4] at hn
    have hnt : ‖t‖ ≤ N + Fo / 4 := norm_of_bound t N Fo hNp hFo hn
    rw [← htr]
    have hc : ‖((2 * IwahoriModel.Rank.r : ℕ) : ℂ)‖ = N := by rw [Complex.norm_natCast, hN2]
    calc ‖t - ((2 * IwahoriModel.Rank.r : ℕ) : ℂ)‖ ≤ ‖t‖ + ‖((2 * IwahoriModel.Rank.r : ℕ) : ℂ)‖ := norm_sub_le _ _
      _ ≤ 4 * (IwahoriModel.Rank.r : ℝ) + rr := by rw [hc, e4]; linarith
  · intro h4 v
    have ht : trace X = ((2 * IwahoriModel.Rank.r : ℕ) : ℂ) := by rw [htr, h4]; exact map_natCast _ _
    have h := re_frobeniusForm_sub_smul_one z hz X hX 1
    have e1 : (star (1 : ℂ) * trace X).re = ((2 * IwahoriModel.Rank.r : ℕ) : ℝ) := by
      rw [ht, star_one, one_mul, Complex.natCast_re]
    rw [e1, Complex.normSq_one, hN4, hN2] at h
    have hE : (T - 1).map w.embedding = X - (1 : ℂ) • 1 := by
      ext i j; by_cases hij : i = j <;> simp [X, hij]
    rw [hE]
    calc majorantNormSq z ((X - (1 : ℂ) • 1) *ᵥ v) ≤ (frb z (X - (1 : ℂ) • 1)).re * majorantNormSq z v := majorantNormSq_mulVec_le_frobeniusForm z hP _ v
      _ ≤ rr * majorantNormSq z v := mul_le_mul_of_nonneg_right (by rw [h]; linarith) (majorantNormSq_nonneg z hP v)

end MonodromySchwarzBound

open MonodromySchwarzBound in
theorem MonodromySchwarzBound.disc_monodromy_of_majorantPosDef (F : Type) [Field F] [NumberField F] [IsCMField F] (hO : SchwarzOffDiagonal F) (hM : MajorantPosDef)
    (hN : SquareZeroLogMonodromy F) (hB : MonodromySignPosSemidef F) (hT : TrivialMonodromyRemovable F) : DiscMonodromyDichotomy F :=
  disc_monodromy_of_positivity (schwarzMatrixBall_of_schwarzOffDiagonal hM hO) (trInt F) hN (pos_of_sign hB) hT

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
namespace MonodromySchwarzBound

theorem splitForm_mulVec_inl_inr (y : BlockIndex₅ → ℂ) (i : Fin IwahoriModel.Rank.r) :
    (Sfm ℂ *ᵥ y) (Sum.inl i) = y (Sum.inr i) ∧ (Sfm ℂ *ᵥ y) (Sum.inr i) = y (Sum.inl i) := by
  constructor <;> simp [Sfm, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

theorem iso_plane (x : BlockIndex₅ → ℂ) (hx : ∀ i, x (Sum.inr i) = 0) : star x ⬝ᵥ (Sfm ℂ *ᵥ x) = 0 := by
  simp only [dotProduct, Fintype.sum_sum_type, Pi.star_apply, (splitForm_mulVec_inl_inr x _).1, (splitForm_mulVec_inl_inr x _).2, hx,
    star_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]

theorem pair_mv {m : Type} [Fintype m] (A : Matrix BlockIndex₅ m ℂ) (x : BlockIndex₅ → ℂ) (c : m → ℂ) :
    star x ⬝ᵥ (A *ᵥ c) = star (Aᴴ *ᵥ x) ⬝ᵥ c := by
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec]

theorem pair_mv' {m : Type} [Fintype m] (A : Matrix m BlockIndex₅ ℂ) (x : m → ℂ) (c : BlockIndex₅ → ℂ) :
    star x ⬝ᵥ (A *ᵥ c) = star (Aᴴ *ᵥ x) ⬝ᵥ c := by
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec]


theorem splitForm_dotProduct_frame_mulVec (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (c : Fin IwahoriModel.Rank.r → ℂ) :
    star (z *ᵥ c) ⬝ᵥ (Sfm ℂ *ᵥ (z *ᵥ c)) = star c ⬝ᵥ ((zᴴ * Sfm ℂ * z) *ᵥ c) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

theorem cross0 (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (c : Fin IwahoriModel.Rank.r → ℂ) (y : BlockIndex₅ → ℂ) (hy : (zᴴ * Sfm ℂ) *ᵥ y = 0) :
    star y ⬝ᵥ (Sfm ℂ *ᵥ (z *ᵥ c)) = 0 ∧ star (z *ᵥ c) ⬝ᵥ (Sfm ℂ *ᵥ y) = 0 := by
  constructor
  · rw [Matrix.mulVec_mulVec, pair_mv, Matrix.conjTranspose_mul, hermitian_conjTranspose_splitForm, hy]; simp
  · rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hy]; simp

theorem orth_pos (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) (y : BlockIndex₅ → ℂ)
    (hy : (zᴴ * Sfm ℂ) *ᵥ y = 0) (hy0 : y ≠ 0) : 0 < (star y ⬝ᵥ (Sfm ℂ *ᵥ y)).re := by
  have hneg : ∀ c : Fin IwahoriModel.Rank.r → ℂ, c ≠ 0 → 0 < -(star c ⬝ᵥ ((zᴴ * Sfm ℂ * z) *ᵥ c)).re := fun c hc => by
    have := hz.re_dotProduct_pos hc
    simpa only [Matrix.neg_mulVec, dotProduct_neg, map_neg, RCLike.re_to_complex] using this
  set z₂ : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ := fun i j => z (Sum.inr i) j with hz₂
  have hz2v : ∀ c i, (z *ᵥ c) (Sum.inr i) = (z₂ *ᵥ c) i := fun c i => rfl
  have hinj : ∀ c, z₂ *ᵥ c = 0 → c = 0 := fun c hc => by
    by_contra hne
    have h0 := iso_plane (z *ᵥ c) (fun i => by rw [hz2v, hc]; rfl)
    rw [splitForm_dotProduct_frame_mulVec] at h0
    have := hneg c hne; rw [h0] at this; simp at this
  have hdet : IsUnit z₂.det := by
    rw [isUnit_iff_ne_zero]; intro h
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    exact hc0 (hinj c hc)
  set y₂ : Fin IwahoriModel.Rank.r → ℂ := fun i => y (Sum.inr i) with hy₂
  set c : Fin IwahoriModel.Rank.r → ℂ := -(z₂⁻¹ *ᵥ y₂) with hc
  have hu : ∀ i, (y + z *ᵥ c) (Sum.inr i) = 0 := fun i => by
    rw [Pi.add_apply, hz2v]
    simp only [c, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv z₂ hdet, Matrix.one_mulVec]
    simp [y₂]
  have h0 := iso_plane _ hu
  have hexp : star (y + z *ᵥ c) ⬝ᵥ (Sfm ℂ *ᵥ (y + z *ᵥ c)) =
      star y ⬝ᵥ (Sfm ℂ *ᵥ y) + star c ⬝ᵥ ((zᴴ * Sfm ℂ * z) *ᵥ c) := by
    rw [star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, (cross0 z c y hy).1,
      (cross0 z c y hy).2, splitForm_dotProduct_frame_mulVec]; ring
  rw [hexp] at h0
  have hQ : star y ⬝ᵥ (Sfm ℂ *ᵥ y) = -(star c ⬝ᵥ ((zᴴ * Sfm ℂ * z) *ᵥ c)) := by linear_combination h0
  by_cases hc0 : c = 0
  · exfalso; apply hy0
    have hy2 : ∀ i, y (Sum.inr i) = 0 := by
      have h1 : z₂⁻¹ *ᵥ y₂ = 0 := neg_eq_zero.mp hc0
      have h2 := congrArg (z₂ *ᵥ ·) h1
      simp only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv z₂ hdet, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h2
      exact fun i => congrFun h2 i
    have hy1 : z₂ᴴ *ᵥ (fun i => y (Sum.inl i)) = 0 := by
      ext j
      have := congrFun hy j
      rw [← Matrix.mulVec_mulVec] at this
      have hw1 : ∀ i, (Sfm ℂ *ᵥ y) (Sum.inl i) = 0 := fun i => by rw [(splitForm_mulVec_inl_inr y i).1, hy2]
      have hw2 : ∀ i, (Sfm ℂ *ᵥ y) (Sum.inr i) = y (Sum.inl i) := fun i => (splitForm_mulVec_inl_inr y i).2
      generalize Sfm ℂ *ᵥ y = w at this hw1 hw2
      rw [← this]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hw1, hw2, mul_zero, Finset.sum_const_zero,
        zero_add, Matrix.conjTranspose_apply, z₂]
      rfl
    have hd2 : z₂ᴴ.det ≠ 0 := by
      rw [Matrix.det_conjTranspose]; exact fun h => (isUnit_iff_ne_zero.mp hdet) (star_eq_zero.mp h)
    have hy1' : (fun i => y (Sum.inl i)) = 0 := by
      by_contra hne
      exact hd2 (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hne, hy1⟩)
    ext k; rcases k with k | k
    · exact congrFun hy1' k
    · exact hy2 k
  · rw [hQ]; simpa using hneg c hc0


theorem herm_pair (H : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) (hH : Hᴴ = H) (a : Fin IwahoriModel.Rank.r → ℂ) :
    star (H *ᵥ a) ⬝ᵥ a = star a ⬝ᵥ (H *ᵥ a) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hH]

theorem majorantPosDef_holds : MajorantPosDef := by
  intro z hz
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hermitian_majorantMatrix_conjTranspose z, fun v hv => ?_⟩
  rw [Complex.lt_def]
  refine ⟨?_, by simpa using ((show (majorantMatrix z).IsHermitian from hermitian_majorantMatrix_conjTranspose z).im_star_dotProduct_mulVec_self v).symm⟩
  set H := -(zᴴ * Sfm ℂ * z) with hH
  have hGH : zᴴ * Sfm ℂ * z = -H := by rw [hH, neg_neg]
  have hHd : IsUnit H.det := isUnit_iff_ne_zero.mpr hz.det_pos.ne'
  have hHi : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hHd
  have hHh : Hᴴ = H := hz.1
  have hGi : (zᴴ * Sfm ℂ * z)⁻¹ = -H⁻¹ := by
    rw [hGH]; apply Matrix.inv_eq_left_inv; rw [neg_mul_neg, Matrix.nonsing_inv_mul H hHd]
  set b := (zᴴ * Sfm ℂ) *ᵥ v with hb
  set a := H⁻¹ *ᵥ b with ha
  have hHa : H *ᵥ a = b := by rw [ha, Matrix.mulVec_mulVec, hHi, Matrix.one_mulVec]
  set q := star a ⬝ᵥ (H *ᵥ a) with hq
  set v' := v + z *ᵥ a with hv'
  have horth : (zᴴ * Sfm ℂ) *ᵥ v' = 0 := by
    rw [hv', Matrix.mulVec_add, Matrix.mulVec_mulVec, hGH, Matrix.neg_mulVec, hHa, ← hb, add_neg_cancel]
  have hbq : star b ⬝ᵥ a = q := by rw [← hHa, herm_pair H hHh]
  have hvz : star v ⬝ᵥ (Sfm ℂ *ᵥ (z *ᵥ a)) = q := by
    rw [Matrix.mulVec_mulVec, pair_mv, Matrix.conjTranspose_mul, hermitian_conjTranspose_splitForm, ← hb, hbq]
  have hzv : star (z *ᵥ a) ⬝ᵥ (Sfm ℂ *ᵥ v) = q := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← hb, ← hHa]
  have e1 : star v' ⬝ᵥ (Sfm ℂ *ᵥ v') = star v ⬝ᵥ (Sfm ℂ *ᵥ v) + q := by
    rw [hv', star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hvz, hzv, splitForm_dotProduct_frame_mulVec,
      hGH, Matrix.neg_mulVec, dotProduct_neg, ← hq]; ring
  have e2 : star v ⬝ᵥ (majorantMatrix z *ᵥ v) = star v ⬝ᵥ (Sfm ℂ *ᵥ v) + 2 * q := by
    have hM : majorantMatrix z *ᵥ v = Sfm ℂ *ᵥ v - (2 : ℂ) • ((Sfm ℂ * z) *ᵥ ((zᴴ * Sfm ℂ * z)⁻¹ *ᵥ b)) := by
      rw [majorantMatrix, Matrix.sub_mulVec, Matrix.smul_mulVec, hb, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      simp only [Matrix.mul_assoc]
    rw [hM, dotProduct_sub, dotProduct_smul, pair_mv (Sfm ℂ * z) v, Matrix.conjTranspose_mul, hermitian_conjTranspose_splitForm, ← hb, hGi,
      Matrix.neg_mulVec, ← ha, dotProduct_neg, hbq, smul_eq_mul]; ring
  have hkey : star v ⬝ᵥ (majorantMatrix z *ᵥ v) = star v' ⬝ᵥ (Sfm ℂ *ᵥ v') + q := by
    rw [e2, e1]; ring
  rw [hkey, Complex.add_re, Complex.zero_re]
  have hS0 : 0 ≤ (star v' ⬝ᵥ (Sfm ℂ *ᵥ v')).re := by
    by_cases h0 : v' = 0
    · rw [h0]; simp
    · exact (orth_pos z hz v' horth h0).le
  by_cases ha0 : a = 0
  · have hvv : v' = v := by rw [hv', ha0, Matrix.mulVec_zero, add_zero]
    have hq0 : q = 0 := by rw [hq, ha0]; simp
    rw [hq0, Complex.zero_re, add_zero, hvv]
    exact orth_pos z hz v (by rw [← hvv]; exact horth) hv
  · have hqp : 0 < q.re := by
      have := hz.re_dotProduct_pos ha0
      simpa only [RCLike.re_to_complex] using this
    linarith

end MonodromySchwarzBound

open MonodromySchwarzBound in
theorem disc_monodromy_of_schwarzOffDiagonal (F : Type) [Field F] [NumberField F] [IsCMField F] (hO : SchwarzOffDiagonal F) (hN : SquareZeroLogMonodromy F)
    (hB : MonodromySignPosSemidef F) (hT : TrivialMonodromyRemovable F) : DiscMonodromyDichotomy F :=
  disc_monodromy_of_positivity (schwarzMatrixBall_of_schwarzOffDiagonal majorantPosDef_holds hO) (trInt F) hN (pos_of_sign hB) hT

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
namespace NegativeStandardFrames
open MonodromySchwarzBound

def frameUpperBlock₂ (Z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ := fun i j => Z (Sum.inl i) j
def frameLowerBlock₂ (Z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ := fun i j => Z (Sum.inr i) j
def normalisedCoord (Z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ := frameUpperBlock₂ Z * (frameLowerBlock₂ Z)⁻¹

theorem form_eq (Z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (y : Fin IwahoriModel.Rank.r → ℂ) :
    star y ⬝ᵥ ((Zᴴ * Sfm ℂ * Z) *ᵥ y) =
      star (frameLowerBlock₂ Z *ᵥ y) ⬝ᵥ (frameUpperBlock₂ Z *ᵥ y) + star (frameUpperBlock₂ Z *ᵥ y) ⬝ᵥ (frameLowerBlock₂ Z *ᵥ y) := by
  rw [← splitForm_dotProduct_frame_mulVec]
  simp only [dotProduct, Fintype.sum_sum_type, Pi.star_apply, (splitForm_mulVec_inl_inr _ _).1, (splitForm_mulVec_inl_inr _ _).2]
  rw [add_comm]; rfl

theorem star_dot (a b : Fin IwahoriModel.Rank.r → ℂ) : star a ⬝ᵥ b = star (star b ⬝ᵥ a) := by
  simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem re_form (Z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (y : Fin IwahoriModel.Rank.r → ℂ) :
    (star y ⬝ᵥ ((Zᴴ * Sfm ℂ * Z) *ᵥ y)).re = 2 * (star (frameLowerBlock₂ Z *ᵥ y) ⬝ᵥ (frameUpperBlock₂ Z *ᵥ y)).re := by
  rw [form_eq, Complex.add_re, star_dot (frameUpperBlock₂ Z *ᵥ y)]
  simp only [Complex.star_def, Complex.conj_re]; ring

theorem neg_re {Z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ} (hz : (-(Zᴴ * Sfm ℂ * Z)).PosDef) {y : Fin IwahoriModel.Rank.r → ℂ} (hy : y ≠ 0) :
    (star (frameLowerBlock₂ Z *ᵥ y) ⬝ᵥ (frameUpperBlock₂ Z *ᵥ y)).re < 0 := by
  have := hz.re_dotProduct_pos hy
  simp only [Matrix.neg_mulVec, dotProduct_neg, map_neg, RCLike.re_to_complex] at this
  rw [re_form] at this; linarith

theorem bot_det {Z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ} (hz : (-(Zᴴ * Sfm ℂ * Z)).PosDef) : (frameLowerBlock₂ Z).det ≠ 0 := by
  intro h
  obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have := neg_re hz hy0
  rw [hy] at this; simp at this

theorem re_normalisedCoord_form_neg {Z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ} (hz : (-(Zᴴ * Sfm ℂ * Z)).PosDef) {x : Fin IwahoriModel.Rank.r → ℂ} (hx : x ≠ 0) :
    (star x ⬝ᵥ (normalisedCoord Z *ᵥ x)).re < 0 := by
  have hu : IsUnit (frameLowerBlock₂ Z).det := isUnit_iff_ne_zero.mpr (bot_det hz)
  set y := (frameLowerBlock₂ Z)⁻¹ *ᵥ x with hy
  have hxy : frameLowerBlock₂ Z *ᵥ y = x := by rw [hy, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  have hy0 : y ≠ 0 := by rintro h; rw [h, Matrix.mulVec_zero] at hxy; exact hx hxy.symm
  have := neg_re hz hy0
  rwa [hxy, hy, Matrix.mulVec_mulVec, ← normalisedCoord] at this

def standardFrameMatrix (ζ : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ := fromRows ζ 1

theorem neg_std (ζ : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) (h : ∀ x : Fin IwahoriModel.Rank.r → ℂ, x ≠ 0 → (star x ⬝ᵥ (ζ *ᵥ x)).re < 0) :
    (-((standardFrameMatrix ζ)ᴴ * Sfm ℂ * standardFrameMatrix ζ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv => ?_⟩
  · show (-((standardFrameMatrix ζ)ᴴ * Sfm ℂ * standardFrameMatrix ζ))ᴴ = _
    rw [conjTranspose_neg, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hermitian_conjTranspose_splitForm,
      Matrix.mul_assoc]
  · have e1 : frameUpperBlock₂ (standardFrameMatrix ζ) = ζ := by ext i j; rfl
    have e2 : frameLowerBlock₂ (standardFrameMatrix ζ) = 1 := by ext i j; rfl
    have hf := form_eq (standardFrameMatrix ζ) v
    rw [e1, e2, Matrix.one_mulVec, star_dot (ζ *ᵥ v)] at hf
    simp only [Matrix.neg_mulVec, dotProduct_neg, hf]
    have := h v hv
    rw [Complex.lt_def]
    simp only [Complex.star_def, Complex.neg_re, Complex.add_re, Complex.conj_re, Complex.neg_im,
      Complex.add_im, Complex.conj_im, Complex.zero_re, Complex.zero_im]
    constructor <;> linarith

theorem mul_bot {Z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ} (hd : (frameLowerBlock₂ Z).det ≠ 0) : Z * (frameLowerBlock₂ Z)⁻¹ = standardFrameMatrix (normalisedCoord Z) := by
  ext (i | i) j
  · rfl
  · show (frameLowerBlock₂ Z * (frameLowerBlock₂ Z)⁻¹) i j = _
    rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd)]; rfl

end NegativeStandardFrames
end UnitaryCusps
end
end
