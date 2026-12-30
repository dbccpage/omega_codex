import Mathlib
import Gln.ZilberPink.SiegelEffective.EffectiveSizes.SiegelQuadraticForm
import Gln.ZilberPink.SiegelEffective.EffectiveSizes.IntegralMatrices

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private lemma app_add' (v : MatrixTensorSquare₂ g ℝ) (X Y : Mat g ℝ) : app v (X + Y) = app v X + app v Y := by
  ext i j
  simp [app, mul_add, Finset.sum_add_distrib]

private lemma app_smul' (v : MatrixTensorSquare₂ g ℝ) (a : ℝ) (X : Mat g ℝ) : app v (a • X) = a • app v X := by
  ext i j
  simp [app, Finset.mul_sum, mul_left_comm]

private lemma mulVec_eq_app (v : MatrixTensorSquare₂ g ℝ) (w : SymplecticIndex g × SymplecticIndex g → ℝ) :
    v *ᵥ w = fun q => app v (Matrix.of fun i j => w (i, j)) q.1 q.2 :=
  rfl

private lemma of_mulVec_eq_app (v : MatrixTensorSquare₂ g ℝ) (w : SymplecticIndex g × SymplecticIndex g → ℝ) :
    (Matrix.of fun i j => (v *ᵥ w) (i, j)) = app v (Matrix.of fun i j => w (i, j)) :=
  rfl

private lemma dotProduct_kronecker_mulVec (M M' : Mat g ℝ) (x y : SymplecticIndex g × SymplecticIndex g → ℝ) :
    x ⬝ᵥ kroneckerMap (· * ·) M M' *ᵥ y =
      ((Matrix.of fun i j => x (i, j))ᵀ * M * (Matrix.of fun i j => y (i, j)) * M'ᵀ).trace := by
  simp only [dotProduct, mulVec, trace, diag, mul_apply, transpose_apply, of_apply,
    kroneckerMap_apply, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ => ?_
  conv_lhs =>
    rw [Finset.sum_comm]
    enter [2, b]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma trace_le_card_of_mul_self {κ : Type} [Fintype κ] [DecidableEq κ] (P : Matrix κ κ ℝ)
    (h : P * P = P) : P.trace ≤ Fintype.card κ := by
  have hf : IsIdempotentElem (Matrix.toLin' P) := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h]
  rw [← Matrix.trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ hf).trace]
  have := Submodule.finrank_le (LinearMap.range (Matrix.toLin' P))
  rw [Module.finrank_fintype_fun_eq_card] at this
  exact_mod_cast this

private lemma eq_of_dotProduct_mulVec {κ : Type} [Fintype κ] [DecidableEq κ] (M M' : Matrix κ κ ℝ)
    (h : ∀ x y : κ → ℝ, x ⬝ᵥ M *ᵥ y = x ⬝ᵥ M' *ᵥ y) : M = M' := by
  ext a b
  simpa [mulVec_single, single_dotProduct] using h (Pi.single a 1) (Pi.single b 1)

private lemma J_mul_transpose_mul_J {𝔩 : Lie g} (h : InSymplecticLieAlgebra₂ 𝔩) {Z : Mat g ℝ} (hZ : Z ∈ rs 𝔩) :
    J (Fin g) ℝ * Zᵀ * J (Fin g) ℝ = Z := by
  have hJ : (Rat.castHom ℝ).mapMatrix (J (Fin g) ℚ) = J (Fin g) ℝ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.J, Matrix.one_apply, apply_ite]
  have key : Zᵀ * J (Fin g) ℝ + J (Fin g) ℝ * Z = 0 := by
    change Z ∈ Submodule.span ℝ _ at hZ
    induction hZ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      have h₀ := congrArg (Rat.castHom ℝ).mapMatrix (h A hA)
      rw [map_add, map_mul, map_mul, map_zero, hJ] at h₀
      simpa [RingHom.mapMatrix_apply, Matrix.transpose_map] using h₀
    | zero => simp
    | add x y _ _ hx hy =>
      rw [transpose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, hx, hy, add_zero]
    | smul a x _ hx =>
      rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]
  have h₁ : Zᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * Z) := eq_neg_of_add_eq_zero_left key
  rw [Matrix.mul_assoc, h₁, Matrix.mul_neg, ← Matrix.mul_assoc, J_squared, Matrix.neg_mul,
    Matrix.one_mul, neg_neg]

private lemma map_mul_mul_of_commute (e : Mat g ℝ → Mat g ℝ) (C : Mat g ℝ) (hC : C * C = -1)
    (hadd : ∀ X Y, e (X + Y) = e X + e Y) (hsmul : ∀ (a : ℝ) X, e (a • X) = a • e X)
    (hcomm : ∀ Y, e (C * Y - Y * C) = C * e Y - e Y * C) (Y : Mat g ℝ) :
    e (C * Y * C) = C * e Y * C := by
  have hneg : ∀ X, e (-X) = -e X := fun X => by simpa using hsmul (-1) X
  have key : ∀ M : Mat g ℝ,
      C * M * C = -M - (1 / 2 : ℝ) • (C * (C * M - M * C) - (C * M - M * C) * C) := by
    intro M
    have h2 : C * (C * M - M * C) - (C * M - M * C) * C =
        C * C * M - C * M * C - C * M * C + M * (C * C) := by noncomm_ring
    rw [h2, hC]
    simp only [neg_mul, one_mul, mul_neg, mul_one]
    module
  rw [key Y, key (e Y), sub_eq_add_neg, hadd, hneg, hneg, hsmul, hcomm, hcomm, ← sub_eq_add_neg]

private lemma map_J_transpose_J {𝔩 : Lie g} (h : InSymplecticLieAlgebra₂ 𝔩) (e : Mat g ℝ → Mat g ℝ) (N : ℝ)
    (hnd : ∀ Y ∈ rs 𝔩, (∀ Z ∈ rs 𝔩, (Y * Z).trace = 0) → Y = 0)
    (he1 : ∀ Y, e Y ∈ rs 𝔩) (he2 : ∀ Y ∈ rs 𝔩, e Y = N • Y)
    (he3 : ∀ Y Z, (e Y * Z).trace = (Y * e Z).trace) (X : Mat g ℝ) :
    e (J (Fin g) ℝ * Xᵀ * J (Fin g) ℝ) = J (Fin g) ℝ * (e X)ᵀ * J (Fin g) ℝ := by
  rw [J_mul_transpose_mul_J h (he1 X)]
  refine sub_eq_zero.1 (hnd _ (sub_mem (he1 _) (he1 _)) fun Z hZ => ?_)
  have hX : (J (Fin g) ℝ * Xᵀ * J (Fin g) ℝ * Z).trace = (X * Z).trace := by
    calc (J (Fin g) ℝ * Xᵀ * J (Fin g) ℝ * Z).trace
        = ((J (Fin g) ℝ * Xᵀ * J (Fin g) ℝ * Z)ᵀ).trace := (trace_transpose _).symm
      _ = (Zᵀ * (J (Fin g) ℝ)ᵀ * X * (J (Fin g) ℝ)ᵀ).trace := by
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = ((J (Fin g) ℝ)ᵀ * Zᵀ * (J (Fin g) ℝ)ᵀ * X).trace := by
        rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = (Z * X).trace := by
        simp only [J_transpose, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
          J_mul_transpose_mul_J h hZ]
      _ = (X * Z).trace := trace_mul_comm _ _
  rw [Matrix.sub_mul, trace_sub, he3, he3, he2 Z hZ, Matrix.mul_smul, Matrix.mul_smul, trace_smul,
    trace_smul, hX, sub_self]

private lemma trace_qf_form_eq_trace_cx_conj (τ : Pt g) (hC : cx τ * cx τ = -1) (X Y : Mat g ℝ) :
    (Xᵀ * qf τ * Y * (qf τ)⁻¹).trace =
      (J (Fin g) ℝ * Xᵀ * J (Fin g) ℝ * (cx τ * Y * cx τ)).trace := by
  have hinv : (qf τ)⁻¹ = -(cx τ * J (Fin g) ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [qf, neg_mul_neg, show J (Fin g) ℝ * cx τ * (cx τ * J (Fin g) ℝ) =
      J (Fin g) ℝ * (cx τ * cx τ) * J (Fin g) ℝ by simp only [Matrix.mul_assoc], hC,
      mul_neg_one, neg_mul, J_squared, neg_neg]
  rw [hinv, qf]
  simp only [mul_neg, neg_mul, neg_neg]
  rw [show Xᵀ * (J (Fin g) ℝ * cx τ) * Y * (cx τ * J (Fin g) ℝ) =
      Xᵀ * J (Fin g) ℝ * (cx τ * Y * cx τ) * J (Fin g) ℝ by simp only [Matrix.mul_assoc],
    trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem exists_effective_projector_size_bound (hL1 : L1) (hL5 : L5) (g : ℕ) (c : ℝ) (R₀ : ℕ) (hR : SiegelEffective.Big R₀) (hκ : g ≤ R₀) (hc : 0 < c)
    (hcR : c⁻¹ ≤ R₀) : ∃ C : ℝ, C ≤ SiegelEffective.E 10 R₀ ∧ SiegelEffective.LemSat g c C := by
  have hS3 := S3_holds
  obtain ⟨c₁, b1, hc₁, h₄⟩ := siegel_quadratic_form_comparable_of_reduced g c hc R₀ hR hκ hcR
  obtain ⟨c₂, b2, hc₂, h₁⟩ := inverse_bound_of_comparable_diagonal (SymplecticIndex g) c₁ hc₁ _ (hR.E 2) (SiegelEffective.up (SiegelEffective.io1 hR hκ)) b1
  rw [SiegelEffective.E_E] at b2
  have hc₃ : 0 < min c₁ c₂ := lt_min hc₁ hc₂
  have b3 : (min c₁ c₂ ^ 2)⁻¹ ≤ SiegelEffective.E 4 R₀ := SiegelEffective.le_E_succ_of_realScaleLe (k := 3) hR (by
    have := SiegelEffective.inv_min_le (SiegelEffective.upR (k := 3) b1) (SiegelEffective.upR b2); repeat' first | exact SiegelEffective.Le.atom (by with_reducible assumption) | exact SiegelEffective.LeR.at' (by with_reducible assumption) (by positivity) | exact SiegelEffective.LeR.sqrt (by with_reducible assumption) | (with_reducible first | apply SiegelEffective.Le.add | apply SiegelEffective.Le.mul | apply SiegelEffective.Le.pow | apply SiegelEffective.Le.fact | apply SiegelEffective.LeR.cast | apply SiegelEffective.LeR.add | apply SiegelEffective.LeR.mul | apply SiegelEffective.LeR.pow | apply SiegelEffective.LeR.div | apply SiegelEffective.LeR.sub | apply SiegelEffective.LeR.abs | apply SiegelEffective.LeR.log | apply SiegelEffective.LeR.inv_mul | apply SiegelEffective.LeR.inv_pow | apply SiegelEffective.LeR.inv_div) | exact SiegelEffective.Le.num | exact SiegelEffective.LeR.num)
  obtain ⟨_, -, -, h₁'⟩ := inverse_bound_of_comparable_diagonal (SymplecticIndex g × SymplecticIndex g) (min c₁ c₂ ^ 2) (by positivity) _ (hR.E 4) (SiegelEffective.up (SiegelEffective.io2 hR hκ)) b3
  obtain ⟨C₅, b5, h₅⟩ := integral_matrix_bound_weighted_form (SymplecticIndex g × SymplecticIndex g) (min c₁ c₂ ^ 2) (by positivity) _ (hR.E 4) (SiegelEffective.up (SiegelEffective.io2 hR hκ)) b3
  rw [SiegelEffective.E_E] at b5
  refine ⟨C₅ * (4 * g ^ 2 + 1), SiegelEffective.mul_le_E_succ_of_realScaleLe (k := 9) hR (SiegelEffective.upR b5) (by positivity) (by have := SiegelEffective.up0 9 hκ; repeat' first | exact SiegelEffective.Le.atom (by with_reducible assumption) | exact SiegelEffective.LeR.at' (by with_reducible assumption) (by positivity) | exact SiegelEffective.LeR.sqrt (by with_reducible assumption) | (with_reducible first | apply SiegelEffective.Le.add | apply SiegelEffective.Le.mul | apply SiegelEffective.Le.pow | apply SiegelEffective.Le.fact | apply SiegelEffective.LeR.cast | apply SiegelEffective.LeR.add | apply SiegelEffective.LeR.mul | apply SiegelEffective.LeR.pow | apply SiegelEffective.LeR.div | apply SiegelEffective.LeR.sub | apply SiegelEffective.LeR.abs | apply SiegelEffective.LeR.log | apply SiegelEffective.LeR.inv_mul | apply SiegelEffective.LeR.inv_pow | apply SiegelEffective.LeR.inv_div) | exact SiegelEffective.Le.num | exact SiegelEffective.LeR.num),
    fun 𝔩 τ N hτ hN hD => ?_⟩
  clear b1 b2 b3 b5 hcR hκ hR
  set Q := qf τ
  obtain ⟨hW, -⟩ := h₄ τ hτ
  obtain ⟨-, hW'⟩ := h₁ _ _ hW
  have hW₃ := (hS3 (SymplecticIndex g) (SymplecticIndex g) c₁ Q _ hc₁ hW).1 _ hc₃ (min_le_left _ _)
  have hW₃' := (hS3 (SymplecticIndex g) (SymplecticIndex g) c₂ Q⁻¹ _ hc₂ hW').1 _ hc₃ (min_le_right _ _)
  have hK := ((hS3 (SymplecticIndex g) (SymplecticIndex g) _ Q _ hc₃ hW₃).2 Q⁻¹ _ hW₃').1
  set K := kroneckerMap (· * ·) Q Q⁻¹
  have hKu : IsUnit K.det := (isUnit_iff_isUnit_det K).1 (PosDef.isUnit (h₁' K _ hK).1)
  have hC : cx τ * cx τ = -1 := ((hL1 g).1 τ hτ.1).1
  obtain ⟨-, hnd, -, hDen, -, hCharacterProjectionTrace⟩ := hL5 g 𝔩 τ hN
  obtain ⟨v, hv⟩ := (hDen N).1 hD
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hv.1
  obtain ⟨he1, he2, he3, he4⟩ := hCharacterProjectionTrace N v hv
  set V : MatrixTensorSquare₂ g ℝ := v.map (Int.cast : ℤ → ℝ)
  have hVV : V * V = (N : ℝ) • V := by
    refine ext_of_mulVec_single fun b => ?_
    rw [← mulVec_mulVec, smul_mulVec, mulVec_eq_app V (V *ᵥ _), of_mulVec_eq_app, he2 _ (he1 _)]
    rfl
  have hsym : K * V = Vᵀ * K := by
    refine eq_of_dotProduct_mulVec _ _ fun x y => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x Vᵀ, vecMul_transpose,
      dotProduct_kronecker_mulVec, dotProduct_kronecker_mulVec, hW'.1.eq, trace_qf_form_eq_trace_cx_conj τ hC,
      trace_qf_form_eq_trace_cx_conj τ hC, mulVec_eq_app V x, mulVec_eq_app V y]
    change (J (Fin g) ℝ * (Matrix.of fun i j => x (i, j))ᵀ * J (Fin g) ℝ *
        (cx τ * app V (Matrix.of fun i j => y (i, j)) * cx τ)).trace =
      (J (Fin g) ℝ * (app V (Matrix.of fun i j => x (i, j)))ᵀ * J (Fin g) ℝ *
        (cx τ * (Matrix.of fun i j => y (i, j)) * cx τ)).trace
    rw [← map_J_transpose_J hN.2.1 (app V) N hnd he1 he2 he3, he3,
      map_mul_mul_of_commute (app V) (cx τ) hC (app_add' V) (app_smul' V) he4]
  have hadj : K⁻¹ * Vᵀ * K = V := by
    rw [Matrix.mul_assoc, ← hsym, ← Matrix.mul_assoc, nonsing_inv_mul K hKu, Matrix.one_mul]
  have htr : (Vᵀ * K * V * K⁻¹).trace ≤ (4 * g ^ 2 + 1) * (N : ℝ) ^ 2 := by
    have hP : ((N : ℝ)⁻¹ • V) * ((N : ℝ)⁻¹ • V) = (N : ℝ)⁻¹ • V := by
      rw [smul_mul_smul_comm, hVV, smul_smul]
      congr 1
      field_simp
    have h1 := trace_le_card_of_mul_self _ hP
    rw [trace_smul, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, smul_eq_mul] at h1
    have h2 : V.trace ≤ N * ((g + g) * (g + g) : ℕ) := by
      rw [inv_mul_le_iff₀ hN0] at h1
      exact h1
    rw [← hsym, Matrix.mul_assoc K, Matrix.mul_assoc K, trace_mul_comm K, Matrix.mul_assoc,
      nonsing_inv_mul K hKu, Matrix.mul_one, hVV, trace_smul, smul_eq_mul]
    push_cast at h2
    nlinarith
  have hν : (0 : ℝ) < (4 * g ^ 2 + 1) * (N : ℝ) ^ 2 := by positivity
  have hb := h₅ K _ _ {v} hK hν (by rintro A rfl; exact htr) v rfl
    (by change K⁻¹ * Vᵀ * K ∈ _; rw [hadj]; exact Submodule.subset_span ⟨v, rfl, rfl⟩)
  refine ⟨v, fun a b => ?_, hv.2⟩
  calc |(v a b : ℝ)| ≤ C₅ * ((4 * g ^ 2 + 1) * (N : ℝ) ^ 2) := hb a b
    _ = C₅ * (4 * g ^ 2 + 1) * (N : ℝ) ^ 2 := by ring

theorem effectiveProjectorSizeBound_of (hL1 : L1) (hL5 : L5) : SiegelEffective.EffectiveProjectorSizeBound := fun g c R₀ hR hκ hc hcR 𝔩 τ N h1 h2 h3 =>
  let ⟨_, b, H⟩ := exists_effective_projector_size_bound hL1 hL5 g c R₀ hR hκ hc hcR
  (H 𝔩 τ N h1 h2 h3).imp fun _ h => ⟨fun i j => (h.1 i j).trans
    (mul_le_mul_of_nonneg_right (SiegelEffective.upR b) (by positivity)), h.2⟩

end SiegelZilberPink

