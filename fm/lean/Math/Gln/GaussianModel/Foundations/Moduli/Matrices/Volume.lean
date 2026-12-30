import Mathlib

noncomputable section
namespace GaussianFoundations.Moduli.Matrices
open Module Submodule RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def logVol (U : Submodule ℝ E) (g : E ≃ₗ[ℝ] E) : ℝ := Real.log ((g.toLinearMap ∘ₗ U.subtype).normDet ^ 2)

theorem normDet_ne (U : Submodule ℝ E) (g : E ≃ₗ[ℝ] E) : (g.toLinearMap ∘ₗ U.subtype).normDet ^ 2 ≠ 0 :=
  pow_ne_zero _ fun h => LinearMap.normDet_eq_zero_iff_ker_ne_bot.1 h (by simp)

theorem logVol_trans (U : Submodule ℝ E) (g h : E ≃ₗ[ℝ] E) : logVol U (g ≪≫ₗ h) = logVol (U.map g.toLinearMap) h + logVol U g := by
  rw [logVol, logVol, logVol, ← Real.log_mul (normDet_ne _ _) (normDet_ne _ _), ← mul_pow, LinearEquiv.coe_trans, LinearMap.comp_assoc,
    LinearMap.normDet_comp]
  have e : (g.toLinearMap ∘ₗ U.subtype).range = U.map g.toLinearMap := by rw [LinearMap.range_comp, range_subtype]
  rw [← e]; rfl

theorem normDet_eq_gram {n} {e : Fin n → E} (o : Orthonormal ℝ e) {U : Submodule ℝ E} (h : span ℝ (Set.range e) = U) (g : E ≃ₗ[ℝ] E) :
    (g.toLinearMap ∘ₗ U.subtype).normDet ^ 2 = (Matrix.gram ℝ (g ∘ e)).det := by
  subst h
  have := (g.toLinearMap ∘ₗ Submodule.subtype _).normDet_sq_eq_det_gram ((Basis.span o.linearIndependent).toOrthonormalBasis
    (by convert orthonormal_span o; simp))
  simpa [Function.comp_def] using this

theorem det_gram_cons {n} (x : E) (v : Fin n → E) :
    (Matrix.gram ℝ (Fin.cons x v : Fin (n + 1) → E)).det = ‖(span ℝ (Set.range v))ᗮ.starProjection x‖ ^ 2 * (Matrix.gram ℝ v).det := by
  set U := span ℝ (Set.range v)
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun ℝ).1 (U.starProjection_apply_mem x)
  have row (y : E) : ⟪x, y⟫ + -∑ i, c i * ⟪v i, y⟫ = ⟪Uᗮ.starProjection x, y⟫ := by
    simp [← hc, inner_sub_left, sum_inner, inner_smul_left, ← sub_eq_add_neg]
  have zero (i) : ⟪Uᗮ.starProjection x, v i⟫ = 0 := inner_left_of_mem_orthogonal (subset_span (Set.mem_range_self i)) (Uᗮ.starProjection_apply_mem x)
  have self : ⟪Uᗮ.starProjection x, x⟫ = ‖Uᗮ.starProjection x‖ ^ 2 := Uᗮ.re_inner_starProjection_eq_normSq x
  have := Matrix.det_updateRow_sum (Matrix.gram ℝ (Fin.cons x v : Fin (n + 1) → E)) 0 (Fin.cons 1 (-c))
  rw [Fin.cons_zero, one_smul] at this
  generalize Uᗮ.starProjection x = z at *
  rw [← this, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, row, zero, self]
  left; congr 1

theorem height_ne {U : Submodule ℝ E} {x : E} (h : x ∉ U) : ‖Uᗮ.starProjection x‖ ≠ 0 := by
  rwa [Ne, norm_eq_zero, starProjection_apply_eq_zero_iff, orthogonal_orthogonal]

theorem logVol_sup_span {U : Submodule ℝ E} {x : E} (h : x ∉ U) :
    ∃ C, ∀ g, logVol (U ⊔ ℝ ∙ x) g = logVol U g + 2 * Real.log ‖(U.map g.toLinearMap)ᗮ.starProjection (g x)‖ + C := by
  let b := stdOrthonormalBasis ℝ U
  let e := U.subtype ∘ b
  have o : Orthonormal ℝ e := b.orthonormal.comp_linearIsometry U.subtypeₗᵢ
  have s : span ℝ (Set.range e) = U := by
    rw [Set.range_comp, ← map_span, ← b.coe_toBasis, b.toBasis.span_eq, map_subtype_top]
  obtain ⟨r, hr, n⟩ : ∃ r : ℝ, r ≠ 0 ∧ ‖r • (x - U.starProjection x)‖ = 1 :=
    ⟨‖Uᗮ.starProjection x‖⁻¹, inv_ne_zero (height_ne h), by simpa [norm_smul] using inv_mul_cancel₀ (height_ne h)⟩
  have o' : Orthonormal ℝ (Fin.cons (r • (x - U.starProjection x)) e : Fin _ → E) :=
    orthonormal_vecCons_iff.2 ⟨n, fun i => by rw [inner_smul_left, starProjection_inner_eq_zero x (e i) (b i).2, mul_zero], o⟩
  have s' : span ℝ (Set.range (Fin.cons (r • (x - U.starProjection x)) e : Fin _ → E)) = U ⊔ ℝ ∙ x := by
    rw [Fin.range_cons, span_insert, s, span_singleton_smul_eq hr.isUnit, sup_comm, ← comap_map_mkQ, ← comap_map_mkQ]
    simp only [map_span, Set.image_singleton, map_sub, mkQ_apply, (Quotient.mk_eq_zero U).2 (U.starProjection_apply_mem x), sub_zero]
  refine ⟨2 * Real.log r, fun g => ?_⟩
  have z : (U.map g.toLinearMap)ᗮ.starProjection (g (U.starProjection x)) = 0 := starProjection_orthogonal_apply_eq_zero (by simp)
  have m : span ℝ (Set.range (g ∘ e)) = U.map g.toLinearMap := by
    rw [Set.range_comp]; exact (map_span g.toLinearMap _).symm.trans (congrArg _ s)
  have p := height_ne (show g x ∉ U.map g.toLinearMap by simpa)
  rw [logVol, normDet_eq_gram o' s', Fin.comp_cons, det_gram_cons, ← normDet_eq_gram o s]
  simp only [m, map_smul, map_sub, z, sub_zero, norm_smul]
  rw [Real.log_mul (by positivity) (normDet_ne _ _), Real.log_pow, Real.log_mul (by positivity) p, logVol, Real.norm_eq_abs, Real.log_abs]
  ring

theorem logVol_submodular (A B : Submodule ℝ E) : ∃ C, ∀ g, logVol (A ⊔ B) g + logVol (A ⊓ B) g ≤ logVol A g + logVol B g + C := by
  suffices h : ∀ X : Submodule ℝ E, X.FG → X ≤ A → ∃ C, ∀ g, logVol (B ⊔ X) g + logVol (A ⊓ B) g ≤ logVol (A ⊓ B ⊔ X) g + logVol B g + C by
    simpa [sup_comm] using h A (IsNoetherian.noetherian _) le_rfl
  intro X f
  induction X, f using fg_sup_span_induction with
  | bot => exact fun _ => ⟨0, by simp [add_comm]⟩
  | sup X x _ ih =>
    rw [sup_le_iff, span_singleton_le_iff_mem, ← sup_assoc, ← sup_assoc]
    intro ⟨l, m⟩
    have le : A ⊓ B ⊔ X ≤ B ⊔ X := sup_le_sup_right inf_le_right _
    by_cases h : x ∈ B ⊔ X
    · have h' : x ∈ A ⊓ B ⊔ X := by rw [inf_sup_assoc_of_le _ l]; exact ⟨m, h⟩
      rw [sup_eq_left.2 ((span_singleton_le_iff_mem ..).2 h), sup_eq_left.2 ((span_singleton_le_iff_mem ..).2 h')]
      exact ih l
    obtain ⟨C, hC⟩ := ih l
    obtain ⟨C₁, h₁⟩ := logVol_sup_span h
    obtain ⟨C₂, h₂⟩ := logVol_sup_span fun m => h (le m)
    refine ⟨C + C₁ - C₂, fun g => ?_⟩
    have : Real.log ‖((B ⊔ X).map g.toLinearMap)ᗮ.starProjection (g x)‖ ≤ Real.log ‖((A ⊓ B ⊔ X).map g.toLinearMap)ᗮ.starProjection (g x)‖ := by
      refine Real.log_le_log ((norm_nonneg _).lt_of_ne' (height_ne (by rwa [mem_map_equiv, g.symm_apply_apply]))) ?_
      rw [← starProjection_comp_starProjection_of_le (orthogonal_le (map_mono le))]
      exact norm_starProjection_apply_le ..
    linarith [hC g, h₁ g, h₂ g]

theorem abs_log_sub_le {x : ℝ} (h : |x| ≤ 1 / 2) : |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := by
  have := Real.abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg]; linarith) 1
  simp only [Finset.sum_range_one, abs_neg] at this
  calc _ ≤ x ^ 2 / (1 - |x|) := by simpa [neg_add_eq_sub] using this
    _ ≤ _ := by rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg x]

theorem logVol_near (U : Submodule ℝ E) {g : E ≃ₗ[ℝ] E} {K : E →L[ℝ] E} (e : ∀ x, g x = x + K x) (small : ‖K‖ ≤ 1 / 6) :
    ∃ b : OrthonormalBasis (Fin (finrank ℝ U)) ℝ U, |logVol U g - 2 * ∑ i, ⟪(b i : E), K (b i)⟫| ≤ finrank ℝ E * (19 * ‖K‖ ^ 2) := by
  have s := (g.toLinearMap ∘ₗ U.subtype).isSymmetric_adjoint_comp_self
  refine ⟨s.eigenvectorBasis rfl, ?_⟩
  have ev (i) : s.eigenvalues rfl i = ‖g (s.eigenvectorBasis rfl i)‖ ^ 2 := by
    have := congrArg (⟪s.eigenvectorBasis rfl i, ·⟫) (s.apply_eigenvectorBasis rfl i)
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, inner_smul_right, OrthonormalBasis.inner_eq_one] at this
    simpa using this.symm
  have d := (LinearMap.normDet_sq _).trans (s.det_eq_prod_eigenvalues rfl)
  simp only [ev, RCLike.ofReal_real_eq_id, id] at d
  generalize s.eigenvectorBasis rfl = b at *
  rw [logVol, d, Real.log_prod (Finset.prod_ne_zero_iff.1 (d ▸ normDet_ne U g)), Finset.mul_sum, ← Finset.sum_sub_distrib]
  have one {x : E} (n : ‖x‖ = 1) : |Real.log (‖g x‖ ^ 2) - 2 * ⟪x, K x⟫| ≤ 19 * ‖K‖ ^ 2 := by
    have h₁ : ‖K x‖ ≤ ‖K‖ := K.unit_le_opNorm x n.le
    have h₂ := abs_le.1 (abs_real_inner_le_norm x (K x))
    have h₃ : ‖K x‖ ^ 2 ≤ ‖K‖ ^ 2 := by gcongr
    rw [n] at h₂
    have h₄ : |2 * ⟪x, K x⟫ + ‖K x‖ ^ 2| ≤ 3 * ‖K‖ := by rw [abs_le]; constructor <;> nlinarith [norm_nonneg (K x)]
    have h₅ := abs_le.1 (abs_log_sub_le (h₄.trans (by linarith)))
    have h₆ := sq_le_sq' (abs_le.1 h₄).1 (abs_le.1 h₄).2
    rw [e, norm_add_sq_real, n, one_pow, add_assoc, abs_le]
    constructor <;> linarith [sq_nonneg ‖K x‖]
  grw [Finset.abs_sum_le_sum_abs, Finset.sum_le_sum fun i _ => one (x := b i) (b.norm_eq_one i), ← U.finrank_le]
  simp

end GaussianFoundations.Moduli.Matrices
