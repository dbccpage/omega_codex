import Gln.Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.CoefficientSystem
section
open Matrix Complex MeasureTheory
open scoped ComplexConjugate ComplexOrder MatrixOrder
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.WeylUnitaryTrick
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] {d : ℕ}
  (μ : Measure K) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] {ρ : K →* WeilDeligneTheory.Mat d ℂ}
def InverseGramMatrix (ρ : K →* WeilDeligneTheory.Mat d ℂ) (k : K) : Matrix (Fin d) (Fin d) ℂ := (ρ k⁻¹)ᴴ * ρ k⁻¹
theorem continuous_inverseGramMatrix (h : ∀ i j, Continuous fun k => ρ k i j) (i j) : Continuous fun k : K => InverseGramMatrix ρ k i j := by
  simp only [InverseGramMatrix, Matrix.mul_apply, conjTranspose_apply]
  refine continuous_finsetSum _ fun c _ => ?_
  have q : ∀ a b, Continuous fun k : K => ρ k⁻¹ a b := fun a b => (h a b).comp continuous_inv
  exact (continuous_star.comp (q c i)).mul (q c j)
theorem integrable_inverseGramMatrix (h : ∀ i j, Continuous fun k => ρ k i j) (i j) : Integrable (fun k : K => InverseGramMatrix ρ k i j) μ :=
  (continuous_inverseGramMatrix h i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
def AveragedHermitianMatrix (ρ : K →* WeilDeligneTheory.Mat d ℂ) : Matrix (Fin d) (Fin d) ℂ := of fun i j => ∫ k : K, InverseGramMatrix ρ k i j ∂μ
theorem Hi_conj (h : ∀ i j, Continuous fun k => ρ k i j) (A B : Matrix (Fin d) (Fin d) ℂ) (i j) :
    (A * AveragedHermitianMatrix μ ρ * B) i j = ∫ k : K, (A * InverseGramMatrix ρ k * B) i j ∂μ := by
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [integral_finsetSum _ fun b _ => ?_]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_finsetSum _ fun a _ => ((integrable_inverseGramMatrix μ h a b).const_mul _).mul_const _]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_mul_const, integral_const_mul]; rfl
  · exact integrable_finsetSum _ fun a _ => ((integrable_inverseGramMatrix μ h a b).const_mul _).mul_const _
theorem Hi_inv (h : ∀ i j, Continuous fun k => ρ k i j) (k₀ : K) : (ρ k₀)ᴴ * AveragedHermitianMatrix μ ρ * ρ k₀ = AveragedHermitianMatrix μ ρ := by
  ext i j
  rw [Hi_conj μ h]
  have e : ∀ k : K, ((ρ k₀)ᴴ * InverseGramMatrix ρ k * ρ k₀) i j = InverseGramMatrix ρ (k₀⁻¹ * k) i j := fun k => by
    simp only [InverseGramMatrix, _root_.mul_inv_rev, inv_inv, map_mul, conjTranspose_mul, Matrix.mul_assoc]
  simp only [e]
  exact integral_mul_left_eq_self (fun k : K => InverseGramMatrix ρ k i j) k₀⁻¹
theorem hermitian_inverseGramMatrix_conjTranspose (k : K) : (InverseGramMatrix ρ k)ᴴ = InverseGramMatrix ρ k := by simp [InverseGramMatrix, conjTranspose_mul]
theorem Hi_herm : (AveragedHermitianMatrix μ ρ).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, AveragedHermitianMatrix, of_apply]
  rw [show star (∫ k : K, InverseGramMatrix ρ k j i ∂μ) = ∫ k : K, star (InverseGramMatrix ρ k j i) ∂μ from (integral_conj).symm]
  refine integral_congr_ae (.of_forall fun k => ?_)
  have := congrFun (congrFun (hermitian_inverseGramMatrix_conjTranspose (ρ := ρ) k) i) j
  simpa [conjTranspose_apply] using this
def nf (ρ : K →* WeilDeligneTheory.Mat d ℂ) (x : Fin d → ℂ) (k : K) : ℝ := ∑ c, ‖(ρ k⁻¹ *ᵥ x) c‖ ^ 2
theorem nf_eq (x : Fin d → ℂ) (k : K) : star x ⬝ᵥ (InverseGramMatrix ρ k *ᵥ x) = (nf ρ x k : ℂ) := by
  rw [InverseGramMatrix, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
  simp only [dotProduct, nf, Pi.star_apply, Complex.star_def, Complex.conj_mul']
  push_cast; rfl
theorem continuous_nf (h : ∀ i j, Continuous fun k => ρ k i j) (x : Fin d → ℂ) : Continuous (nf ρ x) := by
  have q : ∀ a b, Continuous fun k : K => ρ k⁻¹ a b := fun a b => (h a b).comp continuous_inv
  have : nf ρ x = fun k : K => ∑ c, ‖∑ b, ρ k⁻¹ c b * x b‖ ^ 2 := rfl
  rw [this]
  exact continuous_finsetSum _ fun c _ => ((continuous_finsetSum _ fun b _ => (q c b).mul continuous_const).norm).pow 2
theorem nf_pos {x : Fin d → ℂ} (hx : x ≠ 0) (k : K) : 0 < nf ρ x k := by
  have y0 : ρ k⁻¹ *ᵥ x ≠ 0 := fun e => hx (by
    have : ρ k *ᵥ ρ k⁻¹ *ᵥ x = x := by rw [mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, one_mulVec]
    rw [e, mulVec_zero] at this; exact this.symm)
  obtain ⟨c, hc⟩ := Function.ne_iff.1 y0
  exact Finset.sum_pos' (fun _ _ => by positivity) ⟨c, Finset.mem_univ _, by
    have : ‖(ρ k⁻¹ *ᵥ x) c‖ ≠ 0 := norm_ne_zero_iff.2 hc
    positivity⟩
theorem Hi_pos (h : ∀ i j, Continuous fun k => ρ k i j) : (AveragedHermitianMatrix μ ρ).PosDef := .of_dotProduct_mulVec_pos (Hi_herm μ) fun x hx => by
  have f1 : star x ⬝ᵥ (AveragedHermitianMatrix μ ρ *ᵥ x) = ∫ k : K, star x ⬝ᵥ (InverseGramMatrix ρ k *ᵥ x) ∂μ := by
    simp only [dotProduct, mulVec, AveragedHermitianMatrix, of_apply, Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ((integrable_inverseGramMatrix μ h i j).mul_const _).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => ((integrable_inverseGramMatrix μ h i j).mul_const _).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_mul_const]
  obtain ⟨k₀, -, hk⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty (continuous_nf (ρ := ρ) h x).continuousOn
  have ce : ∫ k : K, (nf ρ x k : ℂ) ∂μ = ((∫ k : K, nf ρ x k ∂μ : ℝ) : ℂ) := integral_ofReal
  simp only [nf_eq] at f1
  rw [f1, ce]
  have : nf ρ x k₀ ≤ ∫ k : K, nf ρ x k ∂μ := by
    have i2 : Integrable (nf ρ x) μ := (continuous_nf h x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc nf ρ x k₀ = ∫ k : K, nf ρ x k₀ ∂μ := by simp
      _ ≤ _ := integral_mono (integrable_const _) i2 fun k => hk (Set.mem_univ k)
  exact_mod_cast (nf_pos hx k₀).trans_le this
include μ in
theorem ex_P₀ (h : ∀ i j, Continuous fun k => ρ k i j) : ∃ P P' : Matrix (Fin d) (Fin d) ℂ, P * P' = 1 ∧ P' * P = 1 ∧
    ∀ k, (P * ρ k * P')ᴴ * (P * ρ k * P') = 1 := by
  have hp := Hi_pos μ h
  obtain ⟨X, hX, -, e⟩ := CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts (a := AveragedHermitianMatrix μ ρ) hp.isHermitian
    (QuasispectrumRestricts.nnreal_of_nonneg hp.posSemidef.nonneg)
  have hs : Xᴴ = X := hX
  have dn : IsUnit X.det := by
    have : (AveragedHermitianMatrix μ ρ).det ≠ 0 := hp.det_pos.ne'
    rw [← e, det_mul] at this
    exact isUnit_iff_ne_zero.2 (left_ne_zero_of_mul this)
  have hs' : (X⁻¹)ᴴ = X⁻¹ := by rw [conjTranspose_nonsing_inv, hs]
  refine ⟨X, X⁻¹, mul_nonsing_inv X dn, nonsing_inv_mul X dn, fun k => ?_⟩
  have hi := Hi_inv μ h k
  rw [conjTranspose_mul, conjTranspose_mul, hs, hs']
  calc X⁻¹ * ((ρ k)ᴴ * X) * (X * ρ k * X⁻¹) = X⁻¹ * ((ρ k)ᴴ * (X * X) * ρ k) * X⁻¹ := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [e, hi, ← e, ← Matrix.mul_assoc, nonsing_inv_mul X dn, Matrix.one_mul, mul_nonsing_inv X dn]
omit [MeasurableSpace K] [BorelSpace K] in
theorem ex_P (h : ∀ i j, Continuous fun k => ρ k i j) : ∃ P P' : Matrix (Fin d) (Fin d) ℂ, P * P' = 1 ∧ P' * P = 1 ∧
    ∀ k, (P * ρ k * P')ᴴ * (P * ρ k * P') = 1 := by
  letI : MeasurableSpace K := borel K
  haveI : BorelSpace K := ⟨rfl⟩
  haveI : IsProbabilityMeasure (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts K)) := ⟨Measure.haarMeasure_self⟩
  exact ex_P₀ (Measure.haarMeasure ⊤) h
end AutomorphicCohomology.WeylUnitaryTrick
end
end
section
open Matrix Complex Module
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace AutomorphicCohomology.DualWeightShift
open UnitaryBaseChange UnitaryBaseChange.Wt
open AutomorphicRepresentationsGL hiding ev
open AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.E
section sh
variable {ι B : Type} [Fintype ι] [DecidableEq ι] [Ring B] [Algebra ℂ B]
theorem sh_ap {C : Type} [Ring C] [Algebra ℂ C] (F : Matrix ι ι C) (c : ℂ) (p q : ι) :
    (F + c • (1 : Matrix ι ι C)) p q = F p q + (if p = q then c else 0) • 1 := by
  by_cases r : p = q <;> simp [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, r]
theorem auxiliary_condition {E : Matrix ι ι B} (h : SatisfiesGlRelations E) (c : ℂ) : SatisfiesGlRelations (E + c • (1 : Matrix ι ι B)) := fun x y a b => by
  have H := h x y a b
  have c1 : ∀ (X : B) (u : ℂ), (u • (1 : B)) * X = X * (u • 1) := fun X u => by
    rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  have cm : ∀ (A D : B) (u v : ℂ), (A + u • 1) * (D + v • 1) - (D + v • 1) * (A + u • 1) = A * D - D * A := fun A D u v => by
    rw [add_mul, add_mul, mul_add, mul_add, mul_add, mul_add, c1 D u, c1 (v • 1) u, ← c1 A v]
    abel
  simp only [sh_ap, cm, H]
  by_cases r : y = a
  · subst r
    by_cases t : x = b
    · subst t; simp
    · simp [t]
  · have r' : ¬ a = y := fun q => r q.symm
    simp [r, r']
theorem Ps_sh (F : Matrix ι ι B) (c : ℂ) : OppositeTranspose (F + c • (1 : Matrix ι ι B)) = OppositeTranspose F + c • (1 : Matrix ι ι Bᵐᵒᵖ) := by
  ext a b
  by_cases r : a = b
  · subst r; simp [OppositeTranspose, Matrix.one_apply]
  · simp [OppositeTranspose, Matrix.one_apply, r, Ne.symm r]
end sh
variable {n d : ℕ} {ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ} {a : Fin n → ℤ}
theorem tr_sc (M : Matrix (Fin n) (Fin n) (Matrix (Fin d) (Fin d) ℂ)) (c : ℂ) (m : ℕ)
    (h : ∀ k, ∃ q : ℂ, (M ^ k).trace = q • 1) : ∃ q : ℂ, ((M + c • 1) ^ m).trace = q • 1 := by
  have cm : Commute M (c • (1 : Matrix (Fin n) (Fin n) (Matrix (Fin d) (Fin d) ℂ))) := (Commute.one_right M).smul_right c
  rw [cm.add_pow, Matrix.trace_sum]
  choose q hq using h
  refine ⟨∑ k ∈ Finset.range (m + 1), c ^ (m - k) * (m.choose k) * q k, ?_⟩
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : M ^ k * (c • (1 : Matrix (Fin n) (Fin n) (Matrix (Fin d) (Fin d) ℂ))) ^ (m - k) * ((m.choose k : ℕ) : Matrix (Fin n) (Fin n) (Matrix (Fin d) (Fin d) ℂ)) =
      (c ^ (m - k) * (m.choose k : ℂ)) • M ^ k := by
    rw [smul_pow, one_pow, mul_smul_comm, mul_one, ← nsmul_eq_mul' , smul_comm, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_comm]
  rw [e, Matrix.trace_smul, hq, smul_smul]
theorem trace_pow_dual_eq_smul_one (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (c : ℂ) (m : ℕ) :
    ((-(MatrixUnitDerivativeMatrix ξ)ᵀ + c • (1 : Matrix (Fin n) (Fin n) (Matrix (Fin d) (Fin d) ℂ))) ^ m).trace =
      UnitaryWhittaker.pp (fun i => -((a i : ℂ) + rhoB n i) + c) m • 1 := by
  obtain ⟨q, hq⟩ := tr_sc (-(MatrixUnitDerivativeMatrix ξ)ᵀ) c m fun k => ⟨_, val_dual h k⟩
  obtain ⟨hA, hI, v, v0, hv⟩ := h
  have key := highestWeight_trace_pow_eq_pp_smul (E := OppositeTranspose (-(MatrixUnitDerivativeMatrix ξ)ᵀ) + c • 1) (auxiliary_condition (satisfiesGlRelations_oppositeTranspose_neg_transpose (satisfiesGlRelations_matrixUnitDerivativeMatrix hA)) c) (opMulVecLinear v) (fun i => -(a i : ℂ) + c)
    (fun x y t e => ?_) (fun x t => ?_) m 1
  · rw [mul_one, ← Ps_sh, ← Ps_pow, Ps_tr, opMulVecLinear_apply, MulOpposite.unop_op, hq,
      show (fun i => -(a i : ℂ) + c - rhoB n i) = fun i => -((a i : ℂ) + rhoB n i) + c from funext fun i => by ring] at key
    have k2 : q • v = UnitaryWhittaker.pp (fun i => -((a i : ℂ) + rhoB n i) + c) m • v := by
      simpa [opMulVecLinear_apply, smul_mulVec] using key
    have k3 : (q - UnitaryWhittaker.pp (fun i => -((a i : ℂ) + rhoB n i) + c) m) • v = 0 := by rw [sub_smul, k2, sub_self]
    rcases smul_eq_zero.1 k3 with e | e
    · rw [hq, sub_eq_zero.1 e]
    · exact (v0 e).elim
  · rw [sh_ap, if_neg e.ne, zero_smul, add_zero, opMulVecLinear_apply, Ps_neg, MulOpposite.unop_mul, MulOpposite.unop_op, ← mulVec_mulVec, neg_mulVec, matrixUnitDerivativeMatrix_mulVec_eq_zero_of_lt hA hv e]
    simp
  · rw [sh_ap, if_pos rfl, add_mul, map_add, smul_mul_assoc, one_mul, map_smul, add_smul]
    congr 1
    rw [opMulVecLinear_apply, opMulVecLinear_apply, Ps_neg, MulOpposite.unop_mul, MulOpposite.unop_op, ← mulVec_mulVec, neg_mulVec, Fm_diag_mulVec_highestWeightVector hA hv x]
    simp [mulVec_smul, mulVec_neg]
end AutomorphicCohomology.DualWeightShift
end
end
section
open Matrix Complex Module
open scoped ComplexConjugate Kronecker Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace AutomorphicCohomology.KroneckerCoefficientDerivative
open UnitaryBaseChange UnitaryBaseChange.Wt
open AutomorphicRepresentationsGL hiding ev
open AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.E
variable {n d e : ℕ}
theorem det_line (Z : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt (fun t : ℝ => ((1 : Matrix (Fin n) (Fin n) ℂ) + (t : ℂ) • Z).det) Z.trace 0 := by
  have e1 : (fun t : ℝ => ((1 : Matrix (Fin n) (Fin n) ℂ) + (t : ℂ) • Z).det) = fun t : ℝ =>
      1 + Z.trace * (t : ℂ) + ((Matrix.det (1 + (Polynomial.X : Polynomial ℂ) • Z.map Polynomial.C)).divX.divX.eval (t : ℂ)) * (t : ℂ) ^ 2 :=
    funext fun t => Matrix.det_one_add_smul (t : ℂ) Z
  rw [e1]
  set P := (Matrix.det (1 + (Polynomial.X : Polynomial ℂ) • Z.map Polynomial.C)).divX.divX
  have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 (0 : ℝ) := Complex.ofRealCLM.hasDerivAt
  have h1 : HasDerivAt (fun t : ℝ => P.eval (t : ℂ)) (P.derivative.eval ((0 : ℝ) : ℂ) * 1) (0 : ℝ) :=
    (P.hasDerivAt ((0 : ℝ) : ℂ)).comp_ofReal.congr_deriv (by simp)
  have h2 := ((h0.const_mul Z.trace).const_add 1).add (h1.mul (h0.pow 2))
  exact HasDerivAt.congr_deriv h2 (by simp)
theorem det_der (Z : Matrix (Fin n) (Fin n) ℂ) : HasDerivAt (fun t : ℝ => (matrixExpGL Z t).val.det) Z.trace 0 := by
  let F : (Fin n → Fin n → ℂ) → ℂ := fun x => (Matrix.of x).det
  have hF : DifferentiableAt ℝ F (fun a b => (1 : Matrix (Fin n) (Fin n) ℂ) a b) :=
    ((contDiff_complex_det (n := n)).restrict_scalars ℝ).differentiable (by simp) _
  have g1 : HasDerivAt (fun t : ℝ => fun a b => (matrixExpGL Z t).val a b) (fun a b => Z a b) 0 :=
    hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun b => by simpa [expG_zero] using exp_deriv Z 0 a b
  have g2 : HasDerivAt (fun t : ℝ => fun a b => ((1 : Matrix (Fin n) (Fin n) ℂ) + (t : ℂ) • Z) a b) (fun a b => Z a b) 0 :=
    hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun b => by
      have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 (0 : ℝ) := Complex.ofRealCLM.hasDerivAt
      simpa [Matrix.add_apply, Matrix.smul_apply] using (h0.mul_const (Z a b)).const_add ((1 : Matrix (Fin n) (Fin n) ℂ) a b)
  have c1 : HasDerivAt (fun t : ℝ => (Matrix.of fun a b => (matrixExpGL Z t).val a b).det) _ 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (f := fun t : ℝ => fun a b => (matrixExpGL Z t).val a b) (l := F) 0 hF.hasFDerivAt g1
      (by funext a b; simp [expG_zero])
  have c2 : HasDerivAt (fun t : ℝ => (Matrix.of fun a b => ((1 : Matrix (Fin n) (Fin n) ℂ) + (t : ℂ) • Z) a b).det) _ 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (f := fun t : ℝ => fun a b => ((1 : Matrix (Fin n) (Fin n) ℂ) + (t : ℂ) • Z) a b) (l := F) 0 hF.hasFDerivAt g2
      (by funext a b; simp)
  have u := c2.unique (det_line Z)
  rw [u] at c1
  exact c1
theorem nrm_der (Z : Matrix (Fin n) (Fin n) ℂ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => ‖(matrixExpGL Z t).val.det‖ ^ (-s)) (-s * Z.trace.re) 0 := by
  have hd := det_der Z
  have hsq := hd.norm_sq
  have hv : (matrixExpGL Z 0).val.det = 1 := by simp [expG_zero]
  have h2 := hsq.rpow_const (p := -s / 2) (Or.inl (by simp [hv]))
  have e : (fun t : ℝ => (‖(matrixExpGL Z t).val.det‖ ^ 2) ^ (-s / 2)) = fun t : ℝ => ‖(matrixExpGL Z t).val.det‖ ^ (-s) := funext fun t => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; push_cast; ring
  have h3 := h2
  simp only [e] at h3
  refine h3.congr_deriv ?_
  simp [hv]
  ring
variable {ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ} {ξ' : GL (Fin n) ℂ →* WeilDeligneTheory.Mat e ℂ}
def k1 (e : ℕ) : Matrix (Fin d) (Fin d) ℂ →+* Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ where
  toFun x := x ⊗ₖ 1
  map_one' := by simp
  map_mul' x y := by rw [← mul_kronecker_mul]; simp
  map_zero' := by simp
  map_add' x y := by simp [add_kronecker]
def k2 (d : ℕ) : Matrix (Fin e) (Fin e) ℂ →+* Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ where
  toFun x := 1 ⊗ₖ x
  map_one' := by simp
  map_mul' x y := by rw [← mul_kronecker_mul]; simp
  map_zero' := by simp
  map_add' x y := by simp [kronecker_add]
theorem k1_ap (x : Matrix (Fin d) (Fin d) ℂ) : k1 e x = x ⊗ₖ 1 := rfl
theorem k2_ap (x : Matrix (Fin e) (Fin e) ℂ) : k2 d x = 1 ⊗ₖ x := rfl
def conjugateMatrix₃ (Z : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ := Z.map (starRingEnd ℂ)
def dV (ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ) (ξ' : GL (Fin n) ℂ →* WeilDeligneTheory.Mat e ℂ) (s : ℝ) (Z : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ :=
  k1 e (dX ξ Z) + k2 d (dX ξ' (conjugateMatrix₃ Z)) + ((-s * Z.trace.re : ℝ) : ℂ) • 1
theorem cT (Z : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (matrixExpGL Z t) = matrixExpGL (conjugateMatrix₃ Z) t := by
  refine Units.ext ?_
  have h : ∀ A : Matrix (Fin n) (Fin n) ℂ, A.map (starRingEnd ℂ) = Aᴴᵀ := fun A => by ext; simp
  show (matrixExpGL Z t).val.map (starRingEnd ℂ) = _
  rw [expG_val, expG_val, h, ← Matrix.exp_conjTranspose, ← Matrix.exp_transpose]
  congr 1
  ext a b
  simp [conjugateMatrix₃]
theorem der (hA : Alg ξ) (hB : Alg ξ') (s : ℝ) (Z : Matrix (Fin n) (Fin n) ℂ) (p q : Fin d × Fin e) :
    HasDerivAt (fun t : ℝ => (((‖(matrixExpGL Z t).val.det‖ ^ (-s) : ℝ) : ℂ) • (ξ (matrixExpGL Z t) ⊗ₖ ξ' (Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (matrixExpGL Z t)))) p q)
      (dV ξ ξ' s Z p q) 0 := by
  have h1 := hA.has Z p.1 q.1
  have h2 := hB.has (conjugateMatrix₃ Z) p.2 q.2
  have h3 : HasDerivAt (fun t : ℝ => ((‖(matrixExpGL Z t).val.det‖ ^ (-s) : ℝ) : ℂ)) ((-s * Z.trace.re : ℝ) : ℂ) 0 := (nrm_der Z s).ofReal_comp
  have h := h3.mul (h1.mul h2)
  have o : (1 : Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ) p q = (1 : Matrix (Fin d) (Fin d) ℂ) p.1 q.1 * (1 : Matrix (Fin e) (Fin e) ℂ) p.2 q.2 := by
    rw [← one_kronecker_one]; rfl
  refine (h.congr_of_eventuallyEq (.of_forall fun t => ?_)).congr_deriv ?_
  · simp only [Matrix.smul_apply, kroneckerMap_apply, cT, smul_eq_mul]; rfl
  · simp only [dV, Pi.mul_apply, Matrix.add_apply, Matrix.smul_apply, k1_ap, k2_ap, kroneckerMap_apply, o, expG_zero, map_one, smul_eq_mul]
    simp
    ring
theorem dW_eq_dV (hA : Alg ξ) (hB : Alg ξ') (s : ℝ) (c : (complexGLSymmetricSpace n).CoefficientSystem (Fin d × Fin e))
    (hc : ∀ g, c.W g = ((‖g.val.det‖ ^ (-s) : ℝ) : ℂ) • (ξ g ⊗ₖ ξ' (Matrix.GeneralLinearGroup.map (starRingEnd ℂ) g))) (Z) :
    c.dW Z = dV ξ ξ' s Z.1 := by
  ext p q
  refine (c.hasDerivAtCoefficient Z p q).unique ?_
  have := der (ξ := ξ) (ξ' := ξ') hA hB s Z.1 p q
  refine this.congr_of_eventuallyEq (.of_forall fun t => ?_)
  show (c.W (matrixExpGL Z.1 t)) p q = _
  rw [hc]
theorem conjMatrix_add (X Y : Matrix (Fin n) (Fin n) ℂ) : conjugateMatrix₃ (X + Y) = conjugateMatrix₃ X + conjugateMatrix₃ Y := by ext; simp [conjugateMatrix₃]
theorem conjMatrix_smul (r : ℝ) (X : Matrix (Fin n) (Fin n) ℂ) : conjugateMatrix₃ (r • X) = r • conjugateMatrix₃ X := by ext; simp [conjugateMatrix₃]
theorem exD (hA : Alg ξ) (hB : Alg ξ') (s : ℝ) : ∃ D : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ,
    ∀ Z, D Z = dV ξ ξ' s Z := by
  obtain ⟨L, hL⟩ := hA.lin
  obtain ⟨L', hL'⟩ := hB.lin
  refine ⟨{ toFun := dV ξ ξ' s, map_add' := fun X Y => ?_, map_smul' := fun r X => ?_ }, fun _ => rfl⟩
  · simp only [dV, ← hL, ← hL', map_add, conjMatrix_add, Matrix.trace_add, Complex.add_re]
    rw [mul_add, Complex.ofReal_add, add_smul]
    abel
  · have e1 : ((r : ℂ)) • X = r • X := Complex.coe_smul r X
    have e2 : ((r : ℂ)) • conjugateMatrix₃ X = r • conjugateMatrix₃ X := Complex.coe_smul r _
    have e3 : ∀ x : Matrix (Fin d) (Fin d) ℂ, k1 e ((r : ℂ) • x) = (r : ℂ) • k1 e x := fun x => smul_kronecker _ _ _
    have e4 : ∀ x : Matrix (Fin e) (Fin e) ℂ, k2 d ((r : ℂ) • x) = (r : ℂ) • k2 d x := fun x => kronecker_smul _ _ _
    have hk1 : k1 e (L (r • X)) = r • k1 e (L X) := by rw [← e1, map_smul, e3, Complex.coe_smul]
    have hk2 : k2 d (L' (conjugateMatrix₃ (r • X))) = r • k2 d (L' (conjugateMatrix₃ X)) := by rw [conjMatrix_smul, ← e2, map_smul, e4, Complex.coe_smul]
    have ht : (((-s * (r • X).trace.re : ℝ) : ℂ)) • (1 : Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ) =
        r • (((-s * X.trace.re : ℝ) : ℂ) • (1 : Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ)) := by
      rw [Matrix.trace_smul, ← Complex.coe_smul r (_ • _), smul_smul]
      congr 1
      simp only [Complex.smul_re, smul_eq_mul]
      push_cast
      ring
    simp only [dV, ← hL, ← hL', RingHom.id_apply, smul_add]
    rw [hk1, hk2, ht]
theorem lieD (hA : Alg ξ) (hB : Alg ξ') (s : ℝ) {D : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ}
    (hD : ∀ Z, D Z = dV ξ ξ' s Z) : IsRealLieHom (A := Matrix _ _ ℂ) D := fun X Y => by
  have c : ∀ x y, k2 d y * k1 e x = k1 e x * k2 d y := fun x y => by
    show (1 ⊗ₖ y) * (x ⊗ₖ 1) = (x ⊗ₖ 1) * (1 ⊗ₖ y)
    rw [← mul_kronecker_mul, ← mul_kronecker_mul]; simp
  have t : (X * Y - Y * X).trace = 0 := by rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  have ec : conjugateMatrix₃ (X * Y - Y * X) = conjugateMatrix₃ X * conjugateMatrix₃ Y - conjugateMatrix₃ Y * conjugateMatrix₃ X := by
    ext a b
    simp [conjugateMatrix₃, Matrix.mul_apply, Matrix.sub_apply]
  have c1 : ∀ (T : Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ) (u : ℂ), (u • (1 : Matrix _ _ ℂ)) * T = T * (u • 1) := fun T u => by
    rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  have cm : ∀ (A B : Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ) (u v : ℂ), (A + u • 1) * (B + v • 1) - (B + v • 1) * (A + u • 1) = A * B - B * A := fun A B u v => by
    rw [add_mul, add_mul, mul_add, mul_add, mul_add, mul_add, c1 B u, c1 (v • 1) u, ← c1 A v]
    abel
  simp only [hD, dV]
  rw [cm, t, ec, lie_dX_commutator hA, lie_dX_commutator hB]
  simp only [Complex.zero_re, mul_zero, Complex.ofReal_zero, zero_smul, add_zero, map_sub, map_mul, add_mul, mul_add, c]
  abel
section val
variable {a : Fin n → ℤ} {b : Fin n → ℤ} {s : ℝ} {D : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ}
theorem conjMatrix_single (x y : Fin n) : conjugateMatrix₃ (single x y (1 : ℂ)) = single x y 1 := by
  ext i j
  by_cases h : i = x ∧ j = y <;> simp [conjugateMatrix₃, single_apply, h]
theorem conjMatrix_I_smul_single (x y : Fin n) : conjugateMatrix₃ (I • single x y (1 : ℂ)) = -I • single x y 1 := by
  ext i j
  by_cases h : x = i ∧ y = j
  · simp [conjugateMatrix₃, single_apply, h]
  · simp [conjugateMatrix₃, single_apply, h]
theorem dVE (hA : Alg ξ) (hB : Alg ξ') (x y : Fin n) :
    dV ξ ξ' s (single x y 1) = k1 e (MatrixUnitDerivativeMatrix ξ x y) + k2 d (MatrixUnitDerivativeMatrix ξ' x y) + (-(s : ℂ) * (if x = y then 1 else 0)) • 1 ∧
    dV ξ ξ' s (I • single x y 1) = I • k1 e (MatrixUnitDerivativeMatrix ξ x y) + (-I) • k2 d (MatrixUnitDerivativeMatrix ξ' x y) := by
  have t1 : (single x y (1 : ℂ)).trace = if x = y then 1 else 0 := by
    by_cases h : x = y
    · subst h; simp
    · simp [h, Matrix.trace_single_eq_of_ne _ _ _ h]
  constructor
  · simp only [dV, conjMatrix_single, t1, MatrixUnitDerivativeMatrix, of_apply]
    congr 2
    by_cases h : x = y <;> simp [h]
  · have e3 : ∀ (u : ℂ) x', k1 e (u • x' : Matrix (Fin d) (Fin d) ℂ) = u • k1 e x' := fun u x' => smul_kronecker _ _ _
    have e4 : ∀ (u : ℂ) x', k2 d (u • x' : Matrix (Fin e) (Fin e) ℂ) = u • k2 d x' := fun u x' => kronecker_smul _ _ _
    have t2 : (I • single x y (1 : ℂ)).trace.re = 0 := by
      rw [Matrix.trace_smul, t1]
      by_cases h : x = y <;> simp [h]
    simp only [dV, conjMatrix_I_smul_single, t2, mul_zero, Complex.ofReal_zero, zero_smul, add_zero, dX_smul hA, dX_smul hB, e3, e4, MatrixUnitDerivativeMatrix, of_apply]
theorem holV (hA : Alg ξ) (hB : Alg ξ') (hD : ∀ Z, D Z = dV ξ ξ' s Z) (x y : Fin n) :
    holomorphicPartMatrix (A := Matrix _ _ ℂ) D x y = k1 e (MatrixUnitDerivativeMatrix ξ x y) + (-((s : ℂ) / 2) * (if x = y then 1 else 0)) • 1 := by
  obtain ⟨e1, e2⟩ := dVE (s := s) hA hB x y
  simp only [holomorphicPartMatrix, of_apply, hD, e1, e2]
  match_scalars <;> first | ring1 | linear_combination (1 / 2 : ℂ) * I_mul_I | linear_combination (-1 / 2 : ℂ) * I_mul_I
theorem antiV (hA : Alg ξ) (hB : Alg ξ') (hD : ∀ Z, D Z = dV ξ ξ' s Z) (x y : Fin n) :
    antiholomorphicPartMatrix (A := Matrix _ _ ℂ) D x y = k2 d (MatrixUnitDerivativeMatrix ξ' x y) + (-((s : ℂ) / 2) * (if x = y then 1 else 0)) • 1 := by
  obtain ⟨e1, e2⟩ := dVE (s := s) hA hB x y
  simp only [antiholomorphicPartMatrix, of_apply, hD, e1, e2]
  match_scalars <;> first | ring1 | linear_combination (1 / 2 : ℂ) * I_mul_I | linear_combination (-1 / 2 : ℂ) * I_mul_I
theorem sh_map {p r : Type} [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r] (f : Matrix p p ℂ →+* Matrix r r ℂ) (hf : ∀ (c : ℂ) x, f (c • x) = c • f x)
    (F : Matrix (Fin n) (Fin n) (Matrix p p ℂ)) (H : Matrix (Fin n) (Fin n) (Matrix r r ℂ)) (c : ℂ)
    (h : ∀ x y, H x y = f (F x y) + (-c * (if x = y then 1 else 0)) • 1) : -Hᵀ = (-Fᵀ + c • 1).map f := by
  ext1 x y
  rw [Matrix.map_apply, AutomorphicCohomology.DualWeightShift.sh_ap, map_add, hf, map_one]
  simp only [Matrix.neg_apply, transpose_apply, h, map_neg, neg_add_rev]
  by_cases t : x = y
  · subst t; simp; abel
  · simp [t, Ne.symm t]
end val
end AutomorphicCohomology.KroneckerCoefficientDerivative
end
end
