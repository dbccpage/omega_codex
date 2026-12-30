import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.Defs
import Gln.Reciprocity.RegularWeight.RepresentationTheory.InvariantForms.TruncatedExponential
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.BlockSumField
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.IsomorphismInvariance
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity.RightTranslation
open DeRhamReciprocity.AlgebraicLieAlgebraParts MvPolynomial

variable {F ι : Type} [Field F] [Fintype ι]

theorem rightTranslation_X (g : Matrix ι ι F) (q : ι × ι) :
    rT g (X q) = ∑ k, X (q.1, k) * C (g k q.2) := by
  simp [rT]

theorem rightTranslation_mul (g h : Matrix ι ι F) (f : MvPolynomial (ι × ι) F) :
    rT (g * h) f = rT g (rT h f) := by
  have e : rT (g * h) = (rT g).comp (rT h) := by
    apply MvPolynomial.algHom_ext
    intro q
    simp only [AlgHom.comp_apply, rightTranslation_X, map_sum, map_mul, MvPolynomial.algHom_C, Matrix.mul_apply,
      Finset.mul_sum, Finset.sum_mul, mul_assoc, algebraMap_eq]
    rw [Finset.sum_comm]
  rw [e]; rfl

theorem rightTranslation_one [DecidableEq ι] (f : MvPolynomial (ι × ι) F) : rT (1 : Matrix ι ι F) f = f := by
  have e : rT (1 : Matrix ι ι F) = AlgHom.id F _ := by
    apply MvPolynomial.algHom_ext
    intro q
    simp [rightTranslation_X, Matrix.one_apply, apply_ite C]
  rw [e]; rfl

theorem lin_deg (g : Matrix ι ι F) (q : ι × ι) :
    (∑ k, X (q.1, k) * C (g k q.2) : MvPolynomial (ι × ι) F).totalDegree ≤ 1 := by
  refine totalDegree_finsetSum_le fun k _ => ?_
  refine (totalDegree_mul _ _).trans ?_
  simp [totalDegree_C]

theorem rightTranslation_mem_restrictTotalDegree (g : Matrix ι ι F) (d : ℕ) (f : MvPolynomial (ι × ι) F)
    (hf : f ∈ restrictTotalDegree (ι × ι) F d) : rT g f ∈ restrictTotalDegree (ι × ι) F d := by
  rw [mem_restrictTotalDegree] at hf ⊢
  conv_lhs => rw [as_sum f]
  rw [map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  refine le_trans ?_ ((le_totalDegree hm).trans hf)
  rw [rT, aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  simp only [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine Finset.sum_le_sum fun q _ => ?_
  refine (totalDegree_pow _ _).trans ?_
  simpa using Nat.mul_le_mul_left (m q) (lin_deg g q)

def chi (e : ι → F) (m : (ι × ι) →₀ ℕ) : F := m.prod fun q k => e q.2 ^ k

theorem rightTranslation_diagonal_monomial [DecidableEq ι] (e : ι → F) (m : (ι × ι) →₀ ℕ) :
    rT (Matrix.diagonal e) (monomial m 1) = chi e m • monomial m (1 : F) := by
  have hX : ∀ q : ι × ι, (∑ k, X (q.1, k) * C (Matrix.diagonal e k q.2) : MvPolynomial (ι × ι) F)
      = C (e q.2) * X q := by
    intro q
    simp [Matrix.diagonal_apply, apply_ite C, mul_comm]
  rw [rT, aeval_monomial]
  simp only [hX, mul_pow, Finsupp.prod_mul, map_one, one_mul, chi, smul_eq_C_mul, monomial_eq,
    map_finsuppProd, map_pow]

end DeRhamReciprocity.RightTranslation
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity.TorusCharacterNonvanishing
open DeRhamReciprocity.AlgebraicLieAlgebraParts DeRhamReciprocity.AlgebraicGroupJordan MvPolynomial DeRhamReciprocity.RightTranslation

theorem diag_ne {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι] (s P : Matrix ι ι F) (e : ι → F)
    (hs : IsUnit s) (hP : IsUnit P) (he : s = P * Matrix.diagonal e * P⁻¹) (j : ι) : e j ≠ 0 := by
  have h1 : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).1 hP)
  have hd : Matrix.diagonal e = P⁻¹ * s * P := by
    rw [he, show P⁻¹ * (P * Matrix.diagonal e * P⁻¹) * P = (P⁻¹ * P) * Matrix.diagonal e * (P⁻¹ * P) by
      simp only [Matrix.mul_assoc], h1, Matrix.one_mul, Matrix.mul_one]
  have hu : IsUnit (Matrix.diagonal e) := by
    rw [hd]; exact ((Matrix.isUnit_nonsing_inv_iff.2 hP).mul hs).mul hP
  have hdet := ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero
  rw [Matrix.det_diagonal] at hdet
  exact Finset.prod_ne_zero_iff.1 hdet j (Finset.mem_univ j)

theorem chi_ne {F ι : Type} [Field F] (e : ι → F) (he : ∀ j, e j ≠ 0) (m : (ι × ι) →₀ ℕ) :
    chi e m ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun q _ => pow_ne_zero _ (he q.2)

theorem trU_holds : TrU := by
  intro F ι _ _ _ _ _ s u hs hsu ⟨P, e, hP, he⟩ hU d
  classical
  obtain ⟨N, hN⟩ := hU d
  have hne := diag_ne s P e hs hP he
  let Λ : Finset F := (Finsupp.finite_of_degree_le (σ := ι × ι) d).toFinset.image (chi e)
  obtain ⟨r, hr⟩ := DeRhamReciprocity.HermiteInterpolationAction.herm Λ (fun l => l⁻¹) N
  refine ⟨Polynomial.X * r, fun f hf => ?_⟩
  let S := (rT s).toLinearMap
  let U := (rT u).toLinearMap
  have hT : (rT (s * u)).toLinearMap = S * U := LinearMap.ext fun g => rightTranslation_mul s u g
  have hSU : S * U = U * S := LinearMap.ext fun g => by
    show rT s (rT u g) = rT u (rT s g)
    rw [← rightTranslation_mul, ← rightTranslation_mul, hsu]
  have hPP : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).1 hP)
  have hPi : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).1 hP)
  have hsP : s * P = P * Matrix.diagonal e := by
    rw [he, Matrix.mul_assoc, hPi, Matrix.mul_one]
  have key : ∀ m : (ι × ι) →₀ ℕ, Finsupp.degree m ≤ d →
      Polynomial.aeval (S * U) (Polynomial.X * r) (rT P (monomial m 1)) = U (rT P (monomial m 1)) := by
    intro m hm
    have hmem : chi e m ∈ Λ := Finset.mem_image.2 ⟨m, by simpa using hm, rfl⟩
    refine DeRhamReciprocity.GeneralizedEigenspaceEvaluation.core S U hSU (chi e m) (chi_ne e hne m) N r (hr _ hmem) _ ?_ ?_
    · show rT s (rT P (monomial m 1)) = _
      rw [← rightTranslation_mul, hsP, rightTranslation_mul, rightTranslation_diagonal_monomial, map_smul]
    · refine hN _ (rightTranslation_mem_restrictTotalDegree P d _ ?_)
      rw [mem_restrictTotalDegree]
      refine (totalDegree_monomial_le _ _).trans ?_
      exact hm
  let g := rT P⁻¹ f
  have hg : g ∈ restrictTotalDegree (ι × ι) F d := rightTranslation_mem_restrictTotalDegree _ d f hf
  have hPg : rT P g = f := by
    show rT P (rT P⁻¹ f) = f
    rw [← rightTranslation_mul, hPP, rightTranslation_one]
  have hf' : f = ∑ m ∈ g.support, coeff m g • rT P (monomial m 1) := by
    conv_lhs => rw [← hPg, as_sum g]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]
  rw [hT, hf', map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [map_smul, map_smul, key m ?_]
  · rfl
  · have := (le_totalDegree hm).trans ((mem_restrictTotalDegree _ _ _).1 hg)
    exact this

end DeRhamReciprocity.TorusCharacterNonvanishing
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity.GeneralizedEigenspaceSpanning

variable {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι]

theorem diag_of_span (s : Matrix ι ι F)
    (hs : Submodule.span F {v : ι → F | ∃ c : F, s *ᵥ v = c • v} = ⊤) :
    ∃ (P : Matrix ι ι F) (e : ι → F), IsUnit P ∧ s = P * Matrix.diagonal e * P⁻¹ := by
  classical
  obtain ⟨b, hbS, hbspan, hbli⟩ := exists_linearIndependent F {v : ι → F | ∃ c : F, s *ᵥ v = c • v}
  let B : Module.Basis b F (ι → F) := Module.Basis.mk hbli (by rw [Subtype.range_coe, hbspan, hs])
  let eqv : b ≃ ι := B.indexEquiv (Pi.basisFun F ι)
  let v : ι → ι → F := fun i => (eqv.symm i : ι → F)
  have hv : ∀ i, ∃ c, s *ᵥ v i = c • v i := fun i => hbS (eqv.symm i).2
  choose e he using hv
  have li : LinearIndependent F v := hbli.comp eqv.symm eqv.symm.injective
  let P : Matrix ι ι F := (Matrix.of v)ᵀ
  have hP : IsUnit P := Matrix.linearIndependent_cols_iff_isUnit.1 (by exact li)
  have hsP : s * P = P * Matrix.diagonal e := by
    ext k i
    have := congrFun (he i) k
    simpa [P, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal, mul_comm] using this
  refine ⟨P, e, hP, ?_⟩
  have hPi : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).1 hP)
  rw [← hsP, Matrix.mul_assoc, hPi, Matrix.mul_one]

theorem mem_gen (h : Matrix ι ι F) (a : F) (v : ι → F)
    (hv : v ∈ Module.End.maxGenEigenspace (Matrix.toLin' h) a) : ∃ K : ℕ, ((h - a • 1) ^ K) *ᵥ v = 0 := by
  obtain ⟨K, hK⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hv
  exact ⟨K, by rw [← DeRhamReciprocity.HermiteInterpolationAction.toLin_pow]; exact hK⟩

theorem top_le [IsAlgClosed F] (h : Matrix ι ι F) (W : Submodule F (ι → F))
    (hW : ∀ (a : F) (v : ι → F) (K : ℕ), ((h - a • 1) ^ K) *ᵥ v = 0 → v ∈ W) : W = ⊤ := by
  rw [eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top (Matrix.toLin' h)]
  refine iSup_le fun a v hv => ?_
  obtain ⟨K, hK⟩ := mem_gen h a v hv
  exact hW a v K hK

theorem ext_gen [IsAlgClosed F] (h M M' : Matrix ι ι F)
    (hM : ∀ (a : F) (v : ι → F) (K : ℕ), ((h - a • 1) ^ K) *ᵥ v = 0 → M *ᵥ v = M' *ᵥ v) : M = M' := by
  have hk := top_le h (LinearMap.ker (Matrix.toLin' (M - M'))) fun a v K hv => by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, hM a v K hv, sub_self]
  rw [LinearMap.ker_eq_top, LinearEquiv.map_eq_zero_iff] at hk
  exact sub_eq_zero.1 hk

end DeRhamReciprocity.GeneralizedEigenspaceSpanning
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity.MultiplicativeJordanDecomposition
open DeRhamReciprocity.AlgebraicGroupJordan

variable {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι]

theorem comm_adj {h x y : Matrix ι ι F} (hx : x ∈ Algebra.adjoin F {h}) (hy : y ∈ Algebra.adjoin F {h}) :
    Commute x y := by
  have hxh : Commute h x := Algebra.commute_of_mem_adjoin_of_forall_mem_commute hx
    (fun b hb => by rw [Set.mem_singleton_iff.1 hb]; exact Commute.refl h)
  exact Algebra.commute_of_mem_adjoin_of_forall_mem_commute hy
    (fun b hb => by rw [Set.mem_singleton_iff.1 hb]; exact hxh.symm)

theorem gen_map (h M : Matrix ι ι F) (a : F) (K : ℕ) (hM : Commute M (h - a • 1)) (v : ι → F)
    (hv : ((h - a • 1) ^ K) *ᵥ v = 0) : ((h - a • 1) ^ K) *ᵥ (M *ᵥ v) = 0 := by
  rw [Matrix.mulVec_mulVec, ← (hM.pow_right K).eq, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]

theorem pow_eq (h s : Matrix ι ι F) (a : F) (K : ℕ)
    (hs : ∀ w : ι → F, ((h - a • 1) ^ K) *ᵥ w = 0 → s *ᵥ w = a • w) :
    ∀ (k : ℕ) (v : ι → F), ((h - a • 1) ^ K) *ᵥ v = 0 → ((h - s) ^ k) *ᵥ v = ((h - a • 1) ^ k) *ᵥ v := by
  intro k
  induction k with
  | zero => intro v _; simp
  | succ k ih =>
    intro v hv
    have h1 : (h - s) *ᵥ v = (h - a • 1) *ᵥ v := by
      rw [Matrix.sub_mulVec, Matrix.sub_mulVec, hs v hv, Matrix.smul_mulVec, Matrix.one_mulVec]
    have h2 := gen_map h (h - a • 1) a K (Commute.refl _) v hv
    rw [pow_succ, ← Matrix.mulVec_mulVec, h1, ih _ h2, Matrix.mulVec_mulVec, ← pow_succ]

theorem jCm_holds : JCm := by
  intro F ι _ _ _ _ _ h hh
  classical
  obtain ⟨s, hsA, hs⟩ := DeRhamReciprocity.HermiteInterpolationAction.exists_act h id
  obtain ⟨Y, hYA, hY⟩ := DeRhamReciprocity.HermiteInterpolationAction.exists_act h (fun a => a⁻¹)
  have hhA : h ∈ Algebra.adjoin F {h} := Algebra.subset_adjoin rfl
  have hsh : Commute s h := comm_adj hsA hhA
  have hne : ∀ (a : F) (v : ι → F) (K : ℕ), ((h - a • 1) ^ K) *ᵥ v = 0 → v ≠ 0 → a ≠ 0 := by
    intro a v K hv hv0 ha
    subst ha
    rw [zero_smul, sub_zero] at hv
    exact hv0 (DeRhamReciprocity.WeightSpaceProducts.unit_ker hh K v hv)
  have hsY : s * Y = 1 := DeRhamReciprocity.GeneralizedEigenspaceSpanning.ext_gen h _ _ fun a v K hv => by
    rw [← Matrix.mulVec_mulVec, hY a v K hv, Matrix.mulVec_smul, hs a v K hv, Matrix.one_mulVec, smul_smul]
    simp only [id]
    by_cases hv0 : v = 0
    · simp [hv0]
    · rw [inv_mul_cancel₀ (hne a v K hv hv0), one_smul]
  have hYs : Y * s = 1 := mul_eq_one_comm.1 hsY
  have huA : h * Y ∈ Algebra.adjoin F {h} := Subalgebra.mul_mem _ hhA hYA
  refine ⟨s, hsA, h * Y, huA, ?_, (comm_adj hsA huA).eq, ⟨⟨s, Y, hsY, hYs⟩, rfl⟩, ?_, ?_,
    fun a v hv => by simpa using hs a v 2 hv⟩
  · rw [← Matrix.mul_assoc, hsh.eq, Matrix.mul_assoc, hsY, Matrix.mul_one]
  · refine ⟨Fintype.card ι, ?_⟩
    have hn : (h - s) ^ Fintype.card ι = 0 := DeRhamReciprocity.GeneralizedEigenspaceSpanning.ext_gen h _ _ fun a v K hv => by
      rw [Matrix.zero_mulVec, pow_eq h s a K (fun w hw => by simpa using hs a w K hw) _ v hv]
      exact DeRhamReciprocity.HermiteInterpolationAction.gen_card h a v K hv
    have e : h * Y - 1 = (h - s) * Y := by rw [Matrix.sub_mul, hsY]
    rw [e, (comm_adj (Subalgebra.sub_mem _ hhA hsA) hYA).mul_pow, hn, zero_mul]
  · apply DeRhamReciprocity.GeneralizedEigenspaceSpanning.diag_of_span
    exact DeRhamReciprocity.GeneralizedEigenspaceSpanning.top_le h _ fun a v K hv => Submodule.subset_span ⟨a, by simpa using hs a v K hv⟩

end DeRhamReciprocity.MultiplicativeJordanDecomposition
end
end
section

namespace DeRhamReciprocity.AlgebraicGroupJordan

theorem trU_holds : TrU := DeRhamReciprocity.TorusCharacterNonvanishing.trU_holds

theorem jCm_holds : JCm := DeRhamReciprocity.MultiplicativeJordanDecomposition.jCm_holds

end DeRhamReciprocity.AlgebraicGroupJordan

end
section

open scoped Matrix
open Polynomial

noncomputable section
namespace DeRhamReciprocity
namespace InvariantFormNondegenerate
open InvariantFormCancellation

variable {k : Type} [Field k] {n : ℕ} {Γ : Type} [Group Γ]

theorem symm_dot {X : Matrix (Fin n) (Fin n) k} (hX : Xᵀ = X) (x y : Fin n → k) :
    x ⬝ᵥ X *ᵥ y = y ⬝ᵥ X *ᵥ x := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hX, dotProduct_comm]

theorem form_inv (θ : Γ →* Γ) (χ : Γ → k) (r : Γ →* GL (Fin n) k) (X : Matrix (Fin n) (Fin n) k) (g : Γ)
    (hi : χ g • ((r g).valᵀ * X * (r (θ g)).val) = X) (x y : Fin n → k) :
    x ⬝ᵥ X *ᵥ y = χ g * (((r g).val *ᵥ x) ⬝ᵥ X *ᵥ ((r (θ g)).val *ᵥ y)) := by
  conv_lhs => rw [← hi]
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec x, Matrix.vecMul_transpose]

def form (S : Submodule k (Fin n → k)) (M : Matrix (Fin n) (Fin n) k) (f : S →ₗ[k] (Fin n → k)) :
    LinearMap.BilinForm k S :=
  LinearMap.mk₂ k (fun x y => f x ⬝ᵥ M *ᵥ f y)
    (fun a b c => by simp [add_dotProduct]) (fun a b c => by simp [smul_dotProduct])
    (fun a b c => by simp [Matrix.mulVec_add, dotProduct_add])
    (fun a b c => by simp [Matrix.mulVec_smul, dotProduct_smul])

theorem form_apply (S : Submodule k (Fin n → k)) (M : Matrix (Fin n) (Fin n) k) (f : S →ₗ[k] (Fin n → k))
    (x y : S) : form S M f x y = f x ⬝ᵥ M *ᵥ f y := rfl

def act (r : Γ →* GL (Fin n) k) (S : Submodule k (Fin n → k)) (hS : Inv r S) (g : Γ) : S →ₗ[k] S :=
  (Matrix.mulVecLin (r g).val).restrict (fun v hv => hS g v hv)

theorem act_apply (r : Γ →* GL (Fin n) k) (S : Submodule k (Fin n → k)) (hS : Inv r S) (g : Γ) (x : S) :
    ((act r S hS g x : S) : Fin n → k) = (r g).val *ᵥ (x : Fin n → k) := rfl

theorem nondeg_form {X : Matrix (Fin n) (Fin n) k} (hX : Xᵀ = X) {S : Submodule k (Fin n → k)}
    (hN : NonDeg X S) : (form S X S.subtype).Nondegenerate :=
  ⟨fun x hx => (Submodule.coe_eq_zero).1 (hN x x.2 (fun y hy => hx ⟨y, hy⟩)),
   fun y hy => (Submodule.coe_eq_zero).1 (hN y y.2 (fun x hx => by rw [symm_dot hX]; exact hy ⟨x, hx⟩))⟩

end InvariantFormNondegenerate
end DeRhamReciprocity
end
end
section

open scoped Matrix
open Polynomial

noncomputable section
namespace DeRhamReciprocity
namespace FormIntertwiner
open InvariantFormCancellation InvariantFormNondegenerate

variable {k : Type} [Field k] {n : ℕ} {Γ : Type} [Group Γ]

def comparisonEndomorphism (S : Submodule k (Fin n → k)) (X X' : Matrix (Fin n) (Fin n) k) (φ : (Fin n → k) →ₗ[k] (Fin n → k))
    (hB : (form S X S.subtype).Nondegenerate) : S →ₗ[k] S :=
  (form S X' (φ ∘ₗ S.subtype)).symmCompOfNondegenerate (form S X S.subtype) hB

theorem form_tmap_left {S : Submodule k (Fin n → k)} {X X' : Matrix (Fin n) (Fin n) k}
    {φ : (Fin n → k) →ₗ[k] (Fin n → k)} (hB : (form S X S.subtype).Nondegenerate) (v w : S) :
    form S X S.subtype (comparisonEndomorphism S X X' φ hB v) w = form S X' (φ ∘ₗ S.subtype) v w :=
  LinearMap.congr_fun (LinearMap.BilinForm.comp_symmCompOfNondegenerate_apply _ hB v) w

theorem form_tmap_selfAdjoint {S : Submodule k (Fin n → k)} {X X' : Matrix (Fin n) (Fin n) k}
    {φ : (Fin n → k) →ₗ[k] (Fin n → k)} (hB : (form S X S.subtype).Nondegenerate)
    (hX : Xᵀ = X) (hX' : X'ᵀ = X') (x y : S) :
    form S X S.subtype (comparisonEndomorphism S X X' φ hB x) y = form S X S.subtype x (comparisonEndomorphism S X X' φ hB y) := by
  have h1 := form_tmap_left (X' := X') (φ := φ) hB x y
  have h2 := form_tmap_left (X' := X') (φ := φ) hB y x
  simp only [form_apply] at h1 h2 ⊢
  rw [h1, symm_dot hX', ← h2, symm_dot hX]

theorem comparisonEndomorphism_injective {r : Γ →* GL (Fin n) k} {S S' : Submodule k (Fin n → k)} {X X' : Matrix (Fin n) (Fin n) k}
    {φ : (Fin n → k) →ₗ[k] (Fin n → k)} (hB : (form S X S.subtype).Nondegenerate)
    (hN' : NonDeg X' S') (hiso : IsoOn r S S' φ) : Function.Injective (comparisonEndomorphism S X X' φ hB) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hmem : φ v ∈ S' := hiso.1 ▸ Submodule.mem_map_of_mem v.2
  have h0 : φ v = 0 := by
    refine hN' _ hmem (fun y hy => ?_)
    rw [← hiso.1] at hy
    obtain ⟨s, hs, rfl⟩ := hy
    have := form_tmap_left (X' := X') (φ := φ) hB v ⟨s, hs⟩
    rw [hv, map_zero, LinearMap.zero_apply, form_apply] at this
    exact this.symm
  exact (Submodule.coe_eq_zero).1 (hiso.2.1 v v.2 h0)

theorem act_act_inv (r : Γ →* GL (Fin n) k) (S : Submodule k (Fin n → k)) (hS : Inv r S) (g : Γ) (z : S) :
    act r S hS g (act r S hS g⁻¹ z) = z := by
  apply Subtype.ext
  rw [act_apply, act_apply, Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
    Units.val_one, Matrix.one_mulVec]

theorem comparisonEndomorphism_comm_act (θ : Γ →* Γ) (χ : Γ → k) {r : Γ →* GL (Fin n) k} {S : Submodule k (Fin n → k)}
    (hS : Inv r S) {X X' : Matrix (Fin n) (Fin n) k}
    {φ : (Fin n → k) →ₗ[k] (Fin n → k)} (hB : (form S X S.subtype).Nondegenerate)
    (hX : Xᵀ = X) (hX' : X'ᵀ = X') (hθ : ∀ g, θ (θ g) = g)
    (hi : ∀ g, χ g • ((r g).valᵀ * X * (r (θ g)).val) = X)
    (hi' : ∀ g, χ g • ((r g).valᵀ * X' * (r (θ g)).val) = X')
    (heq : ∀ g, ∀ v ∈ S, φ ((r g).val *ᵥ v) = (r g).val *ᵥ φ v) (h : Γ) (y : S) :
    comparisonEndomorphism S X X' φ hB (act r S hS h y) = act r S hS h (comparisonEndomorphism S X X' φ hB y) := by
  set T := comparisonEndomorphism S X X' φ hB
  set g := θ h
  have hg : θ g = h := hθ h
  have key : ∀ x : S, χ g * form S X S.subtype (act r S hS g x) (T (act r S hS h y) - act r S hS h (T y)) = 0 := by
    intro x
    have e1 : form S X S.subtype (act r S hS g x) (T (act r S hS h y))
        = form S X' (φ ∘ₗ S.subtype) (act r S hS g x) (act r S hS h y) := by
      rw [← form_tmap_selfAdjoint hB hX hX', form_tmap_left]
    have e2 : χ g * form S X' (φ ∘ₗ S.subtype) (act r S hS g x) (act r S hS h y)
        = form S X' (φ ∘ₗ S.subtype) x y := by
      simp only [form_apply, LinearMap.comp_apply, Submodule.coe_subtype]
      rw [act_apply, act_apply, heq g x x.2, heq h y y.2, ← hg]
      exact (form_inv θ χ r X' g (hi' g) _ _).symm
    have e3 : χ g * form S X S.subtype (act r S hS g x) (act r S hS h (T y))
        = form S X S.subtype x (T y) := by
      simp only [form_apply, Submodule.coe_subtype]
      rw [act_apply, act_apply, ← hg]
      exact (form_inv θ χ r X g (hi g) _ _).symm
    have e4 : form S X S.subtype x (T y) = form S X' (φ ∘ₗ S.subtype) x y := by
      rw [← form_tmap_selfAdjoint hB hX hX', form_tmap_left]
    rw [map_sub]
    linear_combination χ g * e1 + e2 - e3 - e4
  rw [← sub_eq_zero]
  apply hB.2
  intro z
  by_cases hc : χ g = 0
  · have hX0 : X = 0 := by rw [← hi g, hc, zero_smul]
    simp [form_apply, hX0]
  · have := key (act r S hS g⁻¹ z)
    rw [act_act_inv] at this
    exact (mul_eq_zero.1 this).resolve_left hc

end FormIntertwiner
end DeRhamReciprocity
end
end
section

open scoped Matrix
open Polynomial

noncomputable section
namespace DeRhamReciprocity
namespace IntertwinerPolynomial
open InvariantFormCancellation InvariantFormNondegenerate

variable {k : Type} [Field k]

theorem pow_comm {E : Type} [AddCommGroup E] [Module k E] (T A : E →ₗ[k] E)
    (h : ∀ x, T (A x) = A (T x)) (m : ℕ) (x : E) : (T ^ m) (A x) = A ((T ^ m) x) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih => rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply, h, ih]

theorem aeval_comm {E : Type} [AddCommGroup E] [Module k E] (T A : E →ₗ[k] E)
    (h : ∀ x, T (A x) = A (T x)) (p : k[X]) (x : E) : aeval T p (A x) = A (aeval T p x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial m a =>
    simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, map_smul, pow_comm T A h]

theorem iso_zero {n : ℕ} {Γ : Type} [Group Γ] (r : Γ →* GL (Fin n) k) (S : Submodule k (Fin n → k))
    (hS : Inv r S) (X : Matrix (Fin n) (Fin n) k) (han : HasNoStableIsotropicSubspace r X S) (M : S →ₗ[k] S)
    (hM : ∀ g x, M (act r S hS g x) = act r S hS g (M x))
    (hiso : ∀ x y, form S X S.subtype (M x) (M y) = 0) : M = 0 := by
  have hV := han ((LinearMap.range M).map S.subtype) (Submodule.map_subtype_le _ _) ?_ ?_
  · refine LinearMap.ext fun x => ?_
    have hx : ((M x : S) : Fin n → k) ∈ (LinearMap.range M).map S.subtype :=
      ⟨M x, ⟨x, rfl⟩, rfl⟩
    rw [hV, Submodule.mem_bot] at hx
    simpa using hx
  · rintro g _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨act r S hS g (M x), ⟨act r S hS g x, hM g x⟩, rfl⟩
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩ _ ⟨_, ⟨y, rfl⟩, rfl⟩
    exact hiso x y

end IntertwinerPolynomial
end DeRhamReciprocity
end
end
section

open scoped Matrix
open Polynomial

noncomputable section
namespace DeRhamReciprocity
namespace InvariantFormCancellation
open InvariantFormNondegenerate FormIntertwiner IntertwinerPolynomial

theorem base_holds : Base := by
  intro k _ _ n Γ _ θ χ r Xm Xm' S S' φ _ hctx hS _ hNF hNF' han hiso
  obtain ⟨hθ, hX, hX', hi, hi', _⟩ := hctx
  have hB := nondeg_form hX hNF.1
  set T := comparisonEndomorphism S Xm.val Xm'.val φ hB with hTdef
  have hadj := form_tmap_selfAdjoint (φ := φ) hB hX hX'
  have hcomm := comparisonEndomorphism_comm_act θ χ hS hB hX hX' hθ hi hi' hiso.2.2
  obtain ⟨q, hq⟩ := AdjointPolynomialSquareRoot.sqrt_poly (form S Xm.val S.subtype) T hadj
    (fun p hp => iso_zero r S hS Xm.val han (aeval T p)
      (fun g x => aeval_comm T (act r S hS g) (fun y => hcomm g y) p x) hp)
    (comparisonEndomorphism_injective hB hNF'.1 hiso)
  set Q := aeval T q with hQ
  have hL : ∀ x, aeval T (q * X) (Q x) = x := by
    intro x
    have e : aeval T (q * X) * Q = 1 := by
      rw [hQ, ← map_mul, show q * X * q = q ^ 2 * X by ring, hq]
    simpa using LinearMap.congr_fun e x
  have hR : ∀ x, Q (aeval T (q * X) x) = x := by
    intro x
    have e : Q * aeval T (q * X) = 1 := by
      rw [hQ, ← map_mul, show q * (q * X) = q ^ 2 * X by ring, hq]
    simpa using LinearMap.congr_fun e x
  have hQTQ : ∀ x, Q (T (Q x)) = x := by
    intro x
    have e : Q * T * Q = 1 := by
      have e0 : aeval T (q * X * q) = 1 := by rw [show q * X * q = q ^ 2 * X by ring, hq]
      rwa [map_mul, map_mul, aeval_X] at e0
    simpa using LinearMap.congr_fun e x
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend ((φ ∘ₗ S.subtype) ∘ₗ Q)
  have hψx : ∀ x : S, ψ x = φ (Q x) := fun x => LinearMap.congr_fun hψ x
  refine ⟨ψ, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [← hiso.1]
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [show v = ((⟨v, hv⟩ : S) : Fin n → k) from rfl, hψx]
      exact ⟨_, (Q ⟨v, hv⟩).2, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      refine ⟨_, (aeval T (q * X) ⟨s, hs⟩).2, ?_⟩
      rw [hψx, hR]
  · intro v hv h0
    rw [show v = ((⟨v, hv⟩ : S) : Fin n → k) from rfl, hψx] at h0
    have h1 : Q ⟨v, hv⟩ = 0 := (Submodule.coe_eq_zero).1 (hiso.2.1 _ (Q ⟨v, hv⟩).2 h0)
    have h2 := hL ⟨v, hv⟩
    rw [h1, map_zero] at h2
    exact congrArg Subtype.val h2.symm
  · intro g v hv
    have e1 : (r g).val *ᵥ v = ((act r S hS g ⟨v, hv⟩ : S) : Fin n → k) := rfl
    have e2 : Q (act r S hS g ⟨v, hv⟩) = act r S hS g (Q ⟨v, hv⟩) :=
      aeval_comm T (act r S hS g) (fun y => hcomm g y) q _
    rw [e1, hψx, e2, act_apply,
      hiso.2.2 g _ (Q ⟨v, hv⟩).2, ← hψx ⟨v, hv⟩]
  · intro x hx y hy
    rw [show x = ((⟨x, hx⟩ : S) : Fin n → k) from rfl, show y = ((⟨y, hy⟩ : S) : Fin n → k) from rfl,
      hψx, hψx]
    have e := form_tmap_left (X' := Xm'.val) (φ := φ) hB (Q ⟨x, hx⟩) (Q ⟨y, hy⟩)
    rw [← AdjointPolynomialSquareRoot.adj_aeval _ T hadj q, hQTQ] at e
    simpa [form_apply] using e.symm

end InvariantFormCancellation
end DeRhamReciprocity

end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace InvariantSubspaceIso

variable {k : Type} [Field k] {n : ℕ} {Γ : Type} [Group Γ] (r : Γ →* GL (Fin n) k)

theorem proj_ex (A B : Submodule k (Fin n → k)) (h : A ⊓ B = ⊥) :
    ∃ p q : (Fin n → k) →ₗ[k] (Fin n → k), ∀ a ∈ A, ∀ b ∈ B, p (a + b) = a ∧ q (a + b) = b := by
  let m : (A × B) →ₗ[k] (Fin n → k) := A.subtype.coprod B.subtype
  have hm : LinearMap.ker m = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨x, y⟩ hxy
    have hxy' : (x : Fin n → k) + (y : Fin n → k) = 0 := by simpa [m] using hxy
    have hx : (x : Fin n → k) ∈ A ⊓ B := by
      refine ⟨x.2, ?_⟩
      have : (x : Fin n → k) = -(y : Fin n → k) := eq_neg_of_add_eq_zero_left hxy'
      rw [this]; exact B.neg_mem y.2
    rw [h, Submodule.mem_bot] at hx
    have hy : (y : Fin n → k) = 0 := by rw [hx, zero_add] at hxy'; exact hxy'
    ext <;> simp [hx, hy]
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective m hm
  refine ⟨A.subtype.comp ((LinearMap.fst k A B).comp g), B.subtype.comp ((LinearMap.snd k A B).comp g), ?_⟩
  intro a ha b hb
  have e : a + b = m (⟨a, ha⟩, ⟨b, hb⟩) := by simp [m]
  have e2 : g (m (⟨a, ha⟩, ⟨b, hb⟩)) = (⟨a, ha⟩, ⟨b, hb⟩) := by
    rw [← LinearMap.comp_apply, hg, LinearMap.id_apply]
  rw [e]
  simp [LinearMap.comp_apply, e2]

theorem iso_refl (A : Submodule k (Fin n → k)) : InvariantFormCancellation.IsoOn r A A LinearMap.id :=
  ⟨Submodule.map_id A, fun _ _ h => h, fun _ _ _ => rfl⟩

theorem iso_comp {A B C : Submodule k (Fin n → k)} {φ ψ : (Fin n → k) →ₗ[k] (Fin n → k)}
    (h1 : InvariantFormCancellation.IsoOn r A B φ) (h2 : InvariantFormCancellation.IsoOn r B C ψ) : InvariantFormCancellation.IsoOn r A C (ψ.comp φ) := by
  obtain ⟨m1, i1, e1⟩ := h1
  obtain ⟨m2, i2, e2⟩ := h2
  have hB : ∀ v ∈ A, φ v ∈ B := fun v hv => m1 ▸ Submodule.mem_map_of_mem hv
  refine ⟨by rw [Submodule.map_comp, m1, m2], fun v hv h0 => i1 v hv (i2 _ (hB v hv) h0), ?_⟩
  intro g v hv
  simp only [LinearMap.comp_apply]
  rw [e1 g v hv, e2 g _ (hB v hv)]

theorem inv_ex {A B : Submodule k (Fin n → k)} {φ : (Fin n → k) →ₗ[k] (Fin n → k)}
    (h : InvariantFormCancellation.IsoOn r A B φ) : ∃ ψ : (Fin n → k) →ₗ[k] (Fin n → k),
      (∀ y ∈ B, ψ y ∈ A ∧ φ (ψ y) = y) ∧ ∀ x ∈ A, ψ (φ x) = x := by
  obtain ⟨m1, i1, _⟩ := h
  have hk : LinearMap.ker (φ.comp A.subtype) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext (i1 x x.2 hx)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hk
  have h2 : ∀ x ∈ A, A.subtype.comp g (φ x) = x := by
    intro x hx
    have := congrArg (fun f => (f ⟨x, hx⟩ : A)) hg
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.id_apply] at this
    simp [this]
  refine ⟨A.subtype.comp g, ?_, h2⟩
  intro y hy
  rw [← m1] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  rw [h2 x hx]
  exact ⟨hx, rfl⟩

theorem iso_symm {A B : Submodule k (Fin n → k)} {φ : (Fin n → k) →ₗ[k] (Fin n → k)}
    (hA : InvariantFormCancellation.Inv r A) (h : InvariantFormCancellation.IsoOn r A B φ) :
    ∃ ψ : (Fin n → k) →ₗ[k] (Fin n → k), InvariantFormCancellation.IsoOn r B A ψ := by
  obtain ⟨ψ, h1, h2⟩ := inv_ex r h
  obtain ⟨m1, _, e1⟩ := h
  have hB : ∀ v ∈ A, φ v ∈ B := fun v hv => m1 ▸ Submodule.mem_map_of_mem hv
  refine ⟨ψ, ?_, ?_, ?_⟩
  · apply le_antisymm
    · rintro _ ⟨y, hy, rfl⟩; exact (h1 y hy).1
    · intro x hx; exact ⟨φ x, hB x hx, h2 x hx⟩
  · intro y hy h0
    rw [← (h1 y hy).2, h0, map_zero]
  · intro g y hy
    obtain ⟨hx, hy'⟩ := h1 y hy
    conv_lhs => rw [← hy', ← e1 g _ hx]
    exact h2 _ (hA g _ hx)

end InvariantSubspaceIso
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace InvariantSubspaceImage

variable {k : Type} [Field k] {n : ℕ} {Γ : Type} [Group Γ] (r : Γ →* GL (Fin n) k)

theorem mem_img {A B : Submodule k (Fin n → k)} {φ : (Fin n → k) →ₗ[k] (Fin n → k)}
    (h : InvariantFormCancellation.IsoOn r A B φ) {v : Fin n → k} (hv : v ∈ A) : φ v ∈ B :=
  h.1 ▸ Submodule.mem_map_of_mem hv

theorem inv_sup {A B : Submodule k (Fin n → k)} (hA : InvariantFormCancellation.Inv r A) (hB : InvariantFormCancellation.Inv r B) :
    InvariantFormCancellation.Inv r (A ⊔ B) := by
  intro g v hv
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
  rw [Matrix.mulVec_add]
  exact Submodule.add_mem_sup (hA g a ha) (hB g b hb)

theorem inv_inf {A B : Submodule k (Fin n → k)} (hA : InvariantFormCancellation.Inv r A) (hB : InvariantFormCancellation.Inv r B) :
    InvariantFormCancellation.Inv r (A ⊓ B) := fun g v hv => ⟨hA g v hv.1, hB g v hv.2⟩

theorem glue {A B A' B' : Submodule k (Fin n → k)} {φ ψ : (Fin n → k) →ₗ[k] (Fin n → k)}
    (hAB : A ⊓ B = ⊥) (hAB' : A' ⊓ B' = ⊥) (hA : InvariantFormCancellation.Inv r A) (hB : InvariantFormCancellation.Inv r B)
    (h1 : InvariantFormCancellation.IsoOn r A A' φ) (h2 : InvariantFormCancellation.IsoOn r B B' ψ) :
    ∃ χ : (Fin n → k) →ₗ[k] (Fin n → k), InvariantFormCancellation.IsoOn r (A ⊔ B) (A' ⊔ B') χ := by
  obtain ⟨p, q, hpq⟩ := InvariantSubspaceIso.proj_ex A B hAB
  have hc : ∀ a ∈ A, ∀ b ∈ B, (φ.comp p + ψ.comp q) (a + b) = φ a + ψ b := by
    intro a ha b hb
    simp only [LinearMap.add_apply, LinearMap.comp_apply, (hpq a ha b hb).1, (hpq a ha b hb).2]
  refine ⟨φ.comp p + ψ.comp q, ?_, ?_, ?_⟩
  · apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
      rw [hc a ha b hb]
      exact Submodule.add_mem_sup (mem_img r h1 ha) (mem_img r h2 hb)
    · intro z hz
      obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hz
      rw [← h1.1] at ha'
      rw [← h2.1] at hb'
      obtain ⟨a, ha, rfl⟩ := ha'
      obtain ⟨b, hb, rfl⟩ := hb'
      exact ⟨a + b, Submodule.add_mem_sup ha hb, hc a ha b hb⟩
  · intro x hx h0
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    rw [hc a ha b hb] at h0
    have e : φ a = -ψ b := eq_neg_of_add_eq_zero_left h0
    have hm : φ a ∈ A' ⊓ B' := ⟨mem_img r h1 ha, e ▸ B'.neg_mem (mem_img r h2 hb)⟩
    rw [hAB', Submodule.mem_bot] at hm
    have hm2 : ψ b = 0 := by rw [hm, zero_add] at h0; exact h0
    rw [h1.2.1 a ha hm, h2.2.1 b hb hm2, add_zero]
  · intro g x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    rw [Matrix.mulVec_add, hc _ (hA g a ha) _ (hB g b hb), hc a ha b hb, Matrix.mulVec_add,
      h1.2.2 g a ha, h2.2.2 g b hb]

theorem compl_iso {W T T' : Submodule k (Fin n → k)} (hW : InvariantFormCancellation.Inv r W) (hT' : InvariantFormCancellation.Inv r T')
    (h1 : W ⊓ T = ⊥) (h2 : W ⊓ T' = ⊥) (h3 : W ⊔ T = W ⊔ T') :
    ∃ π : (Fin n → k) →ₗ[k] (Fin n → k), InvariantFormCancellation.IsoOn r T T' π := by
  obtain ⟨p, q, hpq⟩ := InvariantSubspaceIso.proj_ex W T' h2
  have dec : ∀ x ∈ T, ∃ w ∈ W, ∃ t ∈ T', w + t = x := fun x hx =>
    Submodule.mem_sup.1 (h3 ▸ Submodule.mem_sup_right hx)
  refine ⟨q, ?_, ?_, ?_⟩
  · apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨w, hw, t, ht, rfl⟩ := dec x hx
      rw [(hpq w hw t ht).2]; exact ht
    · intro t ht
      obtain ⟨w, hw, x, hx, e⟩ := Submodule.mem_sup.1 (h3.symm ▸ Submodule.mem_sup_right ht :
        t ∈ W ⊔ T)
      have ex : x = -w + t := by rw [← e]; abel
      refine ⟨x, hx, ?_⟩
      rw [ex, (hpq _ (W.neg_mem hw) t ht).2]
  · intro x hx h0
    obtain ⟨w, hw, t, ht, rfl⟩ := dec x hx
    rw [(hpq w hw t ht).2] at h0
    subst h0
    rw [add_zero] at hx ⊢
    have : w ∈ W ⊓ T := ⟨hw, hx⟩
    rwa [h1, Submodule.mem_bot] at this
  · intro g x hx
    obtain ⟨w, hw, t, ht, rfl⟩ := dec x hx
    rw [Matrix.mulVec_add, (hpq _ (hW g w hw) _ (hT' g t ht)).2, (hpq w hw t ht).2]

theorem finrank_eq {A B : Submodule k (Fin n → k)} {φ : (Fin n → k) →ₗ[k] (Fin n → k)}
    (h : InvariantFormCancellation.IsoOn r A B φ) : Module.finrank k A = Module.finrank k B := by
  have hi : Function.Injective (φ.comp A.subtype) := by
    intro x y hxy
    have : φ ((x : Fin n → k) - y) = 0 := by
      rw [map_sub]; exact sub_eq_zero.2 hxy
    exact Subtype.ext (sub_eq_zero.1 (h.2.1 _ (A.sub_mem x.2 y.2) this))
  rw [← LinearMap.finrank_range_of_inj hi, LinearMap.range_comp, Submodule.range_subtype, h.1]

theorem iso_restr {A B A₀ : Submodule k (Fin n → k)} {φ : (Fin n → k) →ₗ[k] (Fin n → k)}
    (h : InvariantFormCancellation.IsoOn r A B φ) (hle : A₀ ≤ A) : InvariantFormCancellation.IsoOn r A₀ (A₀.map φ) φ :=
  ⟨rfl, fun v hv => h.2.1 v (hle hv), fun g v hv => h.2.2 g v (hle hv)⟩

theorem inv_map {A B A₀ : Submodule k (Fin n → k)} {φ : (Fin n → k) →ₗ[k] (Fin n → k)}
    (h : InvariantFormCancellation.IsoOn r A B φ) (hle : A₀ ≤ A) (h0 : InvariantFormCancellation.Inv r A₀) : InvariantFormCancellation.Inv r (A₀.map φ) := by
  rintro g _ ⟨x, hx, rfl⟩
  rw [← h.2.2 g x (hle hx)]
  exact Submodule.mem_map_of_mem (h0 g x hx)

theorem map_disj {A B A₀ A₁ : Submodule k (Fin n → k)} {φ : (Fin n → k) →ₗ[k] (Fin n → k)}
    (h : InvariantFormCancellation.IsoOn r A B φ) (h0 : A₀ ≤ A) (h1 : A₁ ≤ A) (hd : A₀ ⊓ A₁ = ⊥) :
    A₀.map φ ⊓ A₁.map φ = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, e⟩⟩
  have hxy : x - y ∈ A := A.sub_mem (h0 hx) (h1 hy)
  have : x - y = 0 := h.2.1 _ hxy (by rw [map_sub, e, sub_self])
  have hxA : x ∈ A₀ ⊓ A₁ := ⟨hx, (sub_eq_zero.1 this) ▸ hy⟩
  rw [hd, Submodule.mem_bot] at hxA
  rw [hxA, map_zero]; exact Submodule.zero_mem _

end InvariantSubspaceImage
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace SimpleSummandCancellation

variable {k : Type} [Field k] {n : ℕ} {Γ : Type} [Group Γ] (r : Γ →* GL (Fin n) k)

theorem inf_sup_eq_bot_of_sup_inf_eq_bot {a b c : Submodule k (Fin n → k)} (h1 : a ⊓ b = ⊥) (h2 : (a ⊔ b) ⊓ c = ⊥) :
    a ⊓ (b ⊔ c) = ⊥ :=
  disjoint_iff.1 (Disjoint.disjoint_sup_right_of_disjoint_sup_left (disjoint_iff.2 h1) (disjoint_iff.2 h2))

theorem simple_ex {H : Submodule k (Fin n → k)} (hH : InvariantFormCancellation.Inv r H) (h0 : H ≠ ⊥) :
    ∃ W ≤ H, InvariantFormCancellation.IsSimpleInvariantSubmodule r W := by
  classical
  have hex : ∃ d, ∃ V : Submodule k (Fin n → k), V ≤ H ∧ InvariantFormCancellation.Inv r V ∧ V ≠ ⊥ ∧
      Module.finrank k V = d := ⟨_, H, le_rfl, hH, h0, rfl⟩
  obtain ⟨W, hWH, hWi, hW0, hWd⟩ := Nat.find_spec hex
  refine ⟨W, hWH, hW0, hWi, ?_⟩
  intro V hVW hVi
  by_cases hV : V = ⊥
  · exact Or.inl hV
  · right
    have : Nat.find hex ≤ Module.finrank k V := Nat.find_min' hex ⟨V, hVW.trans hWH, hVi, hV, rfl⟩
    exact Submodule.eq_of_le_of_finrank_le hVW (hWd ▸ this)

theorem compl_in (hs : SemisimpleNormalFormStatements.SSr r) {W H : Submodule k (Fin n → k)} (hW : InvariantFormCancellation.Inv r W)
    (hH : InvariantFormCancellation.Inv r H) (hle : W ≤ H) :
    ∃ H₀ : Submodule k (Fin n → k), InvariantFormCancellation.Inv r H₀ ∧ W ⊓ H₀ = ⊥ ∧ W ⊔ H₀ = H := by
  obtain ⟨V, hV, hc⟩ := hs W hW
  refine ⟨V ⊓ H, InvariantSubspaceImage.inv_inf r hV hH, ?_, ?_⟩
  · rw [eq_bot_iff]
    exact le_trans (inf_le_inf_left W inf_le_left) (le_of_eq hc.inf_eq_bot)
  · rw [← sup_inf_assoc_of_le V hle, hc.sup_eq_top, top_inf_eq]

theorem cancel1 (hs : SemisimpleNormalFormStatements.SSr r) {W T W' T' : Submodule k (Fin n → k)} {φ ψ : (Fin n → k) →ₗ[k] (Fin n → k)}
    (hW : InvariantFormCancellation.IsSimpleInvariantSubmodule r W) (hT : InvariantFormCancellation.Inv r T) (hW' : InvariantFormCancellation.Inv r W') (hT' : InvariantFormCancellation.Inv r T')
    (h1 : W ⊓ T = ⊥) (h2 : W' ⊓ T' = ⊥) (hψ : InvariantFormCancellation.IsoOn r W W' ψ)
    (hφ : InvariantFormCancellation.IsoOn r (W ⊔ T) (W' ⊔ T') φ) : ∃ φ₁, InvariantFormCancellation.IsoOn r T T' φ₁ := by
  have hWi := hW.2.1
  have iW := InvariantSubspaceImage.iso_restr r hφ (le_sup_left : W ≤ W ⊔ T)
  have iT := InvariantSubspaceImage.iso_restr r hφ (le_sup_right : T ≤ W ⊔ T)
  have hS : W.map φ ⊔ T.map φ = W' ⊔ T' := by rw [← Submodule.map_sup, hφ.1]
  have hd : W.map φ ⊓ T.map φ = ⊥ := InvariantSubspaceImage.map_disj r hφ le_sup_left le_sup_right h1
  have iW'' : InvariantFormCancellation.Inv r (W.map φ) := InvariantSubspaceImage.inv_map r hφ le_sup_left hWi
  have iT'' : InvariantFormCancellation.Inv r (T.map φ) := InvariantSubspaceImage.inv_map r hφ le_sup_right hT
  suffices key : ∃ π, InvariantFormCancellation.IsoOn r (T.map φ) T' π by
    obtain ⟨π, hπ⟩ := key
    exact ⟨_, InvariantSubspaceIso.iso_comp r iT hπ⟩
  let I : Submodule k (Fin n → k) := W ⊓ W'.comap φ
  have hI : InvariantFormCancellation.Inv r I := by
    intro g v hv
    refine ⟨hWi g v hv.1, ?_⟩
    show φ _ ∈ W'
    rw [hφ.2.2 g v (le_sup_left (a := W) (b := T) hv.1)]
    exact hW' g _ hv.2
  rcases hW.2.2 I inf_le_left hI with h0 | h0
  ·
    have hd2 : W' ⊓ W.map φ = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨hy, ⟨x, hx, rfl⟩⟩
      have : x ∈ I := ⟨hx, hy⟩
      rw [h0, Submodule.mem_bot] at this
      rw [this, map_zero]; exact Submodule.zero_mem _
    have hle : W' ⊔ W.map φ ≤ W' ⊔ T' := sup_le le_sup_left (hS ▸ le_sup_left)
    obtain ⟨V, hV, hc⟩ := hs (W' ⊔ W.map φ) (InvariantSubspaceImage.inv_sup r hW' iW'')
    have hC : InvariantFormCancellation.Inv r (V ⊓ (W' ⊔ T')) := InvariantSubspaceImage.inv_inf r hV (InvariantSubspaceImage.inv_sup r hW' hT')
    have hc1 : (W' ⊔ W.map φ) ⊓ (V ⊓ (W' ⊔ T')) = ⊥ := by
      rw [eq_bot_iff]; exact le_trans (inf_le_inf_left _ inf_le_left) (le_of_eq hc.inf_eq_bot)
    have hc2 : (W' ⊔ W.map φ) ⊔ (V ⊓ (W' ⊔ T')) = W' ⊔ T' := by
      rw [← sup_inf_assoc_of_le V hle, hc.sup_eq_top, top_inf_eq]
    set C := V ⊓ (W' ⊔ T')
    obtain ⟨π1, h1'⟩ := InvariantSubspaceImage.compl_iso r hW' (InvariantSubspaceImage.inv_sup r iW'' hC) h2 (inf_sup_eq_bot_of_sup_inf_eq_bot hd2 hc1)
      (by rw [← sup_assoc, hc2])
    have hc1' : (W.map φ ⊔ W') ⊓ C = ⊥ := by rw [sup_comm]; exact hc1
    obtain ⟨π2, h2'⟩ := InvariantSubspaceImage.compl_iso r iW'' (InvariantSubspaceImage.inv_sup r hW' hC) hd
      (inf_sup_eq_bot_of_sup_inf_eq_bot (by rw [inf_comm]; exact hd2) hc1') (by rw [hS, ← sup_assoc, sup_comm (W.map φ) W', hc2])
    obtain ⟨ψ', hψ'⟩ := InvariantSubspaceIso.iso_symm r hWi hψ
    have iWW := InvariantSubspaceIso.iso_comp r hψ' iW
    obtain ⟨χ, hχ⟩ := InvariantSubspaceImage.glue r (eq_bot_iff.2 (le_trans (inf_le_inf_right C le_sup_left) (le_of_eq hc1)))
      (eq_bot_iff.2 (le_trans (inf_le_inf_right C le_sup_right) (le_of_eq hc1))) hW' hC iWW
      (InvariantSubspaceIso.iso_refl r C)
    obtain ⟨π3, h3'⟩ := InvariantSubspaceIso.iso_symm r hT' h1'
    exact ⟨_, InvariantSubspaceIso.iso_comp r (InvariantSubspaceIso.iso_comp r h2' hχ) h3'⟩
  ·
    have hle : W.map φ ≤ W' := by
      rintro _ ⟨x, hx, rfl⟩
      have : x ∈ I := h0 ▸ hx
      exact this.2
    have heq : W.map φ = W' := Submodule.eq_of_le_of_finrank_eq hle
      (by rw [← InvariantSubspaceImage.finrank_eq r iW, InvariantSubspaceImage.finrank_eq r hψ])
    rw [heq] at hd hS
    exact InvariantSubspaceImage.compl_iso r hW' hT' hd h2 hS

end SimpleSummandCancellation
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace SemisimpleCancellation

variable {k : Type} [Field k] {n : ℕ} {Γ : Type} [Group Γ] (r : Γ →* GL (Fin n) k)

theorem exists_isoOn_cancel_base {H H' S₁ S₁' : Submodule k (Fin n → k)} {φ ψ : (Fin n → k) →ₗ[k] (Fin n → k)}
    (hH : H = ⊥) (hψ : InvariantFormCancellation.IsoOn r H H' ψ) (hφ : InvariantFormCancellation.IsoOn r (H ⊔ S₁) (H' ⊔ S₁') φ) :
    ∃ φ₁, InvariantFormCancellation.IsoOn r S₁ S₁' φ₁ := by
  have h' : H' = ⊥ := by
    rw [← Submodule.finrank_eq_zero, ← InvariantSubspaceImage.finrank_eq r hψ, hH, finrank_bot]
  rw [hH, h', bot_sup_eq, bot_sup_eq] at hφ
  exact ⟨φ, hφ⟩

theorem exists_isoOn_cancel_aux (hs : SemisimpleNormalFormStatements.SSr r) (d : ℕ) : ∀ (H H' S₁ S₁' : Submodule k (Fin n → k))
    (φ ψ : (Fin n → k) →ₗ[k] (Fin n → k)), Module.finrank k H ≤ d →
    InvariantFormCancellation.Inv r H → InvariantFormCancellation.Inv r H' → InvariantFormCancellation.Inv r S₁ → InvariantFormCancellation.Inv r S₁' →
    H ⊓ S₁ = ⊥ → H' ⊓ S₁' = ⊥ → InvariantFormCancellation.IsoOn r H H' ψ → InvariantFormCancellation.IsoOn r (H ⊔ S₁) (H' ⊔ S₁') φ →
    ∃ φ₁, InvariantFormCancellation.IsoOn r S₁ S₁' φ₁ := by
  induction d with
  | zero =>
    intro H H' S₁ S₁' φ ψ hd _ _ _ _ _ _ hψ hφ
    exact exists_isoOn_cancel_base r (Submodule.finrank_eq_zero.1 (Nat.le_zero.1 hd)) hψ hφ
  | succ d ih =>
    intro H H' S₁ S₁' φ ψ hd hH hH' hS hS' h1 h1' hψ hφ
    by_cases h0 : H = ⊥
    · exact exists_isoOn_cancel_base r h0 hψ hφ
    obtain ⟨W, hWH, hW⟩ := SimpleSummandCancellation.simple_ex r hH h0
    obtain ⟨H₀, hH₀, hd0, hs0⟩ := SimpleSummandCancellation.compl_in r hs hW.2.1 hH hWH
    have hH₀le : H₀ ≤ H := hs0 ▸ le_sup_right
    have hS0 : W.map ψ ⊔ H₀.map ψ = H' := by rw [← Submodule.map_sup, hs0, hψ.1]
    have hd0' : W.map ψ ⊓ H₀.map ψ = ⊥ := InvariantSubspaceImage.map_disj r hψ hWH hH₀le hd0
    have iW' := InvariantSubspaceImage.inv_map r hψ hWH hW.2.1
    have iH₀' := InvariantSubspaceImage.inv_map r hψ hH₀le hH₀
    have e1 : H ⊔ S₁ = W ⊔ (H₀ ⊔ S₁) := by rw [← sup_assoc, hs0]
    have e2 : H' ⊔ S₁' = W.map ψ ⊔ (H₀.map ψ ⊔ S₁') := by rw [← sup_assoc, hS0]
    have dj : W ⊓ (H₀ ⊔ S₁) = ⊥ := SimpleSummandCancellation.inf_sup_eq_bot_of_sup_inf_eq_bot hd0 (by rw [hs0]; exact h1)
    have dj' : W.map ψ ⊓ (H₀.map ψ ⊔ S₁') = ⊥ := SimpleSummandCancellation.inf_sup_eq_bot_of_sup_inf_eq_bot hd0' (by rw [hS0]; exact h1')
    rw [e1, e2] at hφ
    obtain ⟨φ₂, hφ₂⟩ := SimpleSummandCancellation.cancel1 r hs hW (InvariantSubspaceImage.inv_sup r hH₀ hS) iW'
      (InvariantSubspaceImage.inv_sup r iH₀' hS') dj dj' (InvariantSubspaceImage.iso_restr r hψ hWH) hφ
    have hlt : H₀ < H := by
      refine lt_of_le_of_ne hH₀le ?_
      intro he
      apply hW.1
      rw [← inf_eq_left.2 (he ▸ hWH : W ≤ H₀), hd0]
    have hdim : Module.finrank k H₀ ≤ d := by
      have := Submodule.finrank_lt_finrank_of_lt hlt
      omega
    exact ih H₀ (H₀.map ψ) S₁ S₁' φ₂ ψ hdim hH₀ iH₀' hS hS'
      (eq_bot_iff.2 (le_trans (inf_le_inf_right S₁ hH₀le) (le_of_eq h1)))
      (eq_bot_iff.2 (le_trans (inf_le_inf_right S₁' (hS0 ▸ le_sup_right)) (le_of_eq h1')))
      (InvariantSubspaceImage.iso_restr r hψ hH₀le) hφ₂

theorem invariantFormCancellation_holds : InvariantFormCancellation.SemisimpleCancellation₂ := by
  intro k _ n Γ _ r S S' H H' S₁ S₁' φ ψ hs hH hH' hS hS' h1 e1 h1' e1' hψ hφ
  subst e1 e1'
  exact exists_isoOn_cancel_aux r hs _ H H' S₁ S₁' φ ψ le_rfl hH hH' hS hS' h1 h1' hψ hφ

end SemisimpleCancellation
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace SimpleSummandProjection

variable {k : Type} [Field k] {n : ℕ} {Γ : Type} [Group Γ] (r : Γ →* GL (Fin n) k)

theorem form_symm {X : Matrix (Fin n) (Fin n) k} (hX : Xᵀ = X) (x y : Fin n → k) :
    x ⬝ᵥ X *ᵥ y = y ⬝ᵥ X *ᵥ x := by
  rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hX]

theorem form_add (X : Matrix (Fin n) (Fin n) k) (x a b : Fin n → k) :
    x ⬝ᵥ X *ᵥ (a + b) = x ⬝ᵥ X *ᵥ a + x ⬝ᵥ X *ᵥ b := by
  rw [Matrix.mulVec_add, dotProduct_add]

theorem indep {X : Matrix (Fin n) (Fin n) k} (hX : Xᵀ = X) {S V V' T : Submodule k (Fin n → k)}
    (h : InvariantFormCancellation.IsNormalFormDecomposition r X S V V' T) : V ⊓ V' = ⊥ ∧ (V ⊔ V') ⊓ T = ⊥ := by
  obtain ⟨hnd, _, _, _, _, _, _, hsup, hoV, hoV', _⟩ := h
  have key : ∀ x ∈ S, (∀ y ∈ V, x ⬝ᵥ X *ᵥ y = 0) → (∀ y ∈ V', x ⬝ᵥ X *ᵥ y = 0) →
      (∀ y ∈ T, x ⬝ᵥ X *ᵥ y = 0) → x = 0 := by
    intro x hx h1 h2 h3
    refine hnd x hx (fun y hy => ?_)
    rw [← hsup] at hy
    obtain ⟨ab, hab, c, hc, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hab
    rw [form_add, form_add, h1 a ha, h2 b hb, h3 c hc, add_zero, add_zero]
  have hVS : V ≤ S := hsup ▸ le_sup_left.trans le_sup_left
  have hV'S : V' ≤ S := hsup ▸ le_sup_right.trans le_sup_left
  have hTS : T ≤ S := hsup ▸ le_sup_right
  constructor
  · rw [eq_bot_iff]
    intro x ⟨hx, hx'⟩
    rw [Submodule.mem_bot]
    exact key x (hVS hx) (fun y hy => hoV x hx y (Submodule.mem_sup_left hy))
      (fun y hy => hoV' x hx' y (Submodule.mem_sup_left hy))
      (fun y hy => hoV x hx y (Submodule.mem_sup_right hy))
  · rw [eq_bot_iff]
    intro x ⟨hx, hxT⟩
    rw [Submodule.mem_bot]
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    refine key _ (hTS hxT) (fun y hy => ?_) (fun y hy => ?_) (fun y hy => ?_)
    · rw [form_symm hX]; exact hoV y hy _ (Submodule.mem_sup_right hxT)
    · rw [form_symm hX]; exact hoV' y hy _ (Submodule.mem_sup_right hxT)
    · rw [add_dotProduct, hoV a ha y (Submodule.mem_sup_right hy), hoV' b hb y (Submodule.mem_sup_right hy),
        add_zero]

theorem simple_of_isoOn {W Y : Submodule k (Fin n → k)} {φ : (Fin n → k) →ₗ[k] (Fin n → k)}
    (hW : InvariantFormCancellation.IsSimpleInvariantSubmodule r W) (h : InvariantFormCancellation.IsoOn r W Y φ) : InvariantFormCancellation.IsSimpleInvariantSubmodule r Y := by
  obtain ⟨hW0, hWi, hWs⟩ := hW
  refine ⟨?_, h.1 ▸ InvariantSubspaceImage.inv_map r h le_rfl hWi, ?_⟩
  · intro hY
    apply hW0
    rw [eq_bot_iff]
    intro x hx
    have : φ x ∈ Y := InvariantSubspaceImage.mem_img r h hx
    rw [hY, Submodule.mem_bot] at this
    exact (Submodule.mem_bot k).2 (h.2.1 x hx this)
  · intro V hVY hVi
    have hI : InvariantFormCancellation.Inv r (W ⊓ V.comap φ) := by
      intro g v hv
      refine ⟨hWi g v hv.1, ?_⟩
      show φ _ ∈ V
      rw [h.2.2 g v hv.1]
      exact hVi g _ hv.2
    rcases hWs _ inf_le_left hI with h0 | h0
    · left
      rw [eq_bot_iff]
      intro y hy
      have hy' := hVY hy
      rw [← h.1] at hy'
      obtain ⟨x, hx, rfl⟩ := hy'
      have : x ∈ W ⊓ V.comap φ := ⟨hx, hy⟩
      rw [h0, Submodule.mem_bot] at this
      rw [this, map_zero]; exact Submodule.zero_mem _
    · right
      refine le_antisymm hVY ?_
      rw [← h.1]
      rintro _ ⟨x, hx, rfl⟩
      have : x ∈ W ⊓ V.comap φ := by rw [h0]; exact hx
      exact this.2

theorem proj_alt {W Y A B : Submodule k (Fin n → k)} {φ : (Fin n → k) →ₗ[k] (Fin n → k)}
    (hW : InvariantFormCancellation.IsSimpleInvariantSubmodule r W) (h : InvariantFormCancellation.IsoOn r W Y φ) (hAB : A ⊓ B = ⊥)
    (hA : InvariantFormCancellation.Inv r A) (hB : InvariantFormCancellation.Inv r B) (hY : Y ≤ A ⊔ B) :
    Y ≤ B ∨ ∃ W₂ ≤ A, InvariantFormCancellation.IsSimpleInvariantSubmodule r W₂ ∧ ∃ ψ, InvariantFormCancellation.IsoOn r W W₂ ψ := by
  obtain ⟨p, q, hpq⟩ := InvariantSubspaceIso.proj_ex A B hAB
  have hWi := hW.2.1
  have dec : ∀ x ∈ W, ∃ a ∈ A, ∃ b ∈ B, a + b = φ x := fun x hx =>
    Submodule.mem_sup.1 (hY (InvariantSubspaceImage.mem_img r h hx))
  have peq : ∀ g, ∀ x ∈ W, p (φ ((r g).val *ᵥ x)) = (r g).val *ᵥ p (φ x) := by
    intro g x hx
    obtain ⟨a, ha, b, hb, e⟩ := dec x hx
    rw [h.2.2 g x hx, ← e, Matrix.mulVec_add, (hpq _ (hA g a ha) _ (hB g b hb)).1, (hpq a ha b hb).1]
  have hK : InvariantFormCancellation.Inv r (W ⊓ (⊥ : Submodule k (Fin n → k)).comap (p.comp φ)) := by
    intro g v hv
    refine ⟨hWi g v hv.1, ?_⟩
    have h2 : p (φ v) = 0 := (Submodule.mem_bot k).1 hv.2
    show p (φ _) ∈ (⊥ : Submodule k (Fin n → k))
    rw [peq g v hv.1, h2, Matrix.mulVec_zero]; exact Submodule.zero_mem _
  rcases hW.2.2 _ inf_le_left hK with h0 | h0
  · right
    have hiso : InvariantFormCancellation.IsoOn r W (W.map (p.comp φ)) (p.comp φ) := by
      refine ⟨rfl, fun v hv hz => ?_, fun g v hv => peq g v hv⟩
      have : v ∈ W ⊓ (⊥ : Submodule k (Fin n → k)).comap (p.comp φ) := ⟨hv, (Submodule.mem_bot k).2 hz⟩
      rwa [h0, Submodule.mem_bot] at this
    refine ⟨_, ?_, simple_of_isoOn r hW hiso, _, hiso⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, ha, b, hb, e⟩ := dec x hx
    show p (φ x) ∈ A
    rw [← e, (hpq a ha b hb).1]; exact ha
  · left
    rw [← h.1]
    rintro _ ⟨x, hx, rfl⟩
    have hx' : x ∈ W ⊓ (⊥ : Submodule k (Fin n → k)).comap (p.comp φ) := by
      rw [h0]; exact hx
    have hp : p (φ x) = 0 := (Submodule.mem_bot k).1 hx'.2
    obtain ⟨a, ha, b, hb, e⟩ := dec x hx
    rw [← e, (hpq a ha b hb).1] at hp
    rw [← e, hp, zero_add]; exact hb

end SimpleSummandProjection
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace IsotypicForms

def OcA : Prop := ∀ (k : Type) [Field k] (n : ℕ) (Γ : Type) [Group Γ] (θ : Γ →* Γ) (χ : Γ → k)
  (r : Γ →* GL (Fin n) k) (X X' : GL (Fin n) k) (W W₁ Y : Submodule k (Fin n → k))
  (φ : (Fin n → k) →ₗ[k] (Fin n → k)),
  InvariantFormCancellation.Ctx θ χ r X X' → InvariantFormCancellation.IsSimpleInvariantSubmodule r W → InvariantFormCancellation.Inv r W₁ → InvariantFormCancellation.Pair X.val W W₁ → InvariantFormCancellation.IsoOn r W Y φ →
  (∀ ψ : (Fin n → k) →ₗ[k] (Fin n → k), ¬ InvariantFormCancellation.IsoOn r W W₁ ψ) → InvariantFormCancellation.Ort X'.val Y Y

def OcB : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (n : ℕ) (Γ : Type) [Group Γ] (θ : Γ →* Γ) (χ : Γ → k)
  (r : Γ →* GL (Fin n) k) (X X' : GL (Fin n) k) (W W₁ Y : Submodule k (Fin n → k))
  (ρ φ : (Fin n → k) →ₗ[k] (Fin n → k)),
  InvariantFormCancellation.Ctx θ χ r X X' → InvariantFormCancellation.IsSimpleInvariantSubmodule r W → InvariantFormCancellation.Inv r W₁ → InvariantFormCancellation.Pair X.val W W₁ → InvariantFormCancellation.IsoOn r W W₁ ρ → InvariantFormCancellation.IsoOn r (W ⊔ W₁) Y φ →
  ∃ Z : Submodule k (Fin n → k), Z ≤ Y ∧ Z ≠ ⊥ ∧ InvariantFormCancellation.Inv r Z ∧ InvariantFormCancellation.Ort X'.val Z Z

end IsotypicForms
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace SimpleOccurrence

variable {k : Type} [Field k] {n : ℕ} {Γ : Type} [Group Γ] (r : Γ →* GL (Fin n) k)

theorem mem_two {V V' T : Submodule k (Fin n → k)} (h1 : V ⊓ V' = ⊥) (h2 : (V ⊔ V') ⊓ T = ⊥) :
    (V' ⊔ T) ⊓ (V ⊔ T) ≤ T := by
  rintro x ⟨hx1, hx2⟩
  obtain ⟨b, hb, t, ht, rfl⟩ := Submodule.mem_sup.1 hx1
  obtain ⟨a, ha, s, hs, e⟩ := Submodule.mem_sup.1 hx2
  have hm : b - a ∈ (V ⊔ V') ⊓ T := by
    refine ⟨Submodule.sub_mem _ (Submodule.mem_sup_right hb) (Submodule.mem_sup_left ha), ?_⟩
    have : b - a = s - t := by rw [sub_eq_sub_iff_add_eq_add, add_comm s, e, add_comm]
    rw [this]; exact T.sub_mem hs ht
  rw [h2, Submodule.mem_bot, sub_eq_zero] at hm
  have hb0 : b ∈ V ⊓ V' := ⟨hm ▸ ha, hb⟩
  rw [h1, Submodule.mem_bot] at hb0
  rw [hb0, zero_add]; exact ht

theorem occ {X : Matrix (Fin n) (Fin n) k} (hX : Xᵀ = X) {S' V V' T W Y : Submodule k (Fin n → k)}
    {φ : (Fin n → k) →ₗ[k] (Fin n → k)} (hN : InvariantFormCancellation.IsNormalFormDecomposition r X S' V V' T) (hW : InvariantFormCancellation.IsSimpleInvariantSubmodule r W)
    (h : InvariantFormCancellation.IsoOn r W Y φ) (hY : Y ≤ S') :
    (∃ W₂, InvariantFormCancellation.IsSimpleInvariantSubmodule r W₂ ∧ (W₂ ≤ V ∨ W₂ ≤ V') ∧ ∃ ψ, InvariantFormCancellation.IsoOn r W W₂ ψ) ∨ Y ≤ T := by
  obtain ⟨h1, h2⟩ := SimpleSummandProjection.indep r hX hN
  obtain ⟨_, _, _, _, iV, iV', iT, hsup, _, _, _⟩ := hN
  have hS1 : S' = V ⊔ (V' ⊔ T) := by rw [← hsup, sup_assoc]
  have hS2 : S' = V' ⊔ (V ⊔ T) := by rw [← hsup, sup_comm V V', sup_assoc]
  rcases SimpleSummandProjection.proj_alt r hW h (SimpleSummandCancellation.inf_sup_eq_bot_of_sup_inf_eq_bot h1 h2) iV (InvariantSubspaceImage.inv_sup r iV' iT) (hS1 ▸ hY)
    with hA | ⟨W₂, hle, hs, ψ, hψ⟩
  · rcases SimpleSummandProjection.proj_alt r hW h (SimpleSummandCancellation.inf_sup_eq_bot_of_sup_inf_eq_bot (by rw [inf_comm]; exact h1) (by rw [sup_comm]; exact h2))
      iV' (InvariantSubspaceImage.inv_sup r iV iT) (hS2 ▸ hY) with hB | ⟨W₂, hle, hs, ψ, hψ⟩
    · exact Or.inr (le_trans (le_inf hA hB) (mem_two h1 h2))
    · exact Or.inl ⟨W₂, hs, Or.inr hle, ψ, hψ⟩
  · exact Or.inl ⟨W₂, hs, Or.inl hle, ψ, hψ⟩

theorem invariantForm_cancellation_of_isotypic (hA : IsotypicForms.OcA) (hB : IsotypicForms.OcB) : InvariantFormCancellation.SimpleSubmoduleOccursIsotropic := by
  intro k _ _ n Γ _ θ χ r X X' S U U' Z S' V V' T W W₁ φ _ hc hN hN' hiso hW hWU hW₁U' hW₁ hP
  have hX' : X'.valᵀ = X'.val := hc.2.2.1
  have hUS : U ≤ S := hN.2.1
  have hU'S : U' ≤ S := hN.2.2.1
  have hAn : InvariantFormCancellation.HasNoStableIsotropicSubspace r X'.val T := hN'.2.2.2.2.2.2.2.2.2.2
  have hWS : W ≤ S := hWU.trans hUS
  have hW₁S : W₁ ≤ S := hW₁U'.trans hU'S
  have iY := InvariantSubspaceImage.iso_restr r hiso hWS
  have hYS : W.map φ ≤ S' := hiso.1 ▸ Submodule.map_mono hWS
  rcases occ r hX' hN' hW iY hYS with ⟨W₂, hs, hle, ψ, hψ⟩ | hYT
  · exact ⟨W₂, ψ, hs, hle, Or.inl hψ⟩
  have hY0 := (SimpleSummandProjection.simple_of_isoOn r hW iY).1
  have iYi : InvariantFormCancellation.Inv r (W.map φ) := (SimpleSummandProjection.simple_of_isoOn r hW iY).2.1
  by_cases hρ : ∃ ρ, InvariantFormCancellation.IsoOn r W W₁ ρ
  · obtain ⟨ρ, hρ⟩ := hρ
    have iY1 := InvariantSubspaceIso.iso_comp r hρ (InvariantSubspaceImage.iso_restr r hiso hW₁S)
    have hY1S : W₁.map φ ≤ S' := hiso.1 ▸ Submodule.map_mono hW₁S
    rcases occ r hX' hN' hW iY1 hY1S with ⟨W₂, hs, hle, ψ, hψ⟩ | hY1T
    · exact ⟨W₂, ψ, hs, hle, Or.inl hψ⟩
    · exfalso
      have iWW := InvariantSubspaceImage.iso_restr r hiso (sup_le hWS hW₁S)
      obtain ⟨Z₀, hZY, hZ0, hZi, hZo⟩ := hB k n Γ θ χ r X X' W W₁ _ ρ φ hc hW hW₁ hP hρ iWW
      have hT : (W ⊔ W₁).map φ ≤ T := by rw [Submodule.map_sup]; exact sup_le hYT hY1T
      exact hZ0 (hAn Z₀ (hZY.trans hT) hZi hZo)
  · exfalso
    have ho := hA k n Γ θ χ r X X' W W₁ (W.map φ) φ hc hW hW₁ hP iY (fun ψ h => hρ ⟨ψ, h⟩)
    exact hY0 (hAn _ hYT iYi ho)

end SimpleOccurrence
end DeRhamReciprocity
end
end
section

namespace DeRhamReciprocity
namespace InvariantFormCancellation

theorem semisimpleCancellation_holds : SemisimpleCancellation₂ := SemisimpleCancellation.invariantFormCancellation_holds

theorem of_ab : IsotypicForms.OcA → IsotypicForms.OcB → SimpleSubmoduleOccursIsotropic := SimpleOccurrence.invariantForm_cancellation_of_isotypic

end InvariantFormCancellation
end DeRhamReciprocity

end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace DualPairingRepresentation
open InvariantFormCancellation

variable {k : Type} [Field k] {n : ℕ}

theorem symm_dot' {X : Matrix (Fin n) (Fin n) k} (hX : Xᵀ = X) (x y : Fin n → k) :
    x ⬝ᵥ X *ᵥ y = y ⬝ᵥ X *ᵥ x := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hX, dotProduct_comm]

theorem pair_inj {X : Matrix (Fin n) (Fin n) k} (hX : Xᵀ = X) {W W₁ : Submodule k (Fin n → k)}
    (hP : InvariantFormCancellation.Pair X W W₁) {v : Fin n → k} (hv : v ∈ W₁) (h : ∀ u ∈ W, u ⬝ᵥ X *ᵥ v = 0) : v = 0 := by
  refine hP.2.2.2 v (Submodule.mem_sup_right hv) (fun y hy => ?_)
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
  rw [Matrix.mulVec_add, dotProduct_add, symm_dot' hX v a, h a ha, hP.2.1 v hv b hb, add_zero]

theorem pair_swap {X : Matrix (Fin n) (Fin n) k} {W W₁ : Submodule k (Fin n → k)}
    (hP : InvariantFormCancellation.Pair X W W₁) : InvariantFormCancellation.Pair X W₁ W :=
  ⟨hP.2.1, hP.1, by rw [inf_comm]; exact hP.2.2.1, by rw [sup_comm]; exact hP.2.2.2⟩

def dmap (X : Matrix (Fin n) (Fin n) k) (W W₁ : Submodule k (Fin n → k)) : W₁ →ₗ[k] Module.Dual k W :=
  LinearMap.mk₂ k (fun v u => (u : Fin n → k) ⬝ᵥ X *ᵥ (v : Fin n → k))
    (fun a b c => by simp [Matrix.mulVec_add, dotProduct_add])
    (fun a b c => by simp [Matrix.mulVec_smul, dotProduct_smul])
    (fun a b c => by simp [add_dotProduct])
    (fun a b c => by simp [smul_dotProduct])

theorem formDualMap_apply (X : Matrix (Fin n) (Fin n) k) (W W₁ : Submodule k (Fin n → k)) (v : W₁) (u : W) :
    dmap X W W₁ v u = (u : Fin n → k) ⬝ᵥ X *ᵥ (v : Fin n → k) := rfl

theorem formDualMap_injective {X : Matrix (Fin n) (Fin n) k} (hX : Xᵀ = X) {W W₁ : Submodule k (Fin n → k)}
    (hP : InvariantFormCancellation.Pair X W W₁) : Function.Injective (dmap X W W₁) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  apply Subtype.ext
  exact pair_inj hX hP v.2 (fun u hu => by
    have := LinearMap.congr_fun hv ⟨u, hu⟩
    rw [formDualMap_apply] at this
    exact this)

theorem finrank_le {X : Matrix (Fin n) (Fin n) k} (hX : Xᵀ = X) {W W₁ : Submodule k (Fin n → k)}
    (hP : InvariantFormCancellation.Pair X W W₁) : Module.finrank k W₁ ≤ Module.finrank k W := by
  have := LinearMap.finrank_le_finrank_of_injective (formDualMap_injective hX hP)
  rwa [Subspace.dual_finrank_eq] at this

theorem finrank_eq {X : Matrix (Fin n) (Fin n) k} (hX : Xᵀ = X) {W W₁ : Submodule k (Fin n → k)}
    (hP : InvariantFormCancellation.Pair X W W₁) : Module.finrank k W₁ = Module.finrank k W :=
  le_antisymm (finrank_le hX hP) (finrank_le hX (pair_swap hP))

def deq {X : Matrix (Fin n) (Fin n) k} (hX : Xᵀ = X) {W W₁ : Submodule k (Fin n → k)}
    (hP : InvariantFormCancellation.Pair X W W₁) : W₁ ≃ₗ[k] Module.Dual k W :=
  LinearMap.linearEquivOfInjective (dmap X W W₁) (formDualMap_injective hX hP)
    (by rw [Subspace.dual_finrank_eq]; exact finrank_eq hX hP)

theorem rep_ex {X : Matrix (Fin n) (Fin n) k} (hX : Xᵀ = X) {W W₁ : Submodule k (Fin n → k)}
    (hP : InvariantFormCancellation.Pair X W W₁) (γ : W →ₗ[k] Module.Dual k W) :
    ∃ ψ : (Fin n → k) →ₗ[k] (Fin n → k), (∀ w ∈ W, ψ w ∈ W₁) ∧
      ∀ u (hu : u ∈ W) w (hw : w ∈ W), γ ⟨w, hw⟩ ⟨u, hu⟩ = u ⬝ᵥ X *ᵥ ψ w := by
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (W₁.subtype ∘ₗ (deq hX hP).symm.toLinearMap ∘ₗ γ)
  refine ⟨g, fun w hw => ?_, fun u hu w hw => ?_⟩
  · have := LinearMap.congr_fun hg ⟨w, hw⟩
    simp only [LinearMap.comp_apply, Submodule.coe_subtype] at this
    rw [this]
    exact Subtype.mem _
  · have := LinearMap.congr_fun hg ⟨w, hw⟩
    simp only [LinearMap.comp_apply, Submodule.coe_subtype] at this
    rw [this]
    have h2 : dmap X W W₁ ((deq hX hP).symm (γ ⟨w, hw⟩)) = γ ⟨w, hw⟩ :=
      (deq hX hP).apply_symm_apply _
    exact (LinearMap.congr_fun h2 ⟨u, hu⟩).symm

end DualPairingRepresentation
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace EquivariantKernel
open DualPairingRepresentation

variable {k : Type} [Field k] {n : ℕ} {Γ : Type} [Group Γ]

def Eqv (r : Γ →* GL (Fin n) k) (S : Submodule k (Fin n → k)) (f : (Fin n → k) →ₗ[k] (Fin n → k)) : Prop :=
  ∀ g, ∀ v ∈ S, f ((r g).val *ᵥ v) = (r g).val *ᵥ f v

theorem form_inv' (θ : Γ →* Γ) (χ : Γ → k) (r : Γ →* GL (Fin n) k) (X : Matrix (Fin n) (Fin n) k) (g : Γ)
    (hi : χ g • ((r g).valᵀ * X * (r (θ g)).val) = X) (x y : Fin n → k) :
    x ⬝ᵥ X *ᵥ y = χ g * (((r g).val *ᵥ x) ⬝ᵥ X *ᵥ ((r (θ g)).val *ᵥ y)) := by
  conv_lhs => rw [← hi]
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec x, Matrix.vecMul_transpose]

theorem act_inv' (r : Γ →* GL (Fin n) k) (h : Γ) (u : Fin n → k) :
    (r h).val *ᵥ ((r h⁻¹).val *ᵥ u) = u := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one,
    Matrix.one_mulVec]

def pairingToDual (X' : Matrix (Fin n) (Fin n) k) (W : Submodule k (Fin n → k))
    (f f' : (Fin n → k) →ₗ[k] (Fin n → k)) : W →ₗ[k] Module.Dual k W :=
  LinearMap.mk₂ k (fun w u => f (u : Fin n → k) ⬝ᵥ X' *ᵥ f' (w : Fin n → k))
    (fun a b c => by simp [Matrix.mulVec_add, dotProduct_add])
    (fun a b c => by simp [Matrix.mulVec_smul, dotProduct_smul])
    (fun a b c => by simp [add_dotProduct])
    (fun a b c => by simp [smul_dotProduct])

theorem rep_eqv (θ : Γ →* Γ) (χ : Γ → k) (r : Γ →* GL (Fin n) k) (X X' : GL (Fin n) k)
    (W W₁ : Submodule k (Fin n → k)) (f f' : (Fin n → k) →ₗ[k] (Fin n → k))
    (hC : InvariantFormCancellation.Ctx θ χ r X X') (hW : InvariantFormCancellation.Inv r W) (hW₁ : InvariantFormCancellation.Inv r W₁)
    (hP : InvariantFormCancellation.Pair X.val W W₁) (hf : Eqv r W f) (hf' : Eqv r W f') :
    ∃ ψ : (Fin n → k) →ₗ[k] (Fin n → k), (∀ w ∈ W, ψ w ∈ W₁) ∧ Eqv r W ψ ∧
      ∀ u ∈ W, ∀ w ∈ W, f u ⬝ᵥ X'.val *ᵥ f' w = u ⬝ᵥ X.val *ᵥ ψ w := by
  obtain ⟨hθ, hX, -, hi, hi', -⟩ := hC
  obtain ⟨ψ, hψ, hrep⟩ := rep_ex hX hP (pairingToDual X'.val W f f')
  have hrep' : ∀ u ∈ W, ∀ w ∈ W, f u ⬝ᵥ X'.val *ᵥ f' w = u ⬝ᵥ X.val *ᵥ ψ w :=
    fun u hu w hw => hrep u hu w hw
  refine ⟨ψ, hψ, fun g w hw => ?_, hrep'⟩
  have hgw := hW g w hw
  have hd : ψ ((r g).val *ᵥ w) - (r g).val *ᵥ ψ w ∈ W₁ := sub_mem (hψ _ hgw) (hW₁ g _ (hψ w hw))
  refine sub_eq_zero.1 (pair_inj hX hP hd (fun u hu => ?_))
  set h := θ g with hh
  have hθh : θ h = g := hθ g
  have key : ∀ u' ∈ W, χ h * (((r h).val *ᵥ u') ⬝ᵥ X.val *ᵥ
      (ψ ((r g).val *ᵥ w) - (r g).val *ᵥ ψ w)) = 0 := by
    intro u' hu'
    have hx := hW h u' hu'
    have e1 := hrep' _ hx _ hgw
    have e2 : f ((r h).val *ᵥ u') ⬝ᵥ X'.val *ᵥ f' ((r g).val *ᵥ w)
        = ((r h).val *ᵥ f u') ⬝ᵥ X'.val *ᵥ ((r (θ h)).val *ᵥ f' w) := by
      rw [hf h u' hu', hf' g w hw, hθh]
    have e3 := form_inv' θ χ r X'.val h (hi' h) (f u') (f' w)
    have e4 := form_inv' θ χ r X.val h (hi h) u' (ψ w)
    rw [hθh] at e3 e4
    rw [hθh] at e2
    have e5 := hrep' u' hu' w hw
    rw [Matrix.mulVec_sub, dotProduct_sub]
    linear_combination (χ h) * e1.symm + (χ h) * e2 - e3 + e4 + e5
  have hu' := hW h⁻¹ u hu
  have := key _ hu'
  rw [act_inv'] at this
  rcases mul_eq_zero.1 this with h0 | h0
  · have hX0 : X.val = 0 := by rw [← hi h, h0, zero_smul]
    rw [hX0, Matrix.zero_mulVec, dotProduct_zero]
  · exact h0

theorem ker_inv {r : Γ →* GL (Fin n) k} {W : Submodule k (Fin n → k)} {T : (Fin n → k) →ₗ[k] (Fin n → k)}
    (hW : InvariantFormCancellation.Inv r W) (hT : Eqv r W T) : InvariantFormCancellation.Inv r (W ⊓ LinearMap.ker T) := by
  intro g v hv
  refine ⟨hW g v hv.1, ?_⟩
  have h0 : T v = 0 := hv.2
  change T _ = 0
  rw [hT g v hv.1, h0, Matrix.mulVec_zero]

theorem equivariant_zero_or_injective_of_simple {r : Γ →* GL (Fin n) k} {W : Submodule k (Fin n → k)} {T : (Fin n → k) →ₗ[k] (Fin n → k)}
    (hS : InvariantFormCancellation.IsSimpleInvariantSubmodule r W) (hT : Eqv r W T) :
    (∀ w ∈ W, T w = 0) ∨ ∀ w ∈ W, T w = 0 → w = 0 := by
  rcases hS.2.2 _ inf_le_left (ker_inv hS.2.1 hT) with h | h
  · right
    intro w hw h0
    have : w ∈ W ⊓ LinearMap.ker T := ⟨hw, h0⟩
    rw [h] at this
    exact (Submodule.mem_bot k).1 this
  · left
    intro w hw
    rw [← h] at hw
    exact hw.2

end EquivariantKernel
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace SchurPairingScalar
open DualPairingRepresentation EquivariantKernel

variable {k : Type} [Field k] {n : ℕ} {Γ : Type} [Group Γ]

theorem schur [IsAlgClosed k] {r : Γ →* GL (Fin n) k} {W W₁ : Submodule k (Fin n → k)}
    {ρ ψ : (Fin n → k) →ₗ[k] (Fin n → k)} (hS : InvariantFormCancellation.IsSimpleInvariantSubmodule r W) (hρ : InvariantFormCancellation.IsoOn r W W₁ ρ)
    (hψ : ∀ w ∈ W, ψ w ∈ W₁) (hψe : Eqv r W ψ) : ∃ c : k, ∀ w ∈ W, ψ w = c • ρ w := by
  have hmap : ∀ w ∈ W, ρ w ∈ W₁ := fun w hw => hρ.1 ▸ Submodule.mem_map_of_mem hw
  let ρ' : W →ₗ[k] W₁ := ρ.restrict hmap
  have hinj : Function.Injective ρ' := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    exact Subtype.ext (hρ.2.1 v v.2 (congrArg Subtype.val hv))
  have hsurj : Function.Surjective ρ' := by
    intro y
    have : (y : Fin n → k) ∈ W.map ρ := hρ.1.symm ▸ y.2
    obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.1 this
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  let e : W ≃ₗ[k] W₁ := LinearEquiv.ofBijective ρ' ⟨hinj, hsurj⟩
  let T : W →ₗ[k] W := e.symm.toLinearMap ∘ₗ ψ.restrict hψ
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 hS.1
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
  obtain ⟨x, hx⟩ := hc.exists_hasEigenvector
  have hTx : T x = c • x := hx.apply_eq_smul
  have hψx : ψ x = c • ρ x := by
    have h1 : e (T x) = e (c • x) := by rw [hTx]
    have h2 : e (T x) = ψ.restrict hψ x := e.apply_symm_apply _
    rw [h2, map_smul] at h1
    exact congrArg Subtype.val h1
  have hE : Eqv r W (ψ - c • ρ) := fun g v hv => by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply]
    rw [hψe g v hv, hρ.2.2 g v hv, Matrix.mulVec_sub, Matrix.mulVec_smul]
  rcases equivariant_zero_or_injective_of_simple hS hE with h | h
  · exact ⟨c, fun w hw => sub_eq_zero.1 (h w hw)⟩
  · exfalso
    have h0 : ((ψ - c • ρ) x : Fin n → k) = 0 := by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply]
      rw [hψx, sub_self]
    exact hx.2 (Subtype.ext (h x x.2 h0))

theorem pair_scalar [IsAlgClosed k] (θ : Γ →* Γ) (χ : Γ → k) (r : Γ →* GL (Fin n) k) (X X' : GL (Fin n) k)
    (W W₁ : Submodule k (Fin n → k)) (ρ f f' : (Fin n → k) →ₗ[k] (Fin n → k))
    (hC : InvariantFormCancellation.Ctx θ χ r X X') (hS : InvariantFormCancellation.IsSimpleInvariantSubmodule r W) (hW₁ : InvariantFormCancellation.Inv r W₁)
    (hP : InvariantFormCancellation.Pair X.val W W₁) (hρ : InvariantFormCancellation.IsoOn r W W₁ ρ) (hf : Eqv r W f) (hf' : Eqv r W f') :
    ∃ c : k, ∀ u ∈ W, ∀ w ∈ W, f u ⬝ᵥ X'.val *ᵥ f' w = c * (u ⬝ᵥ X.val *ᵥ ρ w) := by
  obtain ⟨ψ, hψ, hψe, hrep⟩ := rep_eqv θ χ r X X' W W₁ f f' hC hS.2.1 hW₁ hP hf hf'
  obtain ⟨c, hc⟩ := schur hS hρ hψ hψe
  exact ⟨c, fun u hu w hw => by
    rw [hrep u hu w hw, hc w hw, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]⟩

end SchurPairingScalar
end DeRhamReciprocity
end
end
