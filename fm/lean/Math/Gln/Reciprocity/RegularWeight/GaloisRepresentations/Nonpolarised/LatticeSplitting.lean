import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Nonpolarised.ClebschGordan
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Nonpolarised.SymmetricPowerTensor
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SymmetricPowerProducts.FreePermutationCycles
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SymmetricPowerProducts.InertialBlockPurity
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity.N
namespace LatticeSplitting
open PureGradingSl2Type

section Lat
variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem fill_eq (G : ι → Submodule K V) (hG : iSupIndep G) (U : ℤ → Submodule K V) (f : ℤ → ι)
    (hU : ∀ n, U n ≤ G (f n)) (hT : ⨆ n, U n = ⊤) (i : ι) :
    G i = ⨆ (n : ℤ) (_ : f n = i), U n := by
  set A := ⨆ (n : ℤ) (_ : f n = i), U n
  set B := ⨆ (n : ℤ) (_ : f n ≠ i), U n
  have hA : A ≤ G i := iSup₂_le fun n h => h ▸ hU n
  have hB : B ≤ ⨆ (j : ι) (_ : j ≠ i), G j :=
    iSup₂_le fun n h => (hU n).trans (le_iSup₂_of_le (f n) h le_rfl)
  have hS : A ⊔ B = ⊤ := by
    rw [← hT]
    refine le_antisymm (sup_le (iSup₂_le fun n _ => le_iSup U n) (iSup₂_le fun n _ => le_iSup U n))
      (iSup_le fun n => ?_)
    by_cases h : f n = i
    · exact le_sup_of_le_left (le_iSup₂_of_le n h le_rfl)
    · exact le_sup_of_le_right (le_iSup₂_of_le n h le_rfl)
  have hD : B ⊓ G i = ⊥ := disjoint_iff.mp (((hG i).mono_right hB).symm)
  calc G i = (A ⊔ B) ⊓ G i := by rw [hS, top_inf_eq]
    _ = A ⊔ B ⊓ G i := sup_inf_assoc_of_le B hA
    _ = A := by rw [hD, sup_bot_eq]

theorem fill_at (G : ι → Submodule K V) (hG : iSupIndep G) (U : ℤ → Submodule K V) (f : ℤ → ι)
    (hf : Function.Injective f) (hU : ∀ n, U n ≤ G (f n)) (hT : ⨆ n, U n = ⊤) (n : ℤ) :
    G (f n) = U n := by
  rw [fill_eq G hG U f hU hT]
  exact le_antisymm (iSup₂_le fun m h => (hf h) ▸ le_rfl) (le_iSup₂_of_le n rfl le_rfl)

theorem fill_off (G : ι → Submodule K V) (hG : iSupIndep G) (U : ℤ → Submodule K V) (f : ℤ → ι)
    (hU : ∀ n, U n ≤ G (f n)) (hT : ⨆ n, U n = ⊤) (i : ι) (hi : G i ≠ ⊥) : ∃ n, f n = i := by
  by_contra h
  simp only [not_exists] at h
  apply hi
  rw [fill_eq G hG U f hU hT]
  exact le_bot_iff.mp (iSup₂_le fun n hn => absurd hn (h n))

theorem two_fill {κ : Type*} (G : ℝ → Submodule K V) (hG : iSupIndep G) (E : ℤ → Submodule K V)
    (hE : iSupIndep E) (r0 : ℝ) (w : κ → V) (g : κ → ℤ) (hwG : ∀ k, w k ∈ G (r0 + g k))
    (hwE : ∀ k, w k ∈ E (g k)) (hw : Submodule.span K (Set.range w) = ⊤) :
    (∀ n : ℤ, G (r0 + n) = E n) ∧ ∀ r, G r ≠ ⊥ → ∃ j : ℤ, r = r0 + j := by
  set U : ℤ → Submodule K V := fun n => Submodule.span K (w '' {k | g k = n})
  have hT : ⨆ n, U n = ⊤ := by
    refine eq_top_iff.mpr (hw ▸ Submodule.span_le.mpr ?_)
    rintro _ ⟨k, rfl⟩
    exact (le_iSup U (g k)) (Submodule.subset_span ⟨k, rfl, rfl⟩)
  have hUG : ∀ n, U n ≤ G (r0 + n) := fun n => Submodule.span_le.mpr (by
    rintro _ ⟨k, hk, rfl⟩; have := hwG k; rw [show g k = n from hk] at this; exact this)
  have hUE : ∀ n, U n ≤ E n := fun n => Submodule.span_le.mpr (by
    rintro _ ⟨k, hk, rfl⟩; have := hwE k; rw [show g k = n from hk] at this; exact this)
  have hinj : Function.Injective (fun n : ℤ => r0 + (n : ℝ)) := fun a b h => by
    simpa using h
  refine ⟨fun n => ?_, fun r hr => ?_⟩
  · rw [fill_at G hG U (fun n : ℤ => r0 + (n : ℝ)) hinj hUG hT n]
    exact (fill_at E hE U id Function.injective_id hUE hT n).symm
  · obtain ⟨n, hn⟩ := fill_off G hG U (fun n : ℤ => r0 + (n : ℝ)) hUG hT r hr
    exact ⟨n, hn.symm⟩

end Lat
end LatticeSplitting
end DeRhamReciprocity.N
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity.N
namespace EigenColumnsTensorVectors
open PureGradingSl2Type

variable {F : Type} [Field F] {m m' : ℕ}

def matrixColumn₂ (P : Matrix (Fin m) (Fin m) F) (j : Fin m) : Fin m → F := fun a => P a j

theorem mulVec_column_eq_smul_of_mul_eq_mul_diagonal (H P : Matrix (Fin m) (Fin m) F) (h : Fin m → ℤ)
    (hH : H * P = P * Matrix.diagonal (fun i => (h i : F))) (i : Fin m) :
    H *ᵥ matrixColumn₂ P i = (h i : F) • matrixColumn₂ P i := by
  funext a
  have e := congrFun (congrFun hH a) i
  rw [Matrix.mul_diagonal, Matrix.mul_apply] at e
  simp only [matrixColumn₂, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, e]
  ring

theorem span_columns_eq_top_of_isUnit (P : Matrix (Fin m) (Fin m) F) (hP : IsUnit P) :
    Submodule.span F (Set.range (matrixColumn₂ P)) = ⊤ := by
  refine eq_top_iff.mpr fun v _ => (Submodule.mem_span_range_iff_exists_fun F).mpr ⟨P⁻¹ *ᵥ v, ?_⟩
  have e : P *ᵥ (P⁻¹ *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det P).mp hP),
      Matrix.one_mulVec]
  conv_rhs => rw [← e]
  funext a
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, matrixColumn₂, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem isUnit_of_linearIndependent_columns (w : Fin m → Fin m → F) (hw : LinearIndependent F w) :
    IsUnit (Matrix.of fun a j => w j a) :=
  Matrix.linearIndependent_cols_iff_isUnit.mp hw

theorem eq_zero_of_span {κ : Type*} (M : Matrix (Fin m) (Fin m) F) (w : κ → Fin m → F)
    (hw : Submodule.span F (Set.range w) = ⊤) (h : ∀ k, M *ᵥ w k = 0) : M = 0 := by
  have e : Matrix.toLin' M = 0 := LinearMap.ext_on_range hw (fun k => by simpa using h k)
  exact Matrix.toLin'.injective (by rw [e, map_zero])

def tensorVector (u : Fin m → F) (u' : Fin m' → F) : Fin (m * m') → F :=
  fun i => u (finProdFinEquiv.symm i).1 * u' (finProdFinEquiv.symm i).2

theorem kronecker_mulVec_tensorVector (A : Matrix (Fin m) (Fin m) F) (B : Matrix (Fin m') (Fin m') F) (u : Fin m → F)
    (u' : Fin m' → F) : kr A B *ᵥ tensorVector u u' = tensorVector (A *ᵥ u) (B *ᵥ u') := by
  funext i
  simp only [kr, tensorVector, Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply]
  rw [Equiv.sum_comp finProdFinEquiv.symm (fun p => A (finProdFinEquiv.symm i).1 p.1 *
      B (finProdFinEquiv.symm i).2 p.2 * (u p.1 * u' p.2)), Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem vecTensor_smul_left₂ (c : F) (u : Fin m → F) (u' : Fin m' → F) : tensorVector (c • u) u' = c • tensorVector u u' := by
  funext i; simp only [tensorVector, Pi.smul_apply, smul_eq_mul]; ring
theorem vecTensor_smul_right₂ (c : F) (u : Fin m → F) (u' : Fin m' → F) : tensorVector u (c • u') = c • tensorVector u u' := by
  funext i; simp only [tensorVector, Pi.smul_apply, smul_eq_mul]; ring
theorem vecTensor_add_left₂ (u v : Fin m → F) (u' : Fin m' → F) : tensorVector (u + v) u' = tensorVector u u' + tensorVector v u' := by
  funext i; simp only [tensorVector, Pi.add_apply]; ring
theorem vecTensor_add_right₂ (u : Fin m → F) (u' v' : Fin m' → F) : tensorVector u (u' + v') = tensorVector u u' + tensorVector u v' := by
  funext i; simp only [tensorVector, Pi.add_apply]; ring
theorem vecTensor_zero_left₂ (u' : Fin m' → F) : tensorVector (0 : Fin m → F) u' = 0 := by
  funext i; simp [tensorVector]
theorem vecTensor_zero_right₂ (u : Fin m → F) : tensorVector u (0 : Fin m' → F) = 0 := by
  funext i; simp [tensorVector]

def tensorVectorBilinear : (Fin m → F) →ₗ[F] (Fin m' → F) →ₗ[F] (Fin (m * m') → F) :=
  LinearMap.mk₂ F tensorVector vecTensor_add_left₂ vecTensor_smul_left₂ vecTensor_add_right₂ vecTensor_smul_right₂

theorem tensorVectorBilinear_apply (u : Fin m → F) (u' : Fin m' → F) : tensorVectorBilinear u u' = tensorVector u u' := rfl

theorem finKronecker_mul_finKronecker (A C : Matrix (Fin m) (Fin m) F) (B D : Matrix (Fin m') (Fin m') F) :
    kr A B * kr C D = kr (A * C) (B * D) := by
  simp only [kr, Matrix.reindex_apply]
  rw [Matrix.submatrix_mul_equiv, Matrix.mul_kronecker_mul]

theorem one_finKronecker_one : kr (1 : Matrix (Fin m) (Fin m) F) (1 : Matrix (Fin m') (Fin m') F) = 1 := by
  simp only [kr, Matrix.reindex_apply]
  rw [Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

theorem finKronecker_pow (A : Matrix (Fin m) (Fin m) F) (B : Matrix (Fin m') (Fin m') F) (n : ℕ) :
    kr A B ^ n = kr (A ^ n) (B ^ n) := by
  induction n with
  | zero => simp only [pow_zero, one_finKronecker_one]
  | succ n ih => rw [pow_succ, ih, finKronecker_mul_finKronecker, ← pow_succ, ← pow_succ]

theorem isUnit_finKronecker (P : Matrix (Fin m) (Fin m) F) (P' : Matrix (Fin m') (Fin m') F) (hP : IsUnit P)
    (hP' : IsUnit P') : IsUnit (kr P P') := by
  have e : kr P P' * kr P⁻¹ P'⁻¹ = 1 := by
    rw [finKronecker_mul_finKronecker, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det P).mp hP),
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det P').mp hP'), one_finKronecker_one]
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse e)

theorem column_finKronecker_eq_vecTensor (P : Matrix (Fin m) (Fin m) F) (P' : Matrix (Fin m') (Fin m') F) (p : Fin m × Fin m') :
    matrixColumn₂ (kr P P') (finProdFinEquiv p) = tensorVector (matrixColumn₂ P p.1) (matrixColumn₂ P' p.2) := by
  funext a
  simp [matrixColumn₂, tensorVector, kr, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]

theorem span_vecTensor_columns_eq_top (P : Matrix (Fin m) (Fin m) F) (P' : Matrix (Fin m') (Fin m') F) (hP : IsUnit P)
    (hP' : IsUnit P') :
    Submodule.span F (Set.range (fun p : Fin m × Fin m' => tensorVector (matrixColumn₂ P p.1) (matrixColumn₂ P' p.2))) = ⊤ := by
  have e : (fun p : Fin m × Fin m' => tensorVector (matrixColumn₂ P p.1) (matrixColumn₂ P' p.2)) = matrixColumn₂ (kr P P') ∘ finProdFinEquiv := by
    funext p; exact (column_finKronecker_eq_vecTensor P P' p).symm
  rw [e, (EquivLike.surjective finProdFinEquiv).range_comp]
  exact span_columns_eq_top_of_isUnit _ (isUnit_finKronecker P P' hP hP')

theorem kroneckerSum_mulVec_vecTensor (H : Matrix (Fin m) (Fin m) F) (H' : Matrix (Fin m') (Fin m') F) (u : Fin m → F)
    (u' : Fin m' → F) (a b : F) (hu : H *ᵥ u = a • u) (hu' : H' *ᵥ u' = b • u') :
    ks H H' *ᵥ tensorVector u u' = (a + b) • tensorVector u u' := by
  rw [ks, Matrix.add_mulVec, kronecker_mulVec_tensorVector, kronecker_mulVec_tensorVector, Matrix.one_mulVec, Matrix.one_mulVec, hu, hu',
    vecTensor_smul_left₂, vecTensor_smul_right₂, add_smul]

end EigenColumnsTensorVectors
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
namespace GradedPiecesIndependent
open PureGradingSl2Type EigenColumnsTensorVectors PureMonodromyGeneric

section Kr
variable {F : Type} [Field F] {m m' : ℕ}
theorem sub_finKronecker (A C : Matrix (Fin m) (Fin m) F) (B : Matrix (Fin m') (Fin m') F) :
    kr (A - C) B = kr A B - kr C B := by
  ext i j; simp only [kr, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.sub_apply]; ring
theorem finKronecker_sub (A : Matrix (Fin m) (Fin m) F) (B D : Matrix (Fin m') (Fin m') F) :
    kr A (B - D) = kr A B - kr A D := by
  ext i j; simp only [kr, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.sub_apply]; ring
theorem smul_finKronecker (c : F) (A : Matrix (Fin m) (Fin m) F) (B : Matrix (Fin m') (Fin m') F) :
    kr (c • A) B = c • kr A B := by
  ext i j; simp only [kr, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.smul_apply, smul_eq_mul]; ring
theorem finKronecker_smul (c : F) (A : Matrix (Fin m) (Fin m) F) (B : Matrix (Fin m') (Fin m') F) :
    kr A (c • B) = c • kr A B := by
  ext i j; simp only [kr, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.smul_apply, smul_eq_mul]; ring
theorem sum_mulVec' {κ : Type*} (s : Finset κ) (M : κ → Matrix (Fin m) (Fin m) F) (v : Fin m → F) :
    (∑ k ∈ s, M k) *ᵥ v = ∑ k ∈ s, M k *ᵥ v := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, ih]
end Kr

variable {p : ℕ} [Fact p.Prime]

theorem mem_gen_iff {d : ℕ} (Φ : Matrix (Fin d) (Fin d) (Ql p)) (μ : Ql p) (v : Fin d → Ql p) :
    v ∈ Module.End.maxGenEigenspace (Matrix.toLin' Φ) μ ↔ ∃ k : ℕ, (Φ - μ • 1) ^ k *ᵥ v = 0 := by
  rw [Module.End.mem_maxGenEigenspace]
  have e : Matrix.toLin' Φ - μ • (1 : Module.End (Ql p) (Fin d → Ql p)) = Matrix.toLin' (Φ - μ • 1) := by
    rw [map_sub, map_smul, Matrix.toLin'_one]; rfl
  simp only [e, ← Matrix.toLin'_pow, Matrix.toLin'_apply]

theorem rpow_inj {q r s : ℝ} (hq : 1 < q) (h : q ^ s = q ^ r) : s = r :=
  le_antisymm ((Real.rpow_le_rpow_left_iff hq).mp h.le) ((Real.rpow_le_rpow_left_iff hq).mp h.ge)

theorem iSupIndep_weightSpace (ι : Ql p ≃+* ℂ) (q : ℝ) (hq : 1 < q) {d : ℕ} (Φ : Matrix (Fin d) (Fin d) (Ql p)) :
    iSupIndep (grS ι q Φ) := by
  intro r
  have h1 : grS ι q Φ r = ⨆ α ∈ {α : Ql p | ‖ι α‖ ^ 2 = q ^ r},
      Module.End.maxGenEigenspace (Matrix.toLin' Φ) α := rfl
  have h2 : (⨆ (s : ℝ) (_ : s ≠ r), grS ι q Φ s) ≤ ⨆ α ∈ {α : Ql p | ‖ι α‖ ^ 2 ≠ q ^ r},
      Module.End.maxGenEigenspace (Matrix.toLin' Φ) α := by
    refine iSup₂_le fun s hs => iSup₂_le fun α hα => le_iSup₂_of_le α ?_ le_rfl
    intro h; exact hs (rpow_inj hq (hα.symm.trans h))
  rw [h1]
  refine Disjoint.mono_right h2 ((Module.End.independent_maxGenEigenspace _).disjoint_biSup_biSup ?_)
  exact Set.disjoint_left.mpr fun α h h' => h' h

theorem iSup_weightSpace_eq_top₂ (ι : Ql p ≃+* ℂ) (q : ℝ) (hq : 1 < q) {d : ℕ} (Φ : Matrix (Fin d) (Fin d) (Ql p))
    (hΦ : IsUnit Φ) : ⨆ r, grS ι q Φ r = ⊤ := by
  refine eq_top_iff.mpr ((Module.End.iSup_maxGenEigenspace_eq_top (Matrix.toLin' Φ)).symm.le.trans
    (iSup_le fun α => ?_))
  by_cases h0 : α = 0
  · subst h0
    intro v hv
    obtain ⟨k, hk⟩ := (mem_gen_iff Φ 0 v).mp hv
    rw [zero_smul, sub_zero] at hk
    have : v = 0 := Matrix.mulVec_injective_iff_isUnit.mpr (hΦ.pow k) (hk.trans (Matrix.mulVec_zero _).symm)
    rw [this]; exact zero_mem _
  · have hne : ι α ≠ 0 := (map_ne_zero ι).mpr h0
    have hpos : 0 < ‖ι α‖ ^ 2 := pow_pos (norm_pos_iff.mpr hne) 2
    refine le_iSup_of_le (Real.logb q (‖ι α‖ ^ 2)) (le_iSup₂_of_le α ?_ le_rfl)
    exact (Real.rpow_logb (by linarith) (ne_of_gt hq) hpos).symm

end GradedPiecesIndependent
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
namespace GradedPiecesShiftTensor
open PureGradingSl2Type EigenColumnsTensorVectors GradedPiecesIndependent PureMonodromyGeneric

variable {p : ℕ} [Fact p.Prime]

theorem gen_shift {d : ℕ} (Φ Nm : Matrix (Fin d) (Fin d) (Ql p)) (q : ℕ)
    (hr : Φ * Nm = (q : Ql p) • (Nm * Φ)) (α : Ql p) (v : Fin d → Ql p)
    (hv : v ∈ Module.End.maxGenEigenspace (Matrix.toLin' Φ) α) :
    Nm *ᵥ v ∈ Module.End.maxGenEigenspace (Matrix.toLin' Φ) ((q : Ql p) * α) := by
  obtain ⟨k, hk⟩ := (mem_gen_iff Φ α v).mp hv
  refine (mem_gen_iff Φ _ _).mpr ⟨k, ?_⟩
  have e1 : (Φ - ((q : Ql p) * α) • 1) * Nm = (q : Ql p) • (Nm * (Φ - α • 1)) := by
    rw [Matrix.sub_mul, hr, Matrix.mul_sub, smul_sub, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_one, mul_smul]
  have e2 : ∀ n : ℕ, (Φ - ((q : Ql p) * α) • 1) ^ n * Nm = (q : Ql p) ^ n • (Nm * (Φ - α • 1) ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, ih, Matrix.mul_smul, ← mul_assoc, e1, Matrix.smul_mul, smul_smul,
        mul_assoc, ← pow_succ', ← pow_succ]
  rw [Matrix.mulVec_mulVec, e2, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hk, Matrix.mulVec_zero,
    smul_zero]

theorem mulVec_mem_weightSpace_add_two (ι : Ql p ≃+* ℂ) (q : ℕ) (hq : 1 < q) {d : ℕ} (Φ Nm : Matrix (Fin d) (Fin d) (Ql p))
    (hr : Φ * Nm = (q : Ql p) • (Nm * Φ)) (r : ℝ) (v : Fin d → Ql p) (hv : v ∈ grS ι q Φ r) :
    Nm *ᵥ v ∈ grS ι q Φ (r + 2) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have h : grS ι q Φ r ≤ (grS ι q Φ (r + 2)).comap (Matrix.toLin' Nm) := by
    refine iSup₂_le fun α hα w hw => ?_
    rw [Submodule.mem_comap, Matrix.toLin'_apply]
    refine (le_iSup₂_of_le ((q : Ql p) * α) ?_ le_rfl : _ ≤ grS ι q Φ (r + 2)) (gen_shift Φ Nm q hr α w hw)
    rw [map_mul, map_natCast, norm_mul, mul_pow, hα, Real.rpow_add hq0, Real.rpow_two]
    simp only [Complex.norm_natCast]
    ring
  simpa [Matrix.toLin'_apply] using h hv

theorem gen_tensor {d d' : ℕ} (Φ : Matrix (Fin d) (Fin d) (Ql p)) (Φ' : Matrix (Fin d') (Fin d') (Ql p))
    (α α' : Ql p) (u : Fin d → Ql p) (u' : Fin d' → Ql p)
    (hu : u ∈ Module.End.maxGenEigenspace (Matrix.toLin' Φ) α)
    (hu' : u' ∈ Module.End.maxGenEigenspace (Matrix.toLin' Φ') α') :
    tensorVector u u' ∈ Module.End.maxGenEigenspace (Matrix.toLin' (kr Φ Φ')) (α * α') := by
  obtain ⟨k, hk⟩ := (mem_gen_iff Φ α u).mp hu
  obtain ⟨k', hk'⟩ := (mem_gen_iff Φ' α' u').mp hu'
  refine (mem_gen_iff _ _ _).mpr ⟨k + k', ?_⟩
  set A := Φ - α • (1 : Matrix (Fin d) (Fin d) (Ql p)) with hA
  set B := Φ' - α' • (1 : Matrix (Fin d') (Fin d') (Ql p)) with hB
  have e : kr Φ Φ' - (α * α') • (1 : Matrix (Fin (d * d')) (Fin (d * d')) (Ql p)) =
      kr A Φ' + α • kr 1 B := by
    rw [hA, hB, sub_finKronecker, finKronecker_sub, smul_finKronecker, finKronecker_smul, one_finKronecker_one, smul_sub, smul_smul]
    abel
  have hc : Commute (kr A Φ') (α • kr 1 B) := by
    refine Commute.smul_right ?_ α
    show kr A Φ' * kr 1 B = kr 1 B * kr A Φ'
    rw [finKronecker_mul_finKronecker, finKronecker_mul_finKronecker, Matrix.mul_one, Matrix.one_mul,
      ((Commute.refl Φ').sub_right ((Commute.one_right Φ').smul_right α')).eq]
  have hterm : ∀ i j : ℕ, i + j = k + k' → (kr A Φ' ^ i * (α • kr 1 B) ^ j) *ᵥ tensorVector u u' = 0 := by
    intro i j hij
    rw [_root_.smul_pow, Matrix.mul_smul, finKronecker_pow, finKronecker_pow, one_pow, finKronecker_mul_finKronecker, Matrix.mul_one, Matrix.smul_mulVec,
      kronecker_mulVec_tensorVector]
    by_cases hi : k ≤ i
    · rw [show A ^ i = A ^ (i - k) * A ^ k by rw [← pow_add, Nat.sub_add_cancel hi],
        ← Matrix.mulVec_mulVec, hk, Matrix.mulVec_zero, vecTensor_zero_left₂,
        smul_zero]
    · have hj : k' ≤ j := by omega
      rw [show B ^ j = B ^ (j - k') * B ^ k' by rw [← pow_add, Nat.sub_add_cancel hj],
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hk',
        Matrix.mulVec_zero, Matrix.mulVec_zero, vecTensor_zero_right₂, smul_zero]
  rw [e, hc.add_pow, sum_mulVec']
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi' : i ≤ k + k' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [← Nat.cast_comm, ← Matrix.mulVec_mulVec, hterm i (k + k' - i) (by omega), Matrix.mulVec_zero]

theorem tensor_mem_weightSpace_kronecker (ι : Ql p ≃+* ℂ) (q : ℝ) (hq : 0 < q) {d d' : ℕ} (Φ : Matrix (Fin d) (Fin d) (Ql p))
    (Φ' : Matrix (Fin d') (Fin d') (Ql p)) (r r' : ℝ) (u : Fin d → Ql p) (hu : u ∈ grS ι q Φ r)
    (u' : Fin d' → Ql p) (hu' : u' ∈ grS ι q Φ' r') : tensorVector u u' ∈ grS ι q (kr Φ Φ') (r + r') := by
  have h1 : ∀ α' : Ql p, ‖ι α'‖ ^ 2 = q ^ r' → ∀ w ∈ Module.End.maxGenEigenspace (Matrix.toLin' Φ') α',
      ∀ v ∈ grS ι q Φ r, tensorVector v w ∈ grS ι q (kr Φ Φ') (r + r') := by
    intro α' hα' w hw
    have h : grS ι q Φ r ≤ (grS ι q (kr Φ Φ') (r + r')).comap (tensorVectorBilinear.flip w) := by
      refine iSup₂_le fun α hα v hv => ?_
      rw [Submodule.mem_comap, LinearMap.flip_apply, tensorVectorBilinear_apply]
      refine (le_iSup₂_of_le (α * α') ?_ le_rfl : _ ≤ grS ι q (kr Φ Φ') (r + r'))
        (gen_tensor Φ Φ' α α' v w hv hw)
      rw [map_mul, norm_mul, mul_pow, hα, hα', Real.rpow_add hq]
    exact fun v hv => h hv
  have h : grS ι q Φ' r' ≤ (grS ι q (kr Φ Φ') (r + r')).comap (tensorVectorBilinear u) :=
    iSup₂_le fun α' hα' w hw => h1 α' hα' w hw u hu
  exact h hu'

end GradedPiecesShiftTensor
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
namespace KroneckerGradesProof
open PureGradingSl2Type LatticeSplitting EigenColumnsTensorVectors GradedPiecesIndependent GradedPiecesShiftTensor PureMonodromyGeneric

theorem kroneckerProductGrades_proof : KroneckerProductGrades := by
  intro p _ ι q c c' d d' Φ H Φ' H' x x' hq hΦ hΦ' hD hD' hE hE'
  obtain ⟨P, h, hP, hHP, -⟩ := hD
  obtain ⟨P', h', hP', hHP', -⟩ := hD'
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hcol : ∀ i, matrixColumn₂ P i ∈ grS ι q Φ (c + h i) := by
    intro i
    have e : matrixColumn₂ P i ∈ ({v | H *ᵥ v = ((h i : ℤ) : Ql p) • v} : Set _) := mulVec_column_eq_smul_of_mul_eq_mul_diagonal H P h hHP i
    rw [← hE.2 (h i)] at e; exact e
  have hcol' : ∀ i, matrixColumn₂ P' i ∈ grS ι q Φ' (c' + h' i) := by
    intro i
    have e : matrixColumn₂ P' i ∈ ({v | H' *ᵥ v = ((h' i : ℤ) : Ql p) • v} : Set _) := mulVec_column_eq_smul_of_mul_eq_mul_diagonal H' P' h' hHP' i
    rw [← hE'.2 (h' i)] at e; exact e
  set w : Fin d × Fin d' → (Fin (d * d') → Ql p) := fun k => tensorVector (matrixColumn₂ P k.1) (matrixColumn₂ P' k.2) with hw
  set g : Fin d × Fin d' → ℤ := fun k => h k.1 + h' k.2 with hg
  have hwG : ∀ k, w k ∈ grS ι q (kr Φ Φ') ((c + c') + g k) := by
    intro k
    have e := tensor_mem_weightSpace_kronecker ι q hq0 Φ Φ' _ _ _ (hcol k.1) _ (hcol' k.2)
    have a : c + (h k.1 : ℝ) + (c' + (h' k.2 : ℝ)) = c + c' + ((g k : ℤ) : ℝ) := by
      simp only [hg]; push_cast; ring
    rw [a] at e; exact e
  have hwE : ∀ k, w k ∈ Module.End.eigenspace (Matrix.toLin' (ks H H')) ((g k : ℤ) : Ql p) := by
    intro k
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply,
      kroneckerSum_mulVec_vecTensor H H' _ _ _ _ (mulVec_column_eq_smul_of_mul_eq_mul_diagonal H P h hHP k.1) (mulVec_column_eq_smul_of_mul_eq_mul_diagonal H' P' h' hHP' k.2)]
    simp only [hg]; push_cast; rfl
  have hE2 : iSupIndep (fun n : ℤ => Module.End.eigenspace (Matrix.toLin' (ks H H')) (n : Ql p)) :=
    (Module.End.eigenspaces_iSupIndep _).comp Int.cast_injective
  obtain ⟨h1, h2⟩ := two_fill (grS ι q (kr Φ Φ')) (iSupIndep_weightSpace ι q hq1 _) _ hE2 (c + c') w g hwG hwE
    (span_vecTensor_columns_eq_top P P' hP hP')
  refine ⟨h2, fun k => ?_⟩
  rw [h1 k]
  ext v
  simp [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]

end KroneckerGradesProof
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
namespace PureGradingProof
open PureGradingSl2Type LatticeSplitting EigenColumnsTensorVectors GradedPiecesIndependent GradedPiecesShiftTensor PureMonodromyGeneric

theorem pureGr_proof : PureGr := by
  intro p _ ι q c d Φ Nm hq hΦ hr hP
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have htop : ⨆ k : ℤ, grS ι q Φ (c + k) = ⊤ := by
    refine eq_top_iff.mpr ((iSup_weightSpace_eq_top₂ ι q hq1 Φ hΦ).symm.le.trans (iSup_le fun r => ?_))
    by_cases h0 : grS ι q Φ r = ⊥
    · rw [h0]; exact bot_le
    · obtain ⟨j, rfl⟩ := hP.1 r h0
      exact le_iSup (fun k : ℤ => grS ι q Φ (c + k)) j
  set s : Set (Fin d → Ql p) := ⋃ k : ℤ, (grS ι q Φ (c + k) : Set _) with hs0
  have hs : Submodule.span (Ql p) s = ⊤ := by rw [hs0, ← Submodule.iSup_eq_span, htop]
  obtain ⟨t, hts, hspan, hli⟩ := exists_linearIndependent (Ql p) s
  let b := Module.Basis.mk hli (le_of_eq (by rw [Subtype.range_coe, hspan, hs]))
  let b' := b.reindex (b.indexEquiv (Pi.basisFun (Ql p) (Fin d)))
  have hmem : ∀ j, ∃ k : ℤ, b' j ∈ grS ι q Φ (c + k) := by
    intro j
    have e : b' j ∈ t := by
      simp only [b', b, Module.Basis.reindex_apply, Module.Basis.mk_apply]; exact Subtype.mem _
    exact Set.mem_iUnion.mp (hts e)
  choose g hg using hmem
  set P : Matrix (Fin d) (Fin d) (Ql p) := Matrix.of fun a j => b' j a with hPdef
  have hPu : IsUnit P := isUnit_of_linearIndependent_columns (fun j => b' j) b'.linearIndependent
  have hcolg : ∀ j, matrixColumn₂ P j ∈ grS ι q Φ (c + g j) := fun j => hg j
  set H := P * Matrix.diagonal (fun i => (g i : Ql p)) * P⁻¹ with hHdef
  have hHP : H * P = P * Matrix.diagonal (fun i => (g i : Ql p)) := by
    rw [hHdef, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det P).mp hPu),
      Matrix.mul_one]
  clear_value H
  have hE2 : iSupIndep (fun n : ℤ => Module.End.eigenspace (Matrix.toLin' H) (n : Ql p)) :=
    (Module.End.eigenspaces_iSupIndep _).comp Int.cast_injective
  have hwE : ∀ j, matrixColumn₂ P j ∈ Module.End.eigenspace (Matrix.toLin' H) ((g j : ℤ) : Ql p) := by
    intro j
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    exact mulVec_column_eq_smul_of_mul_eq_mul_diagonal H P g hHP j
  obtain ⟨h1, h2⟩ := two_fill (grS ι q Φ) (iSupIndep_weightSpace ι q hq1 Φ) _ hE2 c (matrixColumn₂ P) g hcolg hwE
    (span_columns_eq_top_of_isUnit P hPu)
  have hGr : GrEq ι q c Φ H := by
    refine ⟨h2, fun k => ?_⟩
    rw [h1 k]
    ext v
    simp [Matrix.toLin'_apply]
  refine ⟨H, Multiset.map g Finset.univ.val, ⟨⟨P, g, hPu, hHP, rfl⟩, ?_, fun j => ?_⟩, hGr⟩
  · have hz : H * Nm - Nm * H - (2 : Ql p) • Nm = 0 := by
      refine eq_zero_of_span _ (matrixColumn₂ P) (span_columns_eq_top_of_isUnit P hPu) fun j => ?_
      have hv := mulVec_column_eq_smul_of_mul_eq_mul_diagonal H P g hHP j
      have hN : Nm *ᵥ matrixColumn₂ P j ∈ (grS ι q Φ (c + ((g j + 2 : ℤ) : ℝ)) : Set (Fin d → Ql p)) := by
        have e := mulVec_mem_weightSpace_add_two ι q hq Φ Nm hr _ _ (hcolg j)
        have a : c + (g j : ℝ) + 2 = c + ((g j + 2 : ℤ) : ℝ) := by push_cast; ring
        rw [a] at e; exact e
      rw [hGr.2 (g j + 2)] at hN
      have hN' : H *ᵥ (Nm *ᵥ matrixColumn₂ P j) = ((g j + 2 : ℤ) : Ql p) • (Nm *ᵥ matrixColumn₂ P j) := hN
      rw [Matrix.sub_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec (M := H) (N := Nm), ← Matrix.mulVec_mulVec (M := Nm) (N := H), hN', hv,
        Matrix.mulVec_smul, Matrix.smul_mulVec]
      push_cast
      module
    exact sub_eq_zero.mp hz
  · have a1 : c - (j : ℝ) = c + (((-(j : ℤ)) : ℤ) : ℝ) := by push_cast; ring
    have a2 : c + (j : ℝ) = c + (((j : ℤ)) : ℝ) := by push_cast; ring
    have hb := hP.2 j
    rw [a1, a2, hGr.2, hGr.2] at hb
    convert hb using 2 <;> ext v <;> simp

end PureGradingProof
end DeRhamReciprocity.N
end
end
section

noncomputable section
namespace DeRhamReciprocity.N
namespace PureGradingSl2Type

theorem pureGr_holds : PureGr := PureGradingProof.pureGr_proof

theorem kroneckerProductGrades_holds : KroneckerProductGrades := KroneckerGradesProof.kroneckerProductGrades_proof

end PureGradingSl2Type
end DeRhamReciprocity.N

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
namespace GenericityFromMonodromy
variable {p : ℕ} [Fact p.Prime]

def NonpolarisedMatrixHypotheses {I : Type} {s m : ℕ} (ι : Ql p ≃+* ℂ) (q : ℕ) (w : Fin s → ℤ) (wθ : ℤ) (aA : ℝ)
    (aφ aτ : I → Ql p) (yφ yτ : I → Fin s → Matrix (Fin 2) (Fin 2) (Ql p))
    (Aφ Aτ : Matrix (Fin m) (Fin m) (Ql p)) : Prop :=
  (∀ i, ‖ι (aφ i)‖ ^ 2 = (q : ℝ) ^ (-(wθ : ℝ))) ∧ (∀ i, aτ i = 1) ∧ Aτ = 1 ∧
  (∀ α, Aφ.charpoly.IsRoot α → ‖ι α‖ ^ 2 = (q : ℝ) ^ aA) ∧
  (∀ i t, IsNilpotent (yτ i t - 1) ∧ yφ i t * yτ i t = yτ i t ^ q * yφ i t ∧
    ∀ α, (yφ i t).charpoly.IsRoot α → ∃ j : ℤ, |j| ≤ 1 ∧ ‖ι α‖ ^ 2 = (q : ℝ) ^ ((j - w t : ℤ) : ℝ) ∧
      (yτ i t = 1 → j = 0))

def LogMonodromyPure : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (I : Type) [Fintype I] (s D N m q : ℕ)
  (k : Fin s → ℕ) (eZ : Fin D ≃ ∀ t, Fin (k t + 1)) (eB : Fin N ≃ I × Fin D) (w : Fin s → ℤ) (wθ : ℤ) (aA : ℝ)
  (aφ aτ : I → Ql p) (yφ yτ : I → Fin s → Matrix (Fin 2) (Fin 2) (Ql p)) (Aφ Aτ : Matrix (Fin m) (Fin m) (Ql p)),
  1 < q → NonpolarisedMatrixHypotheses ι q w wθ aA aφ aτ yφ yτ Aφ Aτ →
  ∃ c : ℝ, IsNilpotent (GaloisPurity.symPowerSumTensorMatrix k eZ eB aτ yτ Aτ - 1) ∧
    GaloisPurity.symPowerSumTensorMatrix k eZ eB aφ yφ Aφ * GaloisPurity.symPowerSumTensorMatrix k eZ eB aτ yτ Aτ =
      GaloisPurity.symPowerSumTensorMatrix k eZ eB aτ yτ Aτ ^ q * GaloisPurity.symPowerSumTensorMatrix k eZ eB aφ yφ Aφ ∧
    PureMonodromyGeneric.IsMonodromyPure ι q c (GaloisPurity.symPowerSumTensorMatrix k eZ eB aφ yφ Aφ) (GaloisPurity.lg (GaloisPurity.symPowerSumTensorMatrix k eZ eB aτ yτ Aτ))

def GaloisWeightMonodromyBlocks : Prop := ∀ (p s D N : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M : Fld) (I : Type) [Fintype I] (σ : I → G)
  (Y : Fin s → Rep 2 (Ol p)) (w : Fin s → ℤ) (θ : G → (Ol p)ˣ) (wθ : ℤ) (k : Fin s → ℕ) (eZ : Fin D ≃ ∀ t, Fin (k t + 1))
  (eB : Fin N ≃ I × Fin D) (Z : Rep D (Ol p)) (B : Rep N (Ol p)) (P : Ideal Zb), Fd L → Fd M → GalOver L M → IsCosetRepresentativeSystem L M σ →
  P.IsMaximal → (p : Zb) ∉ P → IsPrd (Gal M) θ Y k eZ Z → IsInducedInBasis L M σ eB Z B → IsRep (Gal L) B → IsRep (Gal M) Z →
  (∀ t, IsRep (Gal M) (Y t)) → IsRep (Gal M) (c1 θ) →
  (∀ i, (∀ t, IsPureOfWeightAt ι M ((σ i)⁻¹ • P) (Y t) (w t)) ∧ ChW ι M ((σ i)⁻¹ • P) θ wθ) →
  ∀ (m : ℕ) (L' : Fld) (A : Rep m (Ol p)), L ≤ L' → FiniteDimensional ℚ L' → IsRep (Gal L') A → IsPotentiallyUnramifiedPure ι L' P A →
    ∀ N' : Fld, FiniteDimensional ℚ N' → ∃ φ ∈ loc L' P ⊓ Gal N', ∃ τ ∈ loc L' P ⊓ Gal N', eps p τ = 1 ∧
      ∃ q : ℕ, 1 < q ∧ eps p φ = (q : Ql p) ∧ ∃ aA : ℝ,
        (gen (tn B A) φ).val = GaloisPurity.symPowerSumTensorMatrix k eZ eB (GaloisPurity.cθ σ θ φ) (GaloisPurity.cY σ Y φ) (gen A φ).val ∧
        (gen (tn B A) τ).val = GaloisPurity.symPowerSumTensorMatrix k eZ eB (GaloisPurity.cθ σ θ τ) (GaloisPurity.cY σ Y τ) (gen A τ).val ∧
        NonpolarisedMatrixHypotheses ι q w wθ aA (GaloisPurity.cθ σ θ φ) (GaloisPurity.cθ σ θ τ) (GaloisPurity.cY σ Y φ) (GaloisPurity.cY σ Y τ)
          (gen A φ).val (gen A τ).val

def Tmb {s : ℕ} (k : Fin s → ℕ) (y : Fin s → Matrix (Fin 2) (Fin 2) (Ql p)) :
    Matrix (∀ t, Fin (k t + 1)) (∀ t, Fin (k t + 1)) (Ql p) :=
  fun u u' => ∏ t, symMat (k t) (y t) (u t) (u' t)

def zt (ι : Ql p ≃+* ℂ) (q : ℕ) (e : ℝ) : Ql p := ι.symm ((Real.sqrt ((q : ℝ) ^ e) : ℝ) : ℂ)

def LocalBlockHypotheses₂ (ι : Ql p ≃+* ℂ) (q : ℕ) {s : ℕ} (w : Fin s → ℤ) (yφ yτ : Fin s → Matrix (Fin 2) (Fin 2) (Ql p)) : Prop :=
  ∀ t, IsNilpotent (yτ t - 1) ∧ yφ t * yτ t = yτ t ^ q * yφ t ∧
    ∀ α, (yφ t).charpoly.IsRoot α → ∃ j : ℤ, |j| ≤ 1 ∧ ‖ι α‖ ^ 2 = (q : ℝ) ^ ((j - w t : ℤ) : ℝ) ∧
      (yτ t = 1 → j = 0)

def TmN : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (q s : ℕ) (k : Fin s → ℕ) (w : Fin s → ℤ)
  (yφ yτ : Fin s → Matrix (Fin 2) (Fin 2) (Ql p)), 1 < q → LocalBlockHypotheses₂ ι q w yφ yτ →
  IsNilpotent (Tmb k yτ - 1) ∧
    GaloisPurity.IsMonodromyPureFintype ι q 0 (Tmb k fun t => zt ι q (w t) • yφ t) (GaloisPurity.lgT (Tmb k yτ))

def AlgGl : Prop := TmN → LogMonodromyPure

theorem genericityFromPurityAnyMonodromy_of (hLA : PureMonodromyGeneric.PureLoweringOperatorVanishes) (hL : GaloisPurity.FrobeniusScalesUnipotentLog) (hW : GaloisWeightMonodromyBlocks) (hA : LogMonodromyPure) : GenericityFromPurityAnyMonodromy := by
  intro p s D N _ ι L M I _ σ Y w θ wθ k eZ eB Z B P h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  apply PureMonodromyGeneric.isGenericAfterTensoring_of hLA
  intro m L' A hKL hfd hA' hU N' hN'
  obtain ⟨φ, hφ, τ, hτ, hετ, q, hq, hεφ, aA, e1, e2, hM⟩ :=
    hW p s D N ι L M I σ Y w θ wθ k eZ eB Z B P h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
      m L' A hKL hfd hA' hU N' hN'
  obtain ⟨c, hn, hrel, hpure⟩ := hA p ι I s D N m q k eZ eB w wθ aA _ _ _ _ _ _ hq hM
  refine ⟨φ, hφ, τ, hτ, hετ, q, hq, hεφ, c, GaloisPurity.lg (gen (tn B A) τ).val,
    fun X hX => GaloisPurity.GaloisPurityAssembly.mul_lg_comm_of_comm hX, ?_, ?_⟩
  · rw [e1, e2]; exact hL p _ q _ _ hn hrel
  · rw [e1, e2]; exact hpure

theorem genericMonodromyAllBlocks_of_tmN_algGl (hLA : PureMonodromyGeneric.PureLoweringOperatorVanishes) (hL : GaloisPurity.FrobeniusScalesUnipotentLog) (hW : GaloisWeightMonodromyBlocks) (hT : TmN) (hG : AlgGl) : GenericityFromPurityAnyMonodromy :=
  genericityFromPurityAnyMonodromy_of hLA hL hW (hG hT)

end GenericityFromMonodromy
end DeRhamReciprocity.N
end
end
