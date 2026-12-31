import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GaloisDefinitions
import Gln.Reciprocity.RegularWeight.NumberFields.Places.QuadraticExtensions
section
open scoped Matrix
noncomputable section
namespace NonPolarizableAndCovers.SymmetricSquareMatrix
variable {K : Type*} [Field K]

def symM (A : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 3) (Fin 3) K :=
  !![A 0 0 ^ 2, 2 * A 0 0 * A 0 1, A 0 1 ^ 2;
     A 0 0 * A 1 0, A 0 0 * A 1 1 + A 0 1 * A 1 0, A 0 1 * A 1 1;
     A 1 0 ^ 2, 2 * A 1 0 * A 1 1, A 1 1 ^ 2]

theorem symSquareTwo_mul (A B : Matrix (Fin 2) (Fin 2) K) : symM (A * B) = symM A * symM B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symM, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring

theorem symSquareTwo_one : symM (1 : Matrix (Fin 2) (Fin 2) K) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symM]

def symHom : Matrix (Fin 2) (Fin 2) K →* Matrix (Fin 3) (Fin 3) K where
  toFun := symM
  map_one' := symSquareTwo_one
  map_mul' := symSquareTwo_mul

theorem continuous_symSquareTwo [TopologicalSpace K] [IsTopologicalRing K] :
    Continuous (symM : Matrix (Fin 2) (Fin 2) K → _) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [symM] <;> fun_prop


def symAdjugate (v : Fin 3 → K) : Matrix (Fin 2) (Fin 2) K := !![v 2, -v 1; -v 1, v 0]

theorem symAdjugate_symSquareTwo_mulVec (A : Matrix (Fin 2) (Fin 2) K) (v : Fin 3 → K) :
    Aᵀ * symAdjugate (symM A *ᵥ v) * A = A.det ^ 2 • symAdjugate v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symAdjugate, symM, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three,
      Matrix.det_fin_two] <;> ring

def dualSymMatrix (w : Fin 3 → K) : Matrix (Fin 2) (Fin 2) K := !![2 * w 0, w 1; w 1, 2 * w 2]

theorem dualSymMatrix_symSquareTwo_transpose (A : Matrix (Fin 2) (Fin 2) K) (w : Fin 3 → K) :
    Aᵀ * dualSymMatrix w * A = dualSymMatrix ((symM A)ᵀ *ᵥ w) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dualSymMatrix, symM, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring

def Mono (m : Matrix (Fin 2) (Fin 2) K) : Prop := (m 1 0 = 0 ∧ m 0 1 = 0) ∨ (m 0 0 = 0 ∧ m 1 1 = 0)

theorem exists_iso [CharZero K] [IsAlgClosed K] (Q : Matrix (Fin 2) (Fin 2) K) (hs : Q 1 0 = Q 0 1) (hd : Q.det ≠ 0) :
    ∃ P : Matrix (Fin 2) (Fin 2) K, P.det ≠ 0 ∧ (Pᵀ * Q * P) 0 0 = 0 ∧ (Pᵀ * Q * P) 1 1 = 0 := by
  rw [Matrix.det_fin_two, hs] at hd
  by_cases h0 : Q 0 0 = 0
  · have hq : Q 0 1 ≠ 0 := by intro h; apply hd; rw [h0, h]; ring
    refine ⟨!![1, Q 1 1; 0, -2 * Q 0 1], ?_, ?_, ?_⟩
    · rw [Matrix.det_fin_two_of]; simpa using hq
    · simp [Matrix.mul_apply, Fin.sum_univ_two, h0]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, h0, hs]; ring
  · obtain ⟨s, hss⟩ := IsAlgClosed.exists_eq_mul_self (Q 0 1 ^ 2 - Q 0 0 * Q 1 1)
    have hs0 : s ≠ 0 := by intro h; apply hd; rw [h] at hss; linear_combination -hss
    refine ⟨!![-Q 0 1 + s, -Q 0 1 - s; Q 0 0, Q 0 0], ?_, ?_, ?_⟩
    · rw [Matrix.det_fin_two_of]
      have : (-Q 0 1 + s) * Q 0 0 - (-Q 0 1 - s) * Q 0 0 = 2 * Q 0 0 * s := by ring
      rw [this]; exact mul_ne_zero (mul_ne_zero two_ne_zero h0) hs0
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hs]; linear_combination (-Q 0 0) * hss
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hs]; linear_combination (-Q 0 0) * hss


theorem mono_of_form [CharZero K] (Q P A : Matrix (Fin 2) (Fin 2) K) (hs : Q 1 0 = Q 0 1) (hd : Q.det ≠ 0)
    (hP : P.det ≠ 0) (h00 : (Pᵀ * Q * P) 0 0 = 0) (h11 : (Pᵀ * Q * P) 1 1 = 0) (hA : A.det ≠ 0) (μ : K)
    (hμ : Aᵀ * Q * A = μ • Q) : Mono (P⁻¹ * A * P) := by
  have hPu : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  have h1 : (P⁻¹)ᵀ * Pᵀ = 1 := by rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hPu, Matrix.transpose_one]
  have h2 : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv _ hPu
  have key : (P⁻¹ * A * P)ᵀ * (Pᵀ * Q * P) * (P⁻¹ * A * P) = μ • (Pᵀ * Q * P) := by
    calc (P⁻¹ * A * P)ᵀ * (Pᵀ * Q * P) * (P⁻¹ * A * P)
        = Pᵀ * Aᵀ * ((P⁻¹)ᵀ * Pᵀ) * Q * (P * P⁻¹) * A * P := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Pᵀ * (Aᵀ * Q * A) * P := by rw [h1, h2]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = μ • (Pᵀ * Q * P) := by rw [hμ]; simp
  set Q' := Pᵀ * Q * P with hQ'
  set m := P⁻¹ * A * P with hm
  have hs' : Q' 1 0 = Q' 0 1 := by
    simp [hQ', Matrix.mul_apply, Fin.sum_univ_two, hs]; ring
  have hdQ : Q'.det ≠ 0 := by
    rw [hQ', Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hP hd) hP
  have hβ : Q' 0 1 ≠ 0 := by
    intro h; apply hdQ; rw [Matrix.det_fin_two, h00, h11, h]; ring
  have hdm : m.det ≠ 0 := by rw [hm, Matrix.det_conj' ((Matrix.isUnit_iff_isUnit_det P).2 hPu)]; exact hA
  have e00 := congrFun (congrFun key 0) 0
  have e11 := congrFun (congrFun key 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, h00, h11, hs'] at e00 e11
  have a1 : Q' 0 1 * (m 0 0 * m 1 0) = 0 := by linear_combination e00 / 2
  have a2 : Q' 0 1 * (m 0 1 * m 1 1) = 0 := by linear_combination e11 / 2
  rw [mul_eq_zero, or_iff_right hβ] at a1 a2
  rw [Matrix.det_fin_two] at hdm
  unfold Mono
  rcases mul_eq_zero.1 a1 with h | h
  · right; refine ⟨h, ?_⟩
    rcases mul_eq_zero.1 a2 with h' | h'
    · exfalso; apply hdm; rw [h, h']; ring
    · exact h'
  · left; refine ⟨h, ?_⟩
    rcases mul_eq_zero.1 a2 with h' | h'
    · exact h'
    · exfalso; apply hdm; rw [h, h']; ring


def gram : Matrix (Fin 3) (Fin 3) K := !![1, 0, 0; 0, 2, 0; 0, 0, 1]

theorem symSquareTwo_transpose_mul_gram (A : Matrix (Fin 2) (Fin 2) K) : (symM A)ᵀ * gram = gram * symM Aᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symM, gram, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem symSquareTwo_smul (c : K) (A : Matrix (Fin 2) (Fin 2) K) : symM (c • A) = c ^ 2 • symM A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symM] <;> ring

theorem det_symSquareTwo (A : Matrix (Fin 2) (Fin 2) K) : (symM A).det = A.det ^ 3 := by
  simp [symM, Matrix.det_fin_three, Matrix.det_fin_two]; ring

theorem det_gram_mul_symSquareTwo_ne_zero [CharZero K] (A : Matrix (Fin 2) (Fin 2) K) (h : A.det ≠ 0) : (gram * symM A).det ≠ 0 := by
  rw [Matrix.det_mul, det_symSquareTwo]
  have : (gram : Matrix (Fin 3) (Fin 3) K).det = 2 := by simp [gram, Matrix.det_fin_three]
  rw [this]; exact mul_ne_zero two_ne_zero (pow_ne_zero _ h)

theorem pairing_symSquareTwo (A X B : Matrix (Fin 2) (Fin 2) K) (c : K) (h : Aᵀ * X * B = c • X) :
    (symM A)ᵀ * (gram * symM X) * symM B = c ^ 2 • (gram * symM X) := by
  rw [← Matrix.mul_assoc, symSquareTwo_transpose_mul_gram, Matrix.mul_assoc gram, ← symSquareTwo_mul, Matrix.mul_assoc, ← symSquareTwo_mul,
    h, symSquareTwo_smul, Matrix.mul_smul]

end NonPolarizableAndCovers.SymmetricSquareMatrix
end
end
section
open scoped Matrix Kronecker
open DworkFamily.St
noncomputable section
namespace NonPolarizableAndCovers.TensorSquareSplittingPairing
open NonPolarizableAndCovers.SymmetricSquareMatrix
variable {K : Type*} [Field K] [CharZero K]

def ix (i j : Fin 2) : Fin (2 * 2) := finProdFinEquiv (i, j)

def tMap (v : Fin (2 * 2) → K) : (b : Bool) → Fin (_root_.cond b 3 1) → K := fun b => match b with
  | true => ![v (_root_.NonPolarizableAndCovers.TensorSquareSplittingPairing.ix 0 0), (v (_root_.NonPolarizableAndCovers.TensorSquareSplittingPairing.ix 0 1) + v (_root_.NonPolarizableAndCovers.TensorSquareSplittingPairing.ix 1 0)) / 2, v (_root_.NonPolarizableAndCovers.TensorSquareSplittingPairing.ix 1 1)]
  | false => ![(v (_root_.NonPolarizableAndCovers.TensorSquareSplittingPairing.ix 0 1) - v (_root_.NonPolarizableAndCovers.TensorSquareSplittingPairing.ix 1 0)) / 2]

def tInv (x : (b : Bool) → Fin (_root_.cond b 3 1) → K) (k : Fin (2 * 2)) : K :=
  !![x true (0 : Fin 3), x true (1 : Fin 3) + x false (0 : Fin 1); x true (1 : Fin 3) - x false (0 : Fin 1),
    x true (2 : Fin 3)] (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

def tEquiv : (Fin (2 * 2) → K) ≃ₗ[K] ((b : Bool) → Fin (_root_.cond b 3 1) → K) where
  toFun := tMap
  invFun := tInv
  map_add' v w := by
    funext b; cases b <;> funext i <;> fin_cases i <;> simp [tMap] <;> ring
  map_smul' c v := by
    funext b; cases b <;> funext i <;> fin_cases i <;> simp [tMap] <;> ring
  left_inv v := by
    funext k
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
    simp only [tInv, Equiv.symm_apply_apply]
    fin_cases i <;> fin_cases j <;> simp [tMap, _root_.NonPolarizableAndCovers.TensorSquareSplittingPairing.ix] <;> ring
  right_inv x := by
    funext b; cases b <;> funext i <;> fin_cases i <;> simp [tMap, tInv, _root_.NonPolarizableAndCovers.TensorSquareSplittingPairing.ix] <;> rfl

omit [CharZero K] in
theorem kron_apply (A : Matrix (Fin 2) (Fin 2) K) (v : Fin (2 * 2) → K) (i j : Fin 2) :
    (Matrix.reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ A) *ᵥ v) (_root_.NonPolarizableAndCovers.TensorSquareSplittingPairing.ix i j) =
      ∑ k : Fin 2, ∑ l : Fin 2, A i k * A j l * v (_root_.NonPolarizableAndCovers.TensorSquareSplittingPairing.ix k l) := by
  simp only [_root_.Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply, _root_.NonPolarizableAndCovers.TensorSquareSplittingPairing.ix, Equiv.symm_apply_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp [Matrix.kroneckerMap_apply]

theorem tEquiv_true_apply (v : Fin (2 * 2) → K) :
    tEquiv v true = ![v (_root_.NonPolarizableAndCovers.TensorSquareSplittingPairing.ix 0 0), (v (_root_.NonPolarizableAndCovers.TensorSquareSplittingPairing.ix 0 1) + v (_root_.NonPolarizableAndCovers.TensorSquareSplittingPairing.ix 1 0)) / 2, v (_root_.NonPolarizableAndCovers.TensorSquareSplittingPairing.ix 1 1)] := _root_.rfl

theorem tEquiv_false_apply (v : Fin (2 * 2) → K) : tEquiv v false = ![(v (_root_.NonPolarizableAndCovers.TensorSquareSplittingPairing.ix 0 1) - v (_root_.NonPolarizableAndCovers.TensorSquareSplittingPairing.ix 1 0)) / 2] := _root_.rfl

theorem tEquiv_true (A : Matrix (Fin 2) (Fin 2) K) (v : Fin (2 * 2) → K) :
    tEquiv (Matrix.reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ A) *ᵥ v) true = _root_.NonPolarizableAndCovers.SymmetricSquareMatrix.symM A *ᵥ tEquiv v true := by
  rw [tEquiv_true_apply, tEquiv_true_apply]
  simp only [kron_apply]
  funext i
  fin_cases i <;> simp [_root_.NonPolarizableAndCovers.SymmetricSquareMatrix.symM, _root_.Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring

theorem tEquiv_false (A : Matrix (Fin 2) (Fin 2) K) (v : Fin (2 * 2) → K) :
    tEquiv (Matrix.reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ A) *ᵥ v) false = A.det • tEquiv v false := by
  rw [tEquiv_false_apply, tEquiv_false_apply]
  simp only [kron_apply]
  funext i
  fin_cases i
  simp [Fin.sum_univ_two, Matrix.det_fin_two]
  ring


section rep
variable {p : ℕ} [Fact p.Prime]
open RegularReciprocity

def symRep (ρ : _root_.DworkFamily.St.Rep p 2) : _root_.DworkFamily.St.Rep p 3 := fun g => _root_.Units.map symHom (ρ g)

theorem symRep_val (ρ : _root_.DworkFamily.St.Rep p 2) (g : _root_.DworkFamily.St.AbsGaloisRat) : (symRep ρ g).val = _root_.NonPolarizableAndCovers.SymmetricSquareMatrix.symM (ρ g).val := _root_.rfl

def detCh (ρ : _root_.DworkFamily.St.Rep p 2) (g : _root_.DworkFamily.St.AbsGaloisRat) : (_root_.DworkFamily.St.Ql p)ˣ := _root_.Matrix.GeneralLinearGroup.det (ρ g)

theorem detCh_val (ρ : _root_.DworkFamily.St.Rep p 2) (g : _root_.DworkFamily.St.AbsGaloisRat) : (detCh ρ g : _root_.DworkFamily.St.Ql p) = (ρ g).val.det := _root_.rfl

theorem isRep_sym {F : _root_.DworkFamily.St.Fld} {ρ : _root_.DworkFamily.St.Rep p 2} (h : _root_.DworkFamily.St.IsRep F ρ) : _root_.DworkFamily.St.IsRep F (symRep ρ) := by
  refine ⟨fun a ha b hb => ?_, continuous_symSquareTwo.comp_continuousOn h.2⟩
  simp only [symRep, h.1 a ha b hb, map_mul]

theorem tens_true {F : _root_.DworkFamily.St.Fld} {ρ : _root_.DworkFamily.St.Rep p 2} {τ : _root_.DworkFamily.St.Rep p (2 * 2)} (hτ : IsTens (_root_.DworkFamily.St.Gal F) ρ ρ τ) {g : _root_.DworkFamily.St.AbsGaloisRat} (hg : g ∈ _root_.DworkFamily.St.Gal F)
    (v : Fin (2 * 2) → _root_.DworkFamily.St.Ql p) : tEquiv ((τ g).val *ᵥ v) true = (symRep ρ g).val *ᵥ tEquiv v true := by
  rw [hτ g hg, tEquiv_true]; rfl

theorem tens_false {F : _root_.DworkFamily.St.Fld} {ρ : _root_.DworkFamily.St.Rep p 2} {τ : _root_.DworkFamily.St.Rep p (2 * 2)} (hτ : IsTens (_root_.DworkFamily.St.Gal F) ρ ρ τ) {g : _root_.DworkFamily.St.AbsGaloisRat} (hg : g ∈ _root_.DworkFamily.St.Gal F)
    (v : Fin (2 * 2) → _root_.DworkFamily.St.Ql p) : tEquiv ((τ g).val *ᵥ v) false = (chRep (detCh ρ) g).val *ᵥ tEquiv v false := by
  rw [hτ g hg, tEquiv_false]
  funext i
  fin_cases i
  simp [chRep, Matrix.GeneralLinearGroup.coe_scalar, detCh_val, _root_.Matrix.mulVec, dotProduct]

theorem pair_sym {F : _root_.DworkFamily.St.Fld} {ρ : _root_.DworkFamily.St.Rep p 2} (χ : _root_.DworkFamily.St.AbsGaloisRat → _root_.DworkFamily.St.Ql p) (c : _root_.DworkFamily.St.AbsGaloisRat) (X : GL (Fin 2) (_root_.DworkFamily.St.Ql p))
    (h : ∀ g ∈ _root_.DworkFamily.St.Gal F, (ρ g).valᵀ * X.val * (ρ (c * g * c)).val = χ g • X.val) :
    ∃ X' : GL (Fin 3) (_root_.DworkFamily.St.Ql p), ∀ g ∈ _root_.DworkFamily.St.Gal F,
      (symRep ρ g).valᵀ * X'.val * (symRep ρ (c * g * c)).val = χ g ^ 2 • X'.val := by
  have hX : X.val.det ≠ 0 := (_root_.Matrix.GeneralLinearGroup.det X).ne_zero
  have hu : IsUnit (_root_.NonPolarizableAndCovers.SymmetricSquareMatrix.gram * _root_.NonPolarizableAndCovers.SymmetricSquareMatrix.symM X.val) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (det_gram_mul_symSquareTwo_ne_zero _ hX))
  refine ⟨hu.unit, fun g hg => ?_⟩
  rw [IsUnit.unit_spec, symRep_val, symRep_val]
  exact pairing_symSquareTwo _ _ _ _ (h g hg)

end rep

end NonPolarizableAndCovers.TensorSquareSplittingPairing
end
end
section
open scoped Matrix
open Module
noncomputable section
namespace NonPolarizableAndCovers.StableQuadraticForm
open NonPolarizableAndCovers.SymmetricSquareMatrix
variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem symAdjugate_smul (c : K) (v : Fin 3 → K) : symAdjugate (c • v) = c • symAdjugate v := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [symAdjugate]

omit [CharZero K] in
theorem dualSymMatrix_smul (c : K) (v : Fin 3 → K) : dualSymMatrix (c • v) = c • dualSymMatrix v := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dualSymMatrix] <;> ring

omit [CharZero K] in
theorem symAdjugate_ne_zero (v : Fin 3 → K) (h : v ≠ 0) : symAdjugate v ≠ 0 := by
  intro e; apply h
  have e00 := congrFun (congrFun e 0) 0
  have e01 := congrFun (congrFun e 0) 1
  have e11 := congrFun (congrFun e 1) 1
  simp [symAdjugate] at e00 e01 e11
  funext i; fin_cases i <;> simp [e00, e01, e11]

theorem dualSymMatrix_ne_zero (v : Fin 3 → K) (h : v ≠ 0) : dualSymMatrix v ≠ 0 := by
  intro e; apply h
  have e00 := congrFun (congrFun e 0) 0
  have e01 := congrFun (congrFun e 0) 1
  have e11 := congrFun (congrFun e 1) 1
  simp [dualSymMatrix] at e00 e01 e11
  funext i; fin_cases i <;> simp [e00, e01, e11]

theorem form_one (T : Set (Matrix (Fin 2) (Fin 2) K)) (hT : ∀ A ∈ T, A.det ≠ 0) (V : Submodule K (Fin 3 → K))
    (hV : ∀ A ∈ T, ∀ v ∈ V, _root_.NonPolarizableAndCovers.SymmetricSquareMatrix.symM A *ᵥ v ∈ V) (h0 : V ≠ ⊥) (h : finrank K V = 1) :
    ∃ Q : Matrix (Fin 2) (Fin 2) K, Q ≠ 0 ∧ Q 1 0 = Q 0 1 ∧ ∀ A ∈ T, ∃ μ : K, Aᵀ * Q * A = μ • Q := by
  obtain ⟨v, hvV, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  refine ⟨symAdjugate v, symAdjugate_ne_zero v hv0, by simp [symAdjugate], fun A hA => ?_⟩
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨v, hvV⟩ : V) (by simpa using hv0)).1 h ⟨_, hV A hA v hvV⟩
  have hc' : c • v = _root_.NonPolarizableAndCovers.SymmetricSquareMatrix.symM A *ᵥ v := by simpa using congrArg _root_.Subtype.val hc
  have hcn : c ≠ 0 := by
    rintro rfl
    apply hv0
    refine Matrix.eq_zero_of_mulVec_eq_zero (M := _root_.NonPolarizableAndCovers.SymmetricSquareMatrix.symM A) ?_ (by rw [← hc', zero_smul])
    rw [det_symSquareTwo]; exact pow_ne_zero _ (hT A hA)
  have key := symAdjugate_symSquareTwo_mulVec A v
  rw [← hc', symAdjugate_smul, Matrix.mul_smul, Matrix.smul_mul] at key
  refine ⟨c⁻¹ * A.det ^ 2, ?_⟩
  rw [mul_smul, ← key, smul_smul, inv_mul_cancel₀ hcn, one_smul]


theorem form_two (T : Set (Matrix (Fin 2) (Fin 2) K)) (V : Submodule K (Fin 3 → K))
    (hV : ∀ A ∈ T, ∀ v ∈ V, _root_.NonPolarizableAndCovers.SymmetricSquareMatrix.symM A *ᵥ v ∈ V) (h : finrank K V = 2) :
    ∃ Q : Matrix (Fin 2) (Fin 2) K, Q ≠ 0 ∧ Q 1 0 = Q 0 1 ∧ ∀ A ∈ T, ∃ μ : K, Aᵀ * Q * A = μ • Q := by
  have hW : finrank K V.dualAnnihilator = 1 := by
    have := Subspace.finrank_add_finrank_dualAnnihilator_eq V
    simp only [finrank_fin_fun] at this; omega
  have hWb : V.dualAnnihilator ≠ ⊥ := by
    intro e; rw [e, finrank_bot] at hW; exact zero_ne_one hW
  obtain ⟨f, hfW, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWb
  set w : Fin 3 → K := fun i => f (fun j => if i = j then 1 else 0) with hw
  have hfw : ∀ x, f x = ∑ i, x i • w i := fun x => LinearMap.pi_apply_eq_sum_univ f x
  have hw0 : w ≠ 0 := by
    intro e; apply hf0; refine _root_.LinearMap.ext fun x => ?_; rw [hfw]; simp [e]
  refine ⟨dualSymMatrix w, dualSymMatrix_ne_zero w hw0, by simp [dualSymMatrix], fun A hA => ?_⟩
  have hmem : f ∘ₗ (_root_.NonPolarizableAndCovers.SymmetricSquareMatrix.symM A).mulVecLin ∈ V.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator] at hfW ⊢
    intro x hx; exact hfW _ (hV A hA x hx)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨f, hfW⟩ : V.dualAnnihilator) (by simpa using hf0)).1 hW ⟨_, hmem⟩
  have hc' : c • f = f ∘ₗ (_root_.NonPolarizableAndCovers.SymmetricSquareMatrix.symM A).mulVecLin := by simpa using congrArg _root_.Subtype.val hc
  have hvec : (_root_.NonPolarizableAndCovers.SymmetricSquareMatrix.symM A)ᵀ *ᵥ w = c • w := by
    funext j
    have e := LinearMap.congr_fun hc' (fun k => if j = k then 1 else 0)
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, Matrix.mulVecLin_apply] at e
    rw [hfw (_root_.NonPolarizableAndCovers.SymmetricSquareMatrix.symM A *ᵥ _)] at e
    simp [_root_.Matrix.mulVec, dotProduct, Matrix.transpose_apply] at e ⊢
    exact e.symm
  exact ⟨c, by rw [dualSymMatrix_symSquareTwo_transpose, hvec, dualSymMatrix_smul]⟩


theorem form_of_stable (T : Set (Matrix (Fin 2) (Fin 2) K)) (hT : ∀ A ∈ T, A.det ≠ 0) (V : Submodule K (Fin 3 → K))
    (hV : ∀ A ∈ T, ∀ v ∈ V, _root_.NonPolarizableAndCovers.SymmetricSquareMatrix.symM A *ᵥ v ∈ V) (h0 : V ≠ ⊥) (h1 : V ≠ ⊤) :
    ∃ Q : Matrix (Fin 2) (Fin 2) K, Q ≠ 0 ∧ Q 1 0 = Q 0 1 ∧ ∀ A ∈ T, ∃ μ : K, Aᵀ * Q * A = μ • Q := by
  have hpos : finrank K V ≠ 0 := fun e => h0 (Submodule.finrank_eq_zero.1 e)
  have hlt : finrank K V < 3 := by simpa using Submodule.finrank_lt h1
  obtain e | e : finrank K V = 1 ∨ finrank K V = 2 := by omega
  · exact form_one T hT V hV h0 e
  · exact form_two T V hV e

theorem mono_exists [IsAlgClosed K] (T : Set (Matrix (Fin 2) (Fin 2) K)) (hT : ∀ A ∈ T, A.det ≠ 0)
    (Q : Matrix (Fin 2) (Fin 2) K) (hQ0 : Q ≠ 0) (hs : Q 1 0 = Q 0 1) (hf : ∀ A ∈ T, ∃ μ : K, Aᵀ * Q * A = μ • Q)
    (hirr : ∀ V : Submodule K (Fin 2 → K), (∀ A ∈ T, ∀ v ∈ V, A *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤) :
    ∃ P : Matrix (Fin 2) (Fin 2) K, P.det ≠ 0 ∧ ∀ A ∈ T, _root_.NonPolarizableAndCovers.SymmetricSquareMatrix.Mono (P⁻¹ * A * P) := by
  by_cases hd : Q.det = 0
  · exfalso
    have hstab : ∀ A ∈ T, ∀ v ∈ _root_.LinearMap.ker Q.mulVecLin, A *ᵥ v ∈ _root_.LinearMap.ker Q.mulVecLin := by
      intro A hA v hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
      obtain ⟨μ, hμ⟩ := hf A hA
      refine Matrix.eq_zero_of_mulVec_eq_zero (M := Aᵀ) (by rw [Matrix.det_transpose]; exact hT A hA) ?_
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hμ, Matrix.smul_mulVec, hv, smul_zero]
    rcases hirr _ hstab with h | h
    · obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
      have : v ∈ _root_.LinearMap.ker Q.mulVecLin := by rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hv
      rw [h, Submodule.mem_bot] at this
      exact hv0 this
    · apply hQ0
      ext i j
      have : (_root_.Pi.single j 1 : Fin 2 → K) ∈ _root_.LinearMap.ker Q.mulVecLin := by rw [h]; trivial
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_single_one] at this
      simpa using congrFun this i
  · obtain ⟨P, hP, h00, h11⟩ := exists_iso Q hs hd
    refine ⟨P, hP, fun A hA => ?_⟩
    obtain ⟨μ, hμ⟩ := hf A hA
    exact mono_of_form Q P A hs hd hP h00 h11 (hT A hA) μ hμ

end NonPolarizableAndCovers.StableQuadraticForm
end
end
section
open scoped Matrix
open DworkFamily.St RegularReciprocity
noncomputable section
namespace NonPolarizableAndCovers.DihedralRankTwo
open NonPolarizableAndCovers.SymmetricSquareMatrix
variable {p : ℕ} [Fact p.Prime]

def mm (ρ : Rep p 2) (P : Matrix (Fin 2) (Fin 2) (Ql p)) (g : AbsGaloisRat) : Matrix (Fin 2) (Fin 2) (Ql p) := P⁻¹ * (ρ g).val * P

theorem rep_one {F : Fld} {ρ : Rep p 2} (hρ : IsRep F ρ) : ρ 1 = 1 := by
  have := hρ.1 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at this
  exact left_eq_mul.mp this |>.symm ▸ rfl


theorem mono_diag {K : Type*} [Field K] {M : Matrix (Fin 2) (Fin 2) K} (hM : Mono M) (hd : M.det ≠ 0) (h : M 0 0 ≠ 0) :
    M 1 0 = 0 ∧ M 0 1 = 0 ∧ M 1 1 ≠ 0 := by
  rw [Matrix.det_fin_two] at hd
  rcases hM with ⟨a, b⟩ | ⟨a, b⟩
  · refine ⟨a, b, fun e => hd ?_⟩; rw [a, b, e]; ring
  · exact absurd a h

theorem mono_anti {K : Type*} [Field K] {M : Matrix (Fin 2) (Fin 2) K} (hM : Mono M) (hd : M.det ≠ 0) (h : M 0 0 = 0) :
    M 1 1 = 0 ∧ M 0 1 ≠ 0 ∧ M 1 0 ≠ 0 := by
  rw [Matrix.det_fin_two] at hd
  rcases hM with ⟨a, b⟩ | ⟨a, b⟩
  · exfalso; apply hd; rw [a, b, h]; ring
  · refine ⟨b, fun e => hd ?_, fun e => hd ?_⟩ <;> rw [h, e] <;> ring

variable {F : Fld} {ρ : Rep p 2} {P : Matrix (Fin 2) (Fin 2) (Ql p)}

theorem conjugatedMatrix_mul₂ (hρ : IsRep F ρ) (hP : P.det ≠ 0) {a b : AbsGaloisRat} (ha : a ∈ Gal F) (hb : b ∈ Gal F) :
    mm ρ P (a * b) = mm ρ P a * mm ρ P b := by
  have h2 : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hP)
  simp only [mm, hρ.1 a ha b hb, Units.val_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc P P⁻¹, h2, Matrix.one_mul]

theorem conjugatedMatrix_one (hρ : IsRep F ρ) (hP : P.det ≠ 0) : mm ρ P 1 = 1 := by
  simp [mm, rep_one hρ, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hP)]

theorem det_conjugatedMatrix_ne_zero (hP : P.det ≠ 0) (g : AbsGaloisRat) : (mm ρ P g).det ≠ 0 := by
  rw [mm, Matrix.det_conj' ((Matrix.isUnit_iff_isUnit_det P).2 (isUnit_iff_ne_zero.2 hP))]
  exact (Matrix.GeneralLinearGroup.det (ρ g)).ne_zero

def diagSub (hρ : IsRep F ρ) (hP : P.det ≠ 0) (hm : ∀ g ∈ Gal F, Mono (mm ρ P g)) : Subgroup AbsGaloisRat where
  carrier := {g | g ∈ Gal F ∧ mm ρ P g 0 0 ≠ 0}
  one_mem' := ⟨one_mem _, by rw [conjugatedMatrix_one hρ hP]; simp⟩
  mul_mem' := by
    rintro a b ⟨ha, ha0⟩ ⟨hb, hb0⟩
    refine ⟨mul_mem ha hb, ?_⟩
    obtain ⟨-, a01, -⟩ := mono_diag (hm a ha) (det_conjugatedMatrix_ne_zero hP a) ha0
    rw [conjugatedMatrix_mul₂ hρ hP ha hb, Matrix.mul_apply, Fin.sum_univ_two, a01, zero_mul, add_zero]
    exact mul_ne_zero ha0 hb0
  inv_mem' := by
    rintro a ⟨ha, ha0⟩
    refine ⟨inv_mem ha, fun e => ?_⟩
    obtain ⟨-, a01, -⟩ := mono_diag (hm a ha) (det_conjugatedMatrix_ne_zero hP a) ha0
    have h1 := congrFun (congrFun (conjugatedMatrix_mul₂ hρ hP ha (inv_mem ha)) 0) 0
    rw [mul_inv_cancel, conjugatedMatrix_one hρ hP, Matrix.mul_apply, Fin.sum_univ_two, a01, e] at h1
    simp at h1


theorem diagSub_open (hρ : IsRep F ρ) (hP : P.det ≠ 0) (hm : ∀ g ∈ Gal F, Mono (mm ρ P g)) (hF : IsFiniteOverRat F) :
    IsOpen (diagSub hρ hP hm : Set AbsGaloisRat) := by
  have hG : IsOpen (Gal F : Set AbsGaloisRat) := (fGal.2.1 F hF).1
  have hc : ContinuousOn (fun g => mm ρ P g 0 0) (Gal F) := by
    have : Continuous fun M : Matrix (Fin 2) (Fin 2) (Ql p) => (P⁻¹ * M * P) 0 0 :=
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_elem 0 0
    exact this.comp_continuousOn hρ.2
  exact hc.isOpen_inter_preimage hG isOpen_compl_singleton

theorem rho_P (hP : P.det ≠ 0) (g : AbsGaloisRat) : (ρ g).val * P = P * mm ρ P g := by
  have h2 : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hP)
  rw [mm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.one_mul]

theorem exists_out (hP : P.det ≠ 0) (hm : ∀ g ∈ Gal F, Mono (mm ρ P g)) (hirr : St.Irr F ρ) :
    ∃ h ∈ Gal F, mm ρ P h 0 0 = 0 := by
  by_contra hno
  push Not at hno
  set x : Fin 2 → Ql p := P *ᵥ Pi.single 0 1 with hx
  have hx0 : x ≠ 0 := by
    intro e
    have := Matrix.eq_zero_of_mulVec_eq_zero hP e
    simpa using congrFun this 0
  have hstab : St.Stab F ρ (Submodule.span (Ql p) {x}) := by
    intro g hg v hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    obtain ⟨a10, -, -⟩ := mono_diag (hm g hg) (det_conjugatedMatrix_ne_zero hP g) (hno g hg)
    refine Submodule.mem_span_singleton.2 ⟨c * mm ρ P g 0 0, ?_⟩
    rw [Matrix.mulVec_smul, hx, Matrix.mulVec_mulVec, rho_P hP, ← Matrix.mulVec_mulVec, mul_smul]
    congr 1
    rw [← Matrix.mulVec_smul]
    congr 1
    funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, a10]
  rcases hirr _ hstab with h | h
  · have : x ∈ Submodule.span (Ql p) {x} := Submodule.mem_span_singleton_self x
    rw [h, Submodule.mem_bot] at this
    exact hx0 this
  · have h1 := finrank_span_singleton (K := Ql p) hx0
    rw [h, finrank_top, Module.finrank_fin_fun] at h1
    exact absurd h1 (by norm_num)


def thetaOf (ρ : Rep p 2) (P : Matrix (Fin 2) (Fin 2) (Ql p)) (g : AbsGaloisRat) : (Ql p)ˣ :=
  haveI := Classical.propDecidable (mm ρ P g 0 0 = 0)
  if h : mm ρ P g 0 0 = 0 then 1 else Units.mk0 _ h

theorem thetaOf_val {g : AbsGaloisRat} (h : mm ρ P g 0 0 ≠ 0) : (thetaOf ρ P g : Ql p) = mm ρ P g 0 0 := by
  rw [thetaOf, dif_neg h, Units.val_mk0]

def basisEquiv (P : Matrix (Fin 2) (Fin 2) (Ql p)) (hP : P.det ≠ 0) : (Fin 2 → Ql p) ≃ₗ[Ql p] (Bool → Fin 1 → Ql p) where
  toFun v := fun b _ => (P⁻¹ *ᵥ v) (cond b 0 1)
  invFun x := P *ᵥ ![x true 0, x false 0]
  map_add' v w := by funext b i; simp [Matrix.mulVec_add]
  map_smul' c v := by funext b i; simp [Matrix.mulVec_smul]
  left_inv v := by
    have e : ![(P⁻¹ *ᵥ v) 0, (P⁻¹ *ᵥ v) 1] = P⁻¹ *ᵥ v := by funext i; fin_cases i <;> rfl
    simp only [cond_true, cond_false]
    rw [e, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hP), Matrix.one_mulVec]
  right_inv x := by
    funext b i
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hP), Matrix.one_mulVec]
    fin_cases i; cases b <;> simp

theorem inv_P (hP : P.det ≠ 0) (g : AbsGaloisRat) (v : Fin 2 → Ql p) : P⁻¹ *ᵥ ((ρ g).val *ᵥ v) = mm ρ P g *ᵥ (P⁻¹ *ᵥ v) := by
  have h2 : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hP)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mm, Matrix.mul_assoc _ P, h2, Matrix.mul_one]


theorem dihedral (hF : IsFiniteOverRat F) (hρ : IsRep F ρ) (hirr : St.Irr F ρ) (hP : P.det ≠ 0)
    (hm : ∀ g ∈ Gal F, Mono (mm ρ P g)) :
    ∃ (K : Fld) (h : AbsGaloisRat) (θ : AbsGaloisRat → (Ql p)ˣ), IsFiniteOverRat K ∧ F ≤ K ∧ h ∈ Gal F ∧ h ∉ Gal K ∧
      (∀ g ∈ Gal F, g ∈ Gal K ∨ h⁻¹ * g ∈ Gal K) ∧
      IsSum (I := Bool) (d := fun _ => 1) (Gal K) ρ fun b => cond b (chRep θ) (conjugateRep h (chRep θ)) := by
  obtain ⟨h, hh, hh0⟩ := exists_out hP hm hirr
  obtain ⟨K, hK, hKH⟩ := fGal.2.2.1 _ (diagSub_open hρ hP hm hF)
  have hle : Gal K ≤ Gal F := by rw [hKH]; exact fun g hg => hg.1
  have hFK : F ≤ K := ((fGal.1 F K).1).1 hle
  have hi0 : mm ρ P h⁻¹ 0 0 = 0 := by
    by_contra e
    have : h⁻¹ ∈ diagSub hρ hP hm := ⟨inv_mem hh, e⟩
    have := (diagSub hρ hP hm).inv_mem this
    rw [inv_inv] at this
    exact this.2 hh0
  obtain ⟨x11, x01, x10⟩ := mono_anti (hm _ (inv_mem hh)) (det_conjugatedMatrix_ne_zero hP _) hi0
  obtain ⟨y11, y01, y10⟩ := mono_anti (hm _ hh) (det_conjugatedMatrix_ne_zero hP _) hh0
  have hxy := congrFun (congrFun (conjugatedMatrix_mul₂ hρ hP (inv_mem hh) hh) 0) 0
  rw [inv_mul_cancel, conjugatedMatrix_one hρ hP, Matrix.one_apply_eq, Matrix.mul_apply, Fin.sum_univ_two, hi0, zero_mul,
    zero_add] at hxy
  refine ⟨K, h, thetaOf ρ P, hK, hFK, hh, ?_, ?_, ?_⟩
  · rw [hKH]; exact fun e => e.2 hh0
  · intro g hg
    rw [hKH]
    by_cases hg0 : mm ρ P g 0 0 = 0
    · right
      refine ⟨mul_mem (inv_mem hh) hg, ?_⟩
      obtain ⟨-, -, g10⟩ := mono_anti (hm g hg) (det_conjugatedMatrix_ne_zero hP g) hg0
      rw [conjugatedMatrix_mul₂ hρ hP (inv_mem hh) hg, Matrix.mul_apply, Fin.sum_univ_two, hi0, zero_mul, zero_add]
      exact mul_ne_zero x01 g10
    · exact Or.inl ⟨hg, hg0⟩
  · refine ⟨basisEquiv P hP, fun g hg v b => ?_⟩
    rw [hKH] at hg
    obtain ⟨hgF, hg0⟩ := hg
    obtain ⟨g10, g01, g11⟩ := mono_diag (hm g hgF) (det_conjugatedMatrix_ne_zero hP g) hg0
    have hv := inv_P (ρ := ρ) hP g v
    cases b
    ·
      have hconj : mm ρ P (h⁻¹ * g * h) 0 0 = mm ρ P g 1 1 := by
        rw [conjugatedMatrix_mul₂ hρ hP (mul_mem (inv_mem hh) hgF) hh, conjugatedMatrix_mul₂ hρ hP (inv_mem hh) hgF]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, hi0, g10, g01, hh0]
        linear_combination (-mm ρ P g 1 1) * hxy
      have hne : mm ρ P (h⁻¹ * g * h) 0 0 ≠ 0 := by rw [hconj]; exact g11
      funext i
      simp only [basisEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, cond_false, hv, conjugateRep, chRep,
        Matrix.GeneralLinearGroup.coe_scalar]
      fin_cases i
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, g10, thetaOf_val hne, hconj]
    · funext i
      simp only [basisEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, cond_true, hv, chRep,
        Matrix.GeneralLinearGroup.coe_scalar]
      fin_cases i
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, g01, thetaOf_val hg0]

end NonPolarizableAndCovers.DihedralRankTwo
end
end
