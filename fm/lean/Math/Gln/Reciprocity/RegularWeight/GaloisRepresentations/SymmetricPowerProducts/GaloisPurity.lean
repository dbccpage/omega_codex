import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SymmetricPowerProducts.InertialBlockPurity
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.FrobeniusInertiaField
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SymmetricPowerProducts.FreePermutationCycles
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SymmetricPowerProducts.AdjointCubicRelation
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.SymmetricPowerMatrix
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.TameKummerCharacter
section

noncomputable section
namespace DeRhamReciprocity.F
namespace GaloisWeightTheorem

theorem galoisLocalMatrixData_of_upY (hY : LocalFrobeniusWeights.UpY) : GaloisPurity.GaloisLocalMatrixData :=
  GaloisWeightAssembly.galoisLocalMatrixData_of_frobenius LocalFrobeniusWeights.exists_frobenius_inertia_field LocalFrobeniusWeights.characterUnramifiedPure_holds LocalFrobeniusWeights.upA_holds hY

end GaloisWeightTheorem
end DeRhamReciprocity.F

end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity.F
namespace GaloisPurity
namespace CommutingPureProduct

theorem eig_root {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n]
    (S : Matrix n n (AutomorphyLiftingStatement.Ql p)) (β : AutomorphyLiftingStatement.Ql p) (h : Module.End.HasEigenvalue (Matrix.toLin' S : Module.End (AutomorphyLiftingStatement.Ql p) (n → AutomorphyLiftingStatement.Ql p)) β) :
    S.charpoly.IsRoot β := by
  rw [← Matrix.charpoly_toLin']
  exact (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp h

theorem toLin_mul {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n]
    (S T : Matrix n n (AutomorphyLiftingStatement.Ql p)) :
    Matrix.toLin' (S * T) = (Matrix.toLin' S : Module.End (AutomorphyLiftingStatement.Ql p) (n → AutomorphyLiftingStatement.Ql p)) * Matrix.toLin' T :=
  Matrix.toLin'_mul S T

theorem comm_lin {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n]
    (S T : Matrix n n (AutomorphyLiftingStatement.Ql p)) (hc : S * T = T * S) :
    Commute (Matrix.toLin' S : Module.End (AutomorphyLiftingStatement.Ql p) (n → AutomorphyLiftingStatement.Ql p)) (Matrix.toLin' T) := by
  show _ * _ = _ * _
  rw [← toLin_mul, ← toLin_mul, hc]

theorem norm_mul_sq {p : ℕ} [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (x y : AutomorphyLiftingStatement.Ql p) :
    ‖ι (x * y)‖ ^ 2 = ‖ι x‖ ^ 2 * ‖ι y‖ ^ 2 := by
  rw [map_mul, norm_mul, mul_pow]

end CommutingPureProduct

theorem commutingGradingShift_holds : CommutingGradingShift := by
  intro p _ ι n _ _ q a S₁ S₂ hq hc hU r
  have hcomm := CommutingPureProduct.comm_lin S₁ S₂ hc
  unfold grT
  rw [CommutingPureProduct.toLin_mul]
  exact PureGradingMul.grade_mul hcomm (fun x => ‖ι x‖ ^ 2) (CommutingPureProduct.norm_mul_sq ι) (by linarith)
    (fun β h => hU β (CommutingPureProduct.eig_root S₂ β h)) r

theorem pureWeightMul_holds : PureWeightMul := by
  intro p _ ι n _ _ q a b S₁ S₂ hq hc hU₁ hU₂ γ hγ
  have hcomm := CommutingPureProduct.comm_lin S₁ S₂ hc
  have h : Module.End.HasEigenvalue (Matrix.toLin' S₁ * Matrix.toLin' S₂ : Module.End (AutomorphyLiftingStatement.Ql p) (n → AutomorphyLiftingStatement.Ql p)) γ := by
    rw [← CommutingPureProduct.toLin_mul, Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    exact hγ
  exact PureGradingMul.pure_mul hcomm (fun x => ‖ι x‖ ^ 2) (CommutingPureProduct.norm_mul_sq ι) (by linarith)
    (fun α h => hU₁ α (CommutingPureProduct.eig_root S₁ α h)) (fun β h => hU₂ β (CommutingPureProduct.eig_root S₂ β h)) γ h

end GaloisPurity
end DeRhamReciprocity.F
end
end
section

open scoped Matrix
open Polynomial AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F
namespace GaloisPurity
namespace SymPowerPureWeight

theorem charpoly_eq_of_mul_eq_mul {n : Type} [Fintype n] [DecidableEq n] {R : Type} [CommRing R] {Φ T : Matrix n n R}
    (P : GL n R) (h : Φ * P.val = P.val * T) : Φ.charpoly = T.charpoly := by
  have e : Φ = P.val * T * (P⁻¹).val := by rw [← h, mul_assoc, Units.mul_inv, mul_one]
  rw [e, Matrix.charpoly_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]

variable {K : Type} [Field K]

theorem exists_charpoly_root_fin_two [IsAlgClosed K] (Φ : Matrix (Fin 2) (Fin 2) K) :
    ∃ l : K, (l - Φ 0 0) * (l - Φ 1 1) - Φ 0 1 * Φ 1 0 = 0 := by
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_root Φ.charpoly (by rw [Matrix.charpoly_degree_eq_dim]; simp)
  refine ⟨l, ?_⟩
  rw [IsRoot, Matrix.charpoly, ← coe_evalRingHom, RingHom.map_det, Matrix.det_fin_two] at hl
  simp at hl
  linear_combination hl

theorem exists_conj_upperTriangular_fin_two [IsAlgClosed K] (Φ : Matrix (Fin 2) (Fin 2) K) :
    ∃ (P : GL (Fin 2) K) (T : Matrix (Fin 2) (Fin 2) K), T 1 0 = 0 ∧ Φ * P.val = P.val * T := by
  by_cases hc : Φ 1 0 = 0
  · exact ⟨1, Φ, hc, by simp⟩
  obtain ⟨l, hl⟩ := exists_charpoly_root_fin_two Φ
  have hdet : IsUnit (!![l - Φ 1 1, 1; Φ 1 0, 0] : Matrix (Fin 2) (Fin 2) K) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of, isUnit_iff_ne_zero]; simpa using hc
  refine ⟨hdet.unit, !![l, 1; 0, Φ 0 0 + Φ 1 1 - l], rfl, ?_⟩
  rw [IsUnit.unit_spec]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> first | linear_combination -hl | linear_combination hl | linear_combination (0 : K) * hl

theorem charpoly_upperTriangular_fin_two (T : Matrix (Fin 2) (Fin 2) K) (h : T 1 0 = 0) :
    T.charpoly = (X - C (T 0 0)) * (X - C (T 1 1)) := by
  rw [Matrix.charpoly_of_isUpperTriangular T (fun i j hij => by
    fin_cases i <;> fin_cases j <;> first | exact h | exact absurd hij (by decide)), Fin.prod_univ_two]

theorem symPowerPureWeight₂ : SymPowerPureWeight₃ := by
  intro p _ ι q k a Φ hq hΦ α hα
  obtain ⟨P, T, hT, hPT⟩ := SymPowerPureWeight.exists_conj_upperTriangular_fin_two Φ
  have h2 := SymPowerPureWeight.charpoly_upperTriangular_fin_two T hT
  have hc := SymPowerPureWeight.charpoly_eq_of_mul_eq_mul P hPT
  have r0 : ‖ι (T 0 0)‖ ^ 2 = (q : ℝ) ^ a := hΦ _ (by rw [IsRoot, hc, h2]; simp)
  have r1 : ‖ι (T 1 1)‖ ^ 2 = (q : ℝ) ^ a := hΦ _ (by rw [IsRoot, hc, h2]; simp)
  have hS : symMat k Φ * (PhiModuleTheory.G.SymmetricPowerMatrixProperties.symPowerGL k P).val = (PhiModuleTheory.G.SymmetricPowerMatrixProperties.symPowerGL k P).val * symMat k T := by
    rw [PhiModuleTheory.G.SymmetricPowerMatrixProperties.symPowerGL_val, ← PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_mul, ← PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_mul, hPT]
  rw [SymPowerPureWeight.charpoly_eq_of_mul_eq_mul _ hS] at hα
  obtain ⟨htri, hdiag⟩ := PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_tri k T hT
  rw [Matrix.charpoly_of_isUpperTriangular _ htri, IsRoot, eval_prod, Finset.prod_eq_zero_iff] at hα
  obtain ⟨i, -, hi⟩ := hα
  rw [eval_sub, eval_X, eval_C, sub_eq_zero, hdiag] at hi
  have q0 : (0 : ℝ) ≤ q := by positivity
  have key : ∀ x : Ql p, ‖ι x‖ ^ 2 = (q : ℝ) ^ a → ∀ m : ℕ, ‖ι (x ^ m)‖ ^ 2 = (q : ℝ) ^ ((m : ℝ) * a) := by
    intro x hx m
    rw [map_pow, norm_pow, ← pow_mul, mul_comm, pow_mul, hx, ← Real.rpow_natCast, ← Real.rpow_mul q0, mul_comm]
  have hik : i.val ≤ k := Nat.lt_succ_iff.1 i.2
  rw [hi, map_mul, norm_mul, mul_pow, key _ r0, key _ r1, ← Real.rpow_add (by exact_mod_cast (by omega : 0 < q)), Nat.cast_sub hik]
  ring_nf

end SymPowerPureWeight
end GaloisPurity
end DeRhamReciprocity.F

end
end
section

open scoped Matrix
open AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F
namespace GaloisPurity
namespace SymPowerMonodromyPurity

def lgM (p : ℕ) [Fact p.Prime] (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) (Ql p) :=
  Matrix.of fun i j => if i.val + 1 = j.val then (j.val : Ql p) else 0

def FrobeniusUnipotentNormalForm : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (q : ℕ) (e : ℝ) (Φ U : Matrix (Fin 2) (Fin 2) (Ql p)),
  1 < q → U ≠ 1 → IsNilpotent (U - 1) → Φ * U = U ^ q * Φ →
  (∀ α, Φ.charpoly.IsRoot α → ∃ j : ℤ, |j| ≤ 1 ∧ ‖ι α‖ ^ 2 = (q : ℝ) ^ ((j : ℝ) + e)) →
  ∃ (P : GL (Fin 2) (Ql p)) (d : Ql p), ‖ι d‖ ^ 2 = (q : ℝ) ^ (e - 1) ∧
    Φ * P.val = P.val * Matrix.diagonal ![(q : Ql p) * d, d] ∧ U * P.val = P.val * !![1, 1; 0, 1]

def MonodromyPurityConjInvariant : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (n : Type) [Fintype n] [DecidableEq n] (q c : ℝ)
  (S : GL n (Ql p)) (Φ D U V : Matrix n n (Ql p)), Φ * S.val = S.val * D → U * S.val = S.val * V →
  IsMonodromyPureFintype ι q c D (lgT V) → IsMonodromyPureFintype ι q c Φ (lgT U)

def LogSymPowerJordanBlock : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : ℕ),
  lgT (symMat k (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (Ql p))) = lgM p k

def DiagonalModelMonodromyPure : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (q k : ℕ) (e : ℝ) (d : Ql p),
  1 < q → ‖ι d‖ ^ 2 = (q : ℝ) ^ (e - 1) →
  IsMonodromyPureFintype ι q (k * e) (symMat k (Matrix.diagonal ![(q : Ql p) * d, d])) (lgM p k)

theorem symPowerMonodromyPure_of (hN : FrobeniusUnipotentNormalForm) (hC : MonodromyPurityConjInvariant) (hL : LogSymPowerJordanBlock) (hD : DiagonalModelMonodromyPure) : SymPowerMonodromyPure := by
  intro p _ ι q k e Φ U hq hU hn hr hw
  obtain ⟨P, d, hd, h1, h2⟩ := hN p ι q e Φ U hq hU hn hr hw
  refine hC p ι (Fin (k + 1)) q (k * e) (PhiModuleTheory.G.SymmetricPowerMatrixProperties.symPowerGL k P) _ (symMat k (Matrix.diagonal ![(q : Ql p) * d, d]))
    _ (symMat k !![1, 1; 0, 1]) ?_ ?_ ?_
  · rw [PhiModuleTheory.G.SymmetricPowerMatrixProperties.symPowerGL_val, ← PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_mul, ← PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_mul, h1]
  · rw [PhiModuleTheory.G.SymmetricPowerMatrixProperties.symPowerGL_val, ← PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_mul, ← PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_mul, h2]
  · rw [hL]; exact hD p ι q k e d hq hd

end SymPowerMonodromyPurity
end GaloisPurity
end DeRhamReciprocity.F
end
end
section

open scoped Matrix
open Polynomial AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F
namespace GaloisPurity
namespace SymPowerUnipotentLog

section shift
variable {R : Type} [CommRing R] {m : ℕ}

def ShiftZ (s : ℕ) (A : Matrix (Fin m) (Fin m) R) : Prop := ∀ i j : Fin m, j.val < i.val + s → A i j = 0

theorem shift_mul {s t : ℕ} {A B : Matrix (Fin m) (Fin m) R} (hA : ShiftZ s A) (hB : ShiftZ t B) :
    ShiftZ (s + t) (A * B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : l.val < i.val + s
  · rw [hA i l hl, zero_mul]
  · rw [hB l j (by omega), mul_zero]

theorem shift_pow {A : Matrix (Fin m) (Fin m) R} (hA : ShiftZ 1 A) (n : ℕ) : ShiftZ n (A ^ n) := by
  induction n with
  | zero =>
    intro i j h
    rw [pow_zero, Matrix.one_apply_ne]
    intro e; rw [e] at h; omega
  | succ n ih => rw [pow_succ]; exact shift_mul ih hA
end shift

variable {p : ℕ} [Fact p.Prime]

def unipotentJordanBlock (p : ℕ) [Fact p.Prime] : Matrix (Fin 2) (Fin 2) (Ql p) := !![1, 1; 0, 1]

theorem symMat_unipotent_sub_one_shift (k : ℕ) : ShiftZ 1 (symMat k (unipotentJordanBlock p) - 1) := by
  obtain ⟨htri, hd⟩ := PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_tri k (unipotentJordanBlock p) (by simp [unipotentJordanBlock])
  intro i j hij
  rw [Matrix.sub_apply]
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hij) with h | h
  · rw [htri (show j < i from h), Matrix.one_apply_ne (by intro e; rw [e] at h; exact lt_irrefl _ h), sub_zero]
  · have e : j = i := Fin.ext h
    subst e
    rw [hd, Matrix.one_apply_eq]; simp [unipotentJordanBlock]

theorem symMat_jordanBlock_sub_one_pow_eq_zero (k : ℕ) : (symMat k (unipotentJordanBlock p) - 1) ^ (k + 1) = 0 := by
  ext i j
  rw [shift_pow (symMat_unipotent_sub_one_shift k) (k + 1) i j (by have := j.2; omega)]; rfl

theorem symMat_diagonal_unipotent_relation (k : ℕ) : symMat k (Matrix.diagonal ![(2 : Ql p), 1]) * symMat k (unipotentJordanBlock p) =
    symMat k (unipotentJordanBlock p) ^ 2 * symMat k (Matrix.diagonal ![(2 : Ql p), 1]) := by
  have e : Matrix.diagonal ![(2 : Ql p), 1] * unipotentJordanBlock p = unipotentJordanBlock p ^ 2 * Matrix.diagonal ![(2 : Ql p), 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [unipotentJordanBlock, sq, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  rw [sq, ← PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_mul, ← PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_mul, ← PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_mul, ← sq, e]

theorem lgT_eq_lg {d : ℕ} (U : Matrix (Fin d) (Fin d) (Ql p)) : lgT U = lg U := by
  unfold lgT lg; rw [Fintype.card_fin]

theorem off_zero (k : ℕ) (i j : Fin (k + 1)) (hij : i.val + 1 ≠ j.val) : lg (symMat k (unipotentJordanBlock p)) i j = 0 := by
  have hW := frobeniusScalesUnipotentLog_holds p (k + 1) 2 _ _ ⟨k + 1, symMat_jordanBlock_sub_one_pow_eq_zero k⟩ (symMat_diagonal_unipotent_relation k)
  rw [PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_diag] at hW
  have key := congrFun (congrFun hW i) j
  rw [Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, smul_eq_mul] at key
  by_contra hne
  have h2 : (2 : Ql p) ^ (k - i.val) = 2 ^ (k - j.val + 1) := by
    apply mul_right_cancel₀ hne
    simp only [one_pow, mul_one, Nat.cast_ofNat] at key
    rw [pow_succ]; linear_combination key
  have h3 : 2 ^ (k - i.val) = 2 ^ (k - j.val + 1) := by exact_mod_cast h2
  have h4 := Nat.pow_right_injective (le_refl 2) h3
  have := i.2; have := j.2
  omega

theorem on_super (k : ℕ) (i j : Fin (k + 1)) (hij : i.val + 1 = j.val) :
    lg (symMat k (unipotentJordanBlock p)) i j = (j.val : Ql p) := by
  unfold lg
  rw [Matrix.sum_apply, Finset.sum_eq_single 0]
  · have hA : PhiModuleTheory.G.SymmetricPowerMatrixProperties.firstColumnLinearForm (unipotentJordanBlock p) = 1 := by simp [PhiModuleTheory.G.SymmetricPowerMatrixProperties.firstColumnLinearForm, unipotentJordanBlock]
    have hB : PhiModuleTheory.G.SymmetricPowerMatrixProperties.secondColumnLinearForm (unipotentJordanBlock p) = 1 + X := by simp [PhiModuleTheory.G.SymmetricPowerMatrixProperties.secondColumnLinearForm, unipotentJordanBlock]
    rw [Matrix.smul_apply, zero_add, pow_one, Matrix.sub_apply,
      Matrix.one_apply_ne (by intro e; rw [e] at hij; omega), sub_zero, PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_apply, hA, hB,
      one_pow, one_mul, coeff_one_add_X_pow, ← hij, Nat.choose_succ_self_right]
    simp
  · intro b _ hb
    rw [Matrix.smul_apply, shift_pow (symMat_unipotent_sub_one_shift k) (b + 1) i j (by omega), smul_zero]
  · intro h; simp at h

theorem logSymPowerJordanBlock_main : SymPowerMonodromyPurity.LogSymPowerJordanBlock := by
  intro p _ k
  change lgT (symMat k (unipotentJordanBlock p)) = _
  ext i j
  rw [lgT_eq_lg, SymPowerMonodromyPurity.lgM, Matrix.of_apply]
  split_ifs with h
  · exact on_super k i j h
  · exact off_zero k i j h

end SymPowerUnipotentLog
end GaloisPurity
end DeRhamReciprocity.F
end
end
section

open scoped Matrix
open Polynomial AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F
namespace GaloisPurity
namespace RankTwoNormalForm

section gen
variable {K : Type} [Field K]

def eMat : Matrix (Fin 2) (Fin 2) K := !![0, 1; 0, 0]

theorem sq_entries {N : Matrix (Fin 2) (Fin 2) K} (h : N * N = 0) :
    N 0 0 * N 0 0 + N 0 1 * N 1 0 = 0 ∧ N 0 0 * N 0 1 + N 0 1 * N 1 1 = 0 ∧
      N 1 0 * N 0 0 + N 1 1 * N 1 0 = 0 ∧ N 1 0 * N 0 1 + N 1 1 * N 1 1 = 0 := by
  have e := fun i j => congrFun (congrFun h i) j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply] at e
  exact ⟨e 0 0, e 0 1, e 1 0, e 1 1⟩

theorem nil_form {N : Matrix (Fin 2) (Fin 2) K} (h : N * N = 0) (h0 : N ≠ 0) :
    ∃ P : GL (Fin 2) K, N * P.val = P.val * eMat := by
  obtain ⟨e1, e2, e3, e4⟩ := sq_entries h
  by_cases hc : N 1 0 = 0
  · by_cases hb : N 0 1 = 0
    · exfalso; apply h0
      have ha : N 0 0 = 0 := by rw [hb, zero_mul, add_zero] at e1; exact mul_self_eq_zero.1 e1
      have hd : N 1 1 = 0 := by rw [hb, mul_zero, zero_add] at e4; exact mul_self_eq_zero.1 e4
      ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]
    · have hu : IsUnit (!![N 0 1, 0; N 1 1, 1] : Matrix (Fin 2) (Fin 2) K) := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of, isUnit_iff_ne_zero]; simpa using hb
      refine ⟨hu.unit, ?_⟩
      rw [IsUnit.unit_spec]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [eMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | linear_combination e2 | linear_combination e4
  · have hu : IsUnit (!![N 0 0, 1; N 1 0, 0] : Matrix (Fin 2) (Fin 2) K) := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of, isUnit_iff_ne_zero]; simpa using hc
    refine ⟨hu.unit, ?_⟩
    rw [IsUnit.unit_spec]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [eMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination e1 | linear_combination e3

theorem pow_nil {N : Matrix (Fin 2) (Fin 2) K} (h : N * N = 0) (q : ℕ) : (1 + N) ^ q = 1 + (q : K) • N := by
  induction q with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, h, smul_zero, add_zero]
    push_cast; rw [add_smul, one_smul]; abel

end gen

theorem frobeniusUnipotentNormalForm_holds : SymPowerMonodromyPurity.FrobeniusUnipotentNormalForm := by
  intro p _ ι q e Φ U hq hU hn hr hw
  set N := U - 1 with hN
  have hN2 : N * N = 0 := by
    have := TruncatedLogBlockDiagonal.nil_pow' hn; rwa [Fintype.card_fin, sq] at this
  have hN0 : N ≠ 0 := fun h => hU (sub_eq_zero.1 h)
  have hU1 : U = 1 + N := by rw [hN]; abel
  have hΦN : Φ * N = (q : Ql p) • (N * Φ) := by
    have h := hr
    rw [hU1, pow_nil hN2, mul_add, add_mul, mul_one, one_mul, smul_mul_assoc] at h
    exact add_left_cancel h
  obtain ⟨P1, h1⟩ := nil_form hN2 hN0
  set F := (P1⁻¹).val * Φ * P1.val with hF
  have hFP : Φ * P1.val = P1.val * F := by rw [hF, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
  have hFE : F * eMat = (q : Ql p) • (eMat * F) := by
    have h : P1.val * (F * eMat) = P1.val * ((q : Ql p) • (eMat * F)) := by
      rw [← mul_assoc, ← hFP, mul_assoc, ← h1, ← mul_assoc, hΦN, smul_mul_assoc, mul_assoc, hFP,
        ← mul_assoc, h1, mul_smul_comm, mul_assoc]
    exact (Units.mul_right_inj P1).1 h
  have hq0 : (q : Ql p) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have g00 := congrFun (congrFun hFE 0) 0
  have g01 := congrFun (congrFun hFE 0) 1
  rw [Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, smul_eq_mul] at g00 g01
  simp [eMat] at g00 g01
  have hF10 : F 1 0 = 0 := g00.resolve_left (by omega)
  have hF00 : F 0 0 = (q : Ql p) * F 1 1 := g01
  have hcp : Φ.charpoly = (X - C (F 0 0)) * (X - C (F 1 1)) := by
    rw [SymPowerPureWeight.charpoly_eq_of_mul_eq_mul P1 hFP, SymPowerPureWeight.charpoly_upperTriangular_fin_two F hF10]
  obtain ⟨j1, hj1, w1⟩ := hw (F 1 1) (by rw [IsRoot, hcp]; simp)
  obtain ⟨j2, hj2, w2⟩ := hw ((q : Ql p) * F 1 1) (by rw [IsRoot, hcp, hF00]; simp)
  have qpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have e3 : (q : ℝ) ^ ((j2 : ℝ) + e) = (q : ℝ) ^ ((j1 : ℝ) + e + 2) := by
    rw [← w2, map_mul, map_natCast, norm_mul, Complex.norm_natCast, mul_pow, w1, ← Real.rpow_natCast,
      ← Real.rpow_add qpos]
    congr 1; push_cast; ring
  have e4 : (j2 : ℝ) + e = j1 + e + 2 :=
    le_antisymm ((Real.rpow_le_rpow_left_iff hq1).1 e3.le) ((Real.rpow_le_rpow_left_iff hq1).1 e3.ge)
  have e5 : j2 = j1 + 2 := by
    have : (j2 : ℝ) = j1 + 2 := by linarith
    exact_mod_cast this
  have e6 : j1 = -1 := by rw [abs_le] at hj1 hj2; omega
  have wd : ‖ι (F 1 1)‖ ^ 2 = (q : ℝ) ^ (e - 1) := by rw [w1, e6]; push_cast; ring_nf
  have d0 : F 1 1 ≠ 0 := by
    intro h
    rw [h, map_zero, norm_zero] at wd
    have := Real.rpow_pos_of_pos qpos (e - 1)
    rw [← wd] at this; norm_num at this
  have q1 : (q : Ql p) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (by omega : q ≠ 1))
  have hu : IsUnit (!![1, -F 0 1 / (F 1 1 * ((q : Ql p) - 1)); 0, 1] : Matrix (Fin 2) (Fin 2) (Ql p)) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]; simp
  have hF2 : F * !![1, -F 0 1 / (F 1 1 * ((q : Ql p) - 1)); 0, 1] =
      !![1, -F 0 1 / (F 1 1 * ((q : Ql p) - 1)); 0, 1] * Matrix.diagonal ![(q : Ql p) * F 1 1, F 1 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hF10, hF00]
    field_simp
    ring
  refine ⟨P1 * hu.unit, F 1 1, wd, ?_, ?_⟩
  · rw [Units.val_mul, IsUnit.unit_spec, ← mul_assoc, hFP, mul_assoc, hF2, ← mul_assoc]
  · have hc : (1 + N) * P1.val = P1.val * (1 + eMat) := by rw [add_mul, one_mul, h1, mul_add, mul_one]
    rw [Units.val_mul, IsUnit.unit_spec, hU1, ← mul_assoc, hc, mul_assoc, mul_assoc]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [eMat, Matrix.mul_apply, Fin.sum_univ_two]
    ring

end RankTwoNormalForm
end GaloisPurity
end DeRhamReciprocity.F
end
end
section

open scoped Matrix
open AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.GaloisPurity.SymPowerMonodromyPurity
namespace PurityConjugation
variable {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n]

theorem toLin_sub_smul_one_pow_apply (Φ : Matrix n n (Ql p)) (μ : Ql p) (k : ℕ) (v : n → Ql p) :
    ((Matrix.toLin' Φ - μ • (1 : Module.End (Ql p) (n → Ql p))) ^ k) v = ((Φ - μ • 1) ^ k) *ᵥ v := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, pow_succ', ← Matrix.mulVec_mulVec]
    simp only [LinearMap.sub_apply, Matrix.toLin'_apply, LinearMap.smul_apply, Module.End.one_apply]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem mem_maxGenEigenspace_iff_mulVec (Φ : Matrix n n (Ql p)) (μ : Ql p) (v : n → Ql p) :
    v ∈ Module.End.maxGenEigenspace (Matrix.toLin' Φ) μ ↔ ∃ k : ℕ, ((Φ - μ • 1) ^ k) *ᵥ v = 0 := by
  rw [Module.End.mem_maxGenEigenspace]
  simp only [toLin_sub_smul_one_pow_apply]

def cE (S : GL n (Ql p)) : (n → Ql p) ≃ₗ[Ql p] (n → Ql p) :=
  LinearEquiv.ofLinearMap (Matrix.toLin' S.val) (Matrix.toLin' (S⁻¹).val)
    (by rw [← Matrix.toLin'_mul, Units.mul_inv, Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, Units.inv_mul, Matrix.toLin'_one])

theorem generalLinearMap_apply (S : GL n (Ql p)) (v : n → Ql p) : cE S v = S.val *ᵥ v := rfl
theorem cE_symm_apply_eq_inv_mulVec (S : GL n (Ql p)) (v : n → Ql p) : (cE S).symm v = (S⁻¹).val *ᵥ v := rfl

theorem inv_mulVec_eq_zero (S : GL n (Ql p)) (v : n → Ql p) : (S⁻¹).val *ᵥ v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have := congrArg (fun w => S.val *ᵥ w) h
    simpa [Matrix.mulVec_mulVec] using this
  · intro h; rw [h, Matrix.mulVec_zero]

theorem ge_conj (S : GL n (Ql p)) (Φ D : Matrix n n (Ql p)) (h : Φ * S.val = S.val * D) (μ : Ql p) :
    Module.End.maxGenEigenspace (Matrix.toLin' Φ) μ =
      (Module.End.maxGenEigenspace (Matrix.toLin' D) μ).map (cE S).toLinearMap := by
  have hs : SemiconjBy S.val (D - μ • 1) (Φ - μ • 1) := by
    unfold SemiconjBy
    rw [mul_sub, sub_mul, h, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
  have hi : SemiconjBy (S⁻¹).val (Φ - μ • 1) (D - μ • 1) := hs.units_inv_symm_left
  ext w
  rw [show (cE S).toLinearMap = ((cE S : (n → Ql p) ≃ₗ[Ql p] (n → Ql p)) : (n → Ql p) →ₗ[Ql p] (n → Ql p))
    from rfl, Submodule.mem_map_equiv, mem_maxGenEigenspace_iff_mulVec, mem_maxGenEigenspace_iff_mulVec, cE_symm_apply_eq_inv_mulVec]
  refine exists_congr fun k => ?_
  rw [Matrix.mulVec_mulVec, ← (hi.pow_right k).eq, ← Matrix.mulVec_mulVec, inv_mulVec_eq_zero]

theorem grT_eq_map_of_conj (ι : Ql p ≃+* ℂ) (q r : ℝ) (S : GL n (Ql p)) (Φ D : Matrix n n (Ql p))
    (h : Φ * S.val = S.val * D) :
    grT ι q Φ r = (grT ι q D r).map (cE S).toLinearMap := by
  unfold grT
  simp only [Submodule.map_iSup, ge_conj S Φ D h]

theorem mem_grT_conj (ι : Ql p ≃+* ℂ) (q r : ℝ) (S : GL n (Ql p)) (Φ D : Matrix n n (Ql p))
    (h : Φ * S.val = S.val * D) (w : n → Ql p) :
    w ∈ grT ι q Φ r ↔ (S⁻¹).val *ᵥ w ∈ grT ι q D r := by
  rw [grT_eq_map_of_conj ι q r S Φ D h]
  exact Submodule.mem_map_equiv (e := cE S) (p := grT ι q D r) (x := w)

theorem semiconjBy_lgT (S : GL n (Ql p)) (U V : Matrix n n (Ql p)) (h : U * S.val = S.val * V) :
    SemiconjBy S.val (lgT V) (lgT U) := by
  have h1 : SemiconjBy S.val (V - 1) (U - 1) := by
    unfold SemiconjBy; rw [mul_sub, sub_mul, h, mul_one, one_mul]
  unfold SemiconjBy lgT
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, (h1.pow_right (j + 1)).eq]

theorem monodromyPurityConjInvariant₂ : MonodromyPurityConjInvariant := by
  intro p _ ι n _ _ q c S Φ D U V hΦ hU hP
  obtain ⟨h1, h2⟩ := hP
  have hm : ∀ r (w : n → Ql p), w ∈ grT ι q Φ r ↔ (S⁻¹).val *ᵥ w ∈ grT ι q D r :=
    fun r w => mem_grT_conj ι q r S Φ D hΦ w
  refine ⟨fun r hr => h1 r fun h0 => hr ?_, fun j => ?_⟩
  · rw [grT_eq_map_of_conj ι q r S Φ D hΦ, h0, Submodule.map_bot]
  have hs : SemiconjBy (S⁻¹).val (lgT U ^ j) (lgT V ^ j) :=
    ((semiconjBy_lgT S U V hU).pow_right j).units_inv_symm_left
  have hp : ∀ w : n → Ql p, (S⁻¹).val *ᵥ (lgT U ^ j *ᵥ w) = lgT V ^ j *ᵥ ((S⁻¹).val *ᵥ w) := fun w => by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hs.eq]
  have hS : ∀ w : n → Ql p, S.val *ᵥ ((S⁻¹).val *ᵥ w) = w := fun w => by
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  have hS' : ∀ w : n → Ql p, (S⁻¹).val *ᵥ (S.val *ᵥ w) = w := fun w => by
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  obtain ⟨m1, m2, m3⟩ := h2 j
  refine ⟨fun w hw => ?_, fun w₁ hw₁ w₂ hw₂ hq => ?_, fun y hy => ?_⟩
  · rw [SetLike.mem_coe, hm] at hw ⊢
    rw [hp]; exact m1 hw
  · rw [SetLike.mem_coe, hm] at hw₁ hw₂
    have hq' := congrArg (fun z => (S⁻¹).val *ᵥ z) hq
    simp only [hp] at hq'
    have := m2 hw₁ hw₂ hq'
    rw [← hS w₁, ← hS w₂]
    exact congrArg (fun z => S.val *ᵥ z) this
  · rw [SetLike.mem_coe, hm] at hy
    obtain ⟨x, hx, hx'⟩ := m3 hy
    refine ⟨S.val *ᵥ x, ?_, ?_⟩
    · rw [SetLike.mem_coe, hm, hS']; exact hx
    · show lgT U ^ j *ᵥ (S.val *ᵥ x) = y
      rw [← hS (lgT U ^ j *ᵥ (S.val *ᵥ x)), hp, hS']
      simp only at hx'
      rw [hx', hS]

end PurityConjugation
end DeRhamReciprocity.F.GaloisPurity.SymPowerMonodromyPurity
end
end
section

open scoped Matrix
open AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.GaloisPurity.SymPowerMonodromyPurity
namespace DiagonalWeightGrading
variable {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n]

def vanishingCoordSubmodule (P : n → Prop) : Submodule (Ql p) (n → Ql p) where
  carrier := {v | ∀ i, P i → v i = 0}
  add_mem' := fun ha hb i hi => by simp [ha i hi, hb i hi]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c v hv i hi => by simp [hv i hi]

theorem ge_diag (lam : n → Ql p) (α : Ql p) (v : n → Ql p) :
    v ∈ Module.End.maxGenEigenspace (Matrix.toLin' (Matrix.diagonal lam)) α ↔ ∀ i, lam i ≠ α → v i = 0 := by
  have hd : ∀ m : ℕ, (Matrix.diagonal lam - α • (1 : Matrix n n (Ql p))) ^ m =
      Matrix.diagonal fun i => (lam i - α) ^ m := fun m => by
    rw [Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub, Matrix.diagonal_pow]; rfl
  rw [PurityConjugation.mem_maxGenEigenspace_iff_mulVec]
  simp only [hd]
  constructor
  · rintro ⟨m, hm⟩ i hi
    have := congrFun hm i
    rw [Matrix.mulVec_diagonal, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hi))
  · intro h
    refine ⟨1, funext fun i => ?_⟩
    rw [Matrix.mulVec_diagonal, Pi.zero_apply, pow_one]
    by_cases hi : lam i = α
    · rw [hi, sub_self, zero_mul]
    · rw [h i hi, mul_zero]

theorem mem_grT_diagonal (ι : Ql p ≃+* ℂ) (q r : ℝ) (lam : n → Ql p) (v : n → Ql p) :
    v ∈ grT ι q (Matrix.diagonal lam) r ↔ ∀ i, ‖ι (lam i)‖ ^ 2 ≠ q ^ r → v i = 0 := by
  constructor
  · intro hv
    have hle : grT ι q (Matrix.diagonal lam) r ≤ vanishingCoordSubmodule fun i => ‖ι (lam i)‖ ^ 2 ≠ q ^ r := by
      unfold grT
      refine iSup_le fun α => iSup_le fun hα => fun w hw => ?_
      rw [ge_diag] at hw
      intro i hi
      exact hw i fun he => hi (he ▸ hα)
    exact hle hv
  · intro hv
    rw [← Finset.univ_sum_single v]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : ‖ι (lam i)‖ ^ 2 = q ^ r
    · unfold grT
      refine Submodule.mem_iSup_of_mem (lam i) (Submodule.mem_iSup_of_mem hi ?_)
      rw [ge_diag]
      intro j hj
      have : j ≠ i := fun e => hj (e ▸ rfl)
      simp [this]
    · rw [hv i hi, Pi.single_zero]; exact Submodule.zero_mem _

theorem rpow_inj {q x y : ℝ} (hq : 1 < q) (h : q ^ x = q ^ y) : x = y :=
  le_antisymm ((Real.rpow_le_rpow_left_iff hq).mp h.le) ((Real.rpow_le_rpow_left_iff hq).mp h.ge)

def wtD (k : ℕ) (e : ℝ) (j : ℕ) : ℝ := (k : ℝ) * e + k - 2 * j

theorem nrm (ι : Ql p ≃+* ℂ) (q k : ℕ) (e : ℝ) (d : Ql p) (hq : 1 < q) (hd : ‖ι d‖ ^ 2 = (q : ℝ) ^ (e - 1))
    (j : ℕ) (hj : j ≤ k) :
    ‖ι (((q : Ql p) * d) ^ (k - j) * d ^ j)‖ ^ 2 = (q : ℝ) ^ wtD k e j := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have h1 : ‖ι (((q : Ql p) * d) ^ (k - j) * d ^ j)‖ ^ 2 = ((q : ℝ) ^ 2) ^ (k - j) * (‖ι d‖ ^ 2) ^ ((k - j) + j) := by
    simp only [map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast]
    ring
  rw [h1, Nat.sub_add_cancel hj, hd, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul_natCast hq0.le,
    ← Real.rpow_add hq0]
  congr 1
  unfold wtD
  push_cast [Nat.cast_sub hj]
  ring

end DiagonalWeightGrading
end DeRhamReciprocity.F.GaloisPurity.SymPowerMonodromyPurity
end
end
section

open scoped Matrix
open AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.GaloisPurity.SymPowerMonodromyPurity
namespace SuperdiagonalAction
variable {p : ℕ} [Fact p.Prime]

def exV {k : ℕ} (v : Fin (k + 1) → Ql p) (j : ℕ) : Ql p := if h : j < k + 1 then v ⟨j, h⟩ else 0

theorem exV_fin {k : ℕ} (v : Fin (k + 1) → Ql p) (i : Fin (k + 1)) : exV v i.val = v i := by
  simp [exV, i.isLt]

theorem exV_big {k : ℕ} (v : Fin (k + 1) → Ql p) {j : ℕ} (h : k + 1 ≤ j) : exV v j = 0 := by
  simp [exV, show ¬ j < k + 1 by omega]

theorem lgM_mulVec (k : ℕ) (v : Fin (k + 1) → Ql p) (i : Fin (k + 1)) :
    (lgM p k *ᵥ v) i = ((i.val + 1 : ℕ) : Ql p) * exV v (i.val + 1) := by
  simp only [Matrix.mulVec, dotProduct, lgM, Matrix.of_apply]
  by_cases h : i.val + 1 < k + 1
  · rw [Fintype.sum_eq_single ⟨i.val + 1, h⟩]
    · simp [exV, h]
    · intro j hj
      have : i.val + 1 ≠ j.val := fun e => hj (Fin.ext e.symm)
      simp [this]
  · rw [exV_big v (by omega), mul_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : i.val + 1 ≠ j.val := by have := j.isLt; omega
    simp [this]

theorem lgM_pow_mulVec (k m : ℕ) (v : Fin (k + 1) → Ql p) (i : Fin (k + 1)) :
    (lgM p k ^ m *ᵥ v) i = (((i.val + m).descFactorial m : ℕ) : Ql p) * exV v (i.val + m) := by
  induction m generalizing i with
  | zero => simp [exV_fin]
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, lgM_mulVec]
    by_cases h : i.val + 1 < k + 1
    · have e1 : exV (lgM p k ^ m *ᵥ v) (i.val + 1) = (lgM p k ^ m *ᵥ v) ⟨i.val + 1, h⟩ := by simp [exV, h]
      rw [e1, ih]
      simp only
      rw [show i.val + 1 + m = i.val + (m + 1) by omega, ← mul_assoc, ← Nat.cast_mul]
      congr 2
      rw [Nat.descFactorial_succ, show i.val + (m + 1) - m = i.val + 1 by omega]
    · rw [exV_big _ (by omega), exV_big v (by omega), mul_zero, mul_zero]

end SuperdiagonalAction
end DeRhamReciprocity.F.GaloisPurity.SymPowerMonodromyPurity
end
end
section

open scoped Matrix
open AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.GaloisPurity.SymPowerMonodromyPurity
namespace DiagonalPurity
open DiagonalWeightGrading SuperdiagonalAction

theorem diagonalModelMonodromyPure₂ : DiagonalModelMonodromyPure := by
  intro p _ ι q k e d hq hd
  rw [PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_diag]
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have memG : ∀ (r : ℝ) (v : Fin (k + 1) → Ql p),
      v ∈ grT ι q (Matrix.diagonal fun j : Fin (k + 1) => ((q : Ql p) * d) ^ (k - j.val) * d ^ j.val) r ↔
        ∀ i : Fin (k + 1), wtD k e i.val ≠ r → v i = 0 := fun r v => by
    rw [mem_grT_diagonal]
    refine forall_congr' fun i => ?_
    rw [nrm ι q k e d hq hd i.val (by omega)]
    constructor
    · intro h hne; exact h fun he => hne (rpow_inj hq' he)
    · intro h hne; exact h fun he => hne (he ▸ rfl)
  refine ⟨fun r hr => ?_, fun m => ?_⟩
  · by_contra hc
    simp only [not_exists] at hc
    apply hr
    rw [Submodule.eq_bot_iff]
    intro v hv
    funext i
    refine (memG r v).mp hv i fun he => hc ((k : ℤ) - 2 * i.val) ?_
    rw [← he]; unfold wtD; push_cast; ring
  have wA : ∀ i : ℕ, wtD k e i = k * e - m ↔ 2 * i = k + m := fun i => by
    unfold wtD
    constructor <;> intro h
    · have : ((2 * i : ℕ) : ℝ) = ((k + m : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · have := congrArg (fun x : ℕ => (x : ℝ)) h
      push_cast at this; linarith
  have wB : ∀ i : ℕ, wtD k e i = k * e + m ↔ 2 * i + m = k := fun i => by
    unfold wtD
    constructor <;> intro h
    · have : ((2 * i + m : ℕ) : ℝ) = ((k : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · have := congrArg (fun x : ℕ => (x : ℝ)) h
      push_cast at this; linarith
  have hA : ∀ v, v ∈ grT ι q (Matrix.diagonal fun j : Fin (k + 1) => ((q : Ql p) * d) ^ (k - j.val) * d ^ j.val)
      (k * e - m) ↔ ∀ i : Fin (k + 1), 2 * i.val ≠ k + m → v i = 0 := fun v => by
    rw [memG]; simp only [ne_eq, wA]
  have hB : ∀ v, v ∈ grT ι q (Matrix.diagonal fun j : Fin (k + 1) => ((q : Ql p) * d) ^ (k - j.val) * d ^ j.val)
      (k * e + m) ↔ ∀ i : Fin (k + 1), 2 * i.val + m ≠ k → v i = 0 := fun v => by
    rw [memG]; simp only [ne_eq, wB]
  refine ⟨fun v hv => ?_, fun v₁ h₁ v₂ h₂ heq => ?_, fun y hy => ?_⟩
  · rw [SetLike.mem_coe, hA] at hv
    rw [SetLike.mem_coe, hB]
    intro i hi
    show (lgM p k ^ m *ᵥ v) i = 0
    rw [lgM_pow_mulVec]
    by_cases hb : i.val + m < k + 1
    · rw [show exV v (i.val + m) = v ⟨i.val + m, hb⟩ by simp [exV, hb], hv _ (by simp only; omega), mul_zero]
    · rw [exV_big v (by omega), mul_zero]
  · rw [SetLike.mem_coe, hA] at h₁ h₂
    simp only at heq
    funext i
    by_cases hi : 2 * i.val = k + m
    · have him : m ≤ i.val := by have := i.isLt; omega
      have key : ∀ w : Fin (k + 1) → Ql p,
          (lgM p k ^ m *ᵥ w) ⟨i.val - m, by omega⟩ = ((i.val.descFactorial m : ℕ) : Ql p) * w i := fun w => by
        rw [lgM_pow_mulVec]
        simp only
        rw [Nat.sub_add_cancel him, exV_fin]
      have hne : ((i.val.descFactorial m : ℕ) : Ql p) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega)
      exact mul_left_cancel₀ hne (by rw [← key, ← key, heq])
    · rw [h₁ i hi, h₂ i hi]
  · rw [SetLike.mem_coe, hB] at hy
    let x : Fin (k + 1) → Ql p := fun i =>
      if 2 * i.val = k + m then exV y (i.val - m) / ((i.val.descFactorial m : ℕ) : Ql p) else 0
    refine ⟨x, ?_, ?_⟩
    · rw [SetLike.mem_coe, hA]
      intro i hi
      simp only [x, if_neg hi]
    · funext i
      show (lgM p k ^ m *ᵥ x) i = y i
      rw [lgM_pow_mulVec]
      by_cases hb : 2 * i.val + m = k
      · have hlt : i.val + m < k + 1 := by omega
        rw [show exV x (i.val + m) = x ⟨i.val + m, hlt⟩ by simp [exV, hlt]]
        simp only [x]
        rw [if_pos (by omega), Nat.add_sub_cancel, exV_fin]
        have hne : (((i.val + m).descFactorial m : ℕ) : Ql p) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega)
        field_simp
      · rw [hy i hb]
        by_cases hb2 : i.val + m < k + 1
        · rw [show exV x (i.val + m) = x ⟨i.val + m, hb2⟩ by simp [exV, hb2]]
          simp only [x]
          rw [if_neg (by omega), mul_zero]
        · rw [exV_big x (by omega), mul_zero]

end DiagonalPurity
end DeRhamReciprocity.F.GaloisPurity.SymPowerMonodromyPurity
end
end
section

namespace DeRhamReciprocity.F.GaloisPurity.SymPowerMonodromyPurity

theorem monodromyPurityConjInvariant_holds : MonodromyPurityConjInvariant := PurityConjugation.monodromyPurityConjInvariant₂

theorem diagonalModelMonodromyPure_holds : DiagonalModelMonodromyPure := DiagonalPurity.diagonalModelMonodromyPure₂

end DeRhamReciprocity.F.GaloisPurity.SymPowerMonodromyPurity

end
section

namespace DeRhamReciprocity.F
namespace GaloisPurity

theorem symPowerPureWeight_holds : SymPowerPureWeight₃ := SymPowerPureWeight.symPowerPureWeight₂

theorem symPowerMonodromyPure_holds : SymPowerMonodromyPure :=
  SymPowerMonodromyPurity.symPowerMonodromyPure_of RankTwoNormalForm.frobeniusUnipotentNormalForm_holds SymPowerMonodromyPurity.monodromyPurityConjInvariant_holds SymPowerUnipotentLog.logSymPowerJordanBlock_main SymPowerMonodromyPurity.diagonalModelMonodromyPure_holds

end GaloisPurity
end DeRhamReciprocity.F

end
section

namespace DeRhamReciprocity.F
namespace PureMonodromyGeneric

theorem galPure_holds : GalPure :=
  GaloisPurity.galPure_of_symmetricPower_inputs (GaloisWeightTheorem.galoisLocalMatrixData_of_upY LocalFrobeniusWeights.upY_holds) GaloisPurity.commutingGradingShift_holds
    GaloisPurity.pureWeightMul_holds GaloisPurity.symPowerMonodromyPure_holds GaloisPurity.symPowerPureWeight_holds GaloisPurity.symPowerUnipotent_holds

end PureMonodromyGeneric

theorem genericityFromPurity_holds : GenericityFromPurity := genericityFromPurity_of_galPure PureMonodromyGeneric.galPure_holds

end DeRhamReciprocity.F

end
