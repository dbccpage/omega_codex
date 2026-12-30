import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Gln.Reciprocity.RegularWeight.AutomorphicForms.NonPolarizable.LevelsAndLattices
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Statements
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.GroupCohomology.PolynomialResolution
import Gln.Reciprocity.RegularWeight.Algebra.CommutativeRings.UniversalResultant
section
open scoped Matrix Classical
open Polynomial
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J.MultiplicativeLaurentMatrix
open Matrix Finset
theorem inf_ne : Set.Infinite {z : ℂ | z ≠ 0} := by
  have : ({z : ℂ | z ≠ 0}) = ({0} : Set ℂ)ᶜ := by ext z; simp
  rw [this]; exact (Set.finite_singleton 0).infinite_compl
theorem coeff_sum {K : ℕ} (c : Fin K → ℂ) (k : Fin K) : (∑ l : Fin K, C (c l) * X ^ (l : ℕ)).coeff k = c k := by
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
  · simp
  · intro l _ hl; rw [coeff_C_mul_X_pow, if_neg]; exact fun h => hl (Fin.ext h.symm)
  · simp
theorem coeff_eq_zero_of_sum_eq_zero_on_nonzero {K : ℕ} (c : Fin K → ℂ) (h : ∀ z : ℂ, z ≠ 0 → ∑ k : Fin K, c k * z ^ (k : ℕ) = 0) (k : Fin K) : c k = 0 := by
  have hq : (∑ l : Fin K, C (c l) * X ^ (l : ℕ)) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine inf_ne.mono fun z hz => ?_
    simp only [Set.mem_ofPred_eq, IsRoot, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    exact h z hz
  rw [← coeff_sum c k, hq, coeff_zero]
variable {δ : Type} [Fintype δ] [DecidableEq δ]
theorem matrix_coeff_eq_zero_of_sum_pow_smul_eq_zero {K : ℕ} (A : Fin K → Matrix δ δ ℂ) (h : ∀ z : ℂ, z ≠ 0 → ∑ k : Fin K, z ^ (k : ℕ) • A k = 0) (k : Fin K) :
    A k = 0 := by
  ext i j
  have := coeff_eq_zero_of_sum_eq_zero_on_nonzero (fun k => A k i j) (fun z hz => by
    have e := congrFun (congrFun (h z hz) i) j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at e
    rw [← e]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _) k
  simpa using this
def Orth {K : ℕ} (A : Fin K → Matrix δ δ ℂ) : Prop := (∀ k l, A k * A l = if k = l then A k else 0) ∧ ∑ k, A k = 1
theorem dec (f : ℂˣ →* Matrix δ δ ℂ) (N : ℕ) (Q : δ → δ → ℂ[X]) (hf : ∀ z i j, f z i j * (z : ℂ) ^ N = (Q i j).eval (z : ℂ)) :
    ∃ (K : ℕ) (A : Fin K → Matrix δ δ ℂ), Orth A ∧ ∀ z : ℂˣ, (z : ℂ) ^ N • f z = ∑ k : Fin K, (z : ℂ) ^ (k : ℕ) • A k := by
  set K := (Finset.univ.sup fun ij : δ × δ => (Q ij.1 ij.2).natDegree) + 1
  set A : Fin K → Matrix δ δ ℂ := fun k => Matrix.of fun i j => (Q i j).coeff k
  have hm : ∀ z : ℂˣ, (z : ℂ) ^ N • f z = ∑ k : Fin K, (z : ℂ) ^ (k : ℕ) • A k := by
    intro z; ext i j
    rw [Matrix.smul_apply, smul_eq_mul, mul_comm, hf, Matrix.sum_apply]
    have hd : (Q i j).natDegree < K := Nat.lt_succ_of_le (Finset.le_sup (f := fun ij : δ × δ => (Q ij.1 ij.2).natDegree)
      (Finset.mem_univ (i, j)))
    rw [Polynomial.eval_eq_sum_range' hd, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ => by simp [A, mul_comm]
  refine ⟨K, A, ⟨fun k l => ?_, ?_⟩, hm⟩
  · have h1 : ∀ w : ℂ, w ≠ 0 → ∑ l : Fin K, w ^ (l : ℕ) • (A k * A l - if k = l then A k else 0) = 0 := by
      intro w hw
      have h2 : ∀ z : ℂ, z ≠ 0 → ∑ k' : Fin K, z ^ (k' : ℕ) • (w ^ (k' : ℕ) • A k' - A k' * ∑ l : Fin K, w ^ (l : ℕ) • A l) = 0 := by
        intro z hz
        have e1 : (((Units.mk0 z hz * Units.mk0 w hw : ℂˣ) : ℂ)) ^ N • f (Units.mk0 z hz * Units.mk0 w hw) =
            (((Units.mk0 z hz : ℂˣ) : ℂ) ^ N • f (Units.mk0 z hz)) * (((Units.mk0 w hw : ℂˣ) : ℂ) ^ N • f (Units.mk0 w hw)) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, map_mul, Units.val_mul, mul_pow]
        rw [hm, hm, hm] at e1
        simp only [Units.val_mul, Units.val_mk0] at e1
        simp only [smul_sub, Finset.sum_sub_distrib, smul_smul, ← mul_pow]
        rw [sub_eq_zero, e1, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k' _ => by rw [smul_mul_assoc]
      have h3 := matrix_coeff_eq_zero_of_sum_pow_smul_eq_zero _ h2 k
      rw [sub_eq_zero, Finset.mul_sum] at h3
      rw [Finset.sum_congr rfl fun (l : Fin K) _ => smul_sub (w ^ (l : ℕ)) (A k * A l) (if k = l then A k else 0), Finset.sum_sub_distrib,
        sub_eq_zero]
      simp only [smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [h3]
      exact Finset.sum_congr rfl fun l _ => (Matrix.mul_smul _ _ _).symm
    have h4 := matrix_coeff_eq_zero_of_sum_pow_smul_eq_zero _ h1 l
    rw [sub_eq_zero] at h4
    exact h4
  · have e := hm 1
    simp only [Units.val_one, one_pow, one_smul, map_one] at e
    rw [← e]
def IsPolynomialMatrix (Φ : ℂ → Matrix δ δ ℂ) : Prop := ∀ i j, ∃ q : ℂ[X], ∀ z, Φ z i j = q.eval z
theorem isPolynomialMatrix_mul {Φ : ℂ → Matrix δ δ ℂ} (h : IsPolynomialMatrix Φ) (A B : Matrix δ δ ℂ) : IsPolynomialMatrix fun z => A * Φ z * B := by
  choose q hq using h
  intro i j
  refine ⟨∑ r, ∑ s, C (A i r * B s j) * q r s, fun z => ?_⟩
  simp only [Matrix.mul_apply, eval_finsetSum, eval_mul, eval_C, Finset.sum_mul, hq]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
theorem pz (c : ℂ) (q : ℂ[X]) {l k : ℕ} (hlk : l ≤ k) (h : ∀ z : ℂ, z ≠ 0 → c * z ^ l = z ^ k * q.eval z) :
    c = 0 ^ (k - l) * q.eval 0 := by
  have hQ : C c * X ^ l - X ^ k * q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine inf_ne.mono fun z hz => ?_
    simp only [Set.mem_ofPred_eq, IsRoot, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
    rw [h z hz, sub_self]
  have e : X ^ l * (C c - X ^ (k - l) * q) = 0 := by
    rw [← hQ, mul_sub, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlk, mul_comm]
  have e2 : C c - X ^ (k - l) * q = 0 := (mul_eq_zero.1 e).resolve_left (pow_ne_zero _ X_ne_zero)
  have := congrArg (eval 0) e2
  simp only [eval_sub, eval_C, eval_mul, eval_pow, eval_X, eval_zero] at this
  exact sub_eq_zero.1 this
theorem pzM {Φ : ℂ → Matrix δ δ ℂ} (hΦ : IsPolynomialMatrix Φ) (M : Matrix δ δ ℂ) {l k : ℕ} (hlk : l ≤ k)
    (h : ∀ z : ℂ, z ≠ 0 → (z ^ l) • M = (z ^ k) • Φ z) : M = (0 ^ (k - l) : ℂ) • Φ 0 := by
  ext i j
  obtain ⟨q, hq⟩ := hΦ i j
  have := pz (M i j) q hlk fun z hz => by
    have e := congrFun (congrFun (h z hz) i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at e
    rw [mul_comm, e, hq]
  rw [Matrix.smul_apply, smul_eq_mul, this, hq]
end NonPolarizableAndCovers.J.MultiplicativeLaurentMatrix
end
end
section
open scoped Matrix Classical
open Polynomial
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J.DiagonalCocharacter
open Matrix Finset NonPolarizableAndCovers.J.MultiplicativeLaurentMatrix
variable {T : Type} [Fintype T] [DecidableEq T] {b c : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ]
def dz (b c : ℕ) (z : ℂ) : Fin (b + c) → ℂ := fun i => if (i : ℕ) < b then z else 1
theorem dz_mul_dz_inv (z : ℂˣ) (i : Fin (b + c)) : dz b c z i * dz b c ((z⁻¹ : ℂˣ) : ℂ) i = 1 := by
  simp only [dz]; split_ifs <;> simp
theorem dz_mul (z w : ℂ) : (fun i => dz b c z i * dz b c w i) = dz b c (z * w) := by
  funext i; simp only [dz]; split_ifs <;> simp
theorem dz_one_eq_one : dz b c 1 = fun _ => 1 := by funext i; simp only [dz]; split_ifs <;> rfl
def tz (T : Type) (b c : ℕ) : ℂˣ →* (T → GL (Fin (b + c)) ℂ) where
  toFun z := fun _ => ⟨diagonal (dz b c z), diagonal (dz b c ((z⁻¹ : ℂˣ) : ℂ)),
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact dz_mul_dz_inv z i,
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; rw [mul_comm]; exact dz_mul_dz_inv z i⟩
  map_one' := by funext τ; apply Units.ext; simp [dz_one_eq_one]
  map_mul' z w := by
    funext τ; apply Units.ext
    simp only [Pi.mul_apply, Units.val_mul, diagonal_mul_diagonal, dz_mul]
theorem torusElement_val₂ (z : ℂˣ) (τ : T) : ((tz T b c z) τ).val = diagonal (dz b c z) := rfl
theorem det_diagonal_eq_pow (z : ℂ) : (diagonal (dz b c z)).det = z ^ b := by
  rw [det_diagonal, Fin.prod_univ_add]; simp [dz]
theorem eval_aeval_eq_eval_comp₂ {σ : Type} (g : σ → ℂ[X]) (P : MvPolynomial σ ℂ) (z : ℂ) :
    (MvPolynomial.aeval g P).eval z = MvPolynomial.eval (fun v => (g v).eval z) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp => simp [hp]
def IsAlg (R : (T → GL (Fin (b + c)) ℂ) →* Matrix δ δ ℂ) (m : ℕ) (P : δ → δ → MvPolynomial (T × Fin (b + c) × Fin (b + c)) ℂ) : Prop :=
  ∀ x i j, R x i j * (∏ τ, (x τ).val.det) ^ m = MvPolynomial.eval (fun z => (x z.1).val z.2.1 z.2.2) (P i j)
theorem exists_polynomial_entries_comp_tz {R : (T → GL (Fin (b + c)) ℂ) →* Matrix δ δ ℂ} {m : ℕ} {P : δ → δ → MvPolynomial (T × Fin (b + c) × Fin (b + c)) ℂ}
    (hR : IsAlg R m P) : ∃ (N : ℕ) (Q : δ → δ → ℂ[X]), ∀ (z : ℂˣ) i j, (R.comp (tz T b c)) z i j * (z : ℂ) ^ N = (Q i j).eval (z : ℂ) := by
  refine ⟨b * Fintype.card T * m, fun i j => MvPolynomial.aeval (fun v : T × Fin (b + c) × Fin (b + c) =>
    if v.2.1 = v.2.2 then (if (v.2.1 : ℕ) < b then X else 1) else 0) (P i j), fun z i j => ?_⟩
  have e := hR (tz T b c z) i j
  simp only [torusElement_val₂, det_diagonal_eq_pow, Finset.prod_const, Finset.card_univ, ← pow_mul] at e
  rw [MonoidHom.comp_apply, e, eval_aeval_eq_eval_comp₂]
  congr 2; funext v
  simp only [diagonal_apply, dz]
  split_ifs <;> simp
def IsUpperBlockTriangularFamily (g : T → GL (Fin (b + c)) ℂ) : Prop := ∀ τ (i j : Fin (b + c)), ¬ (i : ℕ) < b → (j : ℕ) < b → (g τ).val i j = 0
def hz (g : T → GL (Fin (b + c)) ℂ) (z : ℂ) : T → Matrix (Fin (b + c)) (Fin (b + c)) ℂ :=
  fun τ i j => (g τ).val i j * (if (i : ℕ) < b ∧ ¬ (j : ℕ) < b then z else 1)
theorem tz_inv_val_eq_diagonal (u : ℂˣ) (τ : T) : (((tz T b c u)⁻¹) τ).val = diagonal (dz b c ((u⁻¹ : ℂˣ) : ℂ)) := by
  rw [← map_inv]; rfl
theorem conj_val {g : T → GL (Fin (b + c)) ℂ} (hg : IsUpperBlockTriangularFamily g) (u : ℂˣ) (τ : T) :
    ((tz T b c u * g * (tz T b c u)⁻¹) τ).val = hz g u τ := by
  ext i j
  simp only [Pi.mul_apply, Units.val_mul]
  rw [tz_inv_val_eq_diagonal u τ, torusElement_val₂]
  rw [mul_diagonal, diagonal_mul]
  simp only [hz, dz]
  by_cases hi : (i : ℕ) < b <;> by_cases hj : (j : ℕ) < b <;> simp [hi, hj]
  all_goals first
    | exact inv_mul_cancel_left₀ u.ne_zero _
    | (rw [mul_comm (u : ℂ), mul_assoc, mul_inv_cancel₀ u.ne_zero, mul_one])
    | (rw [hg τ i j hi hj]; simp)
    | ring
theorem det_conj (g : T → GL (Fin (b + c)) ℂ) (u : ℂˣ) (τ : T) :
    ((tz T b c u * g * (tz T b c u)⁻¹) τ).val.det = (g τ).val.det := by
  have h1 := congrArg Matrix.det (congrArg Units.val (mul_inv_cancel (tz T b c u τ)))
  simp only [Units.val_mul, Units.val_one, det_mul, det_one] at h1
  simp only [Pi.mul_apply, Pi.inv_apply, Units.val_mul, det_mul]
  rw [mul_comm (det (tz T b c u τ).val), mul_assoc, h1, mul_one]
def BlockScaledPolynomialMatrix (g : T → GL (Fin (b + c)) ℂ) (τ : T) : Matrix (Fin (b + c)) (Fin (b + c)) ℂ[X] :=
  fun i j => C ((g τ).val i j) * (if (i : ℕ) < b ∧ ¬ (j : ℕ) < b then X else 1)
theorem ev_Hp (g : T → GL (Fin (b + c)) ℂ) (z : ℂ) (τ : T) (i j : Fin (b + c)) : (BlockScaledPolynomialMatrix g τ i j).eval z = hz g z τ i j := by
  simp only [BlockScaledPolynomialMatrix, hz]; split_ifs <;> simp
theorem det_hz0 {g : T → GL (Fin (b + c)) ℂ} (hg : IsUpperBlockTriangularFamily g) (τ : T) : (hz g 0 τ).det = (g τ).val.det := by
  have e : ∀ z, ((BlockScaledPolynomialMatrix g τ).det).eval z = (hz g z τ).det := by
    intro z
    rw [← coe_evalRingHom, RingHom.map_det]
    congr 1; ext i j; exact ev_Hp g z τ i j
  have := pz ((g τ).val.det) (BlockScaledPolynomialMatrix g τ).det (le_refl 0) fun z hz0 => by
    rw [pow_zero, mul_one, one_mul, e]
    have := conj_val hg (Units.mk0 z hz0) τ
    rw [Units.val_mk0] at this
    rw [← this, det_conj]
  rw [this, pow_zero, one_mul, e]
end NonPolarizableAndCovers.J.DiagonalCocharacter
end
end
section
open scoped Matrix Classical
open Polynomial
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J.CocharacterConjugate
open Matrix Finset NonPolarizableAndCovers.J.MultiplicativeLaurentMatrix NonPolarizableAndCovers.J.DiagonalCocharacter
variable {T : Type} [Fintype T] [DecidableEq T] {b c : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ]
theorem det_ne (x : GL (Fin (b + c)) ℂ) : x.val.det ≠ 0 := by
  have h1 := congrArg Matrix.det (congrArg Units.val (mul_inv_cancel x))
  simp only [Units.val_mul, Units.val_one, det_mul, det_one] at h1
  exact left_ne_zero_of_mul_eq_one h1
theorem dprod_ne (g : T → GL (Fin (b + c)) ℂ) : ∏ τ, (g τ).val.det ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun τ _ => det_ne (g τ)
def Φ (m : ℕ) (P : δ → δ → MvPolynomial (T × Fin (b + c) × Fin (b + c)) ℂ) (g : T → GL (Fin (b + c)) ℂ) (z : ℂ) :
    Matrix δ δ ℂ :=
  ((∏ τ, (g τ).val.det) ^ m)⁻¹ • Matrix.of fun i j => MvPolynomial.eval (fun v => hz g z v.1 v.2.1 v.2.2) (P i j)
theorem isPolynomialMatrix_Φ (m : ℕ) (P : δ → δ → MvPolynomial (T × Fin (b + c) × Fin (b + c)) ℂ) (g : T → GL (Fin (b + c)) ℂ) :
    IsPolynomialMatrix (Φ m P g) := fun i j =>
  ⟨C ((∏ τ, (g τ).val.det) ^ m)⁻¹ * MvPolynomial.aeval (fun v => BlockScaledPolynomialMatrix g v.1 v.2.1 v.2.2) (P i j), fun z => by
    simp only [Φ, Matrix.smul_apply, of_apply, smul_eq_mul, eval_mul, eval_C, eval_aeval_eq_eval_comp₂, ev_Hp]⟩
variable {R : (T → GL (Fin (b + c)) ℂ) →* Matrix δ δ ℂ} {m : ℕ} {P : δ → δ → MvPolynomial (T × Fin (b + c) × Fin (b + c)) ℂ}
theorem Φ_unit (hR : IsAlg R m P) {g : T → GL (Fin (b + c)) ℂ} (hg : IsUpperBlockTriangularFamily g) (u : ℂˣ) :
    Φ m P g u = R (tz T b c u * g * (tz T b c u)⁻¹) := by
  ext i j
  have e := hR (tz T b c u * g * (tz T b c u)⁻¹) i j
  rw [Finset.prod_congr rfl fun τ _ => det_conj g u τ] at e
  rw [show (fun z : T × Fin (b + c) × Fin (b + c) => ((tz T b c u * g * (tz T b c u)⁻¹) z.1).val z.2.1 z.2.2) =
    fun v => hz g u v.1 v.2.1 v.2.2 from funext fun v => by rw [conj_val hg]] at e
  simp only [Φ, Matrix.smul_apply, of_apply, smul_eq_mul]
  rw [inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ (dprod_ne g)), ← e, mul_comm]
theorem Φ_zero (hR : IsAlg R m P) {g : T → GL (Fin (b + c)) ℂ} (hg : IsUpperBlockTriangularFamily g) (d : T → GL (Fin (b + c)) ℂ)
    (hd : ∀ τ, (d τ).val = hz g 0 τ) : Φ m P g 0 = R d := by
  ext i j
  have e := hR d i j
  rw [Finset.prod_congr rfl fun τ _ => by rw [hd τ, det_hz0 hg τ]] at e
  rw [show (fun z : T × Fin (b + c) × Fin (b + c) => (d z.1).val z.2.1 z.2.2) =
    fun v => hz g 0 v.1 v.2.1 v.2.2 from funext fun v => by rw [hd]] at e
  simp only [Φ, Matrix.smul_apply, of_apply, smul_eq_mul]
  rw [inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ (dprod_ne g)), ← e, mul_comm]
end NonPolarizableAndCovers.J.CocharacterConjugate
end
end
section
open scoped Matrix Classical
open Polynomial
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J.CocharacterGrading
open Matrix Finset NonPolarizableAndCovers.J.MultiplicativeLaurentMatrix NonPolarizableAndCovers.J.DiagonalCocharacter NonPolarizableAndCovers.J.CocharacterConjugate
variable {T : Type} [Fintype T] [DecidableEq T] {b c : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ]
variable {R : (T → GL (Fin (b + c)) ℂ) →* Matrix δ δ ℂ} {m : ℕ} {P : δ → δ → MvPolynomial (T × Fin (b + c) × Fin (b + c)) ℂ}
theorem tz_comm_of_block_diagonal (d : T → GL (Fin (b + c)) ℂ) (hd : ∀ τ (i j : Fin (b + c)), ((i : ℕ) < b ↔ (j : ℕ) < b) ∨ (d τ).val i j = 0)
    (u : ℂˣ) : tz T b c u * d = d * tz T b c u := by
  funext τ; apply Units.ext
  simp only [Pi.mul_apply, Units.val_mul, torusElement_val₂]
  ext i j
  rw [diagonal_mul, mul_diagonal]
  rcases hd τ i j with h | h
  · simp only [dz, h]; ring
  · rw [h]; simp
theorem grade (hR : IsAlg R m P) : ∃ (K : ℕ) (A : Fin K → Matrix δ δ ℂ), Orth A ∧
    (∀ g d : T → GL (Fin (b + c)) ℂ, IsUpperBlockTriangularFamily g → (∀ τ, (d τ).val = hz g 0 τ) →
      (∀ l k : Fin K, l < k → A l * R g * A k = 0) ∧ ∀ k, A k * R g * A k = A k * R d * A k) ∧
    (∀ d : T → GL (Fin (b + c)) ℂ, (∀ τ (i j : Fin (b + c)), ((i : ℕ) < b ↔ (j : ℕ) < b) ∨ (d τ).val i j = 0) →
      ∀ k, A k * R d = R d * A k) := by
  obtain ⟨N, Q, hQ⟩ := exists_polynomial_entries_comp_tz hR
  obtain ⟨K, A, hO, hm⟩ := dec (R.comp (tz T b c)) N Q hQ
  have L1 : ∀ (z : ℂˣ) l, A l * R (tz T b c z) = ((z : ℂ) ^ N)⁻¹ • ((z : ℂ) ^ (l : ℕ) • A l) := by
    intro z l
    have h : (z : ℂ) ^ N • (A l * R (tz T b c z)) = (z : ℂ) ^ (l : ℕ) • A l := by
      rw [← Matrix.mul_smul]
      rw [show (z : ℂ) ^ N • R (tz T b c z) = (z : ℂ) ^ N • (R.comp (tz T b c)) z from rfl, hm, Finset.mul_sum]
      simp only [Matrix.mul_smul, hO.1, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [← h, inv_smul_smul₀ (pow_ne_zero _ z.ne_zero)]
  have L2 : ∀ (z : ℂˣ) k, R (tz T b c z) * A k = ((z : ℂ) ^ N)⁻¹ • ((z : ℂ) ^ (k : ℕ) • A k) := by
    intro z k
    have h : (z : ℂ) ^ N • (R (tz T b c z) * A k) = (z : ℂ) ^ (k : ℕ) • A k := by
      rw [← Matrix.smul_mul]
      rw [show (z : ℂ) ^ N • R (tz T b c z) = (z : ℂ) ^ N • (R.comp (tz T b c)) z from rfl, hm, Finset.sum_mul]
      simp only [Matrix.smul_mul, hO.1, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← h, inv_smul_smul₀ (pow_ne_zero _ z.ne_zero)]
  have main : ∀ (g : T → GL (Fin (b + c)) ℂ), IsUpperBlockTriangularFamily g → ∀ (u : ℂˣ) (l k : Fin K),
      (u : ℂ) ^ (k : ℕ) • (A l * Φ m P g u * A k) = (u : ℂ) ^ (l : ℕ) • (A l * R g * A k) := by
    intro g hg u l k
    rw [Φ_unit hR hg u, map_mul, map_mul, ← map_inv (tz T b c) u]
    rw [show A l * (R (tz T b c u) * R g * R (tz T b c u⁻¹)) * A k =
      (A l * R (tz T b c u)) * R g * (R (tz T b c u⁻¹) * A k) by simp only [Matrix.mul_assoc]]
    rw [L1, L2]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    rw [Units.val_inv_eq_inv_val]
    have hu : (u : ℂ) ≠ 0 := u.ne_zero
    field_simp
    simp only [← mul_pow, mul_one_div_cancel hu, one_div_mul_cancel hu, one_pow]
  have pzk : ∀ (g d : T → GL (Fin (b + c)) ℂ), IsUpperBlockTriangularFamily g → (∀ τ, (d τ).val = hz g 0 τ) → ∀ l k : Fin K, l ≤ k →
      A l * R g * A k = (0 ^ ((k : ℕ) - l) : ℂ) • (A l * R d * A k) := by
    intro g d hg hd l k hlk
    rw [← Φ_zero hR hg d hd]
    exact pzM (isPolynomialMatrix_mul (isPolynomialMatrix_Φ m P g) (A l) (A k)) _ (Fin.le_def.1 hlk) fun z hz => by
      have := main g hg (Units.mk0 z hz) l k
      simp only [Units.val_mk0] at this
      exact this.symm
  refine ⟨K, A, hO, fun g d hg hd => ⟨fun l k hlk => ?_, fun k => ?_⟩, fun d hd k => ?_⟩
  · rw [pzk g d hg hd l k hlk.le, zero_pow (Nat.sub_ne_zero_of_lt (Fin.lt_def.1 hlk)), zero_smul]
  · rw [pzk g d hg hd k k le_rfl, Nat.sub_self, pow_zero, one_smul]
  · have hz : ∀ z : ℂ, z ≠ 0 → ∑ k : Fin K, z ^ (k : ℕ) • (A k * R d - R d * A k) = 0 := by
      intro z hz
      have e := hm (Units.mk0 z hz)
      simp only [Units.val_mk0] at e
      have e2 : ∑ k : Fin K, z ^ (k : ℕ) • (A k * R d - R d * A k) =
          (∑ k : Fin K, z ^ (k : ℕ) • A k) * R d - R d * ∑ k : Fin K, z ^ (k : ℕ) • A k := by
        simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
      rw [e2, ← e, Matrix.smul_mul, Matrix.mul_smul, MonoidHom.comp_apply, ← map_mul, ← map_mul, tz_comm_of_block_diagonal d hd, sub_self]
    exact sub_eq_zero.1 (matrix_coeff_eq_zero_of_sum_pow_smul_eq_zero _ hz k)
end NonPolarizableAndCovers.J.CocharacterGrading
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J.LeviBlockAlgebraicity
open Matrix Finset NonPolarizableAndCovers.J.DiagonalCocharacter
variable {T : Type} [Fintype T] [DecidableEq T] {b c : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ]
def bdC (T : Type) (b c : ℕ) : (T → GL (Fin b) ℂ) × (T → GL (Fin c) ℂ) →* (T → GL (Fin (b + c)) ℂ) where
  toFun y := fun τ => AutomorphicCohomology.blockDiagonalGL b c (y.1 τ, y.2 τ)
  map_one' := funext fun τ => map_one (AutomorphicCohomology.blockDiagonalGL b c)
  map_mul' y z := funext fun τ => map_mul (AutomorphicCohomology.blockDiagonalGL b c) (y.1 τ, y.2 τ) (z.1 τ, z.2 τ)
abbrev PairVariables (T : Type) (b c : ℕ) : Type := (T × Fin b × Fin b) ⊕ (T × Fin c × Fin c)
def sub (v : T × Fin (b + c) × Fin (b + c)) : MvPolynomial (PairVariables T b c) ℂ :=
  Fin.addCases (fun i => Fin.addCases (fun j => MvPolynomial.X (Sum.inl (v.1, i, j))) (fun _ => 0) v.2.2)
    (fun i => Fin.addCases (fun _ => 0) (fun j => MvPolynomial.X (Sum.inr (v.1, i, j))) v.2.2) v.2.1
def pt (y : (T → GL (Fin b) ℂ) × (T → GL (Fin c) ℂ)) : PairVariables T b c → ℂ :=
  Sum.elim (fun z => (y.1 z.1).val z.2.1 z.2.2) fun z => (y.2 z.1).val z.2.1 z.2.2
theorem ev_sub (y : (T → GL (Fin b) ℂ) × (T → GL (Fin c) ℂ)) (v : T × Fin (b + c) × Fin (b + c)) :
    MvPolynomial.eval (pt y) (sub v) = (bdC T b c y v.1).val v.2.1 v.2.2 := by
  obtain ⟨τ, i, j⟩ := v
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp [sub, pt, bdC, AutomorphicCohomology.BlockCongruences.blk_cc, AutomorphicCohomology.BlockCongruences.blockDiagonalGL_castAdd_natAdd, AutomorphicCohomology.BlockCongruences.blockDiagonalGL_natAdd_castAdd, AutomorphicCohomology.BlockCongruences.blk_nn]
theorem ev_bind {σ τ' : Type} (g : σ → MvPolynomial τ' ℂ) (Q : MvPolynomial σ ℂ) (x : τ' → ℂ) :
    MvPolynomial.eval x (MvPolynomial.bind₁ g Q) = MvPolynomial.eval (fun v => MvPolynomial.eval x (g v)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp => simp [hp]
theorem det_bd (y : (T → GL (Fin b) ℂ) × (T → GL (Fin c) ℂ)) (τ : T) :
    (bdC T b c y τ).val.det = (y.1 τ).val.det * (y.2 τ).val.det := by
  show (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (y.1 τ).val 0 0 (y.2 τ).val)).det = _
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]
def R2 (R : ((F →+* ℂ) → GL (Fin (b + c)) ℂ) →* Matrix δ δ ℂ) (Ug Ug' : Matrix δ δ ℂ) (h1 : Ug * Ug' = 1) (h2 : Ug' * Ug = 1) :
    ((F →+* ℂ) → GL (Fin b) ℂ) × ((F →+* ℂ) → GL (Fin c) ℂ) →* Matrix δ δ ℂ where
  toFun y := Ug' * R (bdC _ b c y) * Ug
  map_one' := by rw [map_one, map_one, Matrix.mul_one, h2]
  map_mul' y z := by
    rw [map_mul, map_mul]
    calc Ug' * (R (bdC _ b c y) * R (bdC _ b c z)) * Ug = Ug' * R (bdC _ b c y) * (Ug * Ug') * R (bdC _ b c z) * Ug := by
          rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
theorem alg2_of_conj_blockDiagonal (ι : Ql p ≃+* ℂ) (a : Pl F) {Γ₁ : Subgroup (GLq F b)} {Γ₂ : Subgroup (GLq F c)}
    (R : ((F →+* ℂ) → GL (Fin (b + c)) ℂ) →* Matrix δ δ ℂ) (m : ℕ)
    (P : δ → δ → MvPolynomial ((F →+* ℂ) × Fin (b + c) × Fin (b + c)) ℂ) (hP : IsAlg R m P)
    (htriv : ∀ x, (∀ τ, OvB ι a τ → x τ = 1) → R x = 1) (Ug Ug' : Matrix δ δ ℂ) (h1 : Ug * Ug' = 1) (h2 : Ug' * Ug = 1)
    (V : Γ₁ × Γ₂ →* Matrix δ δ (Ol p))
    (hV : ∀ x : Γ₁ × Γ₂, (V x).map (fun o => ι (o : Ql p)) = Ug' * R (bdC _ b c (cpt x.1.1, cpt x.2.1)) * Ug) : IsAlgebraicLatticeProdAt ι a V := by
  refine ⟨R2 R Ug Ug' h1 h2, m, fun i j => ∑ r, ∑ s, MvPolynomial.C (Ug' i r * Ug s j) * MvPolynomial.bind₁ sub (P r s),
    fun y i j => ?_, fun y hy => ?_, fun x => hV x⟩
  · have hD : ∏ τ, (bdC _ b c y τ).val.det = (∏ τ, (y.1 τ).val.det) * ∏ τ, (y.2 τ).val.det := by
      simp only [det_bd, Finset.prod_mul_distrib]
    have key : ∀ r s, R (bdC _ b c y) r s * ((∏ τ, (y.1 τ).val.det) * ∏ τ, (y.2 τ).val.det) ^ m =
        MvPolynomial.eval (pt y) (MvPolynomial.bind₁ sub (P r s)) := by
      intro r s
      rw [← hD, hP, ev_bind]
      congr 2; funext v; rw [ev_sub]
    change (Ug' * R (bdC _ b c y) * Ug) i j * _ = MvPolynomial.eval (pt y) _
    simp only [mul_apply, Finset.sum_mul, map_sum, MvPolynomial.eval_mul, MvPolynomial.eval_C]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [← key]; ring
  · have e : bdC _ b c y = fun τ => if OvB ι a τ then 1 else bdC _ b c y τ := by
      funext τ; split_ifs with h
      · show AutomorphicCohomology.blockDiagonalGL b c (y.1 τ, y.2 τ) = 1
        rw [(hy τ h).1, (hy τ h).2]; exact map_one (AutomorphicCohomology.blockDiagonalGL b c)
      · rfl
    show Ug' * R (bdC _ b c y) * Ug = 1
    rw [htriv _ fun τ hτ => by rw [e]; simp [hτ], Matrix.mul_one, h2]
end NonPolarizableAndCovers.J.LeviBlockAlgebraicity
end
end
section
open scoped NumberField Matrix Classical
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace ConjugateAlgebraicity

section coh
variable {S T 𝒢 Γ₁ Γ₂ N : Type} [CommRing S] [CommRing T] [Algebra S T] [Group 𝒢] [Group Γ₁] [Group Γ₂]
  [AddCommGroup N] [Module S N] {L : Level S 𝒢}

theorem rho_val (a : L.Act T) {Γ : Type} [Group Γ] (ι : Γ →* 𝒢) (γ : Γ) (f : ArithmeticGroupCohomology.Fn a N) (g : 𝒢) :
    (ArithmeticGroupCohomology.Fn.rho a N ι γ f).val g = f.val ((ι γ)⁻¹ * g) := rfl

def trE (a : L.Act T) (G : 𝒢) (u : N ≃ₗ[S] N) : ArithmeticGroupCohomology.Fn a N ≃ₗ[T] ArithmeticGroupCohomology.Fn a N :=
  LinearEquiv.ofLinearMap ((AutomorphicCohomology.FunctionModuleMaps.fnLin a u.toLinearMap).comp (ArithmeticGroupCohomology.Fn.rho a N (MonoidHom.id 𝒢) G⁻¹))
    ((ArithmeticGroupCohomology.Fn.rho a N (MonoidHom.id 𝒢) G).comp (AutomorphicCohomology.FunctionModuleMaps.fnLin a u.symm.toLinearMap))
    (LinearMap.ext fun f => ArithmeticGroupCohomology.Fn.ext fun y => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, rho_val, AutomorphicCohomology.FunctionModuleMaps.fnLin_val, MonoidHom.id_apply,
        LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, inv_inv, inv_mul_cancel_left, mul_inv_cancel_left])
    (LinearMap.ext fun f => ArithmeticGroupCohomology.Fn.ext fun y => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, rho_val, AutomorphicCohomology.FunctionModuleMaps.fnLin_val, MonoidHom.id_apply,
        LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, inv_inv, inv_mul_cancel_left, mul_inv_cancel_left])

theorem trE_val (a : L.Act T) (G : 𝒢) (u : N ≃ₗ[S] N) (f : ArithmeticGroupCohomology.Fn a N) (y : 𝒢) :
    (trE a G u f).val y = u (f.val (G * y)) := by
  show u (f.val ((G⁻¹)⁻¹ * y)) = _; rw [inv_inv]

theorem coh_conj (a : L.Act T) (ι₁ : Γ₁ →* 𝒢) (ι₂ : Γ₂ →* 𝒢) (e : Γ₁ ≃* Γ₂) (G : 𝒢)
    (he : ∀ γ, ι₂ (e γ) = G⁻¹ * ι₁ γ * G) (ρ₁ : Representation S Γ₁ N) (ρ₂ : Representation S Γ₂ N)
    (u : N ≃ₗ[S] N) (hu : ∀ γ x, u (ρ₁ γ x) = ρ₂ (e γ) (u x)) (q : ℕ) :
    Nonempty (groupCohomology (AutomorphicCohomology.coefficientModule a ρ₁ ι₁) q ≃ₗ[T] groupCohomology (AutomorphicCohomology.coefficientModule a ρ₂ ι₂) q) := by
  refine ⟨(groupCohomology.mapIso (A := AutomorphicCohomology.coefficientModule a ρ₂ ι₂) (B := AutomorphicCohomology.coefficientModule a ρ₁ ι₁) e (trE a G u) ?_ q).toLinearEquiv⟩
  intro γ
  refine LinearMap.ext fun (f : ArithmeticGroupCohomology.Fn a N) => ArithmeticGroupCohomology.Fn.ext (T := T) (a := a) (N := N) fun y => ?_
  show u (ρ₁ γ (f.val ((ι₁ γ)⁻¹ * ((G⁻¹)⁻¹ * y)))) = ρ₂ (e γ) (u (f.val ((G⁻¹)⁻¹ * ((ι₂ (e γ))⁻¹ * y))))
  rw [hu, he]
  simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]

theorem kills_conj (a : L.Act T) (ι₁ : Γ₁ →* 𝒢) (ι₂ : Γ₂ →* 𝒢) (e : Γ₁ ≃* Γ₂) (G : 𝒢)
    (he : ∀ γ, ι₂ (e γ) = G⁻¹ * ι₁ γ * G) (ρ₁ : Representation S Γ₁ N) (ρ₂ : Representation S Γ₂ N)
    (u : N ≃ₗ[S] N) (hu : ∀ γ x, u (ρ₁ γ x) = ρ₂ (e γ) (u x)) (q : ℕ) (I : Ideal T)
    (h : WeightedShifting.Kills I (groupCohomology (AutomorphicCohomology.coefficientModule a ρ₂ ι₂) q)) : WeightedShifting.Kills I (groupCohomology (AutomorphicCohomology.coefficientModule a ρ₁ ι₁) q) :=
  WeightedShifting.FlagAnnihilatorTransport.kills_of_equiv (coh_conj a ι₁ ι₂ e G he ρ₁ ρ₂ u hu q).some h

end coh

section alg
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {n : ℕ}

theorem cpt_conj (g y : GLq F n) : cpt (g * y * g⁻¹) = cpt g * cpt y * (cpt g)⁻¹ := by
  funext τ; simp only [cpt, map_mul, map_inv, Pi.mul_apply, Pi.inv_apply]

theorem det_conj' {c x : GL (Fin n) ℂ} : (c * x * c⁻¹).val.det = x.val.det := by
  have e : c.val.det * (c⁻¹).val.det = 1 := by rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
  rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul]
  calc c.val.det * x.val.det * (c⁻¹).val.det = x.val.det * (c.val.det * (c⁻¹).val.det) := by ring
    _ = _ := by rw [e, mul_one]

theorem eval_bind {σ τ : Type} (xf : τ → ℂ) (h : σ → MvPolynomial τ ℂ) (φ : MvPolynomial σ ℂ) :
    eval xf (bind₁ h φ) = eval (fun z => eval xf (h z)) φ := eval₂Hom_bind₁ _ _ _ _

theorem alg1_comp_conj {a : Pl F} {Γ Γ' : Subgroup (GLq F n)} {δ : Type} [Fintype δ] [DecidableEq δ]
    (W : Γ →* Matrix δ δ (Ol p)) (hW : IsAlgebraicLatticeAt ι a W) (g : GLq F n) (φ : Γ' →* Γ)
    (hφ : ∀ y, (φ y).1 = g * y.1 * g⁻¹) : IsAlgebraicLatticeAt ι a (W.comp φ) := by
  obtain ⟨R, m, P, h1, h2, h3⟩ := hW
  set c := cpt g with hc
  refine ⟨R.comp (MulAut.conj c).toMonoidHom, m, fun i j => bind₁ (fun z : (F →+* ℂ) × Fin n × Fin n =>
    ∑ k, ∑ l, C ((c z.1).val z.2.1 k) * X (z.1, k, l) * C (((c z.1)⁻¹).val l z.2.2)) (P i j), fun x i j => ?_,
    fun x hx => ?_, fun γ => ?_⟩
  · have hd : ∏ τ, (x τ).val.det = ∏ τ, ((c * x * c⁻¹) τ).val.det :=
      Finset.prod_congr rfl fun τ _ => by rw [Pi.mul_apply, Pi.mul_apply, Pi.inv_apply, det_conj']
    have inner : ∀ z : (F →+* ℂ) × Fin n × Fin n, eval (fun z => (x z.1).val z.2.1 z.2.2)
        (∑ k, ∑ l, C ((c z.1).val z.2.1 k) * X (z.1, k, l) * C (((c z.1)⁻¹).val l z.2.2)) =
        ((c * x * c⁻¹) z.1).val z.2.1 z.2.2 := by
      intro z
      simp only [map_sum, map_mul, eval_C, eval_X, Pi.mul_apply, Pi.inv_apply, Units.val_mul, Matrix.mul_apply,
        Finset.sum_mul]
      exact Finset.sum_comm
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    rw [hd, h1, eval_bind]
    exact congrArg (fun f => eval f (P i j)) (funext fun z => (inner z).symm)
  · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    exact h2 _ fun τ hτ => by simp [Pi.mul_apply, hx τ hτ]
  · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    rw [h3 (φ γ), hφ, cpt_conj]

end alg

end ConjugateAlgebraicity
end NonPolarizableAndCovers.J
end
end
