import Gln.GaussianModel.SteinbergForms.Frames.Wronskians.Casimir.Defs
import Gln.GaussianModel.SteinbergForms.Frames.Wronskians.Casimir.Eigenvalues
import Gln.GaussianModel.SteinbergForms.Frames.Wronskians.Casimir.Polarisations

noncomputable section
namespace SteinbergForms.Lam.Casimir
variable {𝔪 : ℕ}
open Finset MvPolynomial
set_option linter.unusedSectionVars false

variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] {d : ι → ℕ}

def expo (e : Mono 𝔪 d) : ι × Fin (𝔪 + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun p => (e p.1).1 p.2

@[simp] theorem monomialMultiExponent_apply (e : Mono 𝔪 d) (p) : expo e p = (e p.1).1 p.2 := rfl
@[simp] theorem monomialMultiExponent_inj {e f : Mono 𝔪 d} : expo e = expo f ↔ e = f := ⟨fun h => by ext j a; exact DFunLike.congr_fun h (j, a), congrArg _⟩

def total (e : Mono 𝔪 d) (a : Fin (𝔪 + 1)) : ℕ := ∑ j, (e j).1 a

def term (e : Mono 𝔪 d) : MvPolynomial (ι × Fin (𝔪 + 1)) K := monomial (expo e) 1

theorem term_eq (e : Mono 𝔪 d) : term (K := K) e = ∏ j, ∏ a, X (j, a) ^ (e j).1 a := by simp [term, monomial_eq, Fintype.prod_prod_type]

abbrev HasDegrees (P : MvPolynomial (ι × Fin (𝔪 + 1)) K) (d : ι → ℕ) := IsWeightedHomogeneous (fun p => Pi.single p.1 1) P d

theorem weight_eq (s : ι × Fin (𝔪 + 1) →₀ ℕ) : Finsupp.weight (fun p => (Pi.single p.1 1 : ι → ℕ)) s = fun j => ∑ a, s (j, a) := by
  ext; simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_prod_type_right, Pi.single_apply]

theorem degrees_term (e : Mono 𝔪 d) : HasDegrees (term (K := K) e) d :=
  isWeightedHomogeneous_monomial _ _ _ ((weight_eq _).trans (funext fun j => (e j).2))

theorem sum_term {P : MvPolynomial (ι × Fin (𝔪 + 1)) K} (h : HasDegrees P d) : ∑ e : Mono 𝔪 d, P.coeff (expo e) • term e = P := by
  induction h using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add _ _ _ _ a b => simp [add_smul, sum_add_distrib, a, b]
  | monomial s c h =>
    obtain ⟨e, rfl⟩ : ∃ e : Mono 𝔪 d, expo e = s := ⟨fun j => ⟨fun a => s (j, a), by rw [← h, weight_eq]⟩, by ext; rfl⟩
    simp [term, smul_monomial]

variable (𝔪 d) in
def mat : Module.End K (MvPolynomial (ι × Fin (𝔪 + 1)) K) →+ Matrix (Mono 𝔪 d) (Mono 𝔪 d) K :=
  .mk' (fun T => .of fun e f => (T (term f)).coeff (expo e)) fun _ _ => by ext; simp

theorem mat_apply (T) (e f : Mono 𝔪 d) : mat (K := K) 𝔪 d T e f = (T (term f)).coeff (expo e) := rfl

theorem mat_mul (S) {T : Module.End K (MvPolynomial (ι × Fin (𝔪 + 1)) K)} (h : ∀ e : Mono 𝔪 d, HasDegrees (T (term e)) d) : mat 𝔪 d (S * T) = mat 𝔪 d S * mat 𝔪 d T := by
  ext e f
  rw [mat_apply, Module.End.mul_apply, ← sum_term (h f)]
  simp [coeff_sum, Matrix.mul_apply, mat_apply, mul_comm]

theorem degrees_lie (a b) {P : MvPolynomial (ι × Fin (𝔪 + 1)) K} (h : HasDegrees P d) : HasDegrees (lie a b P) d := by
  rw [lie, LinearMap.sum_apply]; refine .sum _ _ _ fun j _ => ?_
  induction h using IsWeightedHomogeneous.induction_on with
  | zero => simpa using isWeightedHomogeneous_zero ..
  | add _ _ _ _ a b => simpa using a.add b
  | monomial s c h =>
    by_cases z : s (j, b) = 0
    · simpa [op_apply, z] using isWeightedHomogeneous_zero ..
    rw [op_apply, pderiv_monomial, ← h, ← Finsupp.weight_sub_single_add z, mul_comm]
    exact (isWeightedHomogeneous_monomial _ _ _ rfl).mul (isWeightedHomogeneous_X K _ (j, a))

theorem degrees_subst (g : Matrix (Fin (𝔪 + 1)) (Fin (𝔪 + 1)) K) (e : Mono 𝔪 d) : HasDegrees ((subst g).toLinearMap (term e)) d := by
  have k (j : ι) (a) : HasDegrees (subst g (X (j, a))) (Pi.single j 1) := by
    simp only [subst_X, smul_eq_C_mul]; exact .sum _ _ _ fun b _ => (isWeightedHomogeneous_X K _ (j, b)).C_mul _
  convert IsWeightedHomogeneous.prod univ _ _ fun j _ => IsWeightedHomogeneous.prod univ _ _ fun a _ => (k j a).pow ((e j).1 a) using 1
  · simp [term_eq]
  · ext j; simp [Pi.single_apply, (e j).2]

variable (𝔪 K d) in
def lieMat (a b : Fin (𝔪 + 1)) := mat (K := K) 𝔪 d (lie a b)

variable (d) in
def rep (g : Matrix (Fin (𝔪 + 1)) (Fin (𝔪 + 1)) K) := mat 𝔪 d (subst g).toLinearMap

theorem mat_mul_lie (S a b) : mat 𝔪 d (S * lie a b) = mat 𝔪 d S * lieMat 𝔪 K d a b := mat_mul S fun e => degrees_lie a b (degrees_term e)

theorem op_term (p) (e : Mono 𝔪 d) : op p p (term (K := K) e) = (expo e p : K) • term e := by
  rw [op_apply, term, X_mul_pderiv_monomial, Nat.cast_smul_eq_nsmul]

theorem isRep : IsRep (lieMat 𝔪 K d) total where
  rel a b c e := by simpa only [map_sub, mat_mul_lie, apply_ite (mat 𝔪 d), map_zero, lieMat] using congrArg (mat 𝔪 d) (lie_rel (K := K) a b c e)
  diag a := by
    ext e f
    simp only [lieMat, mat_apply, lie, LinearMap.sum_apply, op_term, coeff_sum]
    obtain rfl | n := eq_or_ne e f
    exacts [by simp [term, total], by simp [term, n, n.symm]]

theorem casimir_lieMat_eq : cas (lieMat 𝔪 K d) = mat 𝔪 d (∑ a, ∑ b, lie a b * lie b a) := by simp only [map_sum, mat_mul_lie]; rfl

theorem commute_rep (g) : Commute (cas (lieMat 𝔪 K d)) (rep d g) := by
  rw [commute_iff_eq, casimir_lieMat_eq, rep, ← mat_mul _ (degrees_subst g), lie_subst g, mat_mul]
  simp only [LinearMap.sum_apply]
  exact fun e => .sum _ _ _ fun a _ => .sum _ _ _ fun b _ => degrees_lie _ _ (degrees_lie _ _ (degrees_term e))

theorem rep_mul_rep {g k : Matrix (Fin (𝔪 + 1)) (Fin (𝔪 + 1)) K} (h : k * g = 1) : rep d g * rep d k = 1 := by
  have : (subst (ι := ι) g).comp (subst k) = .id _ _ := algHom_ext fun p => by
    simp only [AlgHom.comp_apply, subst_X, map_sum, map_smul, smul_sum, smul_smul]
    rw [sum_comm]; simp [← sum_smul, ← Matrix.mul_apply, h, Matrix.one_apply]
  rw [rep, rep, ← mat_mul _ (degrees_subst k), Module.End.mul_eq_comp, ← AlgHom.comp_toLinearMap, this]
  ext; simp [mat_apply, term, Matrix.one_apply, eq_comm]

theorem rep_mem {S : Subring K} {g : Matrix (Fin (𝔪 + 1)) (Fin (𝔪 + 1)) K} (h : ∀ a b, g a b ∈ S) (e f) : rep d g e f ∈ S := by
  obtain ⟨P, k⟩ : ∃ P, subst g (term f) = MvPolynomial.map S.subtype P :=
    ⟨∏ j, ∏ a, (∑ b, C ⟨_, h a b⟩ * X (j, b)) ^ (f j).1 a, by simp [term_eq, subst_X, smul_eq_C_mul]⟩
  simp [rep, mat_apply, k, coeff_map]

theorem sum_rep {L : Type} [CommRing L] [Algebra K L] (g : Matrix (Fin (𝔪 + 1)) (Fin (𝔪 + 1)) K) (v : ι → Fin (𝔪 + 1) → L) (f : Mono 𝔪 d) :
    ∑ e, rep d g e f • ∏ j, ∏ a, v j a ^ (e j).1 a = ∏ j, ∏ a, (∑ b, g a b • v j b) ^ (f j).1 a := by
  convert congrArg (aeval fun p : ι × Fin (𝔪 + 1) => v p.1 p.2) (sum_term (degrees_subst g f)) using 1
  · simp only [map_sum, map_smul]; congr! 2; simp [term_eq]
  · simp [term_eq, subst_X]

theorem casimir_diag (e : Mono 𝔪 d) : cas (lieMat 𝔪 K d) e e = (∑ a, ∑ b, if a = b then total e a ^ 2 else ∑ j, (e j).1 a * ((e j).1 b + 1) : ℕ) := by
  simp only [cas, Matrix.sum_apply, Nat.cast_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  split_ifs with n
  · simp [n, isRep.diag, sq]
  rw [lieMat, ← mat_mul_lie, mat_apply, lie, lie, sum_mul_sum]
  simp only [LinearMap.sum_apply, coeff_sum, Nat.cast_sum, Module.End.mul_apply]
  refine sum_congr rfl fun i _ => (Fintype.sum_eq_single i fun j m => ?_).trans ?_
  · simp only [op_apply, term, pderiv_monomial, X, monomial_mul_monomial, coeff_monomial]
    exact ite_eq_right fun h => by simpa [n, m.symm] using DFunLike.congr_fun h (i, a)
  · have k (P : MvPolynomial (ι × Fin (𝔪 + 1)) K) : op (i, a) (i, b) (op (i, b) (i, a) P) = op (i, b) (i, b) (op (i, a) (i, a) P) + op (i, a) (i, a) P := by
      simp [op_op, Ne.symm n, mul_comm]
    simp only [k, op_term, map_smul]; simp [term, mul_add]

end SteinbergForms.Lam.Casimir
