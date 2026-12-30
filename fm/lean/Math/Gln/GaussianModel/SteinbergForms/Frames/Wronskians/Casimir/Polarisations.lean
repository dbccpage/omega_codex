import Mathlib.RingTheory.MvPolynomial.EulerIdentity

noncomputable section
namespace SteinbergForms.Lam.Casimir
variable {𝔪 : ℕ}
open Finset MvPolynomial
set_option linter.unusedSectionVars false

variable {K σ ι : Type} [Field K] [DecidableEq σ] [Fintype ι] [DecidableEq ι]

def op (p q : σ) : Module.End K (MvPolynomial σ K) := LinearMap.mulLeft K (X p) * (pderiv q).toLinearMap

theorem op_apply (p q : σ) (P : MvPolynomial σ K) : op p q P = X p * pderiv q P := rfl

theorem pderiv_swap (p q : σ) (P : MvPolynomial σ K) : pderiv p (pderiv q P) = pderiv q (pderiv p P) := by
  induction P using MvPolynomial.induction_on with
  | C => simp
  | add _ _ a b => simp [a, b]
  | mul_X _ _ a => simp [a, Pi.single_apply, apply_ite (pderiv _)]; ring

theorem op_op (p q r s : σ) (P : MvPolynomial σ K) : op p q (op r s P) = X p * X r * pderiv q (pderiv s P) + if q = r then op p s P else 0 := by
  split_ifs with e <;> simp [op_apply, e] <;> ring

def lie (a b : Fin (𝔪 + 1)) : Module.End K (MvPolynomial (ι × Fin (𝔪 + 1)) K) := ∑ j, op (j, a) (j, b)
def polar (𝔪 : ℕ) (i j : ι) : Module.End K (MvPolynomial (ι × Fin (𝔪 + 1)) K) := ∑ a, op (i, a) (j, a)

def subst (g : Matrix (Fin (𝔪 + 1)) (Fin (𝔪 + 1)) K) : MvPolynomial (ι × Fin (𝔪 + 1)) K →ₐ[K] MvPolynomial (ι × Fin (𝔪 + 1)) K :=
  aeval fun p => ∑ b, g p.2 b • X (p.1, b)

theorem subst_X (g : Matrix (Fin (𝔪 + 1)) (Fin (𝔪 + 1)) K) (p : ι × Fin (𝔪 + 1)) : subst g (X p) = ∑ b, g p.2 b • X (p.1, b) := aeval_X ..

theorem lie_rel (a b c d : Fin (𝔪 + 1)) : lie (K := K) (ι := ι) a b * lie c d - lie c d * lie a b = (if b = c then lie a d else 0) - if a = d then lie c b else 0 := by
  refine LinearMap.ext fun P => ?_
  rw [lie, lie, sum_mul_sum, sum_mul_sum, sum_comm]
  simp only [LinearMap.sub_apply, LinearMap.sum_apply, Module.End.mul_apply, op_op, sum_add_distrib]
  rw [sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg₂ (· * ·) (mul_comm (X (j, a)) (X (i, c))) (pderiv_swap (j, b) (i, d) P)]
  simp only [Prod.mk.injEq, eq_comm (a := d)]
  split_ifs <;> simp [lie, *]

theorem lie_polar : ∑ a, ∑ b, lie (K := K) (ι := ι) a b * lie b a + Fintype.card ι • ∑ i, polar 𝔪 i i = ∑ i, ∑ j, polar 𝔪 i j * polar 𝔪 j i + (𝔪 + 1) • ∑ i, polar 𝔪 i i := by
  refine LinearMap.ext fun P => ?_
  simp only [lie, polar, sum_mul_sum, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, Module.End.mul_apply, op_op, sum_add_distrib, add_assoc]
  congr 1
  · rw [← Fintype.sum_prod_type', sum_comm]
    refine sum_congr rfl fun i _ => sum_comm.trans (sum_congr rfl fun j _ => ?_)
    exact (Fintype.sum_prod_type _).trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [pderiv_swap])
  · refine (add_comm ..).trans ?_; congr 1
    · simp [mul_sum]
    · rw [sum_comm (s := (univ : Finset ι))]; simp [mul_sum]

theorem polar_subst (i j : ι) (g : Matrix (Fin (𝔪 + 1)) (Fin (𝔪 + 1)) K) : Commute (polar 𝔪 i j) (subst g).toLinearMap := by
  have m (P Q : MvPolynomial (ι × Fin (𝔪 + 1)) K) : polar 𝔪 i j (P * Q) = polar 𝔪 i j P * Q + P * polar 𝔪 i j Q := by
    simp only [polar, LinearMap.sum_apply, sum_mul, mul_sum, ← sum_add_distrib]; congr! 1; simp [op_apply]; ring
  have x (p) : polar (K := K) 𝔪 i j (X p) = if p.1 = j then X (i, p.2) else 0 := by
    simp [polar, op_apply, Pi.single_apply, Prod.ext_iff, ite_and]
  refine LinearMap.ext fun P => (?_ : polar 𝔪 i j (subst g P) = subst g (polar 𝔪 i j P))
  induction P using MvPolynomial.induction_on with
  | C => simp [polar, op_apply]
  | add _ _ a b => simp [a, b]
  | mul_X _ p a => by_cases e : p.1 = j <;> simp [m, x, a, subst_X, e]

theorem lie_subst (g : Matrix (Fin (𝔪 + 1)) (Fin (𝔪 + 1)) K) : Commute (∑ a, ∑ b, lie (ι := ι) a b * lie b a) (subst g).toLinearMap := by
  have e := Commute.sum_left univ _ _ fun (i : ι) _ => polar_subst i i g
  rw [eq_sub_of_add_eq lie_polar]
  exact ((Commute.sum_left _ _ _ fun i _ => .sum_left _ _ _ fun j _ => (polar_subst i j g).mul_left (polar_subst j i g)).add_left
    (e.smul_left _)).sub_left (e.smul_left _)

end SteinbergForms.Lam.Casimir
