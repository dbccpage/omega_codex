import Gln.GaussianModel.MaassForms.Automorphic.LSeries.Eigenvalues

noncomputable section
namespace Maass.Automorphic.Series
open Statement LSeries
open scoped UpperHalfPlane
variable {N : ℕ} {f : ℍ → ℂ} {a : ℕ → ℂ} {s : ℂ}

def factor (N : ℕ) (a : ℕ → ℂ) (p : ℕ) (s : ℂ) : ℂ := 1 - a p * (p : ℂ) ^ (-s) + (if p ∣ N then 0 else 1) * ((p : ℂ) ^ (-s)) ^ 2

variable (h : IsEigenform N f a) (z : N ≠ 0) (S : LSeriesSummable a s)
include h z S

theorem factor_mul (p : Nat.Primes) : factor N a p s * ∑' k, term a s (p ^ k) = 1 := by
  have t (k : ℕ) : term a s (p ^ k) = a (p ^ k) * ((p : ℂ) ^ (-s)) ^ k := by
    rw [term_of_ne_zero (pow_ne_zero _ p.2.ne_zero), Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul, Complex.cpow_neg, inv_pow]; rfl
  have e := (S.comp_injective (Nat.pow_right_injective p.2.two_le)).hasSum
  simp only [Function.comp_def, t] at e ⊢
  have k := ((hasSum_nat_add_iff' 2).2 e).unique (((((hasSum_nat_add_iff' 1).2 e).mul_left (a p * (p : ℂ) ^ (-s))).sub
    (e.mul_left ((if (p : ℕ) ∣ N then 0 else 1) * ((p : ℂ) ^ (-s)) ^ 2))).congr_fun fun k => by rw [h.prime_mul z p.2]; ring)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, h.map_one z] at k
  rw [factor]; linear_combination k

theorem hasProd_factor : HasProd (fun p : Nat.Primes => (factor N a p s)⁻¹) (LSeries a s) := by
  refine (EulerProduct.eulerProduct_hasProd (f := term a s) (by simp [h.map_one z]) (fun {m n} c => ?_) S.norm rfl).congr_fun
    fun p => inv_eq_of_mul_eq_one_right (factor_mul h z S p)
  simp only [term, mul_eq_zero, ite_or]
  split_ifs <;> simp [h.map_mul z c, Complex.natCast_mul_natCast_cpow, div_mul_div_comm]

end Maass.Automorphic.Series
