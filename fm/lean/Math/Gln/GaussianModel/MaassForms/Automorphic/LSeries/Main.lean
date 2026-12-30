import Gln.GaussianModel.MaassForms.Automorphic.Defs
import Gln.GaussianModel.MaassForms.Automorphic.LSeries.RankinSelberg
import Gln.GaussianModel.MaassForms.Automorphic.LSeries.AnalyticContinuation
import Gln.GaussianModel.MaassForms.Automorphic.LSeries.EulerProduct

namespace Maass.Automorphic.Series
open Statement Adelic
open scoped UpperHalfPlane
variable {N : ℕ} {f : ℍ → ℂ} {a : ℕ → ℂ} {b : ℕ → ℝ}

theorem obeysRiemann (z : N ≠ 0) (h : IsEigenform N f a) (l : Lists N a b) : PartialRH b → ObeysRiemann a := by
  rintro ⟨d, k, M, σ, F, o, D, Z, P⟩
  have S := lSeriesSummable h z
  obtain ⟨L, c, e⟩ := exists_continuation h z S
  refine ⟨L, c, fun s i => e s i ▸ (S s i).LSeriesHasSum, fun s i w => Z s i ?_⟩
  obtain ⟨T, t⟩ : ∃ T : Finset Nat.Primes, ∀ p, p ∈ T ↔ p < M ∨ (p : ℕ) ∣ N :=
    ⟨(Finset.range M ∪ N.divisors).preimage _ Nat.Primes.coe_nat_injective.injOn, fun _ => Finset.mem_preimage.trans (by simp [z])⟩
  let v (p : ℕ) (s : ℂ) := if M ≤ p then (1 + ((p : ℂ) ^ (-s)) ^ 2)⁻¹ ^ d else 1
  refine (eqOn_of_far (B := fun s => L s ^ d * (∏ p ∈ T, v p s * factor N a p s ^ d) * (s - 1) ^ k) (isOpen_lt continuous_const Complex.continuous_re)
    (convex_halfSpace_re_gt 0) (fun _ => id) D (.mul (.mul (by fun_prop) (.fun_finsetProd fun p _ => ?_)) (by fun_prop)) (max 1 σ) (fun s j => ?_) i).trans
    (by simp [w, o.ne'])
  · have n : (p : ℂ) ≠ 0 := mod_cast p.2.ne_zero
    refine .mul ?_ (by unfold factor; fun_prop (disch := exact .inl n))
    simp only [v]; split_ifs
    · have c : Differentiable ℂ fun s : ℂ => 1 + ((p : ℂ) ^ (-s)) ^ 2 := by fun_prop (disch := exact .inl n)
      refine (c.differentiableOn.fun_inv fun s i => Complex.slitPlane_ne_zero (Complex.mem_slitPlane_of_norm_lt_one ?_)).fun_pow d
      rw [norm_pow, Complex.norm_natCast_cpow_of_pos p.2.pos]
      exact pow_lt_one₀ (by positivity) (Real.rpow_lt_one_of_one_lt_of_neg (mod_cast p.2.one_lt) (by simpa)) two_ne_zero
    · fun_prop
  obtain ⟨i, j⟩ := max_lt_iff.1 j
  let u (p : Nat.Primes) := if M ≤ p then (1 - b p * (p : ℂ) ^ (-s) + ((p : ℂ) ^ (-s)) ^ 2)⁻¹ ^ d else 1
  have Q : HasProd u (F s / (s - 1) ^ k) := (Function.Injective.hasProd_iff (f := u) (g := fun p : {p : ℕ // p.Prime ∧ M ≤ p} => ⟨p, p.2.1⟩)
    (fun _ _ e => Subtype.ext congr($(e).1)) fun p n => ite_eq_right fun m => n ⟨⟨p, p.2, m⟩, rfl⟩).1 ((P s j).congr_fun fun p => ite_eq_left p.2.2)
  have R := ((hasProd_factor h z (S s i)).pow d).congr_cofinite₀ (s := T) (g := u)
    (fun p _ => by simp [left_ne_zero_of_mul_eq_one (factor_mul h z (S s i) p)]) fun p n => by
      rw [t, not_or, not_lt] at n
      simp [u, n, factor, l p p.2]
  rw [← div_eq_iff (pow_ne_zero _ (sub_ne_zero.2 (by rintro rfl; simp at i))), Q.unique R, e s i, ← Finset.prod_div_distrib]
  refine congrArg _ (Finset.prod_congr rfl fun p m => ?_)
  obtain m | m := (t p).1 m
  exacts [by simp [u, v, m.not_ge], by simp [u, v, l p p.2, m]]

instance inst : Series where
  bounded z h := h.bounded z
  rankin z h l := fun ⟨_, k⟩ => have m := mean_square h z (fun p P n => by simp [l p P, n]) k; ⟨m, share_of_mean k m.choose_spec⟩
  riemann := obeysRiemann

end Maass.Automorphic.Series
