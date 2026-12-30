import Gln.GaussianModel.RankTwo.Automorphic.Twists.GammaFactors
import Gln.GaussianModel.RankTwo.Automorphic.Twists.FunctionalEquation
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.EulerProducts

noncomputable section
namespace Automorphic.Twists
open Complex Set Filter Topology NumberField GaussianFoundations.HeckeCharacters₂ ComplexConjugate
open NumberField.Units.dirichletUnitTheorem (w₀)
open scoped Real
variable {F : Type} [Field F] [NumberField F] {ψ : Hecke F} {𝔮 : Place F} {B : ℝ} {b : Ideal (𝓞 F) → ℂ}

theorem hecke_int (ψ : Hecke F) {n : ℤ} (z : n ≠ 0) (m : (n - 1 : 𝓞 F) ∈ ψ.𝔪) :
    ψ.χ (.span {(n : 𝓞 F)}) = exp (Real.log n * ∑ v, ψ.t v * I) * ∏ v, (n / (|n| : ℝ) : ℂ) ^ ψ.n v := by
  rw [ψ.principal _ (by simpa) m, Finset.mul_sum, exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  have : v ((n : 𝓞 F) : F) = |(n : ℝ)| := by simp [← Int.norm_cast_real]
  rw [this, cpow_def_of_ne_zero (by simpa), ← ofReal_log (abs_nonneg _)]; simp

theorem isPrimitive (h : Admissible 𝔮 B ψ) : Known.IsPrimitive ψ := fun φ d e => by_contra fun ne => by
  have top : φ.𝔪 = ⊤ := (h.modulus ▸ 𝔮.isMaximal).out.2 _ ((Ideal.le_of_dvd d).lt_of_ne' ne)
  have lim := ((((Real.tendsto_log_comp_add_sub_log 2).comp (tendsto_atTop_add_const_right _ (-1)
    (tendsto_natCast_atTop_atTop.atTop_mul_const (pnorm_pos 𝔮)))).ofReal.mul_const (∑ v, φ.t v * I - ∑ v, ψ.t v * I)).cexp.eventually_ne (b₂ := -1) (by norm_num))
  obtain ⟨m, ne, one⟩ := (lim.and (eventually_ge_atTop 1)).exists
  obtain ⟨n, two, mem, eq⟩ : ∃ n : ℕ, (2 : ℝ) ≤ n ∧ (n : 𝓞 F) ∈ ψ.𝔪 ∧ (m * pnorm 𝔮 : ℝ) = n := ⟨m * pnorm 𝔮, by grw [← one, one_mul, two_le_pnorm 𝔮],
    by rw [h.modulus, Nat.cast_mul]; exact Ideal.mul_mem_left _ _ 𝔮.asIdeal.absNorm_mem, by simp⟩
  have key {n : ℤ} (z : n ≠ 0) (m : (n - 1 : 𝓞 F) ∈ ψ.𝔪) : exp (Real.log n * (∑ v, φ.t v * I - ∑ v, ψ.t v * I)) = n / (|n| : ℝ) := by
    have x := e _ (GaussianFoundations.Statement.Hecke.coprime_of_sub m)
    rw [hecke_int ψ z m, Fintype.prod_eq_single w₀ fun v n => by simp [h.even v n], h.odd,
      show Ideal.span {(n : 𝓞 F)} = .span {((|n| : ℤ) : 𝓞 F)} by obtain e | e := abs_choice n <;> simp [e], hecke_int φ (by simpa) (by simp [top])] at x
    rw [Int.cast_abs, abs_abs, Real.log_abs, ← ofReal_intCast |n|, Int.cast_abs, div_self (by simpa)] at x
    simpa [mul_sub, exp_sub, div_eq_iff, mul_comm (_ / _)] using x
  have x := key (n := 1 + n) (by positivity) (by simpa)
  have y := key (n := -(n - 1)) (by norm_cast at two; omega) (by simpa)
  simp only [Int.cast_add, Int.cast_neg, Int.cast_sub, Int.cast_one, Int.cast_natCast, Real.log_neg_eq_log, abs_neg] at x y
  rw [abs_of_pos (by linarith)] at x y
  rw [Function.comp, eq, ofReal_sub, sub_mul, exp_sub, show (n + -1 + 2 : ℝ) = 1 + n by ring, ← sub_eq_add_neg, x, y] at ne
  push_cast at ne
  rw [neg_div, div_self (ne_zero_of_re_pos (by simp; linarith)), div_self (ne_zero_of_re_pos (by rw [sub_re, natCast_re, one_re]; linarith))] at ne
  norm_num at ne

theorem exists_series_le (m : Moment b 2) : ∃ M ≥ 0, ∀ (ψ : Hecke F) L, Sums (fun 𝔫 => b 𝔫 * ψ.χ 𝔫) L → ∀ s : ℂ, 5 / 4 ≤ s.re → ‖L s‖ ≤ M := by
  obtain ⟨M, h⟩ := moment_iff.1 (m.of_le one_le_two) (5 / 4) (by norm_num)
  refine ⟨M, h.nonneg fun _ => by positivity, fun ψ L e s l => (e s (by linarith)).norm_le_of_bounded h fun 𝔫 => ?_⟩
  by_cases z : 𝔫 = ⊥
  · simp [z, ne_zero_of_re_pos (s := s) (by linarith)]
  have := one_le_absNorm z
  grw [norm_div, norm_mul, ψ.norm_le, mul_one, pow_one, norm_natCast_cpow_of_re_ne_zero _ (by linarith)]; gcongr

end Automorphic.Twists
