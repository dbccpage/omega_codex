import Gln.Reciprocity.FontaineMazur.WeilPairing.NullDivisors.OddIntegerSums
import Gln.ForMathlib.NumberTheory.PrimeNumberTheorem.WienerIkehara

open Real Finset Filter Topology DirichletCharacter
open ArithmeticFunction (moebius)

namespace FontaineMazurTheory.Weil

theorem abs_moebius_real_le (n : ℕ) : |(moebius n : ℝ)| ≤ 1 :=
  mod_cast ArithmeticFunction.abs_moebius_le_one

private theorem tendsto_mean {c : ℝ} (hc : |c| ≤ 1) : Tendsto (fun N : ℕ =>
    (∑ n ∈ Ioc 0 N, (oddOne n + c * (oddOne n * moebius n))) / N) atTop (𝓝 2⁻¹) := by
  let L := LFunctionTrivChar₁ 2
  have diff : Differentiable ℂ L := differentiable_LFunctionTrivChar₁ 2
  have one : L 1 = 2⁻¹ := by norm_num [L, Nat.prime_two.primeFactors]
  have off {s : ℂ} (h : s ≠ 1) : L s = (s - 1) * LFunctionTrivChar 2 s := Function.update_of_ne h ..
  have le (n : ℕ) : |c * moebius n| ≤ 1 := by
    grw [abs_mul, hc, abs_moebius_real_le, one_mul]
  have h := Science.PrimeNumberTheorem.wiener_ikehara (A := 2⁻¹) (C := 2)
    (f := fun n => oddOne n + c * (oddOne n * moebius n))
    (G := fun s => dslope L 1 s + c * (s - 1) / L s)
    (fun n => by nlinarith [oddOne_nonneg n, abs_le.1 (le n)]) two_pos
    (fun N => (sum_le_card_nsmul _ _ 2 fun n _ => by
      nlinarith [oddOne_nonneg n, oddOne_le_one n, abs_le.1 (le n)]).trans (by simp [mul_comm]))
    ?_ ?_
  · simpa [Function.comp_def, ← Icc_add_one_left_eq_Ioc] using h.comp tendsto_natCast_atTop_atTop
  · refine (((continuousOn_dslope univ_mem).2 ⟨diff.continuous.continuousOn, diff 1⟩).mono
      (Set.subset_univ _)).add (.div (by fun_prop) diff.continuous.continuousOn fun s hs => ?_)
    obtain rfl | ne := eq_or_ne s 1
    · simp [one]
    · exact off ne ▸ mul_ne_zero (sub_ne_zero.2 ne) (LFunction_ne_zero_of_one_le_re _ (.inr ne) hs)
  · intro s hs
    have ne : s ≠ 1 := by rintro rfl; simp at hs
    let χ : DirichletCharacter ℂ 2 := 1
    have inv := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
    have sum := LSeries_add (LSeriesSummable_of_one_lt_re χ hs)
      ((LSeriesSummable_mul χ (ArithmeticFunction.LSeriesSummable_moebius_iff.2 hs)).smul c)
    rw [LSeries_smul, eq_inv_of_mul_eq_one_right inv] at sum
    push_cast [ofReal_oddOne]
    refine .trans ?_ (congrArg (· - _) sum.symm)
    rw [dslope_of_ne _ ne, slope_def_field, one, off ne, LFunctionTrivChar, LFunction_eq_LSeries χ hs]
    field [sub_ne_zero.2 ne, left_ne_zero_of_mul_eq_one inv]

theorem tendsto_mean_odd_moebius :
    Tendsto (fun N : ℕ => (∑ n ∈ Ioc 0 N, oddOne n * moebius n) / N) atTop (𝓝 0) := by
  simpa [sum_add_distrib, add_div] using
    (tendsto_mean (c := 1) (by simp)).sub (tendsto_mean (c := 0) (by simp))

theorem eventually_abs_sum_odd_moebius_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ m ≤ N, |∑ n ∈ Ioc 0 m, oddOne n * moebius n| ≤ ε * N := by
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 tendsto_mean_odd_moebius ε hε
  have far := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hε
  filter_upwards [(Set.finite_Iic M).eventually_all.2 fun m _ =>
    far.eventually_ge_atTop |∑ n ∈ Ioc 0 m, oddOne n * moebius n|] with N hN m hm
  obtain le | lt := le_or_gt m M
  · exact hN m le
  have h := (hM m lt.le).le
  rw [dist_zero_right, norm_div, Real.norm_natCast, div_le_iff₀ (Nat.cast_pos.2 (by omega))] at h
  exact h.trans (by gcongr)

theorem VariationLE.abs_sum_mul_le {B C M : ℝ} {φ : ℝ → ℝ} (hφ : VariationLE C φ)
    (hB : ∀ u, |φ u| ≤ B) {c x : ℕ → ℝ} (hx : Monotone x) {N : ℕ}
    (hc : ∀ m ≤ N, |∑ n ∈ Ioc 0 m, c n| ≤ M) : |∑ n ∈ Ioc 0 N, c n * φ (x n)| ≤ M * (C + B) := by
  obtain ⟨V, mem, hV⟩ := hφ
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hc N le_rfl)
  have main (m) (hm : m ≤ N) :
      |∑ n ∈ Ioc 0 m, c n * φ (x n) - (∑ n ∈ Ioc 0 m, c n) * φ (x m)| ≤ M * V (x m) := by
    induction m with
    | zero => simpa using mul_nonneg M0 (mem _).1
    | succ m ih =>
      have step := mul_le_mul (hc m (by omega)) (hV _ _ (hx m.le_succ)) (abs_nonneg _) M0
      have ih := ih (by omega)
      rw [← abs_mul] at step
      simp only [sum_Ioc_succ_top m.zero_le, abs_le] at step ih ⊢
      constructor <;> linarith
  have last := mul_le_mul (hc N le_rfl) (hB (x N)) (abs_nonneg _) M0
  rw [← abs_mul] at last
  linarith [(abs_sub_abs_le_abs_sub _ _).trans (main N le_rfl),
    mul_le_mul_of_nonneg_left (mem (x N)).2 M0]

theorem sum_sum_moebius_mul {G : ℕ → ℝ} {N : ℕ} (hG : ∀ k, N < k → G k = 0) :
    ∑ n ∈ Ioc 0 N, ∑ m ∈ Ioc 0 N, moebius n * G (n * m) = G 1 := by
  have pick (a : ℝ) {j} (pos : 0 < j) : (∑ k ∈ Ioc 0 N, if j = k then a * G k else 0) = a * G j := by
    simp +contextual [pos, hG]
  calc _ = ∑ x ∈ Ioc 0 N ×ˢ Ioc 0 N, ∑ k ∈ Ioc 0 N,
        if x.1 * x.2 = k then moebius x.1 * G k else 0 := by
        rw [sum_product]
        exact sum_congr rfl fun n hn => sum_congr rfl fun m hm =>
          (pick _ (mul_pos (mem_Ioc.1 hn).1 (mem_Ioc.1 hm).1)).symm
    _ = ∑ k ∈ Ioc 0 N, if 1 = k then 1 * G k else 0 := by
        rw [sum_comm]
        refine sum_congr rfl fun k hk => ?_
        have one := congrArg (· k) (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
        simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.intCoe_apply,
          ArithmeticFunction.one_apply] at one
        rw [← sum_filter, ← Nat.divisorsAntidiagonal_eq_prod_filter_of_le (mem_Ioc.1 hk).1.ne'
          (mem_Ioc.1 hk).2, ← sum_mul, Nat.sum_divisorsAntidiagonal fun n _ => (moebius n : ℝ), one]
        grind
    _ = G 1 := by rw [pick 1 one_pos, one_mul]

end FontaineMazurTheory.Weil
