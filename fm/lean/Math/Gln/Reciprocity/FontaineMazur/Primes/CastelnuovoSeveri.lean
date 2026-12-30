import Gln.GaussianModel.AbcAndZeta.Zeta.CastelnuovoSeveri
later_mathlib

open Function Filter Set Discrete CatZeroCone NumberField ModP FiltrationCone HeightUpperBound
  DigitProfile Real ExplicitFormula

namespace FontaineMazurTheory.Primes

theorem exists_prime_castelnuovoSeveri (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    [Fact (IsSquare (-1 : L))] (q₀ : ℕ) : ∃ q > q₀, q.Prime ∧ ∃ Q : ℕ, (2 * q : ℝ) ^ 2 ≤ Q ∧
    CastelnuovoSeveri (fun σ : Gal(L/ℚ) => LSeries.roughPart Q (frobeniusVonMangoldt L σ)) q := by
  classical
  obtain ⟨A⟩ := (AdelicModel.nonempty L).map FiltrationCone.mk
  obtain ⟨𝔮, above⟩ := PadicPoint.exists_lt_p L q₀
  have hq : (2 : ℝ) ≤ 𝔮.p := mod_cast 𝔮.prime.out.two_le
  obtain ⟨C, hC, upper⟩ := Ladder.exists_nearHeightLEOn_windowProfile A Gal(L/ℚ) hq
  obtain ⟨w₀, upper⟩ := eventually_atTop.1 upper
  obtain ⟨ω, Q, le_Q, hQ⟩ := Ladder.exists_isLargePrime A 𝔮
  have log_pos := hQ.prime.log_pos
  have one_le := one_le_two.trans hq
  obtain ⟨K, hK, below⟩ :=
    Ladder.exists_le_two_pow_and_log_le (A := 4 * log Q) one_le (by positivity) (w₀ + Q)
  set d := Fintype.card Gal(L/ℚ)
  let C' := 2 * (17 / 16 * (𝔮.p - 1) * log Q + d)
  have hC' : 0 < C' := by positivity [sub_pos.2 (one_lt_two.trans_le hq)]
  refine ⟨𝔮.p, above, 𝔮.prime.out, Q, mod_cast le_Q, d * (C * (K + 3) + C' * 2), by positivity,
    fun N T h => ?_⟩
  obtain ⟨w, le_w, wide, rate⟩ := below T
  let a := 4 * log Q * (w + 1) ^ 2
  have Q_le : Q ≤ 2 ^ w := le_trans (by omega) w.lt_two_pow_self.le
  refine Ladder.primeSideLEDegrees_of_nat (one_lt_two.trans_le hq) a fun n large => ?_
  let M := ∑ i, n i
  let r := 2 * M * (w + 1) ^ 2
  let z := (r + 1) * log Q + M / d * log 𝔮.p
  rw [← Nat.cast_sum] at large
  have n_le (i) : n i ≤ M := Finset.single_le_sum (by simp) (Finset.mem_univ i)
  have n_pos (i) : (0 : ℝ) < n i := (exp_pos _).trans_le (large i)
  have M_pos (i) : (0 : ℝ) < M := (n_pos i).trans_le (mod_cast n_le i)
  have one_lt (i) : 1 < n i :=
    mod_cast (one_lt_exp_iff.2 (by positivity [n_pos i, M_pos i])).trans_le (large i)
  have le_ratio (i) : w ^ 2 ≤ z / n i := (le_div_iff₀ (n_pos i)).2 <|
    calc (w : ℝ) ^ 2 * n i ≤ r := mod_cast by grw [n_le i]; grind
      _ ≤ z := hQ.le_size r M
  have ratio_le (i) : z / n i ≤ a * (M / n i) := by
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right (n_pos i)]
    calc z ≤ 2 * r * log Q := hQ.size_le (by grind [n_le i, one_lt i])
      _ = a * M := by push_cast [r, a]; ring
  obtain ⟨γ, _, _, heights⟩ := upper w (by omega) T le_ratio fun i => by grw [ratio_le, large i]
  let size (i) := T.scale i * n i ^ 2
  let loss := ∑ i, size i * T.rate i
  have errors (i) : C * (size i * log (z / n i)) + C' * size i ≤
      (C * K + C' * 2) * (size i * T.rate i) + C * (size i * log (M / n i)) := by
    have ⟨s_pos, n_pos, M_pos⟩ := And.intro (T.scale_pos i) (And.intro (n_pos i) (M_pos i))
    have log_le : log (z / n i) ≤ K * T.rate i + log (M / n i) := by
      grw [ratio_le, log_mul (by positivity) (by positivity), rate i]
    linear_combination C * size i * log_le + C' * size i * T.one_le_two_mul_rate one_le i
  have small : ∑ i, size i * log (M / n i) ≤ 3 * loss := by
    simpa [M] using T.sum_mul_log_div_le one_le n_pos
  let mainTerm := degreeProduct (T.trapezoidSum (n ·))
  calc primeSide (LSeries.roughPart Q <| frobeniusVonMangoldt L ·) (T.trapezoidSum (n · - 1))
    _ ≤ mainTerm + d * ∑ i, (C * (size i * log (z / n i)) + C' * size i) :=
        T.primeSide_le_of_nearHeightLEOn hQ wide Q_le one_lt le_rfl rfl heights
    _ ≤ mainTerm + d * ((C * K + C' * 2) * loss + C * (3 * loss)) := by
        grw [errors, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, small]
    _ = mainTerm + d * (C * (K + 3) + C' * 2) * loss := by ring

end FontaineMazurTheory.Primes
