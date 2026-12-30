import Gln.Reciprocity.FontaineMazur.Fibres.FirstVariation.EnergyDerivative
import Gln.Reciprocity.FontaineMazur.Fibres.FirstVariation.Normalisation

open Finset Real Filter

namespace FontaineMazurTheory.Fibres

theorem eventually_blockParameters (C₁ : ℕ) {C : ℕ} (one_le : 1 ≤ C) : ∀ᶠ N : ℕ in atTop, 1 ≤ log N ∧
    ∀ γ : ℝ, 2 ≤ γ → γ ≤ N → ∃ Γ, BlockParameters C₁ C N γ (N ^ 6) Γ ((6 * (32 * C₁ + 220) : ℕ) * log N) ∧
      (2 * N * Γ) ^ 2 * (10000 * C * ((N ^ 6 : ℕ) : ℝ)⁻¹) ≤ 1 / N := by
  obtain ⟨B, hB, spread⟩ := exists_spread
  have ev (c : ℝ) : ∀ᶠ N : ℕ in atTop, c ≤ N := tendsto_natCast_atTop_atTop.eventually_ge_atTop c
  filter_upwards [ev (100 * C), ev B, ev (120 ^ 2 * 10000 * C ^ 3)] with N e₁ e₂ e₃
  have hC : (1 : ℝ) ≤ C := mod_cast one_le
  have N1 : (1 : ℝ) ≤ N := by linarith
  have pos : (0 : ℝ) < N := by linarith
  have l : 1 ≤ log N := (le_log_iff_exp_le pos).2 (by linarith [exp_one_lt_d9])
  have p₁ : (N : ℝ) ≤ N ^ 6 := le_self_pow₀ N1 (by norm_num)
  have p₂ : (N : ℝ) ^ 2 ≤ N ^ 6 := pow_le_pow_right₀ N1 (by norm_num)
  have far {k : ℕ} (hk : k ≤ 32 * C₁ + 220) : ((N : ℝ) ^ 6) ^ k ≤ exp ((6 * (32 * C₁ + 220) : ℕ) * log N) := by
    rw [exp_nat_mul, exp_log pos, pow_mul]
    exact pow_le_pow_right₀ (N1.trans p₁) hk
  refine ⟨l, fun γ hγ le => ?_⟩
  have up : 30 * C * (γ + log N) ≤ 60 * C * N := by nlinarith [log_le_sub_one_of_pos pos]
  refine ⟨30 * C * (γ + log N), ⟨?_, ?_, ?_, by nlinarith, ?_, ?_, ?_⟩, ?_⟩ <;> rw [Nat.cast_pow]
  · nlinarith only [p₂, e₁, hC]
  · rw [mul_inv_le_iff₀ (by positivity)]; linarith
  · simp only [log_pow, log_inv]; push_cast; nlinarith only [hC, hγ]
  · nlinarith only [p₂, e₁, pos, up]
  · refine spread (by positivity) (le_trans ?_ (far (k := 220) (by omega)))
    calc _ ≤ ((N : ℝ) ^ 6 / (((N : ℝ) ^ 6)⁻¹ ^ 5) ^ 2) ^ 20 := by gcongr; linarith
      _ = _ := by field_simp
  · exact far (by omega)
  · calc _ ≤ (2 * N * (60 * C * N)) ^ 2 * (10000 * C * ((N : ℝ) ^ 6)⁻¹) := by gcongr (_ * ?_) ^ 2 * _
      _ = 120 ^ 2 * 10000 * C ^ 3 / N ^ 2 := by field_simp; ring
      _ ≤ N / N ^ 2 := by gcongr
      _ = _ := by field_simp

theorem hasVariation_of_hasWindows (C₁ C : ℕ) (one_le : 1 ≤ C) : ∃ C' : ℕ, ∀ {Λ : DepthSpace} {K : Type}
    [Fintype K] [Group K] {P : PrimeDepths Λ} {bad : Finset ℕ} {law : ℕ → K → ℝ} {V : PlaceDepths P bad law}
    {S W Q : Bundle Λ} [W.IsNeutral] {γ : ℝ}, S.dim = 1 → W.dim = 1 → Tensor S W Q → 2 ≤ γ →
    (∀ p ∈ bad, (p : ℝ) ≤ γ) → HasFibres V W C₁ γ → HasWindows V S C γ → HasVariation V W C' γ := by
  obtain ⟨a, large⟩ := (eventually_blockParameters C₁ one_le).exists_forall_of_atTop
  have hk : 2 ≤ 6 * (32 * C₁ + 220) := by omega
  generalize 6 * (32 * C₁ + 220) = k at large hk
  refine ⟨(a + 2) * (k + 3), fun {Λ K _ _ P bad law V S W Q _ γ} dimS dim τ hγ bad_le fib win => ?_⟩
  intro b M z w hb hM size bounded ht y hy
  have M2 := hγ.trans hM
  have pos : 0 < M := by linarith
  obtain ⟨N, aN, MN, NM⟩ : ∃ N : ℕ, a ≤ N ∧ M ≤ N ∧ N ≤ M ^ (a + 2) := by
    refine ⟨2 ^ a * ⌈M⌉₊, Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ (Nat.ceil_pos.2 pos)),
      (Nat.le_ceil M).trans (mod_cast Nat.le_mul_of_pos_left _ (by positivity)), ?_⟩
    rw [pow_add]
    push_cast
    gcongr
    nlinarith [Nat.ceil_lt_add_one pos.le]
  have N0 := pos.trans_le MN
  obtain ⟨l, par⟩ := large N aN
  obtain ⟨Γ, par, error⟩ := par γ hγ (hM.trans MN)
  have Γ0 : 0 < Γ := by linarith [par.log_le]
  have hy' : y ∈ Set.Icc (-log N) 0 := ⟨by linarith [hy.1, log_le_log pos MN], hy.2⟩
  have good (p) (mem : p ∈ bad) : log p < k * log N := by
    refine lt_of_le_of_lt ?_ (lt_mul_of_one_lt_left (by linarith) (mod_cast hk))
    rw [le_log_iff_exp_le N0]
    rcases p.eq_zero_or_pos with rfl | p0
    · simp only [Nat.cast_zero, log_zero, exp_zero]; linarith
    · rw [exp_log (mod_cast p0)]; linarith [bad_le p mem]
  obtain ⟨b', y', v, v', c, z₁, z₂, w', le, H⟩ := par.exists_block (w := w) one_le fib win dimS dim (by linarith)
    (hM.trans MN) good hb (size.mono hb.le pos MN) (fun κ => (bounded κ).mono MN) (fun κ => (ht κ).mono (by gcongr)) hy'
  have key := fun a => H.sum_abs_le τ (a := a)
  generalize (v' - v) / ((N ^ 6 : ℕ) : ℝ)⁻¹ ^ 2 = g at key
  have D0 : 0 < (2 * N * Γ) ^ 2 := by positivity
  generalize (2 * N * Γ) ^ 2 = D at key error D0
  refine ⟨D * g - c, fun X hX => ?_⟩
  obtain ⟨x, rfl⟩ : ∃ x, exp x = X := ⟨_, exp_log (lt_of_lt_of_le (by positivity) hX)⟩
  have hx : (k + 3 : ℕ) * log N ≤ x := by
    rw [← exp_le_exp, exp_nat_mul, exp_log N0]
    exact le_trans (by rw [pow_mul]; gcongr) hX
  specialize key x (by push_cast at hx; linarith [hy'.1])
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left key D0.le).trans (error.trans (one_div_le_one_div_of_le pos MN)))
  rw [mul_sum, ← exp_add]
  refine (sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => by positivity).trans_eq
    (sum_congr rfl fun p _ => ?_)
  · have := Primes.mem_between_exp.1 hp
    exact mem_primesIn.2 ⟨this.1, this.2.1, by linarith⟩
  · rw [div_sub' D0.ne', abs_div, abs_of_pos D0, sub_sub_eq_add_sub]
    field_simp

end FontaineMazurTheory.Fibres
