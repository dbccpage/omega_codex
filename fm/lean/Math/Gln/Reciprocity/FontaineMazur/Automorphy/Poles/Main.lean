import Gln.Reciprocity.FontaineMazur.Automorphy.Poles.Cuspidality
import Gln.Reciprocity.FontaineMazur.Automorphy.WhittakerFunctions.Main
import Gln.Reciprocity.FontaineMazur.Automorphy.Eisenstein.Main

open Filter Topology Real

namespace FontaineMazurTheory.Automorphy

variable {K : Type} [Field K] [NumberField K] {n k : ℕ} {a : Place K → Fin n → ℂ}

namespace Poles

theorem exists_complexity_twist {c : ℕ} (hc : 0 < c) : ∃ D : ℕ, ∀ m, ∀ᶠ N : ℕ in divisible, ∀ β : Place K → Fin k → ℂ,
    HasComplexity (N ^ c) m β → ∀ t : ℝ, ∃ e > (0 : ℕ), HasComplexity (N ^ e) m (twist (t * Complex.I) β) ∧
      e * log N ≤ D * (log N + log (1 + |t|)) := by
  obtain ⟨d, d0, tw⟩ := exists_hasComplexity_twist K k
  refine ⟨c * d, fun m => ?_⟩
  filter_upwards [eventually_multiples ((tw m).filter_mono divisible_le_atTop), eventually_two_le] with N tw two β hβ t
  have one : (1 : ℝ) < N := mod_cast two
  obtain ⟨j, h₁, h₂⟩ := exists_nat_pow_near (x := 1 + |t|) (by simp) one
  refine ⟨c * (j + 1) * d, by positivity, ?_, ?_⟩
  · rw [pow_mul]
    refine tw _ (by positivity) (dvd_pow_self _ (by positivity)) β
      (hβ.mono (by positivity) (pow_dvd_pow _ (Nat.le_mul_of_pos_right _ j.succ_pos)) le_rfl) t ?_
    push_cast [Nat.succ_eq_add_one]
    linarith [pow_le_pow_right₀ one.le (Nat.le_mul_of_pos_left (j + 1) hc)]
  · grw [← h₁, log_pow]; push_cast; linarith

theorem eventually_smallSums {I : Type} [Finite I] [Nonempty I] {rank : I → ℕ} {τ : ∀ i, Place K → Fin (rank i) → ℂ}
    (h : ∀ i, IsAuxiliary k a (τ i)) (sep : ∀ᶠ v in cofinite, Separates τ v) (irr : IsIrreducible a) (not : ¬IsCuspidal a) :
    ∀ᶠ c : ℕ in atTop, ∀ p : ℕ → ℕ, (∀ N, (p N).Prime) → (∀ N ≥ 2, N ^ c < p N ∧ p N ≤ N ^ (c + 1)) →
      SmallSums (fun N => off (N * p N) a) k := by
  obtain ⟨i⟩ := ‹Nonempty I›
  filter_upwards [not_isPole h sep irr not, eventually_gt_atTop 0] with c₁ none c0 p prime size c hc
  obtain ⟨C, bound⟩ := (h i).exists_bound
  obtain ⟨D, tw⟩ := exists_complexity_twist (K := K) (k := k) hc
  refine ⟨6 * C * (D + c₁ + 1) + 1, fun α hα B => ?_⟩
  obtain ⟨r, hr⟩ := exists_nat_ge (2 * B + 20 : ℝ)
  have B0 := B.cast_nonneg (α := ℝ)
  obtain ⟨m₀, bound⟩ := bound r (by linarith)
  obtain ⟨m, none, hm⟩ := ((none (3 * r) (by linarith)).and (eventually_ge_atTop m₀)).exists
  obtain ⟨A, A0, move⟩ := exists_norm_shiftSum_le hα (r := r) (R := 3 * r) (by linarith) (by linarith) (C * (3 * r) * D)
  refine ⟨m, ?_⟩
  filter_upwards [none, bound, tw m, eventually_two_le, eventually_le_log (log A)] with N none bound tw two large β hβ x hx
  obtain ⟨lt, le⟩ := size N two
  obtain ⟨M, M0, bound⟩ := bound _ (prime N) (not_dvd_of_pow_lt two c0 lt)
  have bd := (bounded_tensor (h i).system hβ).mul (p N)
  rw [off_pow_mul hc] at bd
  rw [smoothSum_eq hα, tensor_off]
  refine (move (M := N * exp (C * (3 * r) * (D + c₁ + 1) * log N)) (M' := M * exp (C * (3 * r) * (D + c₁ + 1) * log N))
    bd.absSumLEExp_coefficient (fun t => ?_) x).trans ?_
  · obtain ⟨e, he, hβ, small⟩ := tw β hβ t
    obtain ⟨F, hF, h₁, h₂⟩ := bound e he _ (hβ.mono (by positivity) dvd_rfl hm) (none e he _ hβ _ (prime N) lt)
    have key : exp (C * (3 * r) * (e * log N + log (p N))) ≤
        exp (C * (3 * r) * (D + c₁ + 1) * log N) * (1 + |t|) ^ (C * (3 * r) * D) := by
      rw [← exp_log (x := 1 + |t|) (by positivity), ← exp_nat_mul, ← exp_add, exp_le_exp]
      grw [small, log_le_log (Nat.cast_pos.2 (prime N).pos) (mod_cast le : (p N : ℝ) ≤ N ^ (c₁ + 1)), log_pow]
      push_cast; linarith
    refine ⟨F, ⟨hF.1, fun s hs k => ?_⟩, by grw [h₁, key, ← mul_assoc], fun y hy => by grw [h₂ y hy, key, ← mul_assoc]⟩
    rw [hF.2 s hs k, euler_twist, bd.dirichlet_eq (by simp; linarith)]
  · have x0 : 0 ≤ x := le_trans (by positivity) hx
    have L0 := log_natCast_nonneg N
    rw [← log_le_iff_le_exp (by positivity), log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_exp, log_exp]
    push_cast at hx
    linarith [mul_le_mul_of_nonneg_left hx (r.cast_nonneg (α := ℝ)), mul_le_mul_of_nonneg_left hr x0,
      mul_le_mul_of_nonneg_left hr L0, mul_nonneg B0 L0]

end Poles

open Poles in
theorem exists_smallSums (aux : HasAuxiliaryForms K) (ha : IsUnitary a) (irr : IsIrreducible a) {θ : ℝ} (hθ : 0 < θ)
    (h : ∀ j > 0, SmallPairing a j θ) (not : ¬IsCuspidal a) (k₀ : ℕ) :
    ∃ p : ℕ → ℕ, (∀ N, (p N).Prime) ∧ (∃ c : ℕ, ∀ N ≥ 2, p N ≤ N ^ c) ∧
      ∀ k ∈ Set.Icc 1 k₀, SmallSums (fun N => off (N * p N) a) k := by
  obtain ⟨I, _, _, rank, τ, hτ, sep⟩ := exists_separating aux (max (k₀ + 1) ⌈4 / θ⌉₊)
  have auxiliary (k) (hk : k ∈ Set.Icc 1 k₀) (i) : IsAuxiliary k a (τ i) := by
    obtain ⟨large, unit, cusp⟩ := hτ i
    rw [max_le_iff, Nat.ceil_le, div_le_iff₀' hθ] at large
    obtain ⟨k₁, k₂⟩ := hk
    exact ⟨ha, k₁, by omega, unit, cusp, (h _ (by omega)).smallSums ha (by linarith [large.2]),
      (cusp.smallPairing unit k₁ (by omega) two_pos).smallSums unit (by simpa),
      (h _ (by omega)).smallDoubleSums ha k₁ large.2⟩
  obtain ⟨c, hc⟩ := ((eventually_all_finite (Set.finite_Icc 1 k₀)).2 fun k hk =>
    eventually_smallSums (auxiliary k hk) sep irr not).exists
  choose p prime size using fun N : ℕ => Nat.exists_prime_lt_and_le_two_mul (max N 2 ^ c) (by positivity)
  have size (N) (hN : N ≥ 2) : N ^ c < p N ∧ p N ≤ N ^ (c + 1) := by
    have := size N
    rw [max_eq_left hN] at this
    exact ⟨this.1, this.2.trans (by rw [pow_succ']; gcongr)⟩
  exact ⟨p, prime, ⟨_, fun N hN => (size N hN).2⟩, fun k hk => hc k hk p prime size⟩

end FontaineMazurTheory.Automorphy
