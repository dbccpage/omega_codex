import Gln.GaussianModel.Foundations.SlidingFunctions.MaximumPrinciple.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.MaximumPrinciple.Shifts

namespace GaussianFoundations.SlidingFunctions.Max
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real Matrix
open Integers (PrimePlace placesOver window HoldsForMostPlaces most)
variable {L : Lin} [World L] {ℓ : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  (T : Tower D Z) (c : Lead R) {M : Coefs ℓ} (B : Frame M) [Averaging L] [Scrambling c]

theorem noSpikes (h : M.IsIntegral M.f) (max : Maximum T c B) : TraceLocalUpperBound T M := by
  obtain ⟨N, max, escape, small, N0, slack⟩ := (max.out.and <| (exists_escape c (8 * B.top)).and <| (err_small c (8 * B.top) (ε := 1 / 4) (by norm_num)).and <|
    (eventually_gt_atTop 0).and (eventually_ge_atTop M.slack)).exists
  obtain ⟨C, hC⟩ := ae_small T h
  have e0 := err_pos c N0
  have q0 := pow_pos' ℓ N
  obtain ⟨δ, δ0, δ1, δ2⟩ : ∃ δ > 0, δ ≤ err c N / 2 ∧ δ ≤ ((ℓ : ℝ) ^ N)⁻¹ / 2 := ⟨_, by positivity, min_le_left _ _, min_le_right _ _⟩
  refine ⟨δ, δ0, ?_⟩
  have q1 := inv_le_one_of_one_le₀ (one_le_pow₀ (n := N) ((Nat.one_le_cast (α := ℝ)).2 (Fact.out : ℓ.Prime).pos))
  have δ3 : δ < 1 := by linarith
  have s := tendsto_atTop_add_const_right _ (-1) tendsto_log_primes
  have t := tendsto_nat_ceil_atTop.comp tendsto_log_primes
  filter_upwards [hC, t.eventually (eventually_high one_pos 3), t.eventually_ge_atTop (10 * N), t.eventually (rounding_small ℓ C (inv_pos.2 q0)),
    s.eventually ((Integers.most_iff.2 (most_int T h) 1).eventually_le_const (ENNReal.ofReal_pos.2 δ0)),
    s.eventually ((PrimeWeights.tendsto_window D zero_le_one).eventually_const_le ((ENNReal.ofReal_lt_ofReal_iff one_pos).2 δ3))]
    with p ⟨good, hC⟩ high big round few full
  simp only [Function.comp, ← sub_eq_add_neg] at high big round few full
  set n := ⌈log p⌉₊ ^ 2
  have n10 : 10 * N ≤ n := big.trans (Nat.le_self_pow two_ne_zero _)
  have l : N + M.slack ≤ n := by omega
  have n0 := pow_pos' ℓ n
  filter_upwards [hC, max n n10 0 p 1 good (le_trans high (by push_cast; linarith [Nat.ceil_lt_add_one (Integers.log_prime_pos p).le]))] with v hC max
  obtain ⟨a, max⟩ := max.exists
  obtain ⟨int, le⟩ := hC 0
  simp only [Nat.cast_one, one_mul, pow_one] at max
  generalize M.int M.f 0 (T.galois (T.θ (p, v))) = F at int le ⊢
  replace le : 1 / ℓ ^ n * |(F : ℝ)| ≤ ((ℓ : ℝ) ^ N)⁻¹ := by
    grw [le, ← round, one_div_mul_eq_div, ← Nat.le_ceil, exp_nat_mul, exp_log (Integers.prime_pos p)]
  by_contra! lt
  have F0 : (F : ℝ) ≠ 0 := fun e => lt.not_ge (by simpa [e] using full)
  set z := Z.real (log p - 1)
  obtain ⟨u, S, -, du, u1, out⟩ := escape (δ := 0) (S := ∅) (BesselInequality.isPairing_response v a (T.norm_box_le c B N0 l .zero 0 z))
    (M.ample N0 l 0 (T.galois (T.θ (p, v)))) fun _ _ _ => rfl
  let b (x) := ⌊ℓ ^ n * (u x / F)⌋
  have fb : Finitary b := .map ⟨S, du⟩ fun t : ℝ => ⌊ℓ ^ n * (t / F)⌋
  have near (x) : |b x / ℓ ^ n * F - u x| ≤ ((ℓ : ℝ) ^ N)⁻¹ := by
    grw [← le, ← abs_floor_div_sub_le n0 (u x / F), ← abs_mul, sub_mul, div_mul_cancel₀ _ F0]
  set τ := R.gate (push 0 n (b · • vec T M.f 1))
  have hidden := out (τ • T.natural c M N n 0 0 (T.θ (p, v))) ((in_neutral_aut τ).2 (T.neutral_natural c _ _ _ _ _))
    (by simpa only [Pi.zero_apply, zero_add] using d2_push_le c (z := 1) N0 l (by rwa [mul_one]) fb ⟨S, du⟩ near)
  have still := d2_box_le (τ := τ) (t := 0) (z := z) (T.marked_main c B N0 l .zero) e0.le
    (P := fun ω => M.form 0 (T.galois (T.θ ω)) ⬝ᵥ M.f = M.int M.f 0 (T.galois (T.θ ω)) ∧ |(M.int M.f 0 (T.galois (T.θ ω)) : ℝ)| < δ * |(F : ℝ)|)
    (by
      simp only [not_and_or, not_lt, ofPred_or, z, Z.pos_real]
      grw [measure_union_le, few, lt, ← ENNReal.ofReal_add δ0.le δ0.le]; gcongr; linarith)
    fun ω ⟨int, lt⟩ _ => d2_push_le c (σ := 0) N0 l (by simpa [z, Box.map_real] using int) fb (.const 0) fun x => by
      have : |b x / ℓ ^ n * (F : ℝ)| ≤ 2 := by
        linarith [abs_sub_abs_le_abs_sub (b x / ℓ ^ n * (F : ℝ)) (u x), near x, u1 x]
      rw [abs_mul] at this
      grw [Pi.zero_apply, sub_zero, abs_mul, lt, mul_left_comm, this]; linarith
  have := BesselInequality.response_le_moved v a τ (T.box c B N n 0 0 z) (T.natural c M N n 0 0 (T.θ (p, v)))
  grw [T.norm_natural_le, rampDist_le_l2Dist, still] at this
  · linarith
  · simp

end GaussianFoundations.SlidingFunctions.Max
