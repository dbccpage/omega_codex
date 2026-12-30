import Gln.GaussianModel.Foundations.Motives.ClassicalTheorems.Defs
import Gln.GaussianModel.Foundations.Integers.PrimeIntervals
import Gln.GaussianModel.Foundations.Hecke.LFunctions.PrimeSums

noncomputable section
namespace GaussianFoundations.Motives.Classic
open Finset Real Statement NumberField Integers Filter Topology

theorem coeff_rat {n : ℕ} (h : n ≠ 0) : (1 : Hecke ℚ).coeff n = 1 := by
  have norm (n : ℕ) : (Ideal.span {(n : 𝓞 ℚ)}).absNorm = n := by
    rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ _), Algebra.norm_algebraMap, RingOfIntegers.rank]; simp
  rw [Hecke.coeff, sum_eq_single_of_mem _ (Hecke.mem_ofNorm.2 (norm n)) fun 𝔞 m ne => (ne ?_).elim, Hecke.one_χ (by simpa)]
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, Ideal.span {(k : 𝓞 ℚ)} = 𝔞 := by
    let e := Rat.ringOfIntegersEquiv.symm
    refine ⟨(𝔞.comap e).absNorm, .trans ?_ (Ideal.map_comap_of_surjective e e.surjective 𝔞)⟩
    conv_rhs => rw [← Int.ideal_span_absNorm_eq_self (𝔞.comap e), Ideal.map_span, Set.image_singleton, map_natCast]
  rw [← Hecke.mem_ofNorm.1 m, norm]

theorem sum_primesLE (rh : (1 : Hecke ℚ).RiemannHypothesisForCharacter) : ∃ C > 0, ∀ m n : ℕ, m ≤ n →
    |∑ p ∈ n.primesLE, log p / p - ∑ p ∈ m.primesLE, log p / p - (log (n + 1) - log (m + 1))| ≤ C * exp (-log (m + 1) / 4) := by
  let θ (n : ℕ) := ∑ p ∈ n.primesLE, log p
  let u (n : ℕ) := exp (-log (n + 1) / 4)
  let e (n : ℕ) := ∑ p ∈ n.primesLE, log p / p - log (n + 1) - θ n / (n + 1)
  obtain ⟨C, C₀, near⟩ : ∃ C > 0, ∀ n, |θ n - n| + 1 ≤ C * u n * (n + 1) := by
    obtain ⟨C, h⟩ := Hecke.norm_sum_primes_le_of_riemannHypothesis (1 / 4) (by simp)
    replace h := h rh fun s k => k.unique Hecke.isPower_one
    generalize C * _ = C at h
    refine ⟨|C| + 1, by positivity, fun n => ?_⟩
    specialize h n
    rw [ite_eq_left Hecke.isPower_one, sum_congr rfl fun p m => by rw [coeff_rat (Nat.mem_primesLE.1 m).2.ne_zero, mul_one], ← Complex.ofReal_sum,
      ← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real] at h
    rw [mul_assoc, show u n * (n + 1) = (n + 1 : ℝ) ^ (1 / 2 + 1 / 4 : ℝ) by
      rw [show (1 / 2 + 1 / 4 : ℝ) = -1 / 4 + 1 by norm_num, rpow_add_one (by positivity), rpow_def_of_pos (by positivity)]; simp only [u]; ring_nf,
      add_one_mul]
    exact add_le_add (h.trans (by gcongr <;> simp [le_abs_self])) (one_le_rpow (by simp) (by positivity))
  have step (n) : |e (n + 1) - e n| ≤ 8 * C * (u n - u (n + 1)) := by
    obtain ⟨δ, eδ⟩ : ∃ δ, δ = log (n + 1 + 1) - log (n + 1) := ⟨_, rfl⟩
    have lo : 1 / (n + 1 + 1) ≤ δ := by
      rw [eδ, ← log_div (by positivity) (by positivity)]
      exact le_of_eq_of_le (by field_simp; ring) (one_sub_inv_le_log_of_pos (by positivity))
    have hi : δ ≤ 1 / (n + 1 + 1) + 1 / ((n + 1) * (n + 1 + 1)) := by
      rw [eδ, ← log_div (by positivity) (by positivity)]
      exact (log_le_sub_one_of_pos (by positivity)).trans_eq (by field_simp; ring)
    calc _ = |(θ (n + 1) - ↑(n + 1)) / ((n + 1) * (n + 1 + 1)) - (δ - 1 / (n + 1 + 1))| := by
          simp only [e, θ, eδ, Nat.primesLE_eq_filter_Icc_one, sum_filter, sum_Icc_succ_top (Nat.le_add_left 1 n)]
          congr 1; split <;> push_cast <;> field_simp <;> ring
      _ ≤ (|θ (n + 1) - ↑(n + 1)| + 1) / ((n + 1) * (n + 1 + 1)) := by
          grw [abs_sub, abs_div, abs_of_nonneg (sub_nonneg.2 lo), abs_of_pos (a := (_ * _ : ℝ)) (by positivity), add_div]; linarith
      _ ≤ 8 * C * (u (n + 1) * (1 / (n + 1 + 1) / 4)) := by
          have : 0 < u (n + 1) := exp_pos _
          grw [near]; push_cast; field_simp; linarith [n.cast_nonneg (α := ℝ)]
      _ ≤ _ := by
          rw [show u n = u (n + 1) * exp (δ / 4) by simp only [u, eδ, ← exp_add]; push_cast; ring_nf, ← mul_sub_one]
          gcongr _ * (_ * ?_); linarith [add_one_le_exp (δ / 4)]
  have ratio (n) : |θ n / (n + 1) - 1| ≤ C * u n := by
    grw [div_sub_one (by positivity), abs_div, abs_of_pos (a := (n + 1 : ℝ)) (by positivity), div_le_iff₀ (by positivity), ← near, ← sub_sub, abs_sub _ 1, abs_one]
  refine ⟨10 * C, by positivity, fun m n le => ?_⟩
  have : |e n - e m| ≤ 8 * C * (u m - u n) := by
    induction n, le using Nat.le_induction with
    | base => simp
    | succ n _ ih => linarith [step n, abs_sub_le (e (n + 1)) (e n) (e m)]
  have a := ratio m
  have b := ratio n
  have : 0 < C * u n := by positivity
  have : 0 < C * u m := by positivity
  simp only [abs_le, e, u] at *
  constructor <;> linarith

def below (a : ℝ) : Finset Nat.Primes := primesIn a 0

@[simp] theorem mem_below {a : ℝ} {p : Nat.Primes} : p ∈ below a ↔ log p < a := by simp [below, (log_prime_pos p).le]

theorem sum_Ico (rh : (1 : Hecke ℚ).RiemannHypothesisForCharacter) : ∃ C > 0, ∀ a b, a ≤ b → |∑ p ∈ primesIn (b - a) a, log p / p - (b - a)| ≤ C * exp (-a / 4) := by
  obtain ⟨C, C₀, h⟩ := sum_primesLE rh
  let n (a) := ⌈exp a⌉₊ - 1
  have en (a) : n a + 1 = ⌈exp a⌉₊ := Nat.sub_add_cancel (Nat.ceil_pos.2 (exp_pos a))
  have lo (a) : a ≤ log (n a + 1) := by rw [le_log_iff_exp_le (by positivity), ← Nat.cast_add_one, en]; exact Nat.le_ceil _
  have hi (a) : log (n a + 1) ≤ a + 4 * exp (-a / 4) := by
    have := pow_add_pow_le (exp_pos (-a / 4)).le zero_le_one four_ne_zero
    grw [add_one_le_exp (exp (-a / 4)), ← exp_nat_mul, ← exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ four_ne_zero] at this
    grw [log_le_iff_le_exp (by positivity), ← Nat.cast_add_one, en, Nat.ceil_lt_add_one (exp_pos a).le, exp_add, ← this]
    simp [mul_add, ← exp_add, add_comm]
  have sum (a) : ∑ p ∈ (n a).primesLE, log p / p = ∑ p ∈ below a, log p / p := by
    have (p : Nat.Primes) : p ∈ below a ↔ p.1 ≤ n a := by rw [← Nat.lt_add_one_iff, en, Nat.lt_ceil, mem_below, log_lt_iff_lt_exp (prime_pos p)]
    exact (sum_nbij (fun p : Nat.Primes => p.1) (fun p m => Nat.mem_primesLE.2 ⟨(this p).1 m, p.2⟩) Nat.Primes.coe_nat_injective.injOn
      (fun p m => ⟨⟨p, (Nat.mem_primesLE.1 m).2⟩, (this _).2 (Nat.mem_primesLE.1 m).1, rfl⟩) fun _ _ => rfl).symm
  refine ⟨C + 4, by positivity, fun a b le => ?_⟩
  have := (h (n a) (n b) (by unfold n; gcongr)).trans (show _ ≤ C * exp (-a / 4) by grw [← lo])
  rw [sum, sum, ← sum_sdiff_eq_sub fun p m => mem_below.2 ((mem_below.1 m).trans_le le),
    show below b \ below a = primesIn (b - a) a by ext; simp [and_comm]] at this
  have k : exp (-b / 4) ≤ exp (-a / 4) := by gcongr
  rw [abs_le] at this ⊢
  constructor <;> linarith [lo a, lo b, hi a, hi b]

theorem primeWeights (rh : (1 : Hecke ℚ).RiemannHypothesisForCharacter) : PrimeWeights := by
  obtain ⟨C, C₀, h⟩ := sum_Ico rh
  refine ⟨C + 2, by positivity, fun a b s le inner outer => ?_⟩
  obtain ⟨δ, δ₀, e⟩ : ∃ δ > 0, exp (-a / 4) = δ := ⟨_, exp_pos _, rfl⟩
  have mono {s t : Finset Nat.Primes} (h : s ⊆ t) := sum_le_sum_of_subset_of_nonneg h fun p _ _ => (weight_pos p).le
  rw [e, abs_le]
  constructor
  · obtain l | l := le_total b (a + δ)
    · linarith [sum_nonneg (s := s) fun p _ => (weight_pos p).le, mul_pos C₀ δ₀]
    linarith [abs_le.1 ((h _ _ l).trans (show _ ≤ C * δ by nth_rw 2 [← e]; gcongr; linarith)), @mono (primesIn (b - (a + δ)) (a + δ)) s
      fun p m => have ⟨_, _⟩ := mem_primesIn.1 m; inner p ⟨by linarith, by linarith⟩]
  · linarith [abs_le.1 (e ▸ h a (b + δ) (by linarith)), @mono s (primesIn (b + δ - a) a)
      fun p m => mem_primesIn.2 ⟨(outer p m).1, by linarith [(outer p m).2]⟩]

end GaussianFoundations.Motives.Classic
