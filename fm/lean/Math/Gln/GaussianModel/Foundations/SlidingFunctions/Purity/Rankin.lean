import Gln.GaussianModel.Foundations.SlidingFunctions.Purity.Mean

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Rankin
open Filter Topology Real
open Integers (primesIn mem_primesIn eventually_primesIn weight_pos tendsto_log_prime)
variable {a b : Nat.Primes → ℝ} {β γ : ℝ}

def Cancels (a : Nat.Primes → ℝ) : Prop := ∀ ξ c : ℕ → ℝ, Tendsto ξ atTop atTop →
  (∀ B, ∃ C, ∀ i, ∀ p : Nat.Primes, |log p - ξ i| ≤ B → |c i * a p| ≤ C) → ∀ (len) (g : ℝ → ℝ), Continuous g →
    Tendsto (fun i => ∑ p ∈ primesIn len (ξ i), log p / p * (c i * a p * g (log p - ξ i))) atTop (𝓝 0)

def Grows (a : Nat.Primes → ℝ) (β : ℝ) : Prop := ∃ C ≥ 0, ∀ p, |a p| ≤ C * exp (β * log p)

theorem grows_of_eventually {C : ℝ} (h : ∀ᶠ p in cofinite, |a p| ≤ C * exp (β * log p)) : Grows a β := by
  obtain ⟨B, k⟩ := (isBoundedUnder_of_eventually_le (h.mono fun p k => (div_le_iff₀ (exp_pos _)).2 k)).bddAbove_range_of_cofinite
  exact ⟨|B|, abs_nonneg _, fun p => (div_le_iff₀ (exp_pos _)).1 ((k ⟨p, rfl⟩).trans (le_abs_self _))⟩

theorem Grows.window (h : Grows a β) (B) : ∃ C, ∀ ξ, ∀ p : Nat.Primes, |log p - ξ| ≤ B → |exp (-β * ξ) * a p| ≤ C := by
  obtain ⟨C, pos, h⟩ := h
  refine ⟨C * exp (|β| * B), fun ξ p l => ?_⟩
  grw [abs_mul, abs_exp, h p, mul_left_comm, ← exp_add, ← l, ← abs_mul, ← le_abs_self]
  exact le_of_eq (by ring_nf)

theorem Cancels.mean (h : Cancels a) (g : Grows a β) : PrimeMean (fun p => a p * exp (-β * log p)) 0 := fun len _ => by
  rw [smul_zero]
  refine tendsto_of_seq_tendsto fun ξ l => (h ξ (fun i => exp (-β * ξ i)) l (fun B => (g.window B).imp fun _ k _ => k _) len
    (fun t => exp (-β * t)) (by fun_prop)).congr fun i => Finset.sum_congr rfl fun p _ => ?_
  rw [mul_right_comm, ← exp_add, smul_eq_mul]
  ring_nf

theorem exists_record (g : Grows b β) {x} (pos : 0 < b x) : ∃ p, b x ≤ b p ∧ ∀ q, b q ≤ b p * exp ((|β| + 1) * |log q - log p|) := by
  obtain ⟨C, _, g⟩ := g
  let f (q : Nat.Primes) := b q * exp (-((|β| + 1) * |log q - log x|))
  have fx : f x = b x := by simp [f]
  have l : Tendsto (fun q : Nat.Primes => C * exp ((|β| + 1) * log x + -log q)) cofinite (𝓝 0) := by
    simpa using (tendsto_exp_atBot.comp (tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp tendsto_log_prime))).const_mul C
  have fin : {q | ¬f q < f x}.Finite := (l.eventually_lt_const pos).mono fun q k => by
    refine lt_of_le_of_lt ?_ (fx ▸ k)
    unfold f
    grw [(le_abs_self _).trans (g q), mul_assoc, ← exp_add]
    gcongr _ * exp ?_
    nlinarith [le_abs_self β, abs_nonneg β, le_abs_self (log q - log x), Integers.log_prime_pos q]
  obtain ⟨p, m, k⟩ := Set.exists_max_image _ f fin ⟨x, lt_irrefl _⟩
  replace m : f x ≤ f p := not_lt.1 m
  have bp : 0 < b p := pos_of_mul_pos_left ((fx ▸ pos).trans_le m) (exp_nonneg _)
  refine ⟨p, fx ▸ m.trans (mul_le_of_le_one_right bp.le (exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))), fun q => ?_⟩
  have : f q ≤ f p := if h : f q < f x then h.le.trans m else k q h
  refine ((le_div_iff₀ (exp_pos _)).2 this).trans ?_
  unfold f
  rw [mul_div_assoc, ← exp_sub]
  gcongr _ * exp ?_
  nlinarith [abs_sub_le (log q) (log p) (log x), abs_nonneg β]

open Classical in
def Flat (a : Nat.Primes → ℝ) : Prop :=
  ∃ δ > (0 : ℝ), ∀ᶠ p : Nat.Primes in cofinite, δ ≤ ∑ q ∈ primesIn 1 (log p - 1) with δ * |a p| ≤ |a q|, log q / q

theorem rankin (g : Grows a β) (flat : Flat a) (h : Cancels b) (rest : Grows (fun p => a p ^ 2 - b p) (2 * γ)) : Grows a γ := by
  by_contra no
  let u (p) := a p ^ 2 * exp (-(2 * γ) * log p)
  have hu (p) : a p ^ 2 = u p * exp (2 * γ * log p) := by simp [u, mul_assoc, ← exp_add]
  have gu : Grows u (2 * β - 2 * γ) := by
    obtain ⟨C, _, g⟩ := g
    refine ⟨C ^ 2, by positivity, fun p => ?_⟩
    unfold u
    grw [abs_mul, abs_exp, abs_pow, g p, mul_pow, mul_assoc, ← exp_nat_mul, ← exp_add]
    exact le_of_eq (by ring_nf)
  have big (i : ℕ) : ∃ x, i + 1 ≤ u x := by
    contrapose! no
    refine ⟨i + 1, by positivity, fun p => abs_le_of_sq_le_sq ?_ (by positivity)⟩
    grw [hu, (no p).le, mul_pow, ← exp_nat_mul, ← le_self_pow₀ (a := (i + 1 : ℝ)) (n := 2) (by simp) two_ne_zero]
    exact le_of_eq (by ring_nf)
  choose x big using big
  choose p le top using fun i => exists_record gu ((Nat.cast_add_one_pos i).trans_le (big i))
  replace le (i) := (big i).trans (le i)
  have one (i) : 1 ≤ u (p i) := le_trans (by simp) (le i)
  have lu : Tendsto (fun i => u (p i)) atTop atTop := tendsto_atTop_mono (fun i => by linarith [le i]) tendsto_natCast_atTop_atTop
  have lp : Tendsto p atTop cofinite := le_cofinite_iff_eventually_ne.2 fun q => (lu.eventually_ne_atTop (u q)).mono fun _ => mt (congrArg u)
  let c (i) := (u (p i))⁻¹ * exp (-(2 * γ) * log (p i))
  have cpos (i) : 0 < c i := by have := one i; positivity
  have small (B) : ∃ C, ∀ i, ∀ q : Nat.Primes, |log q - log (p i)| ≤ B → |c i * (a q ^ 2 - b q)| ≤ (u (p i))⁻¹ * |C| :=
    (rest.window B).imp fun C k i q l => by
      have := one i
      unfold c
      grw [mul_assoc, abs_mul, k _ q l, abs_of_pos (by positivity), ← le_abs_self C]
  have lim := h (fun i => log (p i) - 1) c (tendsto_atTop_add_const_right _ _ (tendsto_log_prime.comp lp)) (fun B => by
    obtain ⟨C, k⟩ := small (B + 1)
    refine ⟨exp ((|2 * β - 2 * γ| + 1) * (B + 1) + |2 * γ| * (B + 1)) + |C|, fun i q l => ?_⟩
    replace l : |log q - log (p i)| ≤ B + 1 := by grind
    have := one i
    rw [show c i * b q = c i * a q ^ 2 - c i * (a q ^ 2 - b q) by ring]
    refine (abs_sub _ _).trans (add_le_add ?_ ((k i q l).trans (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ this))))
    have := (cpos i).le
    grw [abs_of_nonneg (by positivity), hu, top i q, ← l, ← abs_mul, ← le_abs_self (2 * γ * _)]
    refine le_of_eq ?_
    simp only [c, mul_sub, exp_add, exp_sub, neg_mul, exp_neg]
    field_simp) 1 1 continuous_const
  obtain ⟨C, small⟩ := small 1
  obtain ⟨δ, pos, flat⟩ := flat
  have lim := lim.add ((lu.inv_tendsto_atTop.mul_const |C|).const_mul (log 4 * exp 1))
  refine (show 0 < δ * δ ^ 2 by positivity).not_ge (ge_of_tendsto (by simpa only [zero_mul, mul_zero, add_zero] using lim) ?_)
  filter_upwards [lp.eventually flat] with i k
  have := one i
  refine (mul_le_mul_of_nonneg_right k (sq_nonneg δ)).trans ?_
  simp only [Pi.inv_apply, Pi.one_apply]
  grw [← Integers.sum_primesIn_le 1 (log (p i) - 1), Finset.sum_filter, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q m => ?_
  have s := (le_abs_self _).trans (small i q (by have := mem_primesIn.1 m; grind))
  have w := (weight_pos q).le
  rw [← mul_add]
  split_ifs with l
  · have e : c i * a (p i) ^ 2 = 1 := by rw [hu]; simp only [c, neg_mul, exp_neg]; field_simp
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) l 2) (cpos i).le
    rw [mul_pow, sq_abs, sq_abs, mul_left_comm, e] at this
    gcongr; linarith
  · rw [zero_mul]; exact mul_nonneg w (by nlinarith [mul_nonneg (cpos i).le (sq_nonneg (a q))])

end GaussianFoundations.SlidingFunctions.Rankin
