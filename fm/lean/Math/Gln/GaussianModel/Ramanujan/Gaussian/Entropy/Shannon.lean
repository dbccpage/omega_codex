import Gln.GaussianModel.Ramanujan.Gaussian.Entropy.Gibbs
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace RamanujanBound.Entropy
open Function Real
open scoped BigOperators

variable {Ω α β κ : Type*} [Fintype Ω] {k : Ω → α} {k' : Ω → β} {ε N : ℝ}

theorem given_le_of_choices (one : 1 ≤ N) (h : ∀ x, ∃ s : Finset α, s.card ≤ N ∧ ∀ y, k' y = k' x → k y ∈ s) : given k k' ≤ logb 2 N := by
  cases isEmpty_or_nonempty Ω
  · simpa [given, ent] using logb_nonneg one_lt_two one
  · simpa using given_le_of_weights (k := k) (k' := k') (N := N) (fun _ _ => 1) (by simp) (by simp) (by simpa using h)

private theorem logb_cast_nonneg (n : ℕ) : 0 ≤ logb 2 n := div_nonneg (log_natCast_nonneg n) (log_nonneg one_le_two)

theorem ent_le_of_mem {s : Finset α} (h : ∀ x, k x ∈ s) : ent k ≤ logb 2 s.card := by
  obtain _ | ⟨⟨x⟩⟩ := isEmpty_or_nonempty Ω
  · simpa [ent] using logb_cast_nonneg _
  · exact given_const k () ▸ given_le_of_choices (mod_cast Finset.card_pos.2 ⟨_, h x⟩) fun _ => ⟨s, le_rfl, fun y _ => h y⟩

theorem ent_le_card [Finite α] (k : Ω → α) : ent k ≤ logb 2 (Nat.card α) := by
  have := Fintype.ofFinite α
  simpa using ent_le_of_mem fun x => Finset.mem_univ (k x)

theorem given_le_add_given (k : Ω → α) (k' : Ω → β) (c : Ω → κ) : given k k' ≤ given k (fun x => (c x, k' x)) + given c k' :=
  given_pair k c k' ▸ given_mono (by simp +contextual) fun _ _ => id

theorem given_le_of_carry (c : Ω → κ) (h : ∀ x y, k' x = k' y → c x = c y → k x = k y) : given k k' ≤ ent c :=
  (given_mono h fun _ _ => id).trans (given_le_ent c k')

theorem gap_le_of_carry (c : Ω → κ) (h : ∀ x y, c x = c y → (k x = k y ↔ k' x = k' y)) : gap k k' ≤ 2 * ent c :=
  two_mul (ent c) ▸ add_le_add (given_le_of_carry c fun x y a b => (h x y b).2 a) (given_le_of_carry c fun x y a b => (h x y b).1 a)

theorem given_le_of_abs_sub_le {k : Ω → ℤ} (p : 0 ≤ N) (h : ∀ x y, k' x = k' y → |(k x : ℝ) - k y| ≤ N) : given k k' ≤ logb 2 (N + 1) := by
  refine given_le_of_choices (by linarith) fun x => ?_
  obtain ⟨z, e, m⟩ := Set.exists_min_image {y | k' y = k' x} k (Set.toFinite _) ⟨x, rfl⟩
  refine ⟨.Icc (k z) (k z + ⌊N⌋₊), ?_, fun y f => Finset.mem_Icc.2 ⟨m y f, ?_⟩⟩
  · rw [Int.card_Icc, show (k z + ⌊N⌋₊ + 1 - k z).toNat = ⌊N⌋₊ + 1 by omega]; simpa using Nat.floor_le p
  · rw [← sub_le_iff_le_add', Int.natCast_floor_eq_floor p, Int.le_floor]; exact_mod_cast le_of_abs_le (h y z (f.trans e.symm))

theorem ent_le_of_abs_le {k : Ω → ℤ} (p : 0 ≤ N) (h : ∀ x, |(k x : ℝ)| ≤ N) : ent k ≤ logb 2 (2 * N + 1) :=
  given_const k () ▸ given_le_of_abs_sub_le (by positivity) fun x y _ => by grw [abs_sub, h, h, two_mul]

theorem ent_mul_log_le [Nonempty Ω] (f : α → ℝ) (h : ∀ s : Finset α, ∑ a ∈ s, exp (-f a) ≤ exp N) : ent k * log 2 ≤ 𝔼 x, f (k x) + N := by
  classical
  have := given_le_of_weights (k := k) (k' := fun _ => ()) (fun a _ => exp (-f a)) (fun _ _ => exp_nonneg _) (fun _ => exp_pos _)
    fun _ => ⟨Finset.univ.image k, h _, by simp⟩
  simp only [given_const, logb, log_exp, ← Finset.expect_div, Finset.expect_neg_distrib] at this
  rw [← le_div_iff₀ (log_pos one_lt_two)]; linear_combination this

theorem ent_le_rpow (k : Ω → ℤ) : ent k ≤ 8 * (𝔼 x, |(k x : ℝ)|) ^ (2 / 3 : ℝ) := by
  cases isEmpty_or_nonempty Ω; · simp [ent]
  obtain z | p := (Finset.expect_nonneg (s := .univ) fun x _ => abs_nonneg (k x : ℝ)).eq_or_lt'
  · obtain rfl : k = fun _ => 0 := funext (by simpa using (Finset.expect_eq_zero_iff_of_nonneg (by simp)).1 z)
    simp
  obtain ⟨u, q, e⟩ : ∃ u > 0, u ^ 3 = 𝔼 x, |(k x : ℝ)| := ⟨_, rpow_pos_of_pos p _, rpow_inv_natCast_pow p.le three_ne_zero⟩
  have := ent_mul_log_le (k := k) (N := 4 * u ^ 2) (fun n => |(n : ℝ)| * u⁻¹) fun s => by
    have g : HasSum (fun n : ℕ => exp (-(n * u⁻¹))) (1 - exp (-u⁻¹))⁻¹ := by
      simpa [← exp_nat_mul] using hasSum_geometric_of_lt_one (exp_nonneg (-u⁻¹)) (by simpa)
    have l : u⁻¹ ^ 2 / 2 ≤ exp u⁻¹ - 1 := by linarith [quadratic_le_exp_of_nonneg (inv_pos.2 q).le, inv_pos.2 q]
    have n : 0 < exp u⁻¹ - 1 := l.trans_lt' (by positivity)
    calc ∑ a ∈ s, exp (-(|(a : ℝ)| * u⁻¹)) ≤ (1 - exp (-u⁻¹))⁻¹ + (1 - exp (-u⁻¹))⁻¹ - exp (-(|((0 : ℤ) : ℝ)| * u⁻¹)) :=
          sum_le_hasSum s (fun _ _ => exp_nonneg _) (.of_nat_of_neg (f := fun a => exp (-(|(a : ℝ)| * u⁻¹))) (by simpa using g) (by simpa using g))
      _ = 2 / (exp u⁻¹ - 1) + 1 := by rw [exp_neg]; generalize exp u⁻¹ = v, exp_pos u⁻¹ = w at n; simp; field_simp; ring
      _ ≤ exp (4 * u ^ 2) := by grw [← l, ← add_one_le_exp]; apply le_of_eq; field_simp; ring
  rw [← Finset.expect_mul, ← e, pow_succ, mul_inv_cancel_right₀ q.ne'] at this
  rw [← e, ← rpow_natCast, ← rpow_mul q.le]; norm_num; nlinarith [log_two_gt_d9, ent_nonneg k]

theorem entropy_le_sqrt_probability (E : Ω → Prop) : ent E ≤ 3 * √(pr E) := by
  classical
  by_cases h : ∃ x, E x; swap
  · simp [show E = fun _ => False by simpa [funext_iff] using h]
  obtain ⟨x, h⟩ := h
  have : Nonempty Ω := ⟨x⟩
  have q := sqrt_pos.2 (probability_pos x h)
  have := ent_mul_log_le (k := E) (N := √(pr E)) (fun e => if e then (√(pr E))⁻¹ else 0) fun s => by
    have : exp (-(√(pr E))⁻¹) ≤ √(pr E) := by rw [exp_neg, inv_le_comm₀ (exp_pos _) q]; linarith [add_one_le_exp (√(pr E))⁻¹]
    grw [Finset.sum_le_univ_sum_of_nonneg fun _ => exp_nonneg _, ← add_one_le_exp √_]; simpa
  rw [← probability_mul_eq_expect, ← div_eq_mul_inv, div_sqrt] at this
  nlinarith [log_two_gt_d9, ent_nonneg E]

theorem given_le_of_rare (E : Ω → Prop) (one : 1 ≤ N) (rare : pr E ≤ ε) (h : ∀ x y, ¬E x → ¬E y → k' x = k' y → k x = k y)
    (few : ∀ x, ∃ s : Finset α, s.card ≤ N ∧ ∀ y, k' y = k' x → k y ∈ s) : given k k' ≤ 3 * √ε + ε * logb 2 N := by
  classical
  have := logb_nonneg one_lt_two one
  grw [given_le_add_given k k' E, given_le_ent E, entropy_le_sqrt_probability, add_comm, ← rare]; gcongr
  cases isEmpty_or_nonempty Ω; · simp [given, ent, pr]
  have := given_le_of_weights (k := k) (k' := fun x => (E x, k' x)) (N := 1) (fun _ b => if b.1 then N⁻¹ else 1) (fun _ _ => by positivity)
    (fun _ => by positivity) fun x => by
      by_cases e : E x
      · exact (few x).imp fun s m => ⟨by simpa [e] using mul_inv_le_one_of_le₀ m.1 (by positivity), fun y f => m.2 y congr($f.2)⟩
      · exact ⟨{k x}, by simp [e], fun y => by simpa [e] using (h y x · e)⟩
  simp only [apply_ite (logb 2), logb_one, logb_inv, ← probability_mul_eq_expect] at this; linarith

theorem given_le_of_carry_of_rare [Finite α] (c : Ω → κ) (E : Ω → Prop) (rare : pr E ≤ ε)
    (h : ∀ x y, ¬E x → ¬E y → k' x = k' y → c x = c y → k x = k y) : given k k' ≤ given c k' + 3 * √ε + ε * logb 2 (Nat.card α) := by
  cases isEmpty_or_nonempty Ω
  · have := (probability_nonneg E).trans rare; have := logb_cast_nonneg (Nat.card α); simp [given, ent]; positivity
  have := Fintype.ofFinite α; have := Nonempty.map k ‹_›
  linarith [given_le_add_given k k' c, given_le_of_rare (k := k) (k' := fun x => (c x, k' x)) (N := Nat.card α) E (mod_cast Nat.card_pos) rare
    (fun x y a b e => h x y a b congr($e.2) congr($e.1)) fun _ => ⟨.univ, by simp⟩]

theorem conditional_entropy_le_of_probability_ne [Finite α] {k k' : Ω → α} (h : pr (fun x => k x ≠ k' x) ≤ ε) : given k k' ≤ 3 * √ε + ε * logb 2 (Nat.card α) := by
  simpa using given_le_of_carry_of_rare (k := k) (k' := k') k' _ h (by simp +contextual)

theorem logb_le_given [Nonempty Ω] (p : 0 < N) (h : ∀ a b, pr (fun x => k x = a ∧ k' x = b) ≤ pr (k' · = b) / N) : logb 2 N ≤ given k k' :=
  given_eq_expect k k' ▸ Finset.le_expect Finset.univ_nonempty fun x _ => logb_le_logb_of_le one_lt_two p ((le_div_comm₀ (probability_pos x ⟨rfl, rfl⟩) p).1 (h ..))

theorem logb_le_ent [Nonempty Ω] (p : 0 < N) (h : ∀ a, pr (k · = a) ≤ N⁻¹) : logb 2 N ≤ ent k := given_const k () ▸ logb_le_given p (by simpa)

theorem given_eq_of_gates [Nonempty Ω] [Finite α] (h : ∀ a b, ∃ γ : Equiv.Perm Ω, ∀ x, k' (γ x) = k' x ∧ (k x = a → k (γ x) = b)) :
    given k k' = logb 2 (Nat.card α) ∧ ent k = logb 2 (Nat.card α) ∧ info k k' = 0 := by
  have := Fintype.ofFinite α; have := Nonempty.map k ‹_›
  have p : (0 : ℝ) < Nat.card α := mod_cast Nat.card_pos
  have := logb_le_given (k := k) (k' := k') p fun a v => by
    rw [le_div_iff₀' p, ← sum_probability_fibre (E := (k' · = v)) fun x _ => Finset.mem_univ (k x), ← nsmul_eq_mul, Nat.card_eq_fintype_card]
    refine Finset.card_nsmul_le_sum _ _ _ fun b _ => ?_
    obtain ⟨γ, e⟩ := h a b
    exact (probability_mono (by simp +contextual [e])).trans ((uniform_equiv γ).probability_comp_eq _).le
  rw [info]; refine ⟨?_, ?_, ?_⟩ <;> linarith [given_le_ent k k', ent_le_card k]

end RamanujanBound.Entropy
