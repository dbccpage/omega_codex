import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
noncomputable section
namespace SteinbergRankThree.Isogeny.Jacobi
open Filter Topology
variable {K : Type*} [NormedField K] {q u v : K}

def term (q u : K) (k : ℤ) : K := q ^ k ^ 2 * u ^ k

def θ (q u : K) : K := ∑' k, term q u k

theorem summable_norm (h : ‖q‖ < 1) (u : K) : Summable fun k => ‖term q u k‖ := by
  have (u : K) : Summable fun k : ℕ => ‖term q u k‖ := by
    refine summable_geometric_two.of_norm_bounded_eventually_nat ?_
    filter_upwards [((tendsto_pow_atTop_nhds_zero_of_norm_lt_one h).mul_const u).norm.eventually_le_const (u := 1 / 2) (by simp)] with k l
    rw [norm_norm, term, sq, zpow_mul, ← mul_zpow, zpow_natCast, zpow_natCast, norm_pow]
    gcongr
  exact .of_nat_of_neg (this u) (by simpa [term] using this u⁻¹)

theorem θ_inv (q u : K) : θ q u⁻¹ = θ q u := by
  rw [θ, ← (Equiv.neg ℤ).tsum_eq]; simp [θ, term]

theorem θ_shift (n : q ≠ 0) (m : u ≠ 0) (j : ℤ) : term q u j * θ q (q ^ (2 * j) * u) = θ q u := by
  rw [θ, θ, ← tsum_mul_left, ← (Equiv.addRight j).tsum_eq (term q u)]
  congr with k
  simp only [term, Equiv.coe_addRight, add_sq, zpow_add₀ n, zpow_add₀ m, mul_zpow, ← zpow_mul]
  ring_nf

def board : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ := .ofBijective (Sum.elim (fun p => (p.1 + p.2, p.1 - p.2)) fun p => (p.1 + p.2 + 1, p.1 - p.2)) <| by
  constructor
  · rintro (⟨a, b⟩ | ⟨a, b⟩) (⟨c, d⟩ | ⟨c, d⟩) <;> simp <;> omega
  · intro (m, n)
    obtain ⟨a, e | e⟩ := (m + n).even_or_odd'
    exacts [⟨.inl (a, a - n), by simp; omega⟩, ⟨.inr (a, a - n), by simp; omega⟩]

theorem board_inl (i j : ℤ) : board (.inl (i, j)) = (i + j, i - j) := rfl
theorem board_inr (i j : ℤ) : board (.inr (i, j)) = (i + j + 1, i - j) := rfl

def constant (e : Bool) (q : K) : K := ∑' k : ℤ, q ^ (k ^ 2 + e.toNat * k).toNat

theorem exponent_le (e : Bool) (k : ℤ) : k.natAbs - 1 ≤ (k ^ 2 + e.toNat * k).toNat := by
  have : 2 * k - 1 ≤ k ^ 2 ∧ -2 * k - 1 ≤ k ^ 2 := ⟨by linarith [sq_nonneg (k - 1)], by linarith [sq_nonneg (k + 1)]⟩
  cases e <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

theorem constant_eq (n : q ≠ 0) (e : Bool) : constant e q = θ q (q ^ e.toNat) := tsum_congr fun k => by
  have : 0 ≤ k ^ 2 + e.toNat * k := by cases e <;> simp <;> linarith [sq_nonneg k, Int.le_self_sq (-k)]
  rw [← zpow_natCast, Int.toNat_of_nonneg this, zpow_add₀ n, zpow_mul, zpow_natCast, term]

theorem constant_false (n : q ≠ 0) : constant false q = θ q 1 := by simp [constant_eq n]
theorem constant_true (n : q ≠ 0) : constant true q = θ q q := by simp [constant_eq n]

@[simp] theorem constant_false_zero : constant false (0 : K) = 1 := by
  rw [constant, tsum_eq_single 0] <;> simp

@[simp] theorem constant_true_zero : constant true (0 : K) = 2 := by
  rw [constant, tsum_eq_sum (s := {0, -1})]
  · norm_num
  · intro k h
    obtain h | h : 0 < k ∨ k < -1 := by simp at h; omega
    all_goals simp; nlinarith

theorem summable_exponent (e : Bool) {r : ℝ} (p : 0 ≤ r) (h : r < 1) : Summable fun k : ℤ => r ^ (k ^ 2 + e.toNat * k).toNat := by
  have : Summable fun k : ℕ => r ^ (k - 1) := (summable_nat_add_iff 1).1 (summable_geometric_of_lt_one p h)
  exact .of_nonneg_of_le (fun _ => by positivity) (fun k => pow_le_pow_of_le_one p h.le (exponent_le e k))
    (.of_nat_of_neg this (by simpa using this))

variable [CompleteSpace K]

theorem hasSum_constant (e : Bool) (h : ‖q‖ < 1) : HasSum (fun k : ℤ => q ^ (k ^ 2 + e.toNat * k).toNat) (constant e q) :=
  (Summable.of_norm (by simpa using summable_exponent e (norm_nonneg q) h)).hasSum

theorem continuousAt_constant (e : Bool) (h : ‖q‖ < 1) : ContinuousAt (constant e) q := by
  obtain ⟨r, l, h⟩ := exists_between h
  refine (continuousOn_tsum (s := Metric.ball 0 r) (fun _ => by fun_prop) (summable_exponent e ((norm_nonneg q).trans l.le) h)
    fun k x m => ?_).continuousAt (Metric.isOpen_ball.mem_nhds (by simpa))
  rw [norm_pow]; gcongr; exact (mem_ball_zero_iff.1 m).le

theorem hasSum_θ (h : ‖q‖ < 1) (u : K) : HasSum (term q u) (θ q u) := (summable_norm h u).of_norm.hasSum

omit [CompleteSpace K] in theorem norm_pow_lt (h : ‖q‖ < 1) (n : ℕ) [NeZero n] : ‖q ^ n‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) h (NeZero.ne n)

theorem θ_mul (h : ‖q‖ < 1) (n : q ≠ 0) (a : u ≠ 0) (b : v ≠ 0) : θ q u * θ q v =
    θ (q ^ 2) (u * v) * θ (q ^ 2) (u / v) + q * u * (θ (q ^ 2) (q ^ 2 * (u * v)) * θ (q ^ 2) (q ^ 2 * (u / v))) := by
  have s {q : K} (h : ‖q‖ < 1) (u v) :=
    (hasSum_θ h u).mul (hasSum_θ h v) (summable_mul_of_summable_norm (summable_norm h u) (summable_norm h v))
  refine (s h u v).unique (board.hasSum_iff.1 (.sum ((s (norm_pow_lt h 2) _ _).congr_fun ?_) (((s (norm_pow_lt h 2) _ _).mul_left _).congr_fun ?_)))
  all_goals
    intro (i, j)
    lift q to Kˣ using n.isUnit
    lift u to Kˣ using a.isUnit
    lift v to Kˣ using b.isUnit
    simp only [Function.comp, board_inl, board_inr, term, ← Units.val_div_eq_div_val,
      ← Units.val_mul, ← Units.val_pow_eq_pow_val, ← Units.val_zpow_eq_zpow_val]
    refine congrArg _ (Additive.ofMul.injective ?_)
    simp only [ofMul_mul, ofMul_div, ofMul_zpow, ofMul_pow]; module

omit [CompleteSpace K] in
theorem ne_zero_of_sq {f : K → K} (c : ContinuousAt f 0) (z : f 0 ≠ 0) (s : ∀ q, ‖q‖ < 1 → q ≠ 0 → f q = 0 → f (q ^ 2) = 0) (h : ‖q‖ < 1) :
    f q ≠ 0 := fun e => by
  obtain ⟨k, n⟩ := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one h).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).eventually
    (c.eventually_ne z)).exists
  refine n (k.rec (by simpa) fun k i => ?_)
  simpa [← pow_mul, ← pow_succ] using s _ (norm_pow_lt h (2 ^ k)) (fun o => z ((congrArg f o).symm.trans i)) i

theorem θ_one_mul (h : ‖q‖ < 1) (n : q ≠ 0) : θ q 1 * θ q (-1) = θ (q ^ 2) (-1) ^ 2 + q * θ (q ^ 2) (-q ^ 2) ^ 2 := by
  simpa [sq, div_neg] using θ_mul h n one_ne_zero (neg_ne_zero.2 one_ne_zero)

omit [CompleteSpace K] in theorem θ_neg (q u : K) : θ (-q) u = θ q (-u) := tsum_congr fun k => by
  obtain e | e := k.even_or_odd
  · simp [term, e.neg_zpow, (e.pow_of_ne_zero two_ne_zero).neg_zpow]
  · simp [term, e.neg_zpow, (e.pow (n := 2)).neg_zpow]

omit [CompleteSpace K] in theorem θ_div (n : q ≠ 0) (m : u ≠ 0) : θ q (q / u) = u * θ q (q * u) := by
  rw [← θ_inv, inv_div, ← θ_shift n (div_ne_zero m n) 1, term]
  congr 1
  · simp; field_simp
  · congr 1; simp; field_simp

variable [CharZero K]

omit [CompleteSpace K] in theorem θ_neg_self (n : q ≠ 0) : θ q (-q) = 0 := by
  simpa [div_neg, CharZero.eq_neg_self_iff] using θ_div n (neg_ne_zero.2 one_ne_zero)

theorem θ_neg_one_ne (h : ‖q‖ < 1) (n : q ≠ 0) : θ q (-1) ≠ 0 := by
  have e {q : K} (n : q ≠ 0) : constant false (-q) = θ q (-1) := by rw [constant_false (neg_ne_zero.2 n), θ_neg]
  refine e n ▸ ne_zero_of_sq (f := fun q => constant false (-q)) ((continuousAt_constant _ (by simp)).comp continuousAt_neg) (by simp) ?_ h
  intro q h n z
  simpa [e (pow_ne_zero 2 n), ← e n, z, θ_neg_self (pow_ne_zero 2 n)] using (θ_one_mul h n).symm

theorem θ_one_ne (h : ‖q‖ < 1) (n : q ≠ 0) : θ q 1 ≠ 0 := by
  simpa [θ_neg] using θ_neg_one_ne (q := -q) (by simpa) (by simpa)

theorem θ_self_ne (h : ‖q‖ < 1) (n : q ≠ 0) : θ q q ≠ 0 := by
  refine constant_true n ▸ ne_zero_of_sq (continuousAt_constant _ (by simp)) (by simp) (fun q h n z => ?_) h
  have m := pow_ne_zero 2 n
  have e := θ_mul h n n n
  have d := θ_div m m
  rw [constant_true ‹_›] at z ⊢
  rw [z, div_self n, ← sq q, mul_one] at e
  rw [div_self m] at d
  refine mul_left_cancel₀ (mul_ne_zero two_ne_zero (θ_one_ne (norm_pow_lt h 2) m)) ?_
  linear_combination θ (q ^ 2) (q ^ 2) * d - e

end SteinbergRankThree.Isogeny.Jacobi
