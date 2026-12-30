import Mathlib

namespace GaussianFoundations.Motives
open Filter Topology Real

def Moderate (f : ℕ → ℝ) : Prop := ∃ k : ℕ, ∀ᶠ j : ℕ in atTop, |f j| ≤ (j : ℝ) ^ k

def Tiny (f : ℕ → ℝ) : Prop := ∀ k : ℕ, ∀ᶠ j : ℕ in atTop, |f j| ≤ ((j : ℝ) ^ k)⁻¹

def Far (j : ℕ) (ξ : ℝ) : Prop := log j ^ 4 ≤ ξ

variable {f g : ℕ → ℝ}

theorem eventually_cast_ge (c : ℝ) : ∀ᶠ j : ℕ in atTop, c ≤ j := tendsto_natCast_atTop_atTop.eventually_ge_atTop c

theorem eventually_log_ge (c : ℝ) : ∀ᶠ j : ℕ in atTop, c ≤ log j :=
  (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop c

namespace Far
variable {i j : ℕ} {ξ η : ℝ}

theorem nonneg (h : Far j ξ) : 0 ≤ ξ := le_trans (by positivity) h
theorem mono (h : Far j ξ) (k : ξ ≤ η) : Far j η := le_trans h k

theorem of_le (h : Far j ξ) (k : i ≤ j) : Far i ξ := by
  obtain rfl | hi := i.eq_zero_or_pos
  · simpa [Far] using h.nonneg
  · exact le_trans (by gcongr) h

end Far

namespace Moderate

theorem of_le (h : Moderate g) (k : ∀ᶠ j in atTop, |f j| ≤ g j) : Moderate f :=
  h.imp fun _ h => by filter_upwards [h, k] with j h k using k.trans ((le_abs_self _).trans h)

theorem const (c : ℝ) : Moderate fun _ => c := ⟨1, by simpa using eventually_cast_ge |c|⟩
theorem index : Moderate fun j => j := ⟨1, by simp⟩
protected theorem abs (h : Moderate f) : Moderate fun j => |f j| := by simpa [Moderate] using h
theorem neg (h : Moderate f) : Moderate fun j => -f j := by simpa [Moderate] using h

theorem mul (h : Moderate f) (k : Moderate g) : Moderate fun j => f j * g j := by
  obtain ⟨a, h⟩ := h; obtain ⟨b, k⟩ := k
  exact ⟨a + b, by filter_upwards [h, k] with j h k; rw [abs_mul, pow_add]; gcongr⟩

protected theorem max (h : Moderate f) (k : Moderate g) : Moderate fun j => max (f j) (g j) := by
  obtain ⟨a, h⟩ := h; obtain ⟨b, k⟩ := k
  refine ⟨a + b, ?_⟩
  filter_upwards [h, k, eventually_cast_ge 1] with j h k hj
  exact abs_max_le_max_abs_abs.trans (max_le (h.trans (pow_le_pow_right₀ hj (by omega))) (k.trans (pow_le_pow_right₀ hj (by omega))))

theorem add (h : Moderate f) (k : Moderate g) : Moderate fun j => f j + g j :=
  ((const 2).mul (h.abs.max k.abs)).of_le <| .of_forall fun j => by
    linarith [abs_add_le (f j) (g j), le_max_left |f j| |g j|, le_max_right |f j| |g j|]

theorem sub (h : Moderate f) (k : Moderate g) : Moderate fun j => f j - g j := h.add k.neg
theorem div (h : Moderate f) (k : Moderate fun j => (g j)⁻¹) : Moderate fun j => f j / g j := h.mul k

theorem pow (h : Moderate f) (n : ℕ) : Moderate fun j => f j ^ n := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => simpa [pow_succ] using ih.mul h

protected theorem sqrt (h : Moderate f) : Moderate fun j => √(f j) := ((const 1).add h.abs).of_le <| .of_forall fun j => by
  rw [abs_of_nonneg (sqrt_nonneg _), sqrt_le_left (by positivity)]; nlinarith [le_abs_self (f j), abs_nonneg (f j)]

theorem log_index : Moderate fun j => log j := index.of_le <| .of_forall fun j => by
  rw [abs_of_nonneg (log_natCast_nonneg j)]; exact log_le_self j.cast_nonneg

theorem le_exp (h : Moderate f) {c : ℝ} (hc : 0 < c) : ∀ᶠ j in atTop, ∀ ξ, Far j ξ → f j ≤ exp (c * ξ) := by
  obtain ⟨k, h⟩ := h
  filter_upwards [h, eventually_log_ge 1, eventually_log_ge (k / c), eventually_gt_atTop 0] with j h h1 hk hj ξ hξ
  refine (le_abs_self _).trans (h.trans ?_)
  rw [← exp_log (x := (j : ℝ) ^ k) (by positivity), log_pow, exp_le_exp]
  have : log j ^ 2 ≤ ξ := le_trans (pow_le_pow_right₀ h1 (by norm_num)) hξ
  rw [div_le_iff₀ hc] at hk; nlinarith

end Moderate

macro "moderate" : tactic => `(tactic| repeat' with_reducible first
  | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub
  | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt
  | apply Moderate.div)

namespace Tiny

theorem of_le (h : Tiny g) (k : ∀ᶠ j in atTop, |f j| ≤ g j) : Tiny f :=
  fun n => by filter_upwards [h n, k] with j h k using k.trans ((le_abs_self _).trans h)

theorem zero : Tiny fun _ => 0 := fun _ => by simp
protected theorem abs (h : Tiny f) : Tiny fun j => |f j| := by simpa [Tiny] using h
theorem neg (h : Tiny f) : Tiny fun j => -f j := by simpa [Tiny] using h
theorem toModerate (h : Tiny f) : Moderate f := ⟨0, by simpa using h 0⟩

theorem mul_right (h : Tiny f) (k : Moderate g) : Tiny fun j => f j * g j := fun n => by
  obtain ⟨a, k⟩ := k
  filter_upwards [h (n + a), k, eventually_gt_atTop 0] with j h k hj
  rw [abs_mul]; exact (mul_le_mul h k (abs_nonneg _) (by positivity)).trans_eq (by field_simp; ring)

theorem mul_left (h : Tiny f) (k : Moderate g) : Tiny fun j => g j * f j := by simpa [mul_comm] using h.mul_right k
theorem div (h : Tiny f) (k : Moderate fun j => (g j)⁻¹) : Tiny fun j => f j / g j := h.mul_right k

protected theorem max (h : Tiny f) (k : Tiny g) : Tiny fun j => max (f j) (g j) :=
  fun n => by filter_upwards [h n, k n] with j h k using abs_max_le_max_abs_abs.trans (max_le h k)

theorem add (h : Tiny f) (k : Tiny g) : Tiny fun j => f j + g j :=
  ((h.abs.max k.abs).mul_left (.const 2)).of_le <| .of_forall fun j => by
    linarith [abs_add_le (f j) (g j), le_max_left |f j| |g j|, le_max_right |f j| |g j|]

theorem sub (h : Tiny f) (k : Tiny g) : Tiny fun j => f j - g j := h.add k.neg

protected theorem rpow (h : Tiny f) {c : ℝ} (hc : 0 < c) : Tiny fun j => f j ^ c := fun n => by
  filter_upwards [h ⌈n / c⌉₊, eventually_cast_ge 1] with j h hj
  refine (abs_rpow_le_abs_rpow _ _).trans ((rpow_le_rpow (abs_nonneg _) h hc.le).trans ?_)
  rw [inv_rpow (by positivity), ← rpow_natCast_mul (by positivity), ← rpow_natCast]
  exact inv_anti₀ (by positivity) (rpow_le_rpow_of_exponent_le hj ((div_le_iff₀ hc).1 (Nat.le_ceil _)))

protected theorem sqrt (h : Tiny f) : Tiny fun j => √(f j) := by simpa only [sqrt_eq_rpow] using h.rpow one_half_pos
theorem pow (h : Tiny f) {n : ℕ} (hn : 0 < n) : Tiny fun j => f j ^ n := by simpa using h.rpow (c := n) (by positivity)

theorem tendsto (h : Tiny f) : Tendsto f atTop (𝓝 0) := squeeze_zero_norm' (by simpa using h 1) tendsto_inv_atTop_nhds_zero_nat

theorem eventually_le (h : Tiny f) {c : ℝ} (hc : 0 < c) : ∀ᶠ j in atTop, f j ≤ c := h.tendsto.eventually (ge_mem_nhds hc)

theorem le_inv (h : Tiny f) (k : Moderate g) : ∀ᶠ j in atTop, ∀ x > 0, x⁻¹ ≤ g j → f j ≤ x := by
  filter_upwards [(h.abs.mul_right k).eventually_le one_pos] with j h x hx hg
  exact (le_abs_self _).trans ((mul_inv_le_iff₀ hx).1 (le_trans (by gcongr) h) |>.trans_eq (one_mul x))

theorem exp_far {c : ℝ} (hc : 0 < c) : Tiny fun j => exp (-(c * log j ^ 4)) := fun n => by
  filter_upwards [(Moderate.index.pow n).le_exp hc, eventually_gt_atTop 0] with j h hj
  rw [abs_exp, exp_neg]; exact inv_anti₀ (by positivity) (h _ le_rfl)

end Tiny

theorem eventually_far {c a : ℝ} (hc : 0 < c) (ha : 0 < a) : ∀ᶠ j : ℕ in atTop, Far j (c * (j : ℝ) ^ a) := by
  filter_upwards [((isLittleO_log_rpow_rpow_atTop (4 : ℕ) ha).comp_tendsto tendsto_natCast_atTop_atTop).bound hc] with j h
  simpa [Far, abs_of_nonneg (log_natCast_nonneg j), abs_of_nonneg (rpow_nonneg j.cast_nonneg a)] using h

theorem Tiny.exp_neg (h : ∀ᶠ j in atTop, Far j (f j)) : Tiny fun j => exp (-f j) :=
  (Tiny.exp_far one_pos).of_le <| h.mono fun j h => by simpa [Far] using h

theorem Tiny.rpow_neg {ℓ c : ℝ} (hℓ : 1 < ℓ) (hc : 0 < c) : Tiny fun j => ℓ ^ (-(c * j)) := by
  simpa [rpow_def_of_pos (one_pos.trans hℓ), mul_assoc] using Tiny.exp_neg (eventually_far (mul_pos (log_pos hℓ) hc) one_pos)

theorem exists_tiny {P : ℕ → ℝ → Prop} (h : ∀ k : ℕ, ∀ᶠ j : ℕ in atTop, P j ((j : ℝ) ^ k)⁻¹) :
    ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, 0 < ε j ∧ P j (ε j) := by
  classical
  refine ⟨fun j => ((j : ℝ) ^ Nat.findGreatest (fun k => P j ((j : ℝ) ^ k)⁻¹) j)⁻¹, fun k => ?_, ?_⟩
  · filter_upwards [h k, eventually_ge_atTop k, eventually_cast_ge 1] with j h hk hj
    rw [abs_of_nonneg (by positivity)]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hj (Nat.le_findGreatest hk h))
  · filter_upwards [h 0, eventually_gt_atTop 0] with j h hj
    exact ⟨by positivity, Nat.findGreatest_spec (P := fun k => P j ((j : ℝ) ^ k)⁻¹) j.zero_le h⟩

theorem Tiny.exists_tail (h : Tiny f) : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, 0 ≤ ε j ∧ |f j| + ε (2 * j) = ε j := by
  have key (k : ℕ) : ∀ᶠ j : ℕ in atTop, ∀ i : ℕ, |f (2 ^ i * j)| ≤ ((j : ℝ) ^ k)⁻¹ / 2 / 2 ^ i := by
    filter_upwards [eventually_forall_ge_atTop.2 (h (k + 1)), eventually_cast_ge 2] with j h hj i
    refine (h _ (Nat.le_mul_of_pos_left _ (by positivity))).trans ?_
    rw [div_div, div_eq_mul_inv, ← mul_inv, pow_succ, mul_comm (2 : ℝ)]; push_cast; gcongr
    exact le_mul_of_one_le_left j.cast_nonneg (one_le_pow₀ one_le_two)
  have hs := (key 0).mono fun j h => (summable_geometric_two' _).of_nonneg_of_le (fun _ => abs_nonneg _) h
  refine ⟨fun j => ∑' i : ℕ, |f (2 ^ i * j)|, fun k => ?_, hs.mono fun j h => ⟨by positivity, ?_⟩⟩
  · filter_upwards [key k, hs] with j h s
    rw [abs_of_nonneg (by positivity)]; exact hasSum_le h s.hasSum (hasSum_geometric_two' _)
  · simp only; rw [h.tsum_eq_zero_add]; simp [pow_succ, mul_assoc]

theorem Tiny.sum_levels (h : Tiny f) : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ n, ∑ i ∈ .range n, |f (2 ^ i * j)| ≤ ε j := by
  obtain ⟨ε, hε, k⟩ := h.exists_tail
  refine ⟨ε, hε, (eventually_forall_ge_atTop.2 k).mono fun j k n => ?_⟩
  have k i := k (2 ^ i * j) (Nat.le_mul_of_pos_left _ (by positivity))
  have : ∑ i ∈ .range n, |f (2 ^ i * j)| + ε (2 ^ n * j) = ε j := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, pow_succ', mul_assoc]; linarith [(k n).2]
  linarith [(k n).1]

syntax "tiny" : tactic
macro_rules | `(tactic| tiny) => `(tactic| with_reducible first
  | assumption | exact Tiny.zero | (apply Tiny.add <;> tiny) | (apply Tiny.sub <;> tiny) | (apply Tiny.max <;> tiny)
  | (apply Tiny.sqrt; tiny) | (apply Tiny.abs; tiny) | (apply Tiny.neg; tiny)
  | (refine Tiny.rpow ?_ (by with_unfolding_all positivity); tiny) | (refine Tiny.pow ?_ (by with_unfolding_all positivity); tiny)
  | (refine Tiny.mul_left ?_ ?_; (· tiny); (· moderate)) | (refine Tiny.mul_right ?_ ?_; (· tiny); (· moderate))
  | (refine Tiny.div ?_ ?_; (· tiny); (· moderate)))

example (h : Tiny f) (k : Moderate g) : Tiny fun j => √(8 * (f j + f j * (g j + 1) ^ 3)) + (j : ℝ) ^ 2 * f j ^ (1 / 4 : ℝ) + f j / 3 := by tiny

end GaussianFoundations.Motives
