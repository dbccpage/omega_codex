import Gln.GaussianModel.RankTwo.Congruence.Counting.Sums

noncomputable section
namespace RankTwoForms.Congruence.Spread
open Finset Filter Topology RankTwoForms.Congruence.Count
open scoped Classical

structure IsHull (h : ℝ → ℝ) : Prop where
  nonneg {x} (_ : 0 < x := by positivity) : 0 ≤ h x
  le {x} (_ : 0 < x := by positivity) : h x ≤ x
  mono {x y} (_ : x ≤ y) (_ : 0 < x := by positivity) : h x ≤ h y
  anti {x y} (_ : x ≤ y) (_ : 0 < x := by positivity) : h y / y ≤ h x / x

abbrev step (k : ℕ) : ℝ := 1 + (k : ℝ)⁻¹

def entropy (k : ℕ) (b : ℝ) (N : ℕ) (h : ℝ → ℝ) : ℝ := ∑ j ∈ range N, h (b * step k ^ j) / (b * step k ^ j)

variable {k N N' : ℕ} {b c e ε μ : ℝ} {h h' : ℝ → ℝ}

theorem one_le_step : 1 ≤ step k := by simp

theorem entropy_add (N N') : entropy k b (N + N') h = entropy k b N h + entropy k (b * step k ^ N) N' h := by
  simp only [entropy, sum_range_add, pow_add, mul_assoc]

theorem entropy_le_add (b0 : 0 < b) (l : ∀ j < N, h (b * step k ^ j) ≤ h' (b * step k ^ j) + b * step k ^ j * c) :
    entropy k b N h ≤ entropy k b N h' + N * c := by
  refine (sum_le_sum (g := fun j => h' (b * step k ^ j) / (b * step k ^ j) + c) fun j m => ?_).trans (by simp [sum_add_distrib, entropy])
  grw [l j (mem_range.1 m)]; apply le_of_eq; field_simp

theorem entropy_const (p : 0 < k) (b0 : 0 < b) : entropy k b N (fun _ => c) = (k + 1) * (c / b) * (1 - (step k ^ N)⁻¹) := by
  induction N with
  | zero => simp [entropy]
  | succ n ih => rw [entropy, sum_range_succ, ← entropy.eq_def k b n fun _ => c, ih, pow_succ]; generalize_proofs
                 have : 0 < step k ^ n := by positivity
                 generalize step k ^ n = x at *; unfold step; field_simp; ring

theorem entropy_le_of_le (p : 0 < k) (b0 : 0 < b) (c0 : 0 ≤ c) (l : ∀ x > 0, h x ≤ c) : entropy k b N h ≤ (k + 1) * (c / b) := by
  grw [entropy_le_add (h' := fun _ => c) (c := 0) b0 fun j _ => by simpa using l _ (by positivity), entropy_const p b0, mul_zero, add_zero]
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))

namespace IsHull
variable (H : IsHull h) (b0 : 0 < b)
include H b0

theorem entropy_mono (l : N ≤ N') : entropy k b N h ≤ entropy k b N' h :=
  sum_le_sum_of_subset_of_nonneg (range_mono l) fun _ _ _ => div_nonneg H.nonneg (by positivity)

theorem entropy_nonneg : 0 ≤ entropy k b N h := H.entropy_mono b0 N.zero_le

theorem entropy_le (l : b ≤ c) : entropy k c N h ≤ N * (h b / b) := by
  simpa [entropy] using sum_le_card_nsmul (range N) _ _ fun j _ => H.anti (l.trans (le_mul_of_one_le_right (b0.le.trans l) (one_le_pow₀ (n := j) (@one_le_step k))))

theorem entropy_le_card : entropy k b N h ≤ N := (H.entropy_le b0 le_rfl).trans (mul_le_of_le_one_right N.cast_nonneg (div_le_one_of_le₀ H.le b0.le))

theorem le_entropy (l : b * step k ^ N ≤ c) : N * (h c / c) ≤ entropy k b N h := by
  simpa [entropy] using card_nsmul_le_sum (range N) _ _ fun j m => H.anti (x := b * step k ^ j) (y := c) (by grw [← l]; gcongr; exacts [one_le_step, (mem_range.1 m).le])

end IsHull

theorem entropy_le_yield (p : 0 < k) (b0 : 0 < b) (N) : ∀ᶠ N' in atTop, ∀ h h', IsHull h' →
    entropy k b N h ≤ (k + 1) * yield N (b / step k * step k ^ ·) (b * step k ^ ·) h h' + entropy k (b * step k ^ k) N' h' + 1 := by
  obtain ⟨M, big⟩ := pow_unbounded_of_one_lt (k : ℝ) (y := step k) (by simpa)
  filter_upwards [eventually_ge_atTop (N + M)] with N' le h h' H
  let g (j : ℕ) := h' (b / step k * step k ^ j) / (b / step k * step k ^ j)
  have sum : (k + 1) * yield N (b / step k * step k ^ ·) (b * step k ^ ·) h h' = entropy k b N h - entropy k b N h' - k * (g N - g 0) := by
    rw [← sum_range_sub, yield, entropy, entropy, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [g, show ∀ j, b / step k * step k ^ (j + 1) = b * step k ^ j from fun j => by rw [pow_succ]; field_simp]
    rw [pow_succ, show b * step k ^ j - b / step k * step k ^ j = b * step k ^ j / (k + 1) by generalize step k ^ j = x; unfold step; field_simp; ring]
    have : 0 < step k ^ j := by positivity
    generalize step k ^ j = x at *; generalize h' (b / _ * _) = y; unfold step; field_simp; ring
  have low : entropy k b k h' ≤ k * g 0 := H.entropy_le (by positivity) (by simpa using div_le_self b0.le one_le_step)
  have high := entropy_le_add (k := k) (N := M) (b := b * step k ^ N) (h := fun _ => h' (b / step k * step k ^ N)) (h' := h') (c := 0) (by positivity)
    fun j _ => by rw [mul_zero, add_zero]; exact H.mono (by grw [div_le_self b0.le one_le_step, ← one_le_pow₀ (n := j) one_le_step, mul_one])
  rw [entropy_const p (by positivity), show (k + 1) * (h' (b / step k * step k ^ N) / (b * step k ^ N)) = k * g N by
    simp only [g]; generalize h' _ = y, step k ^ N = x; unfold step; field_simp] at high
  have tail : g N * (k / step k ^ M) ≤ 1 :=
    (mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ H.le (by positivity))).trans (div_le_one_of_le₀ big.le (by positivity))
  have mono := H.entropy_mono (k := k) b0 (le.trans (N'.le_add_left k))
  rw [entropy_add, entropy_add] at mono
  linear_combination mono + low + high + tail - sum

theorem isHull_min : IsHull (min · 1) where
  nonneg _ := by positivity
  le _ := min_le_left ..
  mono _ _ := by gcongr
  anti l p := by have q := p.trans_le l; rw [← min_div_div_right p.le, ← min_div_div_right q.le, div_self p.ne', div_self q.ne']; gcongr

theorem le_card_between {m B : ℕ} (p : 0 < k) (μ0 : 0 < μ) (μ2 : μ ≤ 2) (lo : step k ^ m ≤ μ * step k ^ (2 * k)) (hi : μ * step k ^ (2 * k) ≤ step k ^ (m + 1))
    (l : m ≤ B ∧ 2 * k ≤ B ∧ B < N) : k * |1 - μ| / 2 - 1 ≤ #{j ∈ range N | (step k ^ B)⁻¹ * step k ^ m * step k ^ j ∈ Set.uIcc 1 μ} := by
  have q0 : 0 < step k := by positivity
  have L0 : 0 < (step k).log := Real.log_pos (by simpa)
  have L1 : k * (step k).log ≤ 1 := by grw [Real.log_le_sub_one_of_pos q0]; simp [p.ne']
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul μ0.ne' (by positivity), Real.log_pow, Real.log_pow] at lo hi
  push_cast at lo hi
  have sub : Ioc (min (B - m) (B - 2 * k)) (max (B - m) (B - 2 * k)) ⊆ {j ∈ range N | (step k ^ B)⁻¹ * step k ^ m * step k ^ j ∈ Set.uIcc 1 μ} := fun j h => by
    rw [mem_Ioc] at h
    refine mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩
    have x0 : 0 < (step k ^ B)⁻¹ * step k ^ m * step k ^ j := by positivity
    rw [Set.mem_uIcc, ← Real.log_le_log_iff x0 μ0, ← Real.log_le_log_iff μ0 x0, ← Real.log_nonneg_iff x0, ← Real.log_nonpos_iff x0.le]
    simp (disch := positivity) only [Real.log_mul, Real.log_inv, Real.log_pow]
    refine (show B ≤ m + j ∧ 2 * k + j ≤ B ∨ m + j ≤ B ∧ B + 1 ≤ 2 * k + j by omega).imp ?_ ?_ <;> intro h <;> rify at h <;> constructor <;> nlinarith [h.1, h.2]
  have card := card_le_card sub
  generalize #{j ∈ range N | (step k ^ B)⁻¹ * step k ^ m * step k ^ j ∈ Set.uIcc 1 μ} = n at card ⊢
  rw [Nat.card_Ioc] at card
  have ⟨a, b⟩ : m ≤ 2 * k + n ∧ 2 * k ≤ m + n := by omega
  rify at a b
  have : |1 - μ| ≤ 2 * (n + 1) * (step k).log := by
    have : 0 ≤ (n + 1) * (step k).log := by positivity
    have c := Real.log_le_sub_one_of_pos μ0
    have d := mul_le_mul_of_nonneg_left ((Real.one_sub_inv_le_log_of_pos μ0).trans (show _ ≤ (n + 1) * (step k).log by nlinarith)) μ0.le
    rw [mul_sub, mul_inv_cancel₀ μ0.ne'] at d
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  linear_combination k / 2 * this + (n + 1) * L1

def Short (e ε μ δ x : ℝ) (h h' : ℝ → ℝ) : Prop := μ * h' (x / μ) ≤ h x + x * δ + min x μ - (1 - 30 * e) * min x 1 - if x ∈ Set.uIcc 1 μ then ε else 0

theorem exists_grid {ℓ : ℕ} (e0 : 0 < e) (e1 : e ≤ 1 / 30) (deep : 1 ≤ 2 ^ ℓ * e) (hμ : μ ∈ Set.Icc (1 / 2) 2) (hε : ε ∈ Set.Icc 0 1)
    (big : 1000 * e * (ℓ + 1) ≤ ε * |1 - μ|) : ∃ k > 0, ∃ b ∈ Set.Ioc 0 e, ∃ N > (0 : ℕ), ∀ N' ≥ N, ∀ h h', IsHull h → IsHull h' → (∀ x > 0, h x ≤ 2) →
      (1 - 3 * e) * e ≤ h e → (∀ x ≥ b, Short e ε μ (1 / N') x h h') → entropy k (b * step k ^ (2 * k)) N' h' + (k + 1) * (2 + e) + 7 < entropy k b N h := by
  obtain ⟨k, ke⟩ := exists_nat_gt (1 / e)
  obtain ⟨⟨μ1, μ2⟩, ε0, ε1⟩ := And.intro hμ hε
  have p : 0 < k := Nat.cast_pos.1 (lt_trans (by positivity) ke)
  have μ0 : 0 < μ := by linarith
  replace ke := ((div_lt_iff₀ e0).1 ke).le
  have q1 : 1 < step k := by simpa
  have two : 2 ≤ step k ^ k := by simpa [p.ne', one_add_one_eq_two] using one_add_mul_le_pow (a := (k : ℝ)⁻¹) (le_trans (by simp) (inv_nonneg.2 k.cast_nonneg)) k
  obtain ⟨m, lo, hi⟩ := exists_nat_pow_near (x := μ * step k ^ (2 * k)) (by grw [pow_mul', ← two, ← μ1]; norm_num) q1
  have m3 : m ≤ 3 * k := (pow_le_pow_iff_right₀ q1).1 (by grw [lo, μ2.trans two]; apply le_of_eq; ring)
  obtain ⟨B, hB⟩ : ∃ B, B = 3 * k + k * ℓ := ⟨_, rfl⟩
  have count {N} := le_card_between (N := N) (B := B) p μ0 μ2 lo hi.le
  set b := (step k ^ B)⁻¹ with hb
  have b0 : 0 < b := by positivity
  have small {a} (l : a ≤ 3 * k) : b * step k ^ a ≤ e := by
    rw [hb, inv_mul_le_iff₀ (by positivity), hB, pow_add, mul_assoc, pow_mul _ k]
    grw [← two, ← deep, mul_one]; exact pow_le_pow_right₀ q1.le l
  obtain ⟨N, long, far⟩ := ((eventually_gt_atTop B).and (((tendsto_pow_atTop_atTop_of_one_lt q1).const_mul_atTop b0).eventually_ge_atTop ((k + 1) * 2))).exists
  refine ⟨k, p, b, ⟨b0, by simpa using small (Nat.zero_le _)⟩, N, by omega, fun N' le h h' H H' bdd full short => ?_⟩
  have tail {h} (l : ∀ x > 0, h x ≤ 2) (a) : entropy k b a h + entropy k (b * step k ^ a) N' h ≤ entropy k b N h + 1 := by
    obtain ⟨n, e⟩ := Nat.exists_eq_add_of_le (show N ≤ a + N' by omega)
    grw [← entropy_add, e, entropy_add, entropy_le_of_le (N := n) p (by positivity) zero_le_two l, ← mul_div_assoc, div_le_one_of_le₀ far (by positivity)]
  have flat {a} (l : a ≤ 3 * k) : a ≤ entropy k b a (min · 1) := by simpa using isHull_min.le_entropy (c := 1) b0 ((small l).trans (by linarith))
  have sum : entropy k (b * step k ^ (2 * k)) N' h' ≤ entropy k (b * step k ^ m) N' h + ∑ _ ∈ range N', 1 / (N' : ℝ) +
      step k * entropy k (b * step k ^ (2 * k)) N' (min · 1) - (1 - 30 * e) * entropy k (b * step k ^ m) N' (min · 1) -
      ε / 2 * #{j ∈ range N' | b * step k ^ m * step k ^ j ∈ Set.uIcc 1 μ} := by
    simp only [entropy, natCast_card_filter, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_le_sum fun j _ => ?_
    have s := short (b * step k ^ m * step k ^ j) (by grw [← one_le_pow₀ (n := m) q1.le, ← one_le_pow₀ (n := j) q1.le]; simp)
    have l₁ : b * step k ^ m * step k ^ j / μ ≤ b * step k ^ (2 * k) * step k ^ j := by grw [lo]; apply le_of_eq; field_simp
    have l₂ : μ / (b * step k ^ m * step k ^ j) ≤ step k * (1 / (b * step k ^ (2 * k) * step k ^ j)) := by grw [(le_div_iff₀ (by positivity)).2 hi.le, pow_succ _ m]; apply le_of_eq; field_simp
    have ⟨x0, y0⟩ : 0 < b * step k ^ m * step k ^ j ∧ 0 < b * step k ^ (2 * k) * step k ^ j := by constructor <;> positivity
    generalize b * step k ^ m * step k ^ j = x at *
    generalize b * step k ^ (2 * k) * step k ^ j = y at *
    have l₃ : min x μ / x ≤ step k * (min y 1 / y) := by
      rw [← min_div_div_right x0.le, ← min_div_div_right y0.le, div_self x0.ne', div_self y0.ne', mul_min_of_nonneg _ _ (by positivity), mul_one]; gcongr
    have l₄ : ε / 2 * (if x ∈ Set.uIcc 1 μ then 1 else 0) ≤ (if x ∈ Set.uIcc 1 μ then ε else 0) / x := by
      split_ifs with h
      exacts [by rw [mul_one]; gcongr; exact h.2.trans (max_le one_le_two μ2), by simp]
    unfold Short at s
    linear_combination (norm := (apply le_of_eq; field_simp; ring)) H'.anti l₁ + s / x + l₃ + l₄
  have Z : entropy k b N (min · 1) ≤ k * (ℓ + 5) := by
    grw [isHull_min.entropy_mono b0 (N.le_add_left B), entropy_add, isHull_min.entropy_le_card b0,
      entropy_le_of_le p (by positivity) zero_le_one fun _ _ => min_le_right .., hb, inv_mul_cancel₀ (by positivity), hB]
    push_cast; linarith [show (1 : ℝ) ≤ k from mod_cast p]
  have a₁ := tail bdd m
  grw [← H.le_entropy b0 (small m3), ← full, mul_div_cancel_right₀ _ e0.ne'] at a₁
  have a₂ := tail (h := (min · 1)) (by simp) (2 * k)
  grw [← flat (by omega)] at a₂
  have a₃ := isHull_min.entropy_mono (k := k) b0 (le.trans (N'.le_add_left m))
  grw [entropy_add, isHull_min.entropy_le_card (N := m) b0] at a₃
  grw [← count (by omega), sum_const, card_range, nsmul_eq_mul, mul_one_div, div_self_le_one] at sum
  rify at m3 a₂ p
  have k1 : (1 : ℝ) ≤ k := mod_cast Nat.cast_pos.1 p
  have a₄ : entropy k (b * step k ^ (2 * k)) N' (min · 1) / k ≤ ℓ + 5 := (div_le_iff₀' p).2 (by linarith)
  have : 0 ≤ 1 - 30 * e := by linarith
  have pos : 0 < k * e * (219 * ℓ + 70) + 30 * e * m := by positivity
  generalize entropy k (b * step k ^ (2 * k)) N' (min · 1) = X at *
  rw [show step k * X = X + X / k by unfold step; ring] at sum
  linear_combination sum + a₁ + a₂ + (1 - 30 * e) * a₃ + a₄ + 30 * e * Z + 3 * e * m3 + k / 4 * big + ε1 / 2 + e * k1 + (ℓ + 19) * ke + pos

end RankTwoForms.Congruence.Spread
