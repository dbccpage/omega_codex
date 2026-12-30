import Gln.Reciprocity.FontaineMazur.Traces.Readings.Sample
import Gln.Reciprocity.FontaineMazur.Traces.Boxes.Defs
import Gln.Reciprocity.FontaineMazur.Traces.Digits
import Gln.Reciprocity.FontaineMazur.Primes.Density

noncomputable section

open Finset Real CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace BigOperators Pointwise

namespace FontaineMazurTheory.Traces.Rep

variable (R : Rep) {n : ℕ}

def dim : ℕ := Fintype.card R.Copy * Fintype.card R.Index

theorem dim_pos : 0 < R.dim := mul_pos Fintype.card_pos Fintype.card_pos

theorem half_le_log_ℓ : 1 / 2 ≤ log R.ℓ :=
  le_trans (by linarith [log_two_gt_d9]) (log_le_log two_pos (mod_cast R.prime.1.two_le))

theorem norm_whole_sq_le (P : Points) (n : ℕ) : ‖P.whole (R.Sample n)‖ ^ 2 ≤ R.dim * (n * log R.ℓ) := by
  obtain ⟨e, le, he⟩ := R.card_sample n
  rw [P.norm_whole_sq, he, Nat.cast_pow, log_pow, ← mul_assoc, mul_comm (R.dim : ℝ)]
  gcongr
  exact_mod_cast le

theorem le_norm_whole_sq (P : Points) (n : ℕ) : n * log R.ℓ ≤ ‖P.whole (R.Sample n)‖ ^ 2 := by
  have : Function.Surjective (R.read n 1 1) := fun a =>
    ⟨a • (R.r : ZMod (R.ℓ ^ n))⁻¹ • R.vec n 1 1, by simp⟩
  have := Nat.card_le_card_of_surjective _ this
  rw [Nat.card_zmod] at this
  rw [P.norm_whole_sq, ← log_pow]
  exact log_le_log (mod_cast pow_pos R.prime.1.pos n) (mod_cast this)

def Fits (e : ℝ) (S S' : Digits R.ℓ n) (Q : ℝ) : Prop :=
  S'.k ≤ S.k ∧
    ∑ p ∈ window 2 Q, log p / p * S.carry (PadicInt.toZModPow n (R.trace p 1) • S'.diff) ≤ e

structure Admissible (e X₁ : ℝ) (S : Digits R.ℓ n) : Prop where
  le_k : R.copyLevel ≤ S.k
  k_le : S.k + R.copyLevel ≤ n
  carry_le : S.carry S.diff ≤ e
  fits : ∀ {Q}, X₁ ≤ Q → Q ≤ X₁ ^ 2 → R.Fits e S S Q

variable {R} {e e' X₁ Q : ℝ} {S S' : Digits R.ℓ n}

theorem Fits.mono (h : R.Fits e S S' Q) (le : e ≤ e') : R.Fits e' S S' Q := ⟨h.1, h.2.trans le⟩

theorem Admissible.mono (h : R.Admissible e X₁ S) (le : e ≤ e') : R.Admissible e' X₁ S :=
  ⟨h.1, h.2, h.3.trans le, fun a b => (h.4 a b).mono le⟩

theorem weight_window_two_le (pos : 0 < Q) : weight (window 2 Q) ≤ 12 := by
  refine (Primes.sum_weight_le (u := log Q) zero_le_two fun p hp => ?_).trans (by norm_num)
  obtain ⟨prime, ge, lt⟩ := mem_window.1 hp
  refine ⟨prime, log_le_log pos ge, (log_le_log (pos.trans_le ge) lt.le).trans ?_⟩
  rw [log_mul (exp_ne_zero _) pos.ne', log_exp, add_comm]

theorem admissible_of_carry_le (pos : 0 < X₁) (first : R.first ≤ X₁) (le_k : R.copyLevel ≤ S.k)
    (k_le : S.k + R.copyLevel ≤ n) (one : S.carry S.diff ≤ e) (h : ∀ p, R.Good p → p ≤ 9 * X₁ ^ 2 →
      S.carry (PadicInt.toZModPow n (R.trace p 1) • S.diff) ≤ e) : R.Admissible (12 * e) X₁ S := by
  have nonneg := (S.carry_nonneg _).trans one
  refine ⟨le_k, k_le, by linarith, fun {Q} ge le => ⟨le_rfl, ?_⟩⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (weight_window_two_le (pos.trans_le ge)) nonneg)
  rw [weight, sum_mul]
  refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (Primes.weight_nonneg p)
  obtain ⟨prime, ge', lt⟩ := mem_window.1 hp
  have : exp 2 ≤ 9 := by
    rw [← one_add_one_eq_two, exp_add]
    nlinarith [exp_one_lt_d9, exp_pos 1]
  exact h p ⟨prime, mod_cast first.trans (ge.trans ge')⟩ (by nlinarith)

variable (R)

structure AreBoxes {γ : ℝ} (M : R.Level (R.level n) γ) (θ e X₁ : ℝ)
    (B : Digits R.ℓ n → ℝ → M.Point (R.Sample n)) : Prop where
  isBox : ∀ {S X}, R.Admissible e X₁ S → X₁ ≤ X → M.IsBox θ (B S X)
  mass : ∀ {S X}, R.Admissible e X₁ S → X₁ ≤ X →
    |⟪B S X, M.whole _⟫ - R.dim * S.logCardTops| ≤ θ * ‖M.whole (R.Sample n)‖ ^ 2
  below : ∀ {S S' : Digits R.ℓ n} {X} {a : ZMod (R.ℓ ^ n)}, X₁ ≤ X → S.carry (a • S'.diff) ≤ e →
    M.Below θ (a • ·) (B S X) (B S' X)
  flat : ∀ {S X X'}, R.Admissible e X₁ S → X₁ ≤ X → X ≤ X' → X' ≤ X₁ * X →
    dist (B S X) (B S X') ≤ θ * ‖M.whole (R.Sample n)‖
  below_of_fits : ∀ {S S' X Q}, R.Admissible e X₁ S → R.Admissible e X₁ S' → X₁ ≤ X → X₁ ≤ Q →
    R.Fits e S S' Q → M.Below θ id (B S X) (B S' (X * Q / X₁))
  congruent : ∀ S {X δ q} (j : ℕ), X₁ ≤ X → R.Good q → 0 < δ → δ ≤ X / X₁ →
    𝔼 v, (M.atDepth v δ).dis (B S (q ^ j * X)) (M.relabel (R.left n (M.φ q v ^ j)) (B S X)) ≤
      θ * ‖M.whole (R.Sample n)‖
  spread_le : ∀ {S S' q} (j : ℕ), R.Admissible e X₁ S → R.Admissible e X₁ S' → R.Good q →
    S.spread (PadicInt.toZModPow n (R.trace q j)) S' ≤
      M.rel (B S X₁) (B S' (q ^ j * X₁)) + θ * ‖M.whole (R.Sample n)‖ ^ 2
  general : ∀ S S' {X Q}, X₁ ≤ X → 1 ≤ Q → ∃ exceptions : Finset ℕ, #exceptions ≤ X₁ ^ 2 * Q ∧
    ∀ {q δ} (j : ℕ), R.Good q → q ∉ exceptions → X / X₁ ≤ δ → M.rel (B S X) (B S' (Q * X)) ≤
      𝔼 v : M.Place q, (M.atDepth v δ).rel (B S (q ^ j * X)) (B S' (q ^ j * (Q * X))) +
        θ * ‖M.whole (R.Sample n)‖ ^ 2

variable {R} in
theorem AreBoxes.dist_le {γ θ : ℝ} {M : R.Level (R.level n) γ} {B} (h : R.AreBoxes M θ e X₁ B)
    (one : 1 ≤ X₁) (hS : R.Admissible e X₁ S) (m : ℕ) {X X' : ℝ} (hX : X₁ ≤ X) (ge : X ≤ X')
    (le : X' ≤ X₁ ^ m * X) : dist (B S X) (B S X') ≤ m * (θ * ‖M.whole (R.Sample n)‖) := by
  induction m generalizing X with
  | zero => simp [le_antisymm ge (by simpa using le)]
  | succ m ih =>
    have mid : X ≤ min X' (X₁ * X) := le_min ge (by nlinarith)
    have := h.flat hS hX mid (min_le_right ..)
    have := ih (hX.trans mid) (min_le_left ..) (by
      rw [mul_min_of_nonneg _ _ (by positivity), ← mul_assoc, ← pow_succ]
      exact le_min (le_mul_of_one_le_left (by linarith) (one_le_pow₀ one)) le)
    push_cast
    linarith [dist_triangle (B S X) (B S (min X' (X₁ * X))) (B S X')]

end FontaineMazurTheory.Traces.Rep
