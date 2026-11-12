import WitnessedDifference.ForwardDifferenceCertificates

/-!
# The harmonic vector: l2-Cauchy with a modulus, not l1-Cauchy, no finitely supported limit

Source: TFQM (the finite quantum mechanics repository) at revision
`127b1519ded2786543d727ecb666dcdf079c1795`, `code/rust/src/qm/hilbert_lift_completion.rs`
(the harmonic replay of `HilbertLiftRationalUniformity.lean`, a Mathlib file that is not
used) and `dag/derivations/10_finite_qm_core/sources/finite_quantum_mechanics_proofs.md`
(section 6, the Hilbert lift). This module is a Lean 4.33 core-only reconstruction from the
stated claims over the constructive rational carrier `Q` of
`WitnessedDifference.FiniteHermitianization`, with the order facts and `natQ` of
`WitnessedDifference.ForwardDifferenceCertificates`; nothing is copied.

Layer: formal distinction. Two uniformities on the space `c00(Q)` of finitely supported
rational sequences are separated by one explicit sequence: the l2 uniformity sees it as
Cauchy, the l1 uniformity does not, and no point of `c00(Q)` is its l2 limit. Choosing the
l2 completion is therefore a choice, not forced by the rational finite data. This is not a
structural obstruction and not a performed witnessing; no real number and no completion is
constructed.

Content. `recip n = 1 / n` (with the carrier's `1 / 0 = 0`); the harmonic vector
`harm N i = 1 / (i + 1)` for `i < N`, else `0`. `sumMap φ f g B = Σ_{i < B} φ (f i) (g i)` with
`sqDist` (`φ a b = (a - b)²`, the squared l2 distance on coordinates below `B`) and `linDist`
(`φ a b = a - b`); `tailSum ψ n k = Σ_{j < k} ψ (n + j + 1)`.
* `sq_step`: `1 / (i + 1)² ≤ 1 / i - 1 / (i + 1)` for `i ≥ 1` (fails at `i = 0`).
* `sq_tail_le`: the telescoping bound `Σ_{n ≤ i < n + k} 1 / (i + 1)² ≤ 1 / n - 1 / (n + k)`,
  `n ≥ 1`.
* `harm_sumMap`: for every `φ` with `φ a a = 0`, the sum over coordinates below `n + j` of
  `φ (h_{n+j} i) (h_n i)` is `Σ_{n ≤ i < n + j} φ (1 / (i + 1)) 0`; `harm_sqDist` and
  `harm_linDist` are its two instances, and `harm_diff_nonneg` (every coordinate of
  `h_{n+j} - h_n` is nonnegative) makes `linDist` the l1 distance.
* `l2_cauchy_modulus`: `‖h_{n+j} - h_n‖₂² < 1 / (k + 1)` whenever `n ≥ k + 1`: the modulus is
  `k ↦ k + 1`, with the strict inequality of the legacy `HasModulusL2`; `modulus_k_fails` is the
  legacy control that `k ↦ k` fails at `k = 0` (`‖h_1 - h_0‖₂² = 1`).
* `l2_norm_le_two`: `‖h_N‖₂² ≤ 2` for every `N`.
* `l1_gap`: `‖h_{2n} - h_n‖₁ ≥ 1 / 2` for `n ≥ 1`, so the sequence is not l1-Cauchy.
* `no_finite_support_limit`: for every `f` vanishing from index `M` on, every `N > M` and every
  window `B > M`, `‖h_N - f‖₂² ≥ 1 / (M + 1)²` (on coordinates below `B`).
* `coordinate_sum_unbounded`: the coordinate-sum functional takes the value
  `Σ_{i < 2^k} 1 / (i + 1) ≥ 1 + k / 2` on `h_{2^k}`, so it is unbounded on a set of l2 norm
  squared at most `2`.

Admissions: `S0_lean_core_host`; the carrier `Q` of FiniteHermitianization (rational data only,
`0⁻¹ = 0`; no real-valued statement is claimed); the two distances are the finite sums named
above, read off on a supplied window of coordinates (a vector of `c00(Q)` is a function
`Nat → Q` together with a support bound, and the window is that bound).

Bounds. `l2_cauchy_modulus` is an upper bound. Task: bound the squared l2 distance of two
harmonic vectors past index `n`. Comparison class: index thresholds `n` as a function of the
target precision `1 / (k + 1)`. Cost measure: the threshold `k + 1`. It is sufficient, not shown
least. `l1_gap` and `no_finite_support_limit` are lower bounds on distances (task: separate the
harmonic sequence from l1-Cauchy sequences and from points of `c00(Q)`; comparison class: the
pairs `(h_{2n}, h_n)` with `n ≥ 1`, and the finitely supported `f` with support below `M`; cost
measure: the distance in `Q`).

Not carried: the completion itself, any real or Hilbert-space statement, the Rust exact values
for sample `N` beyond what the theorems give, and the claim that every l1-bounded functional
fails to extend (only the coordinate sum is treated).
-/

namespace WitnessedDifference.LogFormEnclosures

open WitnessedDifference.FiniteHermitianization
open WitnessedDifference

local notation "natQ" => ForwardDifferenceCertificates.natQ

/-! ## Order and reciprocal facts on `Q` -/

theorem q_le_refl (a : Q) : a ≤ a := ForwardDifferenceCertificates.le_refl a

theorem q_le_trans {a b c : Q} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c :=
  ForwardDifferenceCertificates.le_trans h1 h2

theorem q_sub_zero (a : Q) : a - 0 = a := by
  rw [Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]

theorem q_add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  rw [Q.le_iff_sub_nonneg] at h1 h2 ⊢
  have e : b + d - (a + c) = (b - a) + (d - c) := by rat_ring
  rw [e]
  exact Q.add_nonneg h1 h2

theorem q_le_add_of_nonneg {a b : Q} (hb : 0 ≤ b) : a ≤ a + b := by
  rw [Q.le_iff_sub_nonneg]
  have e : a + b - a = b := by rat_ring
  rw [e]
  exact hb

theorem q_lt_iff_sub_pos (a b : Q) : a < b ↔ 0 < b - a := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      change (a.num * b.den < b.num * a.den) ↔ (0 * (b.den * a.den) < (b.num * a.den - a.num * b.den) * 1)
      have h0 : 0 * (b.den * a.den) = 0 := Int.zero_mul _
      constructor <;> intro h <;> omega

theorem q_sub_le_self {a b : Q} (hb : 0 ≤ b) : a - b ≤ a := by
  rw [Q.le_iff_sub_nonneg]
  have e : a - (a - b) = b := by rat_ring
  rw [e]
  exact hb

/-- `1 / n` in `Q`, with `1 / 0 = 0`. -/
def recip (n : Nat) : Q := (natQ n)⁻¹

theorem natQ_add (a : Nat) : ∀ d : Nat, natQ (a + d) = natQ a + natQ d
  | 0 => by
      show natQ a = natQ a + 0
      rw [Q.add_zero]
  | d + 1 => by
      show natQ (a + d) + 1 = natQ a + (natQ d + 1)
      rw [natQ_add a d, Q.add_assoc]

theorem recip_pos {n : Nat} (hn : 0 < n) : 0 < recip n :=
  Q.inv_pos.mpr (ForwardDifferenceCertificates.natQ_pos n hn)

theorem recip_nonneg : ∀ n : Nat, 0 ≤ recip n
  | 0 => q_le_refl 0
  | n + 1 => ForwardDifferenceCertificates.le_of_lt (recip_pos (Nat.succ_pos n))

theorem natQ_mul_recip {n : Nat} (hn : 0 < n) : natQ n * recip n = 1 :=
  Q.mul_inv_cancel _ (ForwardDifferenceCertificates.natQ_ne_zero hn)

/-- `1 / a - 1 / (a + d) = (1 / a) (1 / (a + d)) d` for `a ≥ 1`. -/
theorem sub_recip {a : Nat} (d : Nat) (ha : 0 < a) :
    recip a - recip (a + d) = recip a * recip (a + d) * natQ d := by
  have h1 := natQ_mul_recip ha
  have h2 := natQ_mul_recip (Nat.lt_of_lt_of_le ha (Nat.le_add_right a d))
  have e : natQ d = natQ (a + d) - natQ a := by
    rw [natQ_add]
    rat_ring
  rw [e]
  calc recip a - recip (a + d)
      = recip a * 1 - 1 * recip (a + d) := by rat_ring
    _ = recip a * (natQ (a + d) * recip (a + d)) - (natQ a * recip a) * recip (a + d) := by
        rw [h1, h2]
    _ = recip a * recip (a + d) * (natQ (a + d) - natQ a) := by rat_ring

theorem recip_anti {a b : Nat} (ha : 0 < a) (hab : a ≤ b) : recip b ≤ recip a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [Q.le_iff_sub_nonneg, sub_recip d ha]
  exact Q.mul_nonneg (Q.mul_nonneg (recip_nonneg a) (recip_nonneg (a + d)))
    (ForwardDifferenceCertificates.natQ_nonneg d)

/-- The telescoping step `1 / (i + 1)² ≤ 1 / i - 1 / (i + 1)`, for `i ≥ 1`. -/
theorem sq_step {i : Nat} (hi : 1 ≤ i) :
    recip (i + 1) * recip (i + 1) ≤ recip i - recip (i + 1) := by
  have e1 := sub_recip 1 hi
  have n1 : natQ 1 = 1 := by decide
  rw [n1, Q.mul_one] at e1
  rw [Q.le_iff_sub_nonneg, e1]
  have e2 : recip i * recip (i + 1) - recip (i + 1) * recip (i + 1)
      = recip (i + 1) * (recip i - recip (i + 1)) := by rat_ring
  rw [e2, e1]
  exact Q.mul_nonneg (recip_nonneg _) (Q.mul_nonneg (recip_nonneg _) (recip_nonneg _))

/-! ## Finite sums, the harmonic vector and the two distances -/

/-- `Σ_{j < k} ψ (n + j + 1)`. -/
def tailSum (ψ : Nat → Q) (n : Nat) : Nat → Q
  | 0 => 0
  | k + 1 => tailSum ψ n k + ψ (n + k + 1)

/-- `Σ_{i < B} φ (f i) (g i)`. -/
def sumMap (φ : Q → Q → Q) (f g : Nat → Q) : Nat → Q
  | 0 => 0
  | B + 1 => sumMap φ f g B + φ (f B) (g B)

/-- The squared l2 distance on the coordinates below `B`. -/
def sqDist (f g : Nat → Q) (B : Nat) : Q := sumMap (fun a b => (a - b) * (a - b)) f g B

/-- The coordinate sum of `f - g` below `B` (the l1 distance when `f - g ≥ 0`). -/
def linDist (f g : Nat → Q) (B : Nat) : Q := sumMap (fun a b => a - b) f g B

/-- The harmonic vector `h_N = Σ_{i < N} (1 / (i + 1)) e_i`. -/
def harm (N i : Nat) : Q := if i < N then recip (i + 1) else 0

theorem sumMap_congr (φ : Q → Q → Q) {f f' g g' : Nat → Q} :
    ∀ B : Nat, (∀ i, i < B → f i = f' i) → (∀ i, i < B → g i = g' i) →
      sumMap φ f g B = sumMap φ f' g' B
  | 0, _, _ => rfl
  | B + 1, hf, hg => by
      show sumMap φ f g B + φ (f B) (g B) = sumMap φ f' g' B + φ (f' B) (g' B)
      rw [sumMap_congr φ B (fun i hi => hf i (Nat.lt_succ_of_lt hi))
        (fun i hi => hg i (Nat.lt_succ_of_lt hi)), hf B (Nat.lt_succ_self B),
        hg B (Nat.lt_succ_self B)]

theorem sumMap_self (φ : Q → Q → Q) (hφ : ∀ a, φ a a = 0) (f : Nat → Q) :
    ∀ B : Nat, sumMap φ f f B = 0
  | 0 => rfl
  | B + 1 => by
      show sumMap φ f f B + φ (f B) (f B) = 0
      rw [sumMap_self φ hφ f B, hφ, Q.add_zero]

/-- On the coordinates below `n + j`, `h_{n+j}` and `h_n` differ exactly at `n ≤ i < n + j`,
by `1 / (i + 1)`. -/
theorem harm_sumMap (φ : Q → Q → Q) (hφ : ∀ a, φ a a = 0) (n : Nat) :
    ∀ j : Nat, sumMap φ (harm (n + j)) (harm n) (n + j) = tailSum (fun i => φ (recip i) 0) n j
  | 0 => sumMap_self φ hφ _ _
  | j + 1 => by
      show sumMap φ (harm (n + j + 1)) (harm n) (n + j) +
          φ (harm (n + j + 1) (n + j)) (harm n (n + j)) =
        tailSum (fun i => φ (recip i) 0) n j + φ (recip (n + j + 1)) 0
      have hc : sumMap φ (harm (n + j + 1)) (harm n) (n + j) =
          sumMap φ (harm (n + j)) (harm n) (n + j) :=
        sumMap_congr φ (n + j) (fun i hi => by
          unfold harm
          rw [if_pos (Nat.lt_succ_of_lt hi), if_pos hi]) (fun _ _ => rfl)
      have h1 : harm (n + j + 1) (n + j) = recip (n + j + 1) := if_pos (Nat.lt_succ_self _)
      have h2 : harm n (n + j) = 0 := if_neg (Nat.not_lt.mpr (Nat.le_add_right n j))
      rw [hc, harm_sumMap φ hφ n j, h1, h2]

theorem harm_sqDist (n j : Nat) :
    sqDist (harm (n + j)) (harm n) (n + j) = tailSum (fun i => recip i * recip i) n j := by
  have e : (fun i => (recip i - 0) * (recip i - 0)) = (fun i => recip i * recip i) := by
    funext i
    rw [q_sub_zero]
  rw [← e]
  exact harm_sumMap _ (fun a => by rw [Q.sub_self, Q.mul_zero]) n j

theorem harm_linDist (n j : Nat) :
    linDist (harm (n + j)) (harm n) (n + j) = tailSum recip n j := by
  have e : (fun i => recip i - 0) = recip := by
    funext i
    rw [q_sub_zero]
  rw [← e]
  exact harm_sumMap _ (fun a => Q.sub_self a) n j

theorem harm_diff_nonneg (n j i : Nat) : 0 ≤ harm (n + j) i - harm n i := by
  unfold harm
  by_cases h1 : i < n
  · rw [if_pos h1, if_pos (Nat.lt_of_lt_of_le h1 (Nat.le_add_right n j)), Q.sub_self]
    exact q_le_refl 0
  · rw [if_neg h1, q_sub_zero]
    by_cases h2 : i < n + j
    · rw [if_pos h2]
      exact recip_nonneg _
    · rw [if_neg h2]
      exact q_le_refl 0

/-! ## The l2 side -/

/-- `Σ_{n ≤ i < n + k} 1 / (i + 1)² ≤ 1 / n - 1 / (n + k)`, for `n ≥ 1`. -/
theorem sq_tail_le {n : Nat} (hn : 1 ≤ n) :
    ∀ k : Nat, tailSum (fun i => recip i * recip i) n k ≤ recip n - recip (n + k)
  | 0 => by
      show (0 : Q) ≤ recip n - recip n
      rw [Q.sub_self]
      exact q_le_refl 0
  | k + 1 => by
      show tailSum (fun i => recip i * recip i) n k + recip (n + k + 1) * recip (n + k + 1)
          ≤ recip n - recip (n + k + 1)
      have h := q_add_le_add (sq_tail_le hn k)
        (sq_step (Nat.le_trans hn (Nat.le_add_right n k)))
      have e : recip n - recip (n + k) + (recip (n + k) - recip (n + k + 1))
          = recip n - recip (n + k + 1) := by rat_ring
      rw [e] at h
      exact h

/-- l2-Cauchy with modulus `k ↦ k + 1`: past index `k + 1` every squared distance is at most
`1 / (k + 1)`. -/
theorem l2_cauchy_modulus (k n j : Nat) (hn : k + 1 ≤ n) :
    sqDist (harm (n + j)) (harm n) (n + j) < recip (k + 1) := by
  rw [harm_sqDist, q_lt_iff_sub_pos]
  have h1 := sq_tail_le (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le k)) hn) j
  have h2 := recip_anti (Nat.succ_pos k) hn
  rw [Q.le_iff_sub_nonneg] at h1 h2
  have hp : 0 < recip (n + j) :=
    recip_pos (Nat.lt_of_lt_of_le (Nat.succ_pos k) (Nat.le_trans hn (Nat.le_add_right n j)))
  have e : recip (k + 1) - tailSum (fun i => recip i * recip i) n j =
      recip (n + j) + ((recip (k + 1) - recip n) +
        (recip n - recip (n + j) - tailSum (fun i => recip i * recip i) n j)) := by rat_ring
  rw [e]
  exact ForwardDifferenceCertificates.pos_add_nonneg hp (Q.add_nonneg h2 h1)

/-- The legacy control: the modulus `k ↦ k` fails at `k = 0`, since `‖h_1 - h_0‖₂² = 1`. -/
theorem modulus_k_fails : ¬ sqDist (harm (0 + 1)) (harm 0) (0 + 1) < recip (0 + 1) := by decide

/-- Every `h_N` has squared l2 norm at most `2` (`h_0` is the zero vector). -/
theorem l2_norm_le_two (N : Nat) : sqDist (harm N) (harm 0) N ≤ 2 := by
  have key : ∀ m : Nat, tailSum (fun i => recip i * recip i) 0 (m + 1) ≤ 2 - recip (m + 1) := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
        show tailSum (fun i => recip i * recip i) 0 (m + 1) +
            recip (0 + (m + 1) + 1) * recip (0 + (m + 1) + 1) ≤ 2 - recip (m + 1 + 1)
        rw [Nat.zero_add]
        have h := q_add_le_add ih (sq_step (Nat.succ_le_succ (Nat.zero_le m)))
        have e : 2 - recip (m + 1) + (recip (m + 1) - recip (m + 1 + 1)) = 2 - recip (m + 1 + 1) := by
          rat_ring
        rw [e] at h
        exact h
  have h0 := harm_sqDist 0 N
  rw [Nat.zero_add] at h0
  rw [h0]
  cases N with
  | zero => decide
  | succ m => exact q_le_trans (key m) (q_sub_le_self (recip_nonneg _))

/-! ## The l1 side and the coordinate sum -/

theorem tail_ge_count {n : Nat} :
    ∀ k : Nat, k ≤ n → natQ k * recip (n + n) ≤ tailSum recip n k
  | 0, _ => by
      show natQ 0 * recip (n + n) ≤ 0
      have e : natQ 0 * recip (n + n) = 0 := Q.zero_mul _
      rw [e]
      exact q_le_refl 0
  | k + 1, hk => by
      show (natQ k + 1) * recip (n + n) ≤ tailSum recip n k + recip (n + k + 1)
      have e : (natQ k + 1) * recip (n + n) = natQ k * recip (n + n) + recip (n + n) := by rat_ring
      rw [e]
      exact q_add_le_add (tail_ge_count k (Nat.le_of_succ_le hk))
        (recip_anti (Nat.succ_pos _) (Nat.add_le_add_left hk n))

/-- `‖h_{2n} - h_n‖₁ ≥ 1 / 2` for `n ≥ 1`: the harmonic sequence is not l1-Cauchy. -/
theorem l1_gap {n : Nat} (hn : 1 ≤ n) : recip 2 ≤ linDist (harm (n + n)) (harm n) (n + n) := by
  rw [harm_linDist]
  have h := tail_ge_count n (Nat.le_refl n)
  have hx : natQ n ≠ 0 := ForwardDifferenceCertificates.natQ_ne_zero hn
  have n2 : natQ 2 = 2 := by decide
  have e : natQ n * recip (n + n) = recip 2 := by
    unfold recip
    rw [natQ_add, ← Q.two_mul, ← n2, Q.inv_mul_rev, ← Q.mul_assoc, Q.mul_inv_cancel _ hx,
      Q.one_mul]
  rw [e] at h
  exact h

theorem tailSum_shift (ψ : Nat → Q) (n : Nat) :
    ∀ k : Nat, tailSum ψ 0 (n + k) = tailSum ψ 0 n + tailSum ψ n k
  | 0 => by
      show tailSum ψ 0 n = tailSum ψ 0 n + 0
      rw [Q.add_zero]
  | k + 1 => by
      show tailSum ψ 0 (n + k) + ψ (0 + (n + k) + 1) = tailSum ψ 0 n + (tailSum ψ n k + ψ (n + k + 1))
      rw [tailSum_shift ψ n k, Nat.zero_add, Q.add_assoc]

/-- The coordinate-sum functional on `h_N` is the harmonic number `Σ_{i < N} 1 / (i + 1)`. -/
theorem coordinate_sum_harm (N : Nat) : linDist (harm N) (harm 0) N = tailSum recip 0 N := by
  have h := harm_linDist 0 N
  rw [Nat.zero_add] at h
  exact h

/-- `Σ_{i < 2^k} 1 / (i + 1) ≥ 1 + k / 2`: the coordinate sum is unbounded on the harmonic
vectors, whose squared l2 norms stay at most `2` (`l2_norm_le_two`). -/
theorem coordinate_sum_unbounded :
    ∀ k : Nat, natQ k * recip 2 + 1 ≤ linDist (harm (2 ^ k)) (harm 0) (2 ^ k)
  | 0 => by decide
  | k + 1 => by
      rw [coordinate_sum_harm] at *
      have ih := coordinate_sum_unbounded k
      rw [coordinate_sum_harm] at ih
      have hp : 1 ≤ 2 ^ k := Nat.two_pow_pos k
      have hgap := l1_gap hp
      rw [harm_linDist] at hgap
      rw [Nat.pow_succ, Nat.mul_two, tailSum_shift]
      have e : natQ (k + 1) * recip 2 + 1 = (natQ k * recip 2 + 1) + recip 2 := by
        show (natQ k + 1) * recip 2 + 1 = (natQ k * recip 2 + 1) + recip 2
        rat_ring
      rw [e]
      exact q_add_le_add ih hgap

/-! ## No finitely supported limit -/

theorem sqDist_nonneg (f g : Nat → Q) : ∀ B : Nat, 0 ≤ sqDist f g B
  | 0 => q_le_refl 0
  | B + 1 => Q.add_nonneg (sqDist_nonneg f g B) (rat_square_nonnegative _)

theorem sqDist_ge_term (f g : Nat → Q) {i : Nat} :
    ∀ B : Nat, i < B → (f i - g i) * (f i - g i) ≤ sqDist f g B
  | 0, h => absurd h (Nat.not_lt_zero i)
  | B + 1, h => by
      show (f i - g i) * (f i - g i) ≤ sqDist f g B + (f B - g B) * (f B - g B)
      match Nat.lt_or_ge i B with
      | Or.inl hlt =>
          exact q_le_trans (sqDist_ge_term f g B hlt)
            (q_le_add_of_nonneg (rat_square_nonnegative _))
      | Or.inr hge =>
          have heq : i = B := Nat.le_antisymm (Nat.le_of_lt_succ h) hge
          rw [heq, Q.add_comm]
          exact q_le_add_of_nonneg (sqDist_nonneg f g B)

/-- No `f` supported below `M` is within `1 / (M + 1)` (squared) of any `h_N` with `N > M`. -/
theorem no_finite_support_limit (f : Nat → Q) (M : Nat) (hf : ∀ i, M ≤ i → f i = 0)
    (N B : Nat) (hN : M < N) (hB : M < B) :
    recip (M + 1) * recip (M + 1) ≤ sqDist (harm N) f B := by
  have h := sqDist_ge_term (harm N) f B hB
  have h1 : harm N M = recip (M + 1) := if_pos hN
  rw [h1, hf M (Nat.le_refl M), q_sub_zero] at h
  exact h

end WitnessedDifference.LogFormEnclosures
