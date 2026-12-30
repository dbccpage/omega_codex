import Mathlib

noncomputable section

namespace DeRhamLocal

open Filter Topology

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

variable {A : Type} [NormedCommRing A] [NormedAlgebra ℚ_[p] A]

variable (p) in
def logSeq (x : A) (k : ℕ) : A := ((p : ℚ_[p]) ^ k)⁻¹ • (x ^ p ^ k - 1)

variable (p) in
def padicBanachLog (x : A) : A := limUnder atTop (logSeq p x)

variable [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]

namespace LogAux

theorem p_pos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
theorem q_pos : (0 : ℝ) < 𝐪 := inv_pos.2 p_pos
theorem q_lt_one : 𝐪 < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
theorem q_sq_lt_one : 𝐪 ^ 2 < 1 := pow_lt_one₀ q_pos.le q_lt_one two_ne_zero
theorem p_ne : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero

theorem norm_inv_pow (k : ℕ) : ‖((p : ℚ_[p]) ^ k)⁻¹‖ = (p : ℝ) ^ k := by
  rw [norm_inv, norm_pow, Padic.norm_p, inv_pow, inv_inv]

omit [NormOneClass A] [CompleteSpace A] in
theorem add_le {a b : A} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖a + b‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

omit [NormOneClass A] [CompleteSpace A] [IsUltrametricDist A] in
theorem mul_le {a b : A} (ha : ‖a‖ ≤ 1) : ‖a * b‖ ≤ ‖b‖ :=
  (norm_mul_le a b).trans (mul_le_of_le_one_left (norm_nonneg _) ha)

omit [CompleteSpace A] in
theorem norm_le_one {x : A} (h : ‖x - 1‖ ≤ 1) : ‖x‖ ≤ 1 := by
  have := add_le h (norm_one (α := A)).le
  rwa [sub_add_cancel] at this

omit [CompleteSpace A] in
theorem second_order {x : A} (h : ‖x - 1‖ ≤ 1) (n : ℕ) :
    ‖x ^ n - 1 - n * (x - 1)‖ ≤ ‖x - 1‖ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : x ^ (n + 1) - 1 - ((n + 1 : ℕ) : A) * (x - 1)
        = x * (x ^ n - 1 - n * (x - 1)) + n * (x - 1) ^ 2 := by push_cast; ring
    rw [e]
    exact add_le ((mul_le (norm_le_one h)).trans ih)
      ((mul_le (IsUltrametricDist.norm_natCast_le_one A n)).trans (norm_pow_le _ _))

omit [NormOneClass A] [CompleteSpace A] [IsUltrametricDist A] in
theorem p_mul (a : A) : (p : A) * a = (p : ℚ_[p]) • a := by
  rw [Algebra.smul_def, map_natCast]

omit [CompleteSpace A] in
theorem step {x : A} {ρ : ℝ} (h : ‖x - 1‖ ≤ ρ) (hq : 𝐪 ≤ ρ) (h1 : ρ ≤ 1) :
    ‖x ^ p - 1‖ ≤ ρ * ‖x - 1‖ := by
  have e : x ^ p - 1 = (x ^ p - 1 - p * (x - 1)) + p * (x - 1) := by ring
  rw [e]
  refine add_le ((second_order (h.trans h1) p).trans ?_) ?_
  · rw [sq]; exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  · rw [p_mul, norm_smul, Padic.norm_p]; exact mul_le_mul_of_nonneg_right hq (norm_nonneg _)

omit [CompleteSpace A] in
theorem steps {x : A} {ρ : ℝ} (h : ‖x - 1‖ ≤ ρ) (hq : 𝐪 ≤ ρ) (h1 : ρ ≤ 1) (k : ℕ) :
    ‖x ^ p ^ k - 1‖ ≤ ρ ^ k * ‖x - 1‖ := by
  have h0 : 0 ≤ ρ := (norm_nonneg _).trans h
  induction k with
  | zero => simp
  | succ k ih =>
    have : ‖x ^ p ^ k - 1‖ ≤ ρ :=
      ih.trans ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ h0 h1)).trans h)
    rw [pow_succ, pow_mul]
    refine (step this hq h1).trans ((mul_le_mul_of_nonneg_left ih h0).trans_eq ?_)
    ring

theorem q_sq_le : 𝐪 ^ 2 ≤ 𝐪 := by
  rw [sq]; exact mul_le_of_le_one_left q_pos.le q_lt_one.le

omit [CompleteSpace A] in
theorem succ_sub {x : A} (hx : ‖x - 1‖ ≤ 𝐪 ^ 2) (k : ℕ) :
    ‖logSeq p x (k + 1) - logSeq p x k‖ ≤ 𝐪 ^ (k + 1) * ‖x - 1‖ := by
  have hq := q_pos (p := p)
  have hp := p_pos (p := p)
  have h1 := steps (hx.trans q_sq_le) le_rfl q_lt_one.le k
  have h2 : ‖x ^ p ^ k - 1‖ ≤ 1 := h1.trans
    (mul_le_one₀ (pow_le_one₀ hq.le q_lt_one.le) (norm_nonneg _) (hx.trans q_sq_lt_one.le))
  have e : logSeq p x (k + 1) - logSeq p x k = ((p : ℚ_[p]) ^ (k + 1))⁻¹ •
      ((x ^ p ^ k) ^ p - 1 - p * (x ^ p ^ k - 1)) := by
    have hs : ((p : ℚ_[p]) ^ (k + 1))⁻¹ * p = ((p : ℚ_[p]) ^ k)⁻¹ := by
      have := p_ne (p := p)
      field_simp
      ring
    rw [p_mul, smul_sub _ (_ - 1), smul_smul, hs, ← pow_mul, ← pow_succ]
    rfl
  rw [e, norm_smul, norm_inv_pow]
  have h3 : ‖x ^ p ^ k - 1‖ ^ 2 ≤ (𝐪 ^ k * ‖x - 1‖) * (𝐪 ^ k * 𝐪 ^ 2) := by
    rw [sq]
    exact mul_le_mul h1 (h1.trans (by gcongr)) (norm_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_left ((second_order h2 p).trans h3) (by positivity)).trans_eq ?_
  have hpq : (p : ℝ) ^ (k + 1) * 𝐪 ^ (k + 1) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hp.ne', one_pow]
  linear_combination (𝐪 ^ (k + 1) * ‖x - 1‖) * hpq

omit [CompleteSpace A] in
theorem add_sub {x : A} (hx : ‖x - 1‖ ≤ 𝐪 ^ 2) (k j : ℕ) :
    ‖logSeq p x (j + k) - logSeq p x k‖ ≤ 𝐪 ^ (k + 1) * ‖x - 1‖ := by
  have hq := q_pos (p := p)
  induction j with
  | zero => simp; positivity
  | succ j ih =>
    have e : logSeq p x (j + 1 + k) - logSeq p x k =
        (logSeq p x (j + k + 1) - logSeq p x (j + k)) + (logSeq p x (j + k) - logSeq p x k) := by
      rw [add_right_comm j 1 k]; ring
    rw [e]
    refine add_le ((succ_sub hx _).trans ?_) ih
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq.le q_lt_one.le (by omega))
      (norm_nonneg _)

theorem tendsto_small {x : A} (hx : ‖x - 1‖ ≤ 𝐪 ^ 2) :
    Tendsto (logSeq p x) atTop (𝓝 (padicBanachLog p x)) := by
  refine CauchySeq.tendsto_limUnder ?_
  refine cauchySeq_of_le_geometric 𝐪 (𝐪 * ‖x - 1‖) q_lt_one fun n => ?_
  rw [dist_comm, dist_eq_norm]
  exact (succ_sub hx n).trans_eq (by ring)

theorem near_small {x : A} (hx : ‖x - 1‖ ≤ 𝐪 ^ 2) (k : ℕ) :
    ‖padicBanachLog p x - logSeq p x k‖ ≤ 𝐪 ^ (k + 1) * ‖x - 1‖ :=
  le_of_tendsto' ((((tendsto_add_atTop_iff_nat k).2 (tendsto_small hx)).sub_const
    (logSeq p x k)).norm) fun j => add_sub hx k j

omit [CompleteSpace A] in
theorem exists_small {c : ℝ} (lt : c < 1) :
    ∃ m, ∀ x : A, ‖x - 1‖ ≤ c → ‖x ^ p ^ m - 1‖ ≤ 𝐪 ^ 2 := by
  have h1 : max 𝐪 c < 1 := max_lt q_lt_one lt
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (pow_pos (q_pos (p := p)) 2) h1
  refine ⟨m, fun x hx => (steps (hx.trans (le_max_right _ _)) (le_max_left _ _) h1.le m).trans ?_⟩
  exact (mul_le_of_le_one_right (pow_nonneg (q_pos.le.trans (le_max_left _ _)) _)
    (hx.trans lt.le)).trans hm.le

omit [NormOneClass A] [CompleteSpace A] [IsUltrametricDist A] in
theorem logSeq_add (x : A) (k m : ℕ) :
    logSeq p x (k + m) = ((p : ℚ_[p]) ^ m)⁻¹ • logSeq p (x ^ p ^ m) k := by
  unfold logSeq
  rw [smul_smul, ← pow_mul, ← pow_add, ← mul_inv, ← pow_add, add_comm m k]

theorem tendsto_shift {x : A} {m : ℕ} (h : ‖x ^ p ^ m - 1‖ ≤ 𝐪 ^ 2) :
    Tendsto (logSeq p x) atTop (𝓝 (((p : ℚ_[p]) ^ m)⁻¹ • padicBanachLog p (x ^ p ^ m))) := by
  refine (tendsto_add_atTop_iff_nat m).1 ?_
  simp only [logSeq_add]
  exact (tendsto_small h).const_smul _

theorem padicLog_eq_inv_smul_padicLog_pow {x : A} {m : ℕ} (h : ‖x ^ p ^ m - 1‖ ≤ 𝐪 ^ 2) :
    padicBanachLog p x = ((p : ℚ_[p]) ^ m)⁻¹ • padicBanachLog p (x ^ p ^ m) := (tendsto_shift h).limUnder_eq

omit [CompleteSpace A] in
theorem tendsto_pow_one {x : A} (h : ‖x - 1‖ < 1) : Tendsto (fun k => x ^ p ^ k) atTop (𝓝 1) := by
  have h1 : max 𝐪 ‖x - 1‖ < 1 := max_lt q_lt_one h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _)
    (fun k => steps (le_max_right _ _) (le_max_left _ _) h1.le k) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
    ((norm_nonneg _).trans (le_max_right _ _)) h1).mul_const ‖x - 1‖

omit [CompleteSpace A] in
theorem pow_sub_one_le {x : A} (h : ‖x - 1‖ ≤ 1) (n : ℕ) : ‖x ^ n - 1‖ ≤ ‖x - 1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : x ^ (n + 1) - 1 = x * (x ^ n - 1) + (x - 1) := by ring
    rw [e]
    exact add_le ((mul_le (norm_le_one h)).trans ih) le_rfl

theorem exists_div (x : A) {y : A} (hy : ‖y - 1‖ < 1) : ∃ z, x = z * y ∧ ‖z - 1‖ = ‖x - y‖ := by
  have hu : IsUnit y := by
    have := (Units.oneSub (1 - y) (by rwa [norm_sub_rev])).isUnit
    simpa using this
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  have hw1 : ‖w‖ ≤ 1 := by
    by_contra! hc
    have e : w = 1 + (1 - y) * w := by linear_combination hw
    have h1 : ‖(1 - y) * w‖ < ‖w‖ := (norm_mul_le _ _).trans_lt
      (mul_lt_of_lt_one_left (by linarith) (by rwa [norm_sub_rev]))
    have h2 := IsUltrametricDist.norm_add_le_max 1 ((1 - y) * w)
    rw [← e, norm_one] at h2
    exact absurd h2 (not_le.2 (max_lt hc h1))
  refine ⟨x * w, by linear_combination (-x) * hw, le_antisymm ?_ ?_⟩
  · have e : x * w - 1 = w * (x - y) := by linear_combination hw
    rw [e]; exact mul_le hw1
  · have e : x - y = y * (x * w - 1) := by linear_combination (-x) * hw
    rw [e]; exact mul_le (norm_le_one hy.le)

theorem norm_small {x : A} (hx : ‖x - 1‖ ≤ 𝐪 ^ 2) : ‖padicBanachLog p x‖ = ‖x - 1‖ := by
  have h := near_small hx 0
  have e : logSeq p x 0 = x - 1 := by simp [logSeq]
  rw [e, zero_add, pow_one] at h
  rcases (norm_nonneg (x - 1)).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero, norm_le_zero_iff, sub_eq_zero] at h
    rw [h]
  · have h1 : ‖padicBanachLog p x - (x - 1)‖ < ‖x - 1‖ := h.trans_lt (mul_lt_of_lt_one_left h0 q_lt_one)
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1.ne
    rwa [sub_add_cancel, max_eq_right h1.le] at this

end LogAux

open LogAux

theorem tendsto_logSeq {x : A} (h : ‖x - 1‖ < 1) : Tendsto (logSeq p x) atTop (𝓝 (padicBanachLog p x)) := by
  obtain ⟨m, hm⟩ := exists_small (p := p) (A := A) h
  rw [padicLog_eq_inv_smul_padicLog_pow (hm x le_rfl)]
  exact tendsto_shift (hm x le_rfl)

theorem exists_logSeq_near {c η : ℝ} (lt : c < 1) (pos : 0 < η) :
    ∃ k₀, ∀ k, k₀ ≤ k → ∀ x : A, ‖x - 1‖ ≤ c → ‖padicBanachLog p x - logSeq p x k‖ ≤ η := by
  obtain ⟨m, hm⟩ := exists_small (p := p) (A := A) lt
  have hp := p_pos (p := p)
  have hq := q_pos (p := p)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos pos (pow_pos hp m)) (q_lt_one (p := p))
  refine ⟨n + m, fun k hk x hx => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + m := ⟨k - m, by omega⟩
  rw [padicLog_eq_inv_smul_padicLog_pow (hm x hx), logSeq_add, ← smul_sub, norm_smul, norm_inv_pow, ← le_div_iff₀' (pow_pos hp m)]
  refine (near_small (hm x hx) j).trans (le_trans ?_ hn.le)
  exact (mul_le_of_le_one_right (by positivity) ((hm x hx).trans q_sq_lt_one.le)).trans
    (pow_le_pow_of_le_one hq.le q_lt_one.le (by omega))

theorem exists_norm_padicLog_le {c : ℝ} (lt : c < 1) : ∃ C : ℝ, ∀ x : A, ‖x - 1‖ ≤ c → ‖padicBanachLog p x‖ ≤ C := by
  obtain ⟨m, hm⟩ := exists_small (p := p) (A := A) lt
  refine ⟨(p : ℝ) ^ m * 𝐪 ^ 2, fun x hx => ?_⟩
  rw [padicLog_eq_inv_smul_padicLog_pow (hm x hx), norm_smul, norm_inv_pow, norm_small (hm x hx)]
  exact mul_le_mul_of_nonneg_left (hm x hx) (by positivity)

theorem padicBanachLog_one : padicBanachLog p (1 : A) = 0 := by
  have h : ‖(1 : A) - 1‖ ≤ 𝐪 ^ 2 := by simp
  simpa using norm_small h

theorem padicBanachLog_mul {x y : A} (hx : ‖x - 1‖ < 1) (hy : ‖y - 1‖ < 1) : padicBanachLog p (x * y) = padicBanachLog p x + padicBanachLog p y := by
  have h := ((tendsto_logSeq (p := p) hx).mul (tendsto_pow_one (p := p) hy)).add (tendsto_logSeq (p := p) hy)
  rw [mul_one] at h
  refine Tendsto.limUnder_eq (h.congr fun k => ?_)
  unfold logSeq
  rw [smul_mul_assoc, ← smul_add, mul_pow]
  congr 1
  ring

theorem padicBanachLog_pow {x : A} (hx : ‖x - 1‖ < 1) (n : ℕ) : padicBanachLog p (x ^ n) = n * padicBanachLog p x := by
  induction n with
  | zero => simp [padicBanachLog_one]
  | succ n ih =>
    rw [pow_succ, padicBanachLog_mul ((pow_sub_one_le hx.le n).trans_lt hx) hx, ih]
    push_cast
    ring

theorem map_padicLog {A' : Type} [NormedCommRing A'] [NormedAlgebra ℚ_[p] A'] (f : A →ₐ[ℚ_[p]] A')
    (cont : Continuous f) {x : A} (hx : ‖x - 1‖ < 1) : f (padicBanachLog p x) = padicBanachLog p (f x) := by
  have h := (cont.tendsto _).comp (tendsto_logSeq (p := p) hx)
  refine (Tendsto.limUnder_eq (h.congr fun k => ?_)).symm
  simp [logSeq]

theorem norm_padicBanachLog {x : A} (hx : ‖x - 1‖ ≤ 𝐪 ^ 2) : ‖padicBanachLog p x‖ = ‖x - 1‖ := norm_small hx

theorem norm_padicBanachLog_sub {x y : A} (hx : ‖x - 1‖ ≤ 𝐪 ^ 2) (hy : ‖y - 1‖ ≤ 𝐪 ^ 2) :
    ‖padicBanachLog p x - padicBanachLog p y‖ = ‖x - y‖ := by
  have hy1 := hy.trans_lt q_sq_lt_one
  obtain ⟨z, hz, hn⟩ := exists_div x hy1
  have h : ‖x - y‖ ≤ 𝐪 ^ 2 := by
    have := add_le hx ((norm_sub_rev 1 y).trans_le hy)
    rwa [sub_add_sub_cancel] at this
  rw [← hn] at h ⊢
  rw [hz, padicBanachLog_mul (h.trans_lt q_sq_lt_one) hy1, add_sub_cancel_right, norm_small h]

theorem exists_norm_padicLog_sub_padicLog_le {c η : ℝ} (lt : c < 1) (pos : 0 < η) : ∃ δ > 0, ∀ x y : A, ‖x - 1‖ ≤ c → ‖y - 1‖ ≤ c →
    ‖x - y‖ ≤ δ → ‖padicBanachLog p x - padicBanachLog p y‖ ≤ η := by
  refine ⟨min (𝐪 ^ 2) η, lt_min (pow_pos q_pos 2) pos, fun x y _ hy hxy => ?_⟩
  have hy1 := hy.trans_lt lt
  obtain ⟨z, hz, hn⟩ := exists_div x hy1
  rw [← hn] at hxy
  have h := hxy.trans (min_le_left _ _)
  rw [hz, padicBanachLog_mul (h.trans_lt q_sq_lt_one) hy1, add_sub_cancel_right, norm_small h]
  exact hxy.trans (min_le_right _ _)

theorem norm_padicLog_sub_logSeq_le {x : A} (hx : ‖x - 1‖ ≤ 𝐪 ^ 2) (k : ℕ) : ‖padicBanachLog p x - logSeq p x k‖ ≤ 𝐪 ^ k := by
  have hq := q_pos (p := p)
  refine (near_small hx k).trans ?_
  exact (mul_le_of_le_one_right (by positivity) (hx.trans q_sq_lt_one.le)).trans
    (pow_le_pow_of_le_one hq.le q_lt_one.le (by omega))

theorem exists_one_add_pow {R : Type} [CommRing R] (u : R) (k : ℕ) :
    ∃ v, (1 + (p : R) ^ 2 * u) ^ p ^ k = 1 + (p : R) ^ (k + 2) * u * (1 + p * u * v) := by
  have hp : p.Prime := Fact.out
  have h1 : (p : R) * u ∣ (p : R) ^ 2 * u := ⟨p, by ring⟩
  have h2 : (p : R) * ((p : R) ^ 2 * u) * ((p : R) * u) ∣ ((p : R) ^ 2 * u) ^ p :=
    (Dvd.intro 1 (by ring)).trans (pow_dvd_pow _ hp.two_le)
  obtain ⟨y, hy⟩ := ZMod.exists_one_add_mul_pow_prime_pow_eq hp h1 h2 1 k
  refine ⟨y, ?_⟩
  rw [mul_one] at hy
  rw [hy]
  ring


end DeRhamLocal
