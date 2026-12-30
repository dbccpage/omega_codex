import Mathlib

open NNReal
noncomputable section
namespace PeriodRingTheory

variable (p : ℕ) [Fact p.Prime]

def Gap (l : ℕ) (P : ℝ) : Prop := 1 ≤ P ∧ 3 / 2 * (p : ℝ) ^ l < p * P ∧ P < 3 / 2 * (p : ℝ) ^ l

def deg (e l n : ℕ) (i : ℤ) : ℚ := i / p ^ n + e * p / (p - 1) *
  (p : ℚ) ^ (if i = 0 then -(l : ℤ) else min (padicValInt p i - n : ℤ) (-l))

variable {p}

theorem exists_deg_eq (e : ℕ) {l n : ℕ} (hn : l ≤ n) (i : ℤ) : ∃ a ≤ n - l, (p : ℤ) ^ a ∣ i ∧
    (a < n - l → ¬ (p : ℤ) ^ (a + 1) ∣ i) ∧
      deg p e l n i = (i + e * p / (p - 1) * p ^ a) / p ^ n := by
  have h0 : (p : ℚ) ≠ 0 := NeZero.ne _
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have key (a : ℕ) : (p : ℚ) ^ (a - (l + m : ℕ) : ℤ) = p ^ a / p ^ (l + m) := by
    rw [zpow_sub₀ h0, zpow_natCast, zpow_natCast]
  rw [deg, Nat.add_sub_cancel_left]
  split_ifs with h
  · refine ⟨m, le_rfl, by simp [h], by simp, ?_⟩
    rw [show -(l : ℤ) = m - (l + m : ℕ) by omega, key]
    ring
  · refine ⟨min (padicValInt p i) m, by simp, (padicValInt_dvd_iff _ _).2 (by simp), fun h1 h2 => ?_, ?_⟩
    · have := ((padicValInt_dvd_iff _ _).1 h2).resolve_left h
      omega
    · rw [show min (padicValInt p i - (l + m : ℕ) : ℤ) (-l) =
        (min (padicValInt p i) m : ℕ) - (l + m : ℕ) by omega, key]
      ring

theorem sub_one_pos : (0 : ℚ) < p - 1 := by
  simpa using (Fact.out : p.Prime).one_lt

theorem deg_injective {e : ℕ} (l n : ℕ) (hn : l ≤ n) : Function.Injective (deg p e l n) := by
  have h0 : (p : ℚ) ≠ 0 := NeZero.ne _
  have h1 := (sub_one_pos (p := p)).ne'
  have key {i j : ℤ} {a b : ℕ} (hab : a < b) (hj : (p : ℤ) ^ b ∣ j)
      (h : i + e * p / (p - 1) * (p : ℚ) ^ a = j + e * p / (p - 1) * (p : ℚ) ^ b) :
      (p : ℤ) ^ (a + 1) ∣ i := by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab.le
    have : i = j + p ^ (a + 1) * (e * ∑ k ∈ Finset.range c, (p : ℤ) ^ k) := by
      apply Int.cast_injective (α := ℚ)
      push_cast
      rw [geom_sum_eq (sub_ne_zero.1 h1)]
      linear_combination h
    exact this ▸ dvd_add ((pow_dvd_pow _ hab).trans hj) (dvd_mul_right ..)
  intro i j h
  obtain ⟨a, ha, hi, hi', e1⟩ := exists_deg_eq (p := p) e hn i
  obtain ⟨b, hb, hj, hj', e2⟩ := exists_deg_eq (p := p) e hn j
  rw [e1, e2, div_left_inj' (pow_ne_zero _ h0)] at h
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact absurd (key hab hj h) (hi' (by omega))
  · simpa using h
  · exact absurd (key hab hi h.symm) (hj' (by omega))

theorem card_bad (e r n : ℕ) (hn : r ≤ n) (d : ℚ) : ∃ s : Finset ℤ, s.card ≤ e * r ∧
    ∀ i, deg p e r n i < d → d ≤ deg p e 0 n i → i ∈ s := by
  have h0 : (0 : ℚ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h1 := sub_one_pos (p := p)
  induction r with
  | zero => exact ⟨∅, by simp, fun i h h' => absurd h h'.not_gt⟩
  | succ r ih =>
    obtain ⟨s, hs, hs'⟩ := ih (by omega)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    set x : ℚ := d * p ^ r - e * p / (p - 1) with hx
    refine ⟨s ∪ (Finset.Ico ⌈x⌉ (⌈x⌉ + e)).image (p ^ (m + 1) * ·), ?_, fun i h h' => ?_⟩
    · refine (Finset.card_union_le ..).trans ((add_le_add hs Finset.card_image_le).trans ?_)
      simp [mul_add]
    by_cases h2 : deg p e r (r + 1 + m) i < d
    · exact Finset.mem_union_left _ (hs' i h2 h')
    obtain ⟨a, ha, hi, hi', e1⟩ := exists_deg_eq (p := p) e hn i
    obtain ⟨b, hb, hj, hj', e2⟩ := exists_deg_eq (p := p) e (hn.trans' r.le_succ) i
    have hab : a ≠ b := by
      rintro rfl
      exact h2 (e2 ▸ e1 ▸ h)
    have hb' : b = m + 1 := by
      by_contra hb'
      rcases hab.lt_or_gt with hab | hab
      · exact hi' (by omega) ((pow_dvd_pow _ hab).trans hj)
      · exact hj' (by omega) ((pow_dvd_pow _ hab).trans hi)
    have ha' : a = m := by
      by_contra ha'
      exact hi' (by omega) ((pow_dvd_pow _ (by omega)).trans hj)
    subst ha' hb'
    obtain ⟨k, rfl⟩ := hj
    refine Finset.mem_union_right _ (Finset.mem_image_of_mem _ ?_)
    rw [e1, div_lt_iff₀ (by positivity)] at h
    rw [e2, not_lt, le_div_iff₀ (by positivity)] at h2
    push_cast at h h2
    rw [Finset.mem_Ico, Int.ceil_le, ← sub_lt_iff_lt_add, Int.lt_ceil, hx]
    refine ⟨le_of_mul_le_mul_left ?_ (pow_pos h0 (a + 1)), lt_of_mul_lt_mul_left ?_
      (pow_pos h0 (a + 1)).le⟩
    · linear_combination h2
    · have : e * p / (p - 1) * (p - 1) = (e * p : ℚ) := div_mul_cancel₀ _ h1.ne'
      push_cast
      linear_combination h + p ^ a * this

variable {Q : Type} [Field Q] (v : Valuation Q ℝ≥0)

omit [Fact p.Prime] in
theorem val_aeval_le {x : Q} (hx : v x ≤ 1) (f : Polynomial ℤ) : v (Polynomial.aeval x f) ≤ 1 :=
  (congrArg v (Polynomial.aeval_algebraMap_apply Q (⟨x, hx⟩ : v.integer) f)).trans_le
    (Polynomial.aeval (⟨x, hx⟩ : v.integer) f).2

open Polynomial in
theorem val_pow_p_sub_one {x : Q} (hx : v (x - 1) < 1) (h : v (x - 1) ^ (p - 1) ≠ v p) :
    v (x ^ p - 1) = v (x - 1) * max (v (x - 1) ^ (p - 1)) (v p) := by
  have hp : p.Prime := Fact.out
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp (X : ℤ[X]) 1
  have h1 : r.coeff 0 = 1 := by
    have := congrArg (fun f => f.derivative.eval 0) hr
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp.two_le
    simp [← coeff_zero_eq_eval_zero r, derivative_pow] at this
    exact (mul_eq_left₀ (by positivity)).1 this.symm
  have h2 : v (aeval (x - 1) r) = 1 := by
    rw [← r.divX_mul_X_add, h1, map_add, map_mul, aeval_X, aeval_C, map_one, add_comm]
    refine v.map_one_add_of_lt ?_
    rw [map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right (val_aeval_le v hx.le _) zero_le hx
  have e : x ^ p - 1 = (x - 1) * ((x - 1) ^ (p - 1) + p * aeval (x - 1) r) := by
    have := congrArg (aeval (x - 1)) hr
    simp only [map_pow, map_add, map_mul, aeval_X, map_one, map_natCast, sub_add_cancel] at this
    rw [this, mul_add, ← pow_succ', Nat.sub_add_cancel hp.one_le]
    ring
  rw [e, map_mul, v.map_add_of_distinct_val (by simpa [h2] using h)]
  simp [h2]

theorem val_zpow_sub_one (hp : v p < 1) {x : Q} (hx : v (x - 1) < 1) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u) :
    v (x ^ u - 1) = v (x - 1) := by
  have h1 : v x = 1 := by simpa using v.map_one_add_of_lt hx
  have key {m : ℕ} (hm : ¬ p ∣ m) : v (x ^ m - 1) = v (x - 1) := by
    have hm1 : v m = 1 := by
      refine le_antisymm (natCast_mem v.integer m) (not_lt.1 fun h => ?_)
      obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 (((Fact.out : p.Prime).coprime_iff_not_dvd).2 hm)
      have e' : a * (p : Q) + b * m = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → Q) e
      refine (v.map_add_lt (g := 1) (x := a * p) (y := b * m) ?_ ?_).ne (by simp [e'])
      all_goals
        rw [map_mul]
        exact mul_lt_one_of_nonneg_of_lt_one_right (intCast_mem v.integer _) zero_le ‹_›
    have : v (∑ i ∈ Finset.range m, x ^ i - m) < v m := by
      rw [hm1, show (m : Q) = ∑ i ∈ Finset.range m, 1 by simp, ← Finset.sum_sub_distrib]
      refine v.map_sum_lt one_ne_zero fun i _ => ?_
      rw [← geom_sum_mul, map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right
        (v.map_sum_le fun j _ => by simp [h1]) zero_le hx
    rw [← geom_sum_mul, map_mul, v.map_eq_of_sub_lt this, hm1, one_mul]
  obtain ⟨m, rfl | rfl⟩ := u.eq_nat_or_neg
  · rw [zpow_natCast, key (by exact_mod_cast hu)]
  · have h0 : x ≠ 0 := by rintro rfl; simp at h1
    rw [← key (m := m) (by simpa [Int.natCast_dvd_natCast] using hu), zpow_neg, zpow_natCast,
      show (x ^ m)⁻¹ - 1 = -(x ^ m - 1) / x ^ m by field_simp; ring, map_div₀, v.map_neg]
    simp [h1]

theorem val_pow_pow_sub_one {y : Q} {m : ℕ} (hp : v p < 1) (hy : v (y - 1) < 1)
    (h1 : v p < v (y - 1) ^ (p ^ m * (p - 1))) (h2 : v (y - 1) ^ (p ^ (m + 1) * (p - 1)) < v p)
    (k : ℕ) : v (y ^ p ^ k - 1) = v p ^ (k - (m + 1)) * v (y - 1) ^ p ^ min k (m + 1) := by
  have hp' : p.Prime := Fact.out
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : v (y ^ p ^ k - 1) < 1 := ih ▸ mul_lt_one_of_nonneg_of_lt_one_right
      (pow_le_one' hp.le _) zero_le (pow_lt_one₀ zero_le hy (pow_pos hp'.pos _).ne')
    rcases le_or_gt k m with h | h
    · rw [show k - (m + 1) = 0 by omega, min_eq_left (by omega), pow_zero, one_mul] at ih
      have h3 : v p < v (y ^ p ^ k - 1) ^ (p - 1) := by
        rw [ih, ← pow_mul]
        exact h1.trans_le (pow_le_pow_of_le_one zero_le hy.le (by gcongr; exact hp'.one_le))
      rw [pow_succ, pow_mul, val_pow_p_sub_one v hlt h3.ne', max_eq_left h3.le, ← pow_succ',
        Nat.sub_add_cancel hp'.one_le, ih, show k + 1 - (m + 1) = 0 by omega,
        min_eq_left (by omega), pow_zero, one_mul, ← pow_mul, pow_succ]
    · rw [min_eq_right h] at ih
      have h3 : v (y ^ p ^ k - 1) ^ (p - 1) < v p := by
        rw [ih, mul_pow, ← pow_mul _ (p ^ _)]
        exact (mul_le_of_le_one_left' (pow_le_one' (pow_le_one' hp.le _) _)).trans_lt h2
      rw [pow_succ, pow_mul, val_pow_p_sub_one v hlt h3.ne, max_eq_right h3.le, ih,
        min_eq_right (by omega), show k + 1 - (m + 1) = k - (m + 1) + 1 by omega]
      ring

theorem val_le_sum {ι : Type} {s : Finset ι} {f : ι → Q}
    (h : ∀ i ∈ s, ∀ j ∈ s, v (f i) = v (f j) → i = j) {i : ι} (hi : i ∈ s) :
    v (f i) ≤ v (∑ j ∈ s, f j) := by
  classical
  obtain ⟨k, hk, hm⟩ := s.exists_max_image (fun j => v (f j)) ⟨i, hi⟩
  rw [v.map_sum_eq_of_lt hk fun j hj => ?_]
  · exact hm i hi
  · simp only [Finset.mem_sdiff, Finset.mem_singleton] at hj
    exact (hm j hj.1).lt_of_ne fun e => hj.2 (h j hj.1 k hk e)

end PeriodRingTheory
