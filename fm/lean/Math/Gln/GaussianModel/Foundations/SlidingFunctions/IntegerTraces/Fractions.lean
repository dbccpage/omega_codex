import Gln.GaussianModel.Foundations.SlidingFunctions.IntegerTraces.PowerSums

namespace GaussianFoundations.SlidingFunctions.Traces
open Filter Topology
variable {ℓ : ℕ} [Fact ℓ.Prime] {U V G B : ℝ}

structure Near (a : ℚ_[ℓ]) (U V ε : ℝ) (q : ℕ) (q' : ℤ) : Prop where
  pos : 0 < q
  den : q ≤ U
  num : |(q' : ℝ)| ≤ U * V
  norm : ‖q * a - q'‖ ≤ ε

def Approximable (a : ℕ → ℚ_[ℓ]) (B : ℝ) : Prop :=
  ∃ U ≥ (1 : ℝ), ∀ W > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ k, ∃ q q', Near (a k) (U ^ N) (B ^ k) (W ^ N)⁻¹ q q'

theorem Near.cross {a : ℚ_[ℓ]} {U' ε ε' q q' r r'} (h : Near a U V ε q q') (k : Near a U' V ε' r r') (l : ε' ≤ ε)
    (s : 2 * U * U' * V * ε < 1) : (r' / r : ℚ_[ℓ]) = q' / q := by
  have u := q.cast_nonneg.trans h.den
  have u' := r.cast_nonneg.trans k.den
  suffices q * r' - r * q' = 0 by
    rw [div_eq_div_iff (mod_cast k.pos.ne') (mod_cast h.pos.ne')]; norm_cast; linarith
  by_contra n
  have b : |((q * r' - r * q' : ℤ) : ℝ)| ≤ 2 * U * U' * V := by
    push_cast
    grw [abs_sub, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast, h.den, k.den, h.num, k.num]; linarith
  have c : ‖((q * r' - r * q' : ℤ) : ℚ_[ℓ])‖ ≤ ε := by
    rw [show ((q * r' - r * q' : ℤ) : ℚ_[ℓ]) = (r : ℤ) * (q * a - q') + (-q : ℤ) * (r * a - r') by push_cast; ring, ← one_mul ε]
    exact (Padic.nonarchimedean ..).trans (max_le (norm_mul_le_of_le (Padic.norm_int_le_one _) h.norm)
      (norm_mul_le_of_le (Padic.norm_int_le_one _) (k.norm.trans l)))
  exact s.not_ge ((one_le_abs_mul_norm ℓ n).trans (mul_le_mul b c (norm_nonneg _) ((abs_nonneg _).trans b)))

theorem Near.eq {a : ℚ_[ℓ]} {N : ℕ} {q q'} (u : 1 ≤ U) (g : 1 < G) (s : 2 * U * V < G ^ N) (k : Near a (U ^ N) V ((U ^ 2 * G) ^ N)⁻¹ q q')
    (h : ∀ n ≥ N, ∃ q q', Near a (U ^ n) V ((U ^ 2 * G) ^ n)⁻¹ q q') : a = q' / q := by
  have key : ∀ n ≥ N, ∃ r r', Near a (U ^ n) V ((U ^ 2 * G) ^ n)⁻¹ r r' ∧ (r' / r : ℚ_[ℓ]) = q' / q := by
    refine Nat.le_induction ⟨q, q', k, rfl⟩ fun n l ⟨r, r', k, e⟩ => ?_
    obtain ⟨t, t', k'⟩ := h (n + 1) (by omega)
    refine ⟨t, t', k', (k.cross k' ?_ ?_).trans e⟩
    · gcongr; exacts [one_le_mul_of_one_le_of_one_le (one_le_pow₀ u) g.le, by omega]
    · convert (div_lt_one (by positivity)).2 (s.trans_le (pow_le_pow_right₀ g.le l)) using 1
      rw [mul_pow]; field_simp; ring
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto (tendsto_pow_atTop_atTop_of_one_lt g).inv_tendsto_atTop
    (eventually_atTop.2 ⟨N, fun n l => ?_⟩)))
  obtain ⟨r, r', k, e⟩ := key n l
  have r0 : (r : ℚ_[ℓ]) ≠ 0 := mod_cast k.pos.ne'
  have o : 1 ≤ r * ‖(r : ℚ_[ℓ])‖ := by simpa using one_le_abs_mul_norm ℓ (Int.natCast_ne_zero.2 k.pos.ne')
  calc _ ≤ r * ‖(r : ℚ_[ℓ])‖ * ‖a - r' / r‖ := e ▸ le_mul_of_one_le_left (norm_nonneg _) o
    _ = r * ‖r * a - r'‖ := by rw [mul_assoc, ← norm_mul, mul_sub, mul_div_cancel₀ _ r0]
    _ ≤ (U ^ 2) ^ n * ((U ^ 2 * G) ^ n)⁻¹ := by grw [k.den, k.norm]; gcongr; nlinarith
    _ = _ := by rw [mul_pow, Pi.inv_apply]; field_simp

theorem Approximable.fractions {a : ℕ → ℚ_[ℓ]} (b : 0 < B) (h : Approximable a B) : Fractions a B := by
  obtain ⟨U, u, h⟩ := h
  intro c l
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt U l
  have m0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; linarith)
  have b1 : 1 < B + 1 := by linarith
  have g := one_lt_pow₀ b1 m0.ne'
  obtain ⟨N, h⟩ := eventually_atTop.1 ((h (U ^ 2 * (B + 1) ^ m) (by positivity)).and
    ((tendsto_pow_atTop_atTop_of_one_lt g).eventually_gt_atTop (2 * U)))
  refine ⟨U ^ (N + 1), fun k => ?_⟩
  obtain ⟨q, q', n⟩ := (h (N + (k / m + 1)) le_self_add).1 k
  have s : U ^ (N + (k / m + 1)) ≤ U ^ (N + 1) * c ^ k := by
    rw [← add_assoc, add_right_comm, pow_add]; gcongr
    grw [hm, ← pow_mul, Nat.mul_div_le]; exact l.le
  refine ⟨q, q', n.pos, n.den.trans s, by grw [n.num, s, mul_pow, mul_assoc], n.eq u g ?_ fun n l => (h n (le_self_add.trans l)).1 k⟩
  rw [pow_add]
  refine mul_lt_mul (h N le_rfl).2 ?_ (by positivity) (by positivity)
  rw [← pow_mul]
  exact (pow_le_pow_left₀ b.le (by linarith) k).trans (pow_le_pow_right₀ b1.le (Nat.lt_mul_div_succ k m0).le)

theorem Approximable.comp_mul {a : ℕ → ℚ_[ℓ]} (h : Approximable a B) (d : ℕ) : Approximable (fun k => a (d * k)) (B ^ d) :=
  h.imp fun _ h => ⟨h.1, fun W w => (h.2 W w).mono fun _ h k => pow_mul B d k ▸ h (d * k)⟩

end GaussianFoundations.SlidingFunctions.Traces
