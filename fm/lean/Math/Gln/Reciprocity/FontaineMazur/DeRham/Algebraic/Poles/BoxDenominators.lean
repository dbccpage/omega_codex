import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.Poles.GelfondLemmaFactor
import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.Register.Defs
import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.Boxes.TraceAtPrimePowers
import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.Boxes.ExceptionalPrimes
import Gln.Reciprocity.FontaineMazur.Traces.PrimesInIntervals
import Gln.Reciprocity.FontaineMazur.Traces.Size.Poles

noncomputable section

open Real Finset Filter FontaineMazurTheory.Traces FontaineMazurTheory.Traces.Size FontaineMazurTheory.DeRham.Algebraic.Register

namespace FontaineMazurTheory.DeRham.Algebraic

variable {R : Rep} {d ω h h' c c' p x : ℕ} {Δ : Poly d} {Q : ℝ}

theorem log_le_of_le_two_pow (pos : 0 < Q) (le : Q ≤ 2 ^ x) : log Q ≤ x := by
  grw [log_le_log pos le, log_pow]
  exact mul_le_of_le_one_right x.cast_nonneg (by linarith [log_two_lt_d9])

theorem le_two_pow_of_mem_window (mem : p ∈ window 1 Q) (le : Q ≤ 2 ^ x) : p ≤ 2 ^ (x + 2) := by
  rify
  grw [(mem_window.1 mem).2.2.le, le, exp_one_lt_three.le, pow_add, mul_comm]
  gcongr; norm_num

theorem good_of_mem_window_two_pow (mem : p ∈ window 1 (2 ^ x)) (le : R.first ≤ x) : R.Good p :=
  ⟨(mem_window.1 mem).1, le.trans (Nat.lt_two_pow_self.le.trans (mod_cast (mem_window.1 mem).2.1))⟩

namespace Stage

variable (s : Stage R d ω)

def Tame (Δ : Poly d) (h c p : ℕ) : Prop :=
  ∃ b, s.IsFraction b h ∧ s.HasDenominator b c ∧ (R.ℓ : ℤ_[R.ℓ]) ^ s.L ^ 2 ∣ s.θ Δ * R.trace p 1 - b

def Typical (Δ : Poly d) (h c : ℕ) (Q : ℝ) : Prop :=
  ∃ e : Finset ℕ, #e * (s.L : ℝ) ^ 2 ≤ Q ∧ ∀ p ∈ window 1 Q, p ∉ e → s.Tame Δ h c p

theorem isNearFraction_small (good : R.Good p) (le : p ≤ s.L ^ ω) : s.IsNearFraction (R.trace p 1) (s.L ^ ω) s.S :=
  ⟨_, (s.isFraction good le le_rfl).weaken (by simp), s.near good le le_rfl⟩

theorem le_two_pow (le : s.S ≤ x) : s.L ^ ω ≤ 2 ^ x := s.le_pow.trans (Nat.pow_le_pow_right two_pos le)

variable {s}

theorem _root_.FontaineMazurTheory.DeRham.Algebraic.FreeOrder.HasDenominator.poly_mul {ℓ} [Fact ℓ.Prime] {O : FreeOrder ℓ d} {a}
    (h : O.HasDenominator a c) (g : Poly d) : O.HasDenominator (O.θ g * a) c :=
  h.imp fun _ h => ⟨h.1, h.2.1, by rw [mul_left_comm]; exact O.order.θ_mul_mem_range g h.2.2⟩

theorem Typical.mono (t : s.Typical Δ h c Q) (le : h ≤ h') (le' : c ≤ c') : s.Typical Δ h' c' Q :=
  t.imp fun _ t => ⟨t.1, fun p mem out => (t.2 p mem out).imp fun _ t => ⟨t.1.weaken le, t.2.1.mono le', t.2.2⟩⟩

theorem Typical.mul (t : s.Typical Δ h c Q) {g : Poly d} (hg : Bounded g h' h') : s.Typical (g * Δ) (h' + h) c Q :=
  t.imp fun _ t => ⟨t.1, fun p mem out => (t.2 p mem out).elim fun _ t =>
    ⟨_, t.1.poly_mul hg, t.2.1.poly_mul g, by rw [map_mul, mul_assoc, ← mul_sub]; exact t.2.2.mul_left _⟩⟩

end Stage

namespace Register

variable {s : Stage R d ω} {C H m D : ℕ} {a b : ℤ_[R.ℓ]}

theorem near_of_sq (r : Register s C H s.L) (h : (R.ℓ : ℤ_[R.ℓ]) ^ s.L ^ 2 ∣ a) : (R.ℓ : ℤ_[R.ℓ]) ^ r.n ∣ a :=
  (pow_dvd_pow _ (r.n_le_mul.trans (sq _).ge)).trans h

theorem lt_log (r : Register s C H m) (le : c ≤ H) : c * r.unit r.W < log (r.set {s.one} c r.W).ncard :=
  (r.le_log le (by have := r.sizes; omega)).trans_lt' (by simp [add_mul, r.unit_pos])

theorem line_subset (r : Register s C H m) {w} : r.set {s.one} c w ⊆ r.set .univ c w := copies_mono _ (part_mono le_rfl le_rfl)

theorem hasDenominator (r : Register s C H m) {Ψ} (near : (R.ℓ : ℤ_[R.ℓ]) ^ r.n ∣ a - b) (fraction : s.IsFraction b h)
    (le : r.set {s.one} c r.W ⊆ Ψ) (lt : gain a Ψ (r.set .univ D r.W) < log (r.set {s.one} c r.W).ncard)
    (hc : c + (h + s.S) ≤ H) (hD : D + h ≤ H) : s.HasDenominator b c := by
  obtain ⟨x, y, hx, hy, e, j, g, hg, g0, eg⟩ := r.exists_relation le lt
  obtain rfl := r.smul_eq near fraction hx hy e hc hD (by have := r.sizes; omega)
  obtain ⟨v, -, e⟩ := hy j
  exact ⟨g, g0, hg.1, v, by rw [e, ← eg, mul_comm]; rfl⟩

variable (R d) in
theorem exists_mean_le : ∃ G, ∀ {ω} {s : Stage R d ω} {C H} (r : Register s C H s.L) {Δ h c Q} (t D),
    s.Typical Δ h c Q → 0 < Q → Q ≤ 2 ^ H → D + ((h + 2) ^ G + s.S) + c ≤ H →
    ∑ p ∈ window 1 Q, log p / p * gain (s.θ Δ * R.trace p 1) (r.set t D r.W) (r.set .univ (D + ((h + 2) ^ G + s.S)) r.W) ≤
      4 * (s.S * c * r.unit r.W) + 5 * r.error := by
  obtain ⟨G, small⟩ := FreeOrder.exists_small_denominator R.ℓ d
  refine ⟨G, ?_⟩
  rintro ω s C H r Δ h c Q t D ⟨e, few, tame⟩ pos le hD
  have := r.sizes; have := r.unit_pos (w := r.W); have := r.error_nonneg; have := r.Λ_pos
  have level : r.n * log R.ℓ ≤ s.L * r.error := by
    grw [log_le_self (by positivity), ← r.le_W.trans r.W_le, show (R.ℓ : ℝ) ≤ H by norm_cast; omega, error]
    push_cast; field_simp; rfl
  calc _ ≤ ∑ p ∈ window 1 Q, (log p / p * (s.S * c * r.unit r.W + r.error) +
        if p ∈ e then s.L / Q * (s.L * r.error) else 0) := sum_le_sum fun p mem => ?_
    _ ≤ 4 * (s.S * c * r.unit r.W + r.error) + r.error := ?_
    _ = _ := by ring
  · split_ifs with he
    · have ge := (mem_window.1 mem).2.1
      refine le_add_of_nonneg_of_le (by positivity) ?_
      grw [gain_le_level, level]
      gcongr
      exact log_le_of_le_two_pow (pos.trans_le ge)
        (mod_cast (le_two_pow_of_mem_window mem le).trans (Nat.pow_le_pow_right two_pos (by omega)))
    · obtain ⟨b, fraction, den, near⟩ := tame p mem he
      obtain ⟨g, g0, deg, hg, holds⟩ := small fraction den
      grw [r.gain_le (r.near_of_sq near) g0 hg deg holds (Nat.le_add_right ..) hD (by omega), add_zero]
  · rw [sum_add_distrib, ← sum_mul, sum_ite_mem, sum_const, nsmul_eq_mul]
    gcongr ?_ * _ + ?_
    · exact Window.weight_le_four le_rfl pos
    · grw [inter_subset_right]
      field_simp; nlinarith only [few, r.error_nonneg]

end Register

variable (R d) {X B : ℕ → ℕ}

theorem large_traces (mX : IsModerate X) : ∃ h, IsModerate h ∧ ∀ᶠ ω in atTop, ∀ (s : Stage R d ω) {p}, R.Good p →
    p ≤ 2 ^ (X s.S + 2) → s.IsNearFraction (R.trace p 1) (s.L ^ 2) (h s.S) := by
  obtain ⟨C, bound⟩ := gain_le_log R
  obtain ⟨k, register⟩ := exists_register R d C (H := fun S => C * 3 * S ^ 2 * (X S + 2) + 2 * S + (X S + 2)) (by moderate)
  refine ⟨(· ^ k), by moderate, ?_⟩
  filter_upwards [register, eventually_ge_atTop k] with ω register kω s p good le
  obtain ⟨r, small, generic⟩ := register s (s.L ^ 3) (R.trace p 1) (by omega) (Nat.le_self_pow (by omega) _) le_rfl
  have := r.sizes; have := r.unit_pos (w := r.W)
  have logp := log_le_of_le_two_pow (Q := p) (x := X s.S + 2) (mod_cast good.1.pos) (mod_cast le)
  have gain := bound (r.isStable (D := C * 3 * s.S ^ 2 * (X s.S + 2)) le_rfl s.isNearFraction_small (by omega) le_rfl
    (by omega) le_rfl) good (logp.trans (by norm_cast; omega))
  obtain ⟨x, y, hx, hy, e, j, g, hg, g0, eg⟩ := r.exists_relation r.line_subset
    (gain.trans_lt ((r.lt_log (by omega)).trans_le' (by grw [logp]; push_cast; linarith)))
  have dvd := generic x y (fun j => part_mono (by omega) le_rfl (hx j)) (fun j => part_mono (by omega) le_rfl (hy j)) e j
  have size := small.trans (s.pow_mono kω)
  have unit : ¬(R.ℓ : ℤ_[R.ℓ]) ^ s.L ∣ x j := fun h =>
    s.order.θ_ne_zero g0 (eg.symm.trans (s.free ((holds_of_mem_part (hx j) (by omega)).mono size size) h))
  obtain ⟨b, eb⟩ := (dvd_sub_right (dvd_mul_left ..)).1
    (((ValuationRing.dvd_total _ _).resolve_left unit).trans ((pow_dvd_pow _ r.L_le).trans dvd))
  refine ⟨b, ⟨g, g0, (bounded_of_mem_box hg (by omega)).mono small small, ?_⟩, pow_dvd_of_dvd_mul unit ?_⟩
  · rw [← eg, ← eb]; exact (holds_of_mem_part (hy j) (by omega)).mono small small
  · rw [sub_mul, mul_comm b, ← eb]
    have two : 2 ≤ s.L := by omega
    exact (pow_dvd_pow _ (by nlinarith only [two, Nat.mul_le_mul_right (s.L ^ 2) two])).trans dvd

theorem prime_powers (mB : IsModerate B) : ∀ᶠ ω in atTop, ∀ (s : Stage R d ω) {Δ q j}, Bounded Δ (B s.S) (B s.S) →
    R.Good q → q ≤ s.L ^ ω → s.S ≤ j → s.S * j ≤ B s.S →
    (∀ x, s.S ≤ x → x ≤ s.S * j → s.Typical Δ (B s.S) (s.S ^ 6) (2 ^ x)) →
    s.HasDenominator (s.θ Δ * (s.frob q ^ j).trace) (s.S ^ 9) := by
  obtain ⟨C, bound⟩ := gain_le_mean R
  obtain ⟨G, mean⟩ := exists_mean_le R d
  obtain ⟨k, register⟩ := exists_register R d C (H := fun S => S ^ 9 + (B S + 2) ^ G + S ^ 6 + 2 * B S + 2 * S) (by moderate)
  filter_upwards [register] with ω register s Δ q j hΔ good le Sj jB typical
  obtain ⟨r, -⟩ := register s s.L 0 (by omega) le_rfl (Nat.le_self_pow (by omega) _)
  have := r.sizes; have pos := r.unit_pos (w := r.W)
  set x := Nat.log 2 (q ^ j)
  have low : 2 ^ x ≤ q ^ j := Nat.pow_log_le_self _ (pow_ne_zero _ good.1.ne_zero)
  have high : q ^ j < 2 ^ (x + 1) := Nat.lt_pow_succ_log_self one_lt_two _
  have ge : s.S ≤ x := Sj.trans (Nat.le_log_of_pow_le one_lt_two (Nat.pow_le_pow_left good.1.two_le _))
  have le' : x ≤ s.S * j := (Nat.pow_le_pow_iff_right one_lt_two).1 (by grw [low, le, s.le_pow, pow_mul])
  refine r.hasDenominator (a := s.θ Δ * R.trace q j) (D := s.S ^ 9 + ((B s.S + 2) ^ G + s.S))
    (by rw [← mul_sub]; exact ((pow_dvd_pow _ r.n_le_pow).trans (s.near good le (by omega))).mul_left _)
    ((s.isFraction good le (by omega)).poly_mul hΔ) r.line_subset ((r.lt_log (by omega)).trans_le' ?_) (by omega) (by omega)
  refine (bound (X := 2 ^ x) _ (r.isStable le_rfl s.isNearFraction_small (by omega) le_rfl (by omega) le_rfl)
    (r.isSeed (by omega) (by omega) (by omega)).1 good (mod_cast (r.n_pow_le (by omega)).trans (s.le_two_pow ge))
    (mod_cast low) (by norm_cast; omega)).trans ?_
  have count : C * (3 * s.S ^ 2 + 4 * s.S ^ 7 + 5) ≤ s.S ^ 9 := by
    have := s.pow_mono (show 2 ≤ 7 by omega); have : 1 ≤ s.S ^ 7 := s.pow_mono (Nat.zero_le 7)
    rw [show s.S ^ 9 = s.S * (s.S * s.S ^ 7) by ring]
    exact Nat.mul_le_mul (by omega) ((Nat.mul_le_mul_right _ (show 12 ≤ s.S by omega)).trans' (by omega))
  grw [mean r _ _ (typical x ge le') (by positivity) (pow_le_pow_right₀ one_le_two (by omega)) (by omega),
    r.error_le_unit le_rfl]
  rify at count; push_cast
  linear_combination r.unit r.W * count

theorem typical_of_common_denominator (mX : IsModerate X) (mB : IsModerate B) : ∃ h, IsModerate h ∧ ∀ᶠ ω in atTop,
    ∀ (s : Stage R d ω) {Δ}, Bounded Δ (B s.S) (B s.S) →
      (∀ q, R.Good q → q ≤ s.L ^ ω → s.HasDenominator (s.θ Δ * (s.frob q ^ 1).trace) 0) →
      ∀ x, s.S ≤ x → x ≤ X s.S → s.Typical Δ (h s.S) 0 (2 ^ x) := by
  obtain ⟨C, unseen⟩ := exists_unseen R
  obtain ⟨G, mean⟩ := exists_mean_le R d
  obtain ⟨h, mh, large⟩ := large_traces R d mX
  obtain ⟨k, register⟩ := exists_register R d C
    (H := fun S => (B S + h S + S + 2) ^ G + B S + h S + S + X S + 2) (by moderate)
  refine ⟨fun S => B S + h S + S, by moderate, ?_⟩
  filter_upwards [register, large] with ω register large s Δ hΔ first x ge le
  obtain ⟨r, -⟩ := register s s.L 0 (by omega) le_rfl (Nat.le_self_pow (by omega) _)
  have := r.sizes; have := r.Λ_pos
  obtain ⟨e, few, step⟩ := unseen (Λ := r.Λ) (Ψ := r.set {s.one} 0 r.W)
    (Ξ := r.set .univ (0 + ((B s.S + h s.S + s.S + 2) ^ G + s.S)) r.W) (s.θ Δ) (by norm_cast; omega) (r.pow_le_n (by omega))
    (r.isSeed (by omega) (by omega) (by omega)) (r.isSeed (by omega) (by omega) (by omega))
    ((r.le_log (by omega) (by omega)).trans' (by simpa using r.div_le_unit le_rfl))
  have count : 3 * (#e * s.L ^ 2) ≤ s.L ^ ω := by
    refine (r.n_pow_le (C' := C + 2 + 1) (by omega)).trans' ?_
    rw [pow_succ' _ (C + 2), pow_add _ C]; gcongr <;> omega
  have early : 3 * R.first ≤ s.L ^ ω := r.n_le_pow.trans' (by omega)
  suffices ∀ q, R.Good q → q ≤ 2 ^ (X s.S + 2) → q ∉ e → s.Tame Δ (B s.S + h s.S + s.S) 0 q from
    ⟨e, by norm_cast; have := s.le_two_pow ge; omega, fun p mem => this p (good_of_mem_window_two_pow mem (by omega))
      (le_two_pow_of_mem_window mem (pow_le_pow_right₀ one_le_two le))⟩
  intro q
  induction q using Nat.strong_induction_on with | _ q ih
  intro good bound out
  obtain small | big := le_total q (s.L ^ ω)
  · refine ⟨_, ((s.isFraction good small le_rfl).poly_mul hΔ).weaken (by omega), first q good small, ?_⟩
    rw [← mul_sub]
    exact ((pow_dvd_pow _ (Nat.pow_le_pow_right s.L_pos (by omega))).trans (s.near good small le_rfl)).mul_left _
  obtain ⟨b, fraction, near⟩ := large s good bound
  replace near := near.mul_left (s.θ Δ)
  rw [mul_sub] at near
  refine ⟨_, (fraction.poly_mul hΔ).weaken (by omega), r.hasDenominator (r.near_of_sq near) (fraction.poly_mul hΔ) subset_rfl
    (step q good out ?_) (by omega) (by omega), near⟩
  have third {y : ℕ} (h : 3 * y ≤ s.L ^ ω) : y ≤ q / exp 1 := by
    grw [le_div_iff₀' (exp_pos 1), exp_one_lt_three.le]; exact mod_cast h.trans big
  have q0 := good.1.pos
  refine (mean r (c := 0) _ _ ⟨e, mod_cast third count, fun p mem => ?_⟩ (by positivity) ?_ (by omega)).trans ?_
  · obtain ⟨prime, ge, lt⟩ := mem_window.1 mem
    rw [mul_div_cancel₀ _ (exp_ne_zero 1), Nat.cast_lt] at lt
    exact ih p lt ⟨prime, mod_cast (third early).trans ge⟩ (by omega)
  · exact (div_le_self (by positivity) (by simp)).trans (mod_cast bound.trans (Nat.pow_le_pow_right two_pos (by omega)))
  · have := r.error_nonneg
    grw [show (5 : ℝ) ≤ r.Λ by norm_cast; omega, error, pow_succ _ C]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add]; field_simp; rfl

end FontaineMazurTheory.DeRham.Algebraic
