import Gln.Reciprocity.FontaineMazur.Automorphy.Poles.Continuation

open Filter Topology Real Finset

namespace FontaineMazurTheory.Automorphy.Poles

variable {K : Type} [Field K] [NumberField K] {n k k' : ℕ} {a : Place K → Fin n → ℂ} {τ : Place K → Fin k' → ℂ}

theorem Extends.shift_small {R : ℝ} {f E : ℂ → ℂ} (h : Extends (R + 15) 3 f E) {z : ℂ} (hz : ‖z‖ ≤ 14) :
    Extends R 18 (fun s => f (s + z)) fun s => E (s + z) :=
  h.shift (by linarith) (by linarith [(abs_le.1 (Complex.abs_re_le_norm z)).1])

theorem Extends.isDenominator {R : ℝ} {f g G H : ℂ → ℂ} (hH : Extends R 18 g H) (hG : Extends R 18 (fun s => f s * g s) G) :
    IsDenominator R f H :=
  ⟨hH.1, G, hG.1, fun s hs k => by rw [hG.2 s hs k, Pi.mul_apply, hH.2 s hs k]⟩

theorem not_dvd_of_pow_lt {N c p : ℕ} (hN : 2 ≤ N) (hc : 0 < c) (h : N ^ c < p) : ¬p ∣ N :=
  Nat.not_dvd_of_pos_of_lt (by omega) ((Nat.le_self_pow hc.ne' N).trans_lt h)

namespace IsAuxiliary

variable (h : IsAuxiliary k a τ)
include h

theorem le_of_isPole : ∀ᶠ c : ℕ in atTop, ∀ R ≥ (20 : ℝ), ∀ᶠ m in atTop, ∀ᶠ N : ℕ in divisible, ∀ e > 0,
    ∀ β : Place K → Fin k → ℂ, HasComplexity (N ^ e) m β → ∀ p : ℕ, p.Prime → N ^ c < p → ∀ s,
    IsPole R (euler (off (N * p) (tensor a β))) s → induced p (tensor τ (twist (s - 1) β)⁻¹) ≤ induced p (tensor a τ) := by
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (2 + 4 * Module.finrank ℚ K * Fintype.card (Fin n × Fin k') : ℝ)] with c c0 hc R hR
  obtain ⟨m₀, cont⟩ := h.exists_continuation.choose_spec R hR
  obtain ⟨N₀, E, dE, ne, fixed⟩ := h.exists_fixed (R := R + 15) (by linarith)
  have fin := finite_zeros dE (by linarith) ne (r := R + 14) (by linarith)
  filter_upwards [eventually_ge_atTop m₀] with m hm
  filter_upwards [eventually_multiples cont, fixed, eventually_two_le, eventually_le_log #fin.toFinset]
    with N cont fixed two large e he β hβ p hp lt s pole
  have hN := not_dvd_of_pow_lt two c0 lt
  have hN' : ¬p ∣ N ^ e := mt hp.dvd_of_dvd_pow hN
  have cont := cont (N ^ e) (by positivity) (dvd_pow_self _ he.ne') β (hβ.mono (by positivity) dvd_rfl hm) p hp hN'
  simp only [off_pow_mul he] at cont
  rw [show tensor τ (twist (s - 1) β)⁻¹ = twist (-(s - 1)) (tensor τ β⁻¹) by
    ext v i; simp only [tensor, twist, power, Pi.inv_apply, mul_inv, neg_mul, Complex.exp_neg]; ring,
    induced_twist hp, Multiset.le_iff_count]
  intro δ
  obtain ⟨γ, rfl⟩ := mul_left_surjective₀ (Complex.exp_ne_zero (- -(s - 1) * (log p : ℝ))) δ
  rw [Multiset.count_map_eq_count' _ _ (mul_right_injective₀ (Complex.exp_ne_zero _))]
  by_cases mem : γ ∈ induced p (tensor τ β⁻¹)
  swap
  · simp [mem]
  obtain ⟨z, hz, eq, out, fac⟩ : ∃ z : ℂ, ‖z‖ ≤ 14 ∧ Complex.exp ((z + 1) * (log p : ℝ)) = γ ∧ s + z ∉ fin.toFinset ∧
      factor N (off N₀ (tensor a τ)) (s + z) ≠ 0 := by
    obtain ⟨z, hz, eq⟩ := exists_exponent_of_complexity h.unitary hβ hp hN' mem
    obtain ⟨y, hy, one, rest⟩ := exists_avoid hp hN (off N₀ (tensor a τ)) fin.toFinset (s + z) (by
      grw [large, card_above K (by omega : 0 < N), ← log_le_log (by positivity) (mod_cast lt.le : (N : ℝ) ^ c ≤ p), log_pow, ← hc]
      linarith)
    exact ⟨z + y, by linarith [norm_add_le z y], by rw [add_right_comm, add_mul, Complex.exp_add, eq, one, mul_one],
      add_assoc s z y ▸ rest⟩
  have small : ‖s + z‖ ≤ R + 14 := by linarith [norm_add_le s z, mem_ball_zero_iff.1 pole.1]
  have a₁ := (dE.analyticOnNhd Metric.isOpen_ball (s + z) (mem_ball_zero_iff.2 (by linarith))).mul
    ((differentiable_factor N (off N₀ (tensor a τ))).analyticAt _)
  have a₂ := (differentiable_factor p (off N (tensor a τ))).analyticAt (s + z)
  have le := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (a₁.mul a₂)).2 fun i hi =>
    pole.3 _ ((((fixed p hp.pos).iteratedDeriv i).shift_small hz).isDenominator (cont z hz i hi).choose_spec.1)
  have order := order_factor (c := tensor a τ) hp hN 0 (s + z)
  simp only [add_zero] at order
  rw [analyticOrderAt_mul a₁ a₂, a₁.analyticOrderAt_eq_zero.2 (mul_ne_zero (fun k => out (fin.mem_toFinset.2 ⟨small, k⟩)) fac),
    zero_add, order, Nat.cast_le] at le
  dsimp only
  rwa [← eq, ← Complex.exp_add, ← add_mul, neg_neg, sub_add_add_cancel]

theorem exists_bound : ∃ C : ℕ, ∀ r ≥ (20 : ℝ), ∃ m, ∀ᶠ N : ℕ in divisible, ∀ p : ℕ, p.Prime → ¬p ∣ N → ∃ M > 0, ∀ e > (0 : ℕ),
    ∀ β : Place K → Fin k → ℂ, HasComplexity (N ^ e) m β → (∀ s, ¬IsPole (3 * r) (euler (off (N * p) (tensor a β))) s) →
    ∃ F, Extends (3 * r) 18 (euler (off (N * p) (tensor a β))) F ∧
      ‖F (-r : ℝ)‖ ≤ N * exp (C * (3 * r) * (e * log N + log p)) ∧
      ∀ y : ℝ, |y| ≤ r → ‖F y‖ ≤ M * exp (C * (3 * r) * (e * log N + log p)) := by
  refine h.exists_continuation.imp fun C cont r hr => (cont (3 * r) (by linarith)).imp fun m cont => ?_
  obtain ⟨N₀, E, dE, ne, fixed⟩ := h.exists_fixed (R := 3 * r + 15) (by linarith)
  have divide {E : ℂ → ℂ} (d : DifferentiableOn ℂ E (Metric.ball 0 (3 * r + 15))) (ne : E 19 ≠ 0) :=
    exists_norm_le_of_mul d (by linarith) ne (r := r + 10) (r' := 2 * r) (by linarith) (by linarith) (by linarith)
  obtain ⟨M₀, -, div₀⟩ := divide dE ne
  filter_upwards [eventually_multiples cont, fixed, eventually_two_le, eventually_le_log M₀] with N cont fixed two large p hp hN
  have fixed := fixed p hp.pos
  obtain ⟨M, pos, div⟩ := divide fixed.1 ((fixed.2 19 (base_mem (by linarith)) (by norm_num)).trans_ne (euler_ne_zero _ _))
  refine ⟨M, pos, fun e he β hβ none => ?_⟩
  have hN' : ¬p ∣ N ^ e := mt hp.dvd_of_dvd_pow hN
  obtain ⟨γ, mem, -⟩ := exists_mem_induced (above_nonempty K hp).choose_spec (tensor τ β⁻¹) (⟨0, h.pos'⟩, ⟨0, h.pos⟩)
  obtain ⟨z, hz, rfl⟩ := exists_exponent_of_complexity h.unitary hβ hp hN' mem
  obtain ⟨G, hG, le⟩ := cont (N ^ e) (by positivity) (dvd_pow_self _ he.ne') β hβ p hp hN' z (by linarith) 0
    (Multiset.count_pos.2 mem)
  simp only [off_pow_mul he, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_pow, log_pow] at hG le
  have hH := fixed.shift_small (z := z) (by linarith)
  obtain ⟨F, hF⟩ := (hH.isDenominator hG).exists_extends
    ((hH.2 19 (base_mem (by linarith)) (by norm_num)).trans_ne (euler_ne_zero _ _)) (by linarith) none
  have eq := eqOn_ball (by linarith) hG.1 (hF.1.mul hH.1) fun s hs k =>
    (hG.2 s hs k).trans (congrArg₂ (· * ·) (hF.2 s hs k) (hH.2 s hs k)).symm
  have inside (s : ℂ) (hs : s ∈ Metric.ball 0 (2 * r)) : s - z ∈ Metric.ball 0 (3 * r) :=
    add_mem_ball (z := -z) hs (by rw [norm_neg]; linarith)
  have dF : DifferentiableOn ℂ (fun s => F (s - z)) (Metric.ball 0 (2 * r)) := hF.1.comp (by fun_prop) inside
  have le (s hs) := eq (inside s hs) ▸ le _ (inside s hs)
  simp only [Pi.mul_apply, sub_add_cancel] at le
  have near (y : ℝ) (hy : |y| ≤ r) : ‖y + z‖ ≤ r + 10 := norm_add_le_of_le (by simpa) hz
  refine ⟨F, hF, ?_, fun y hy => by simpa using div _ _ dF le _ (near y hy)⟩
  have := div₀ _ _ ((dF.mul (differentiable_factor N (off N₀ (tensor a τ))).differentiableOn).mul
    (differentiable_factor p (off N (tensor a τ))).differentiableOn)
    (fun s hs => (congrArg norm (by simp only [Pi.mul_apply]; ring)).trans_le (le s hs)) _
    (near (-r) (abs_le.2 ⟨le_rfl, by linarith⟩))
  have left (M N) := one_le_norm_factor (M := M) (N := N) (unitary_tensor h.system h.unitary) (s := (-r : ℝ) + z)
    (by rw [Complex.add_re, Complex.ofReal_re]; linarith [Complex.re_le_norm z])
  simp only [Pi.mul_apply, norm_mul, add_sub_cancel_right] at this
  grw [← left, ← left, mul_one, mul_one, large.trans (log_le_self N.cast_nonneg)] at this
  exact this

end IsAuxiliary

end FontaineMazurTheory.Automorphy.Poles
