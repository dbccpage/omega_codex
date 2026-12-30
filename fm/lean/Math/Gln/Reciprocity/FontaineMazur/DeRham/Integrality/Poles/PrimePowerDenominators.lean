import Gln.Reciprocity.FontaineMazur.DeRham.Integrality.Poles.DigitSets
import Gln.Reciprocity.FontaineMazur.Traces.Readings.Boxes
import Gln.Reciprocity.FontaineMazur.Traces.Boxes.ShearOrder

noncomputable section

open Real Filter NumberField PadicInt FontaineMazurTheory.Traces FontaineMazurTheory.Traces.Growth CatZeroCone EuclideanCone
open scoped Pointwise

namespace FontaineMazurTheory.DeRham.Integral.Poles

variable {R : Rep}

theorem spread_le_of_chain {n K q j : ℕ} {γ θ e x₁ y t : ℝ} {M : R.Level (R.level n) γ} {B}
    (h : R.AreBoxes M θ e (exp x₁) B) (hθ : 0 ≤ θ) {S : ℕ → Digits R.ℓ n}
    (admissible : ∀ i ≤ K, R.Admissible e (exp x₁) (S i)) (fits : ∀ i < K, R.Fits e (S i) (S (i + 1)) (exp y))
    (le : x₁ ≤ y) (lower : y - x₁ ≤ t) (upper : t ≤ y) (good : R.Good q) (eq : j * log q = K * t) :
    (S 0).spread (toZModPow n (R.trace q j)) (S K) ≤ (63 * K + 2) * (θ * ‖M.whole (R.Sample n)‖ ^ 2) := by
  have nonneg (i : ℕ) : 0 ≤ i * t := mul_nonneg i.cast_nonneg (by linarith)
  have far (i : ℕ) : exp x₁ ≤ exp (i * t + x₁) := exp_le_exp.2 (by linarith [nonneg i])
  have first := h.isBox (admissible 0 K.zero_le) le_rfl
  have box (i) (hi : i ≤ K) := (h.isBox (admissible i hi) (far i)).mono (θ' := θ + 2 * θ) (by linarith)
  have chain (i) (hi : i ≤ K) : M.rel (B (S 0) (exp x₁)) (B (S i) (exp (i * t + x₁))) ≤
      (63 * i + 1) * (θ * ‖M.whole (R.Sample n)‖ ^ 2) := by
    induction i with
    | zero =>
      have := M.innerPairing.pair_self (B (S 0) (exp x₁))
      simp only [Points.innerPairing_pair, Points.rel, Nat.cast_zero, zero_mul, zero_add] at this ⊢
      linarith [(abs_le.1 first.abs_le).1]
    | succ i ih =>
      have hi' := i.le_succ.trans hi
      have below := h.below_of_fits (admissible i hi') (admissible _ hi) (far i) (exp_le_exp.2 le) (fits i hi)
      rw [← exp_add, ← exp_sub] at below
      have := Points.rel_anti_right (first.mono (by linarith)) (box i hi') (box _ hi) (below.of_dist_le (by
        rw [dist_self, zero_add]
        refine h.flat (admissible _ hi) ?_ ?_ ?_ <;>
          simp only [← exp_add, exp_le_exp, Nat.cast_succ] <;> linarith [nonneg i]))
      push_cast at this ⊢
      linarith [ih hi']
  have := chain K le_rfl
  rw [← eq, exp_add, exp_nat_mul, exp_log (mod_cast good.1.pos)] at this
  linarith [h.spread_le j (admissible 0 K.zero_le) (admissible K le_rfl) good]

variable {E : Type} [Field E] [NumberField E] (ι : 𝓞 E →+* ℤ_[R.ℓ])

variable (R) in
theorem eventually_areBoxes : ∃ N ≥ 8, ∀ᶠ Λ : ℝ in atTop, ∀ {L Y x₁ : ℝ} {n : ℕ}, 1 ≤ Y → Y * Λ ^ N ≤ L →
    L ≤ Λ * n → n ≤ Λ * L → Λ * log L ≤ x₁ →
    ∃ (γ e : ℝ) (M : R.Level (R.level n) γ) (B : _), Λ * Y ≤ e ∧ R.AreBoxes M (Λ ^ 6)⁻¹ e (exp x₁) B := by
  obtain ⟨C, hC, boxes⟩ := R.exists_areBoxes
  obtain ⟨C', level⟩ := R.exists_level
  refine ⟨6 * C + 2, by omega, ?_⟩
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (2 * C : ℝ), eventually_ge_atTop (2 * C' : ℝ)]
    with Λ two large large' L Y x₁ n hY hL lower upper hx
  have one : 1 ≤ Λ := by linarith
  have eight : Λ ^ 8 ≤ L := (pow_le_pow_right₀ one (by omega)).trans
    ((le_mul_of_one_le_left (by positivity) hY).trans hL)
  have oneL : 1 ≤ L := (one_le_pow₀ one).trans eight
  have key : Λ * Y * (Λ ^ 6) ^ C ≤ n :=
    le_of_mul_le_mul_left (le_trans (le_of_eq (by ring)) (hL.trans lower)) (by positivity)
  obtain ⟨M⟩ := level n
  obtain ⟨B, hB⟩ := boxes (Λ := Λ ^ 6) (X₁ := exp x₁) (M.mono inf_le_left)
    (two.trans (le_self_pow₀ one (by simp)))
    ((le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le one hY)).trans key) (calc
      _ ≤ (Λ / 2 * (Λ * L + Λ * L) * Λ ^ 6) ^ C := by
        gcongr; exacts [by linarith, one_le_mul_of_one_le_of_one_le one oneL]
      _ = (Λ ^ 8 * L) ^ C := by congr 1; ring
      _ ≤ (L * L) ^ C := by gcongr
      _ ≤ _ := by
        rw [← log_le_iff_le_exp (by positivity), ← sq, log_pow, log_pow]
        push_cast
        nlinarith [log_nonneg oneL])
  exact ⟨_, _, _, B, (le_div_iff₀ (by positivity)).2 key, hB⟩

set_option maxHeartbeats 400000 in
theorem eventually_nearFraction : ∃ N ≥ 2, ∀ᶠ Λ : ℝ in atTop, ∀ {L Y G x₁ y t : ℝ} {K q j : ℕ} {v : ℤ_[R.ℓ]ˣ}
    {d : ℕ → ℝ}, 1 ≤ Y → Y * Λ ^ N ≤ L → Λ * log L ≤ x₁ → 0 ≤ G → K * G ≤ L → K ≤ Λ →
    (∀ p, R.Good p → log p ≤ 3 * x₁ → IsUnitQuotient ι (R.trace p 1) Y Y) →
    (∀ p ∈ window 2 (exp y), 0 ≤ d p ∧ IsUnitQuotient ι (R.trace p 1 * v) (d p) (G + d p)) →
    ∑ p ∈ window 2 (exp y), log p / p * d p ≤ Y → x₁ ≤ y → y - x₁ ≤ t → t ≤ y → R.Good q →
    j * log q = K * t → NearFraction ι (R.trace q j * v ^ K) L (L / Λ ^ 3) (K * G + L / Λ ^ 3) := by
  obtain ⟨N, hN, boxes⟩ := eventually_areBoxes R
  obtain ⟨C, hC, digits⟩ := exists_smallDigitSets ι
  have step0 := step_pos E R.ℓ
  have k0 := degree_pos E
  refine ⟨N, by omega, ?_⟩
  filter_upwards [boxes, eventually_forall_ge_atTop.2 digits, eventually_ge_atTop (C + 9),
    eventually_ge_atTop (R.first : ℝ), eventually_ge_atTop ((R.copyLevel + 1) * step E R.ℓ),
    eventually_ge_atTop (11 / step E R.ℓ), eventually_ge_atTop (12 * degree E * (C + 6 + step E R.ℓ)),
    eventually_ge_atTop (715 * R.dim * degree E)] with Λ boxes digits nine first copy inv carry dim
    L Y G x₁ y t K q j v d hY hL hx hG total hK small common sum le lower upper good eq
  have one : 1 ≤ Λ := by linarith
  have Λ4 : Λ ≤ Λ ^ 4 := le_self_pow₀ one (by simp)
  have four : Λ ^ 4 ≤ L := (pow_le_pow_right₀ one (by omega)).trans
    ((le_mul_of_one_le_left (by positivity) hY).trans hL)
  have L0 : 0 < L := by linarith
  have LX : L ≤ exp x₁ := (log_le_iff_le_exp L0).1
    ((le_mul_of_one_le_left (log_nonneg (by linarith)) one).trans hx)
  have copy0 : 0 ≤ R.copyLevel * step E R.ℓ := by positivity
  obtain ⟨T, hT⟩ := digits L (by linarith)
  obtain ⟨γ, e, M, B, he, hB⟩ := boxes (n := T.n) hY hL
    (by linarith [T.le_n, mul_le_mul_of_nonneg_left (show step E R.ℓ ≤ Λ by linarith) T.n.cast_nonneg])
    (by grw [← inv, div_mul_eq_mul_div, le_div_iff₀ step0, T.n_le]) hx
  replace he : 12 * (degree E * (Y + (C + 5 + step E R.ℓ))) ≤ e := by
    linear_combination he + Y * carry + 12 * degree E * (C + 5 + step E R.ℓ) * hY
  have mem (i : ℕ) (hi : i ≤ K) : i * G ∈ Set.Icc 0 L := ⟨by positivity, le_trans (by gcongr) total⟩
  have cancel {a b : ℕ} (h : a * step E R.ℓ ≤ b * step E R.ℓ) : a ≤ b := 
    Nat.cast_le.1 (le_of_mul_le_mul_right h step0)
  have spread := spread_le_of_chain hB (by positivity) (S := fun i => scaled (T.S (i * G)) (v ^ i))
    (fun i hi => by
      have hD := mem i hi
      have bound {b} (hb : IsUnitQuotient ι b Y Y) :=
        carry_scaled_le T hC hT hD hD (zero_le_one.trans hY) (v ^ i) 1 (b := b) (by simpa using hb)
      simp only [mul_one] at bound
      refine (Rep.admissible_of_carry_le (exp_pos _) (by linarith) ?_ ?_ ?_
        fun p good le => bound (small p good ?_)).mono he
      · exact cancel (b := (T.S (i * G)).k) (by linarith [T.lt_k _ hD, hD.2])
      · exact cancel (a := (T.S (i * G)).k + R.copyLevel) (by push_cast; linarith [T.k_le _ hD, hD.1, T.le_n])
      · simpa using bound (b := 1) ⟨1, 1, by simp, by simp, houseLE_one (by linarith), houseLE_one (by linarith)⟩
      · grw [log_le_iff_le_exp (mod_cast good.1.pos), le, show 9 ≤ exp x₁ by linarith, ← pow_succ', ← exp_nat_mul]
        simp)
    (fun i hi => ⟨T.k_anti (mem i hi.le) (mem _ hi) (by push_cast; linarith), calc
      _ ≤ ∑ p ∈ window 2 (exp y), log p / p * (degree E * (d p + (C + 5 + step E R.ℓ))) := by
        refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [pow_succ v i]
        exact carry_scaled_le T hC hT (mem i hi.le) (mem _ hi) (common p hp).1 (v ^ i) v
          ((common p hp).2.mono le_rfl (by push_cast; linarith))
      _ = degree E * ∑ p ∈ window 2 (exp y), log p / p * d p +
          degree E * (C + 5 + step E R.ℓ) * weight (window 2 (exp y)) := by
        simp only [weight, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ => by ring
      _ ≤ e := by
        grw [sum, Rep.weight_window_two_le (exp_pos _)]
        linarith [show 0 ≤ degree E * Y by positivity]⟩) le lower upper good eq
  simp only [pow_zero, Nat.cast_zero, zero_mul] at spread
  have u1 : 1 ≤ L / Λ ^ 4 := (one_le_div (by positivity)).2 four
  have room : 2 * (L / Λ ^ 4) + C ≤ L / Λ ^ 3 := by
    rw [show L / Λ ^ 3 = L / Λ ^ 4 * Λ by field_simp]
    linear_combination L / Λ ^ 4 * nine + (C + 7) * u1
  refine (T.nearFraction 0 ⟨le_rfl, L0.le⟩ _ (mem K le_rfl) (L / Λ ^ 4) ⟨by positivity, by gcongr; linarith⟩ _
    ((spread_le_scaled _ _ (v ^ K) _).trans (spread.trans ?_))).mono (by linarith) (by linarith)
  grw [R.norm_whole_sq_le, log_eq_mul_step E, mul_left_comm (T.n : ℝ), T.n_le,
    show (63 * K + 2 : ℝ) ≤ 65 * Λ by linarith]
  field_simp
  linarith

end FontaineMazurTheory.DeRham.Integral.Poles
