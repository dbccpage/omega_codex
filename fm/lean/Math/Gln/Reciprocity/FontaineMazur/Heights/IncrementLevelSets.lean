import Gln.Reciprocity.FontaineMazur.Heights.TameFunctions
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Reciprocity.FontaineMazur.Heights.GapFunction

open Finset
noncomputable section
namespace FontaineMazurTheory.Heights

def nullUnit (r μ : ℝ) : ℝ := gap r μ / (12 * r)

def tilt (r : ℝ) (K c m : ℕ) (μ : ℝ) : ℝ := gap r μ / (2 * r * K) * ((K - m : ℕ) - (m + 1 - c : ℕ))

def rise (r : ℝ) {K B : ℕ} (p : Fin (K + 1) × Fin B) (c : ℕ) (μ : ℝ) : ℕ :=
  #{j ∈ range c | (p.2 + 1 : ℝ) ≤ B * tilt r K c (p.1 + j) μ}

variable {r μ : ℝ} {K B c m j : ℕ} {p : Fin (K + 1) × Fin B} {a : ℝ → ℕ}

theorem nullUnit_nonneg (hr : 0 < r) (μ : ℝ) : 0 ≤ nullUnit r μ := div_nonneg (gap_nonneg ..) (by positivity)

theorem nullUnit_le (hr : 0 < r) (μ : ℝ) : nullUnit r μ ≤ 1 / 12 := by
  rw [nullUnit, div_le_iff₀ (by positivity)]; linarith [gap_le hr μ]

theorem nullUnit_le_mul (hr : 0 < r) (pos : 0 ≤ μ) : nullUnit r μ ≤ r⁻¹ / 12 * μ :=
  (div_le_div_of_nonneg_right (gap_le_of_nonneg r pos) (by positivity)).trans_eq (by ring)

theorem nullUnit_support (hr : 0 < r) (ne : nullUnit r μ ≠ 0) : μ ∈ Set.Ioc 0 (2 * r) :=
  gap_support hr (left_ne_zero_of_mul ne)

theorem nullUnit_eq_zero (hr : 0 < r) (lt : 2 * r < μ) : nullUnit r μ = 0 :=
  not_not.1 fun ne => (nullUnit_support hr ne).2.not_gt lt

@[fun_prop] theorem continuous_nullUnit (r : ℝ) : Continuous (nullUnit r) :=
  (continuous_gap.comp (.prodMk_right r)).div_const _

theorem tame_nullUnit (hr : 0 < r) : Tame (nullUnit r) :=
  .of_le (continuous_nullUnit r).measurable
    (fun μ pos => (abs_of_nonneg (nullUnit_nonneg hr μ)).trans_le (nullUnit_le_mul hr pos.le))
    fun _ => nullUnit_eq_zero hr

theorem deg_nullUnit (hr : 0 < r) : deg (nullUnit r) = Real.log 2 / 12 := by
  unfold nullUnit; simp only [div_eq_inv_mul]; rw [Tame.deg_mul, deg_gap hr]; field_simp

theorem wt_nullUnit (hr : 0 < r) : wt (nullUnit r) = r * Real.log 2 / 12 := by
  unfold nullUnit; simp only [div_eq_inv_mul]; rw [Tame.wt_mul, wt_gap hr]; field_simp

theorem tilt_le (hr : 0 < r) : tilt r K c m μ ≤ gap r μ / (2 * r * K) * (K - m : ℕ) :=
  mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg _)) (div_nonneg (gap_nonneg ..) (by positivity))

theorem gap_mul_sub_le (hr : 0 < r) : gap r μ / (2 * r * K) * (K - m : ℕ) ≤ gap r μ / (2 * r) := by
  rw [← div_div, div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_of_le_one_right (div_nonneg (gap_nonneg ..) (by positivity))
    (div_le_one_of_le₀ (Nat.cast_le.2 (K.sub_le m)) K.cast_nonneg)

theorem gap_mul_sub_le_one (hr : 0 < r) : gap r μ / (2 * r * K) * (K - m : ℕ) ≤ 1 :=
  (gap_mul_sub_le hr).trans ((div_le_one (by positivity)).2 (by linarith [gap_le hr μ]))

theorem tilt_rev {l : ℕ} (hl : l ≤ K) (hj : j < c) :
    tilt r K c (K - l + j) μ = -tilt r K c (l + (c - 1 - j)) μ := by
  rw [tilt, tilt, ← mul_neg, neg_sub]; congr 3 <;> omega

theorem lt_rise (hr : 0 < r) :
    j < rise r p c μ ↔ j < c ∧ (p.2 + 1 : ℝ) ≤ B * tilt r K c (p.1 + j) μ := by
  have := gap_nonneg r μ
  have anti {i i' : ℕ} (le : i ≤ i') : B * tilt r K c (p.1 + i') μ ≤ B * tilt r K c (p.1 + i) μ := by
    unfold tilt; gcongr
  constructor
  · contrapose!
    refine fun h => (card_le_card fun i hi => ?_).trans (card_range j).le
    simp only [mem_filter, mem_range] at hi ⊢
    exact not_le.1 fun le => (h (le.trans_lt hi.1)).not_ge (hi.2.trans (anti le))
  · refine fun h => (card_range (j + 1)).ge.trans (card_le_card fun i hi => ?_)
    simp only [mem_filter, mem_range] at hi ⊢
    exact ⟨by omega, h.2.trans (anti (by omega))⟩

theorem rise_le : rise r p c μ ≤ c := (card_filter_le ..).trans (card_range c).le

theorem lt_rise_of_le (hr : 0 < r) (le : K ≤ c) :
    j < rise r p c μ ↔ (p.2 + 1 : ℝ) ≤ B * (gap r μ / (2 * r * K) * (K - (p.1 + j) : ℕ)) := by
  rw [lt_rise hr]
  refine ⟨fun h => h.2.trans (by gcongr; exact tilt_le hr), fun h => ?_⟩
  have : K - (p.1 + j) ≠ 0 := fun z => h.not_gt (by rw [z]; simp; positivity)
  exact ⟨by omega, by rwa [tilt, show p.1 + j + 1 - c = 0 by omega, Nat.cast_zero, sub_zero]⟩

theorem rise_le_rise (hr : 0 < r) : rise r p c μ ≤ rise r p K μ := le_of_forall_lt fun _ h =>
  (lt_rise_of_le hr le_rfl).2 (((lt_rise hr).1 h).2.trans (by gcongr; exact tilt_le hr))

theorem rise_eq (hr : 0 < r) (le : K ≤ c) : rise r p c μ = rise r p K μ :=
  eq_of_forall_lt_iff fun _ => by rw [lt_rise_of_le hr le, lt_rise_of_le hr le_rfl]

theorem measurable_rise (meas : Measurable a) : Measurable fun μ => rise r p (a μ) μ := by
  have : Continuous (gap r) := continuous_gap.comp (.prodMk_right r)
  suffices h : Measurable fun x : ℝ × ℕ => rise r p x.2 x.1 by
    simpa only [Function.comp_def, id] using h.comp (measurable_id.prodMk meas)
  refine measurable_from_prod_countable_left fun c => ?_
  simp only [rise, card_filter]
  exact measurable_sum _ fun j _ => .ite (measurableSet_le measurable_const (by unfold tilt; fun_prop))
    measurable_const measurable_const

theorem isCount_rise (hr : 0 < r) (p : Fin (K + 1) × Fin B) (meas : Measurable a) :
    IsCount K (r * (p.2 + 1) / B) (2 * r) fun μ => rise r p (a μ) μ := by
  refine ⟨measurable_rise meas, fun μ => Nat.cast_le.2 ((rise_le_rise hr).trans rise_le), fun μ ne => ?_⟩
  have hB : (0 : ℝ) < B := Nat.cast_pos.2 p.2.pos
  have h : (p.2 + 1 : ℝ) ≤ B * (gap r μ / (2 * r)) := ((lt_rise hr).1 (Nat.pos_of_ne_zero ne)).2.trans
    (by gcongr; exact (tilt_le hr).trans (gap_mul_sub_le hr))
  have m := gap_support (μ := μ) hr fun z => h.not_gt (by rw [z]; simp; positivity)
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at h
  exact ⟨(div_lt_iff₀ hB).2 (by nlinarith [gap_le_of_nonneg r m.1.le, m.1]), m.2⟩

theorem tame_rise (hr : 0 < r) (p : Fin (K + 1) × Fin B) (meas : Measurable a) :
    Tame fun μ => rise r p (a μ) μ :=
  (isCount_rise hr p meas).tame (by have := p.2.pos; positivity)

theorem wt_rise_le (hr : 0 < r) (p : Fin (K + 1) × Fin B) (meas : Measurable a) :
    wt (fun μ => rise r p (a μ) μ) ≤ 2 * r * K :=
  (tame_rise hr p meas).wt_le (by positivity) (fun μ _ => (isCount_rise hr p meas).le μ)
    fun μ h => by simp [(isCount_rise hr p meas).eq_zero_above μ h]

private theorem sum_triangle (n : ℕ) : ∀ M ≥ n, ∑ j ∈ range M, ((n - j : ℕ) : ℝ) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rintro (_ | M) le
    · omega
    simp only [sum_range_succ', Nat.add_sub_add_right, ih M (by omega), Nat.sub_zero]; push_cast; ring

private theorem sum_range_sub_add_eq_tetrahedral (K : ℕ) :
    ∑ l ∈ range (K + 1), ∑ j ∈ range K, ((K - (l + j) : ℕ) : ℝ) = K * (K + 1) * (K + 2) / 6 := by
  simp only [← Nat.sub_sub, sum_triangle _ K (K.sub_le _)]
  induction K with
  | zero => simp
  | succ K ih => rw [sum_range_succ']; simp only [Nat.add_sub_add_right, ih, Nat.sub_zero]; push_cast; ring

theorem sum_rise_mem (hr : 0 < r) (hK : 0 < K) (B : ℕ) (μ : ℝ) :
    (K + 1) * B * (K + 2) * nullUnit r μ - ∑ p : Fin (K + 1) × Fin B, (rise r p K μ : ℝ) ∈
      Set.Icc (0 : ℝ) ((K + 1) * K) := by
  let x (l j : ℕ) : ℝ := B * (gap r μ / (2 * r * K) * (K - (l + j) : ℕ))
  have nonneg (l j) : 0 ≤ x l j := by have := gap_nonneg r μ; positivity
  have count {n M : ℕ} (le : n ≤ M) : ∑ j ∈ range M, (if j < n then 1 else 0) = n := by
    rw [← card_filter, ← card_range n]; congr 1; ext j; simp; omega
  have h1 (l : Fin (K + 1)) : ∑ t : Fin B, rise r (l, t) K μ = ∑ j ∈ range K, ⌊x l j⌋₊ := by
    rw [sum_congr rfl fun t _ => (count (rise_le (r := r) (p := (l, t)) (c := K) (μ := μ))).symm, sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← count (Nat.floor_le_of_le (a := x l j) (mul_le_of_le_one_right B.cast_nonneg (gap_mul_sub_le_one hr))),
      sum_range]
    refine sum_congr rfl fun t _ => if_congr ?_ rfl rfl
    rw [lt_rise_of_le hr le_rfl, ← Nat.add_one_le_iff, Nat.le_floor_iff (nonneg ..), Nat.cast_succ]
  have h2 : (K + 1) * B * (K + 2) * nullUnit r μ = ∑ l ∈ range (K + 1), ∑ j ∈ range K, x l j := by
    simp only [x, ← mul_sum, sum_range_sub_add_eq_tetrahedral, nullUnit]; field_simp; ring
  rw [h2, sum_range, ← Nat.cast_sum, Fintype.sum_prod_type]
  simp only [h1, Nat.cast_sum, ← sum_sub_distrib]
  refine ⟨sum_nonneg fun l _ => sum_nonneg fun j _ => sub_nonneg.2 (Nat.floor_le (nonneg ..)), ?_⟩
  exact (sum_le_sum fun l _ => sum_le_sum fun j _ => (Nat.self_sub_floor_lt_one _).le).trans (by simp)

theorem sum_rise_le (hr : 0 < r) (hK : 0 < K) (B c : ℕ) (μ : ℝ) :
    ∑ p : Fin (K + 1) × Fin B, (rise r p c μ : ℝ) ≤ (K + 1) * B * (K + 2) * nullUnit r μ :=
  (sum_le_sum fun _ _ => Nat.cast_le.2 (rise_le_rise hr)).trans (sub_nonneg.1 (sum_rise_mem hr hK B μ).1)

theorem sum_deg_rise_le (hr : 0 < r) (hK : 0 < K) (B : ℕ) (meas : Measurable a) :
    ∑ p : Fin (K + 1) × Fin B, deg (fun μ => rise r p (a μ) μ) ≤ (K + 1) * B * (K + 2) * (Real.log 2 / 12) := by
  rw [← Tame.deg_sum (tame_rise hr · meas), ← deg_nullUnit hr, ← Tame.deg_mul]
  exact (Tame.sum (tame_rise hr · meas)).deg_mono ((tame_nullUnit hr).mul _) fun μ _ => sum_rise_le hr hK ..

theorem sum_sq_rise_le (hr : 0 < r) (hK : 0 < K) (hB : 0 < B) {T x M : ℝ} (hT : K = ⌊T⌋₊) (hx : |x| ≤ M) (μ : ℝ) :
    ∑ p : Fin (K + 1) × Fin B, (x + (rise r p K μ - T * nullUnit r μ)) ^ 2 ≤
      (K + 1) * B * (x ^ 2 + T ^ 2 + 2 * M * (T / B + 1)) := by
  have T0 : 0 < T := Nat.pos_of_floor_pos (hT ▸ hK)
  have T1 : K ≤ T := hT ▸ Nat.floor_le T0.le
  have T2 : T < K + 1 := hT ▸ Nat.lt_floor_add_one T
  have n0 := nullUnit_nonneg hr μ
  have n1 := nullUnit_le hr μ
  obtain ⟨s0, s1⟩ := sum_rise_mem hr hK B μ
  have P : (0 : ℝ) ≤ (K + 1) * B := by positivity
  have mean : |∑ p : Fin (K + 1) × Fin B, (rise r p K μ - T * nullUnit r μ)| ≤ (K + 1) * B * (T / B + 1) := by
    have e : (K + 1) * B * (T / B + 1) = (K + 1) * T + (K + 1) * B := by field_simp
    have h1 : 0 ≤ (K + 2 - T) * nullUnit r μ := by nlinarith
    have h2 : (K + 2 - T) * nullUnit r μ ≤ 1 := by nlinarith
    have h3 : ((K : ℝ) + 1) * K ≤ (K + 1) * T := by gcongr
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, e, abs_le]
    push_cast
    constructor <;> linarith [mul_nonneg P h1, mul_le_mul_of_nonneg_left h2 P]
  calc _ ≤ ∑ p : Fin (K + 1) × Fin B, (x ^ 2 + T ^ 2 + 2 * x * (rise r p K μ - T * nullUnit r μ)) := by
        refine sum_le_sum fun p _ => ?_
        have r0 : (0 : ℝ) ≤ rise r p K μ := Nat.cast_nonneg _
        have r1 : (rise r p K μ : ℝ) ≤ K := Nat.cast_le.2 rise_le
        have : (rise r p K μ - T * nullUnit r μ) ^ 2 ≤ T ^ 2 := sq_le_sq' (by nlinarith) (by nlinarith)
        linarith
    _ ≤ _ := by
        have := (le_abs_self _).trans ((abs_mul ..).trans_le
          (mul_le_mul hx mean (abs_nonneg _) ((abs_nonneg _).trans hx)))
        rw [sum_add_distrib, ← mul_sum]
        simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        linarith

theorem exists_periods (B : ℕ) : ∃ w : Fin B → ℕ, (∀ t : Fin B, (2 * B : ℝ) ≤ 2 ^ w t * (t + 1)) ∧
    ∑ t, w t * Real.log 2 ≤ 3 * B := by
  have big (t : Fin B) : (1 : ℝ) ≤ B / (t + 1) := (one_le_div (by positivity)).2 (mod_cast t.2)
  choose w low up using fun t => exists_nat_pow_near (big t) one_lt_two
  refine ⟨(w · + 2), fun t => ?_, ?_⟩
  · have := (div_lt_iff₀ (by positivity)).1 (up t)
    simp only [pow_succ] at this ⊢; linarith
  have h : ∏ t : Fin B, (2 : ℝ) ^ w t ≤ Real.exp B := by
    refine (prod_le_prod₀ (fun _ _ => by positivity) fun t _ => low t).trans
      (le_of_eq_of_le ?_ (Real.pow_div_factorial_le_exp _ B.cast_nonneg B))
    rw [← prod_range_add_one_eq_factorial, prod_range]; simp
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_prod fun _ _ => by positivity] at h
  simp only [Real.log_pow] at h
  simp only [Nat.cast_add, add_mul, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat]
  nlinarith [Real.log_two_lt_d9, B.cast_nonneg (α := ℝ)]

private theorem sum_first {n : Fin (K + 1) → ℝ} {z : ℝ} (hz : ∑ l, n l = (K + 1) * z) (A : ℝ) :
    ∑ p : Fin (K + 1) × Fin B, (n p.1 - A) = (K + 1) * B * (z - A) := by
  simp [Fintype.sum_prod_type, ← mul_sum, hz]; ring

theorem forward_terms (hr : 0 < r) (hK : 0 < K) (B : ℕ) (ha : Tame (a ·)) {Z z : ℝ} {n : Fin (K + 1) → ℝ}
    (hn : ∀ l, n l ∈ Set.Icc Z (Z + K)) (hz : ∑ l, n l = (K + 1) * z) (small : deg (a ·) ≤ Z) :
    (K + 1) * B * ((z - deg (a ·) - K * Real.log 2 / 12) * wt (a ·) + r * (K * Real.log 2 / 12) * (z - deg (a ·)) -
      (wt (a ·) + r * K ^ 2)) - (K + 1) * (2 * r * K * Z) ≤
    ∑ p : Fin (K + 1) × Fin B,
      (n p.1 - deg fun μ => (a μ + rise r p K μ : ℕ)) * wt fun μ => (a μ + rise r p K μ : ℕ) := by
  have const : Measurable fun _ : ℝ => K := measurable_const
  have tame (p : Fin (K + 1) × Fin B) := tame_rise hr p const
  simp only [Nat.cast_add, ha.deg_add (tame _), ha.wt_add (tame _)]
  have A0 : 0 ≤ deg (a ·) := Tame.deg_nonneg fun _ => Nat.cast_nonneg _
  have W0 : 0 ≤ wt (a ·) := Tame.wt_nonneg fun _ => Nat.cast_nonneg _
  generalize deg (a ·) = A, wt (a ·) = W at *
  have h1 := sum_deg_rise_le hr hK B const
  have h2 := (((tame_nullUnit hr).mul _).sub (Tame.sum tame)).wt_le (C := 2 * r) (by positivity)
    (fun μ _ => (sum_rise_mem hr hK B μ).2) fun μ h => by
      rw [nullUnit_eq_zero hr h, mul_zero, sub_nonpos]; positivity
  rw [((tame_nullUnit hr).mul _).wt_sub (Tame.sum tame), Tame.wt_mul, wt_nullUnit hr, Tame.wt_sum tame] at h2
  have h3 : z ≤ Z + K := le_of_mul_le_mul_left (a := (K : ℝ) + 1)
    (hz ▸ (sum_le_sum fun l _ => (hn l).2).trans (by simp [mul_add])) (by positivity)
  refine le_trans ?_ (sum_le_sum (f := fun p : Fin (K + 1) × Fin B => W * (n p.1 - A) -
    (W + 2 * r * K) * deg (rise r p K ·) + (Z - A) * wt (rise r p K ·)) fun p _ => ?_)
  · rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_first hz]
    have K1 : (1 : ℝ) ≤ K := mod_cast hK
    have l0 : 0 < Real.log 2 := by positivity
    have l1 := Real.log_two_lt_d9
    have ZA : 0 ≤ Z - A := by linarith
    have h4 : Real.log 2 / 6 ≤ 1 := by linarith
    have h5 : (3 * K + 4) * Real.log 2 / 12 ≤ K := by nlinarith
    linear_combination (W + 2 * r * K) * h1 + (Z - A) * h2 + (K + 1) * B * (r * K * Real.log 2 / 12) * h3 +
      (K + 1) * B * W * h4 + (K + 1) * B * r * K * h5 + (K + 1) * 2 * r * K * A0 +
      (K + 1) * B * r * Real.log 2 / 6 * ZA
  · have d0 : 0 ≤ deg (rise r p K ·) := Tame.deg_nonneg fun _ => Nat.cast_nonneg _
    have w0 : 0 ≤ wt (rise r p K ·) := Tame.wt_nonneg fun _ => Nat.cast_nonneg _
    linarith [mul_le_mul_of_nonneg_left (wt_rise_le hr p const) d0, mul_le_mul_of_nonneg_left (hn p.1).1 w0]

theorem backward_terms (hr : 0 < r) (hK : 0 < K) (meas : Measurable a) (ha : Tame (a ·)) {z c : ℝ}
    {n : Fin (K + 1) → ℝ} {m : Fin B → ℝ} (hz : ∑ l, n l = (K + 1) * z) (m0 : ∀ t, 0 ≤ m t)
    (hm : ∑ t, m t ≤ K * (3 * B)) (hc : wt (a ·) + 2 * r * deg (a ·) ≤ c) :
    (K + 1) * B * ((z - deg (a ·) + K * Real.log 2 / 12) * wt (a ·) + r * (K * Real.log 2 / 12) * deg (a ·) -
      7 * r * K ^ 2 + c * (deg (a ·) - (K + 2) * Real.log 2 / 12)) ≤
    ∑ p : Fin (K + 1) × Fin B,
      ((n p.1 - deg fun μ => (a μ - rise r p (a μ) μ : ℕ)) * wt (fun μ => (a μ - rise r p (a μ) μ : ℕ)) +
        (n p.1 - m p.2) * wt (fun μ => rise r p (a μ) μ) + c * deg fun μ => (a μ - rise r p (a μ) μ : ℕ)) := by
  have tame (p : Fin (K + 1) × Fin B) := tame_rise hr p meas
  simp only [Nat.cast_sub rise_le, ha.deg_sub (tame _), ha.wt_sub (tame _)]
  have A0 : 0 ≤ deg (a ·) := Tame.deg_nonneg fun _ => Nat.cast_nonneg _
  have W0 : 0 ≤ wt (a ·) := Tame.wt_nonneg fun _ => Nat.cast_nonneg _
  generalize deg (a ·) = A, wt (a ·) = W at *
  have h1 := sum_deg_rise_le hr hK B meas
  have h2 := (((tame_nullUnit hr).mul _).sub (Tame.sum tame)).wt_le_mul_deg (C := 2 * r)
    (fun μ => sub_nonneg.2 (sum_rise_le hr hK B (a μ) μ)) fun μ h => by
      simp [nullUnit_eq_zero hr h, (isCount_rise hr _ meas).eq_zero_above μ h]
  rw [((tame_nullUnit hr).mul _).wt_sub (Tame.sum tame), Tame.wt_mul, wt_nullUnit hr, Tame.wt_sum tame,
    ((tame_nullUnit hr).mul _).deg_sub (Tame.sum tame), Tame.deg_mul, deg_nullUnit hr, Tame.deg_sum tame] at h2
  have h3 : ∑ p : Fin (K + 1) × Fin B, m p.2 = (K + 1) * ∑ t, m t := by simp [Fintype.sum_prod_type]
  refine le_trans ?_ (sum_le_sum (f := fun p : Fin (K + 1) × Fin B => W * (n p.1 - A) +
    (W - 2 * r * K - c) * deg (fun μ => rise r p (a μ) μ) + A * wt (fun μ => rise r p (a μ) μ) +
    -(2 * r * K) * m p.2 + c * A) fun p _ => ?_)
  · simp only [sum_add_distrib, ← mul_sum, sum_first hz, h3, sum_const, card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have K1 : (1 : ℝ) ≤ K := mod_cast hK
    have c0 : 0 ≤ c - (W + 2 * r * A) := by linarith
    have h5 : (K + 2) * Real.log 2 / 6 ≤ K := by nlinarith [Real.log_two_lt_d9]
    linear_combination (c - (W + 2 * r * A) + 2 * r * K) * h1 + A * h2 + (K + 1) * 2 * r * K * hm +
      (K + 1) * B * r * K * h5 + (K + 1) * B * Real.log 2 / 6 * (W0 + r * A0)
  · have d0 : 0 ≤ deg (fun μ => rise r p (a μ) μ) := Tame.deg_nonneg fun _ => Nat.cast_nonneg _
    linarith [mul_le_mul_of_nonneg_left (wt_rise_le hr p meas) (add_nonneg d0 (m0 p.2))]

end FontaineMazurTheory.Heights
