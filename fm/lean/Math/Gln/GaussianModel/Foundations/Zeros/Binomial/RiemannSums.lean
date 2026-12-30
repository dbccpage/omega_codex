import Gln.GaussianModel.Foundations.Flow.HaarVolume

noncomputable section
namespace GaussianFoundations.Zeros.Binom
open MeasureTheory Filter Topology Set Real
variable {u δ r V : ℝ}

abbrev HasLogShiftSum (f : ℝ → ℝ) (ξ s : ℝ) : Prop := HasSum (fun n : ℕ => f (ξ + log (n + 1))) s

def Lip (f : ℝ → ℝ) : Prop := ∃ K, LipschitzWith K f

theorem Lip.add {f g} (a : Lip f) (b : Lip g) : Lip fun ξ => f ξ + g ξ := ⟨_, a.choose_spec.add b.choose_spec⟩
theorem Lip.mul {f} (a : Lip f) (c : ℝ) : Lip fun ξ => c * f ξ := ⟨_, (lipschitzWith_smul c).comp a.choose_spec⟩
theorem Lip.continuous {f} (a : Lip f) : Continuous f := a.choose_spec.continuous

def saw (y : ℝ) : ℝ := Int.fract y * (1 - Int.fract y)

theorem sawtooth_nonneg (y) : 0 ≤ saw y := mul_nonneg (Int.fract_nonneg y) (sub_nonneg.2 (Int.fract_lt_one y).le)
theorem sawtooth_le_quarter (y) : saw y ≤ 1 / 4 := by unfold saw; nlinarith [sq_nonneg (Int.fract y - 1 / 2)]

theorem sawtooth_sub_le_abs_sub (y z) : saw y - saw z ≤ |y - z| := by
  have := sawtooth_nonneg z; have := le_abs_self (y - z); have := neg_le_abs (y - z)
  have := Int.floor_add_fract y; have := Int.floor_add_fract z
  have := Int.fract_nonneg y; have := Int.fract_nonneg z; have := Int.fract_lt_one y; have := Int.fract_lt_one z
  unfold saw at *
  rcases lt_trichotomy ⌊y⌋ ⌊z⌋ with h | h | h
  · have : (⌊y⌋ : ℝ) + 1 ≤ ⌊z⌋ := mod_cast h
    linarith [sq_nonneg (1 - Int.fract y)]
  · have : (⌊y⌋ : ℝ) = ⌊z⌋ := mod_cast h
    rcases le_total (Int.fract y) (Int.fract z) with l | l <;> nlinarith
  · have : (⌊z⌋ : ℝ) + 1 ≤ ⌊y⌋ := mod_cast h
    linarith [sq_nonneg (Int.fract y)]

@[fun_prop] theorem continuous_sawtooth : Continuous saw :=
  (LipschitzWith.of_le_add fun y z => sub_le_iff_le_add'.1 (sawtooth_sub_le_abs_sub y z)).continuous

def rem (u ξ : ℝ) : ℝ := exp ξ * saw (u / exp ξ) / 2

theorem abs_rem_le (u ξ) : |rem u ξ| ≤ exp ξ := by
  have := sawtooth_nonneg (u / exp ξ)
  rw [rem, abs_of_nonneg (by positivity)]; nlinarith [sawtooth_le_quarter (u / exp ξ), exp_pos ξ]

theorem abs_rem_sub_le (h : 0 ≤ u) (ξ η) : |rem u ξ - rem u η| ≤ u * |ξ - η| := by
  wlog l : η ≤ ξ
  · rw [abs_sub_comm, abs_sub_comm ξ]; exact this h _ _ (le_of_not_ge l)
  have m : u / exp ξ ≤ u / exp η := by gcongr
  have a := sawtooth_sub_le_abs_sub (u / exp ξ) (u / exp η); have b := sawtooth_sub_le_abs_sub (u / exp η) (u / exp ξ)
  rw [abs_sub_comm] at a; rw [abs_of_nonneg (sub_nonneg.2 m)] at a b
  have c : saw (u / exp ξ) ≤ u / exp ξ := by
    simpa [abs_div, abs_of_nonneg h, show saw 0 = 0 by simp [saw]] using sawtooth_sub_le_abs_sub (u / exp ξ) 0
  have d := mul_le_mul_of_nonneg_left (add_one_le_exp (η - ξ)) h
  have e : exp η * (u / exp η - u / exp ξ) = u - u * exp (η - ξ) := by rw [exp_sub]; field_simp
  have f : (exp ξ - exp η) * (u / exp ξ) = u - u * exp (η - ξ) := by rw [exp_sub]; field_simp
  have p := sub_nonneg.2 (exp_le_exp.2 l)
  have := mul_le_mul_of_nonneg_left a (exp_pos η).le; have := mul_le_mul_of_nonneg_left b (exp_pos η).le
  have := mul_le_mul_of_nonneg_left c p; have := mul_nonneg p (sawtooth_nonneg (u / exp ξ))
  rw [abs_of_nonneg (sub_nonneg.2 l), abs_le, rem, rem]; constructor <;> linarith

theorem hasLogShiftSum_poly (h : 0 ≤ u) (a b ξ : ℝ) : HasLogShiftSum (fun ξ => (a + b * exp ξ) * max (u - exp ξ) 0) ξ
    (let k : ℝ := ⌊u / exp ξ⌋; a * u * k + (b * u - a) * exp ξ * k * (k + 1) / 2 - b * exp ξ ^ 2 * k * (k + 1) * (2 * k + 1) / 6) := by
  have p : 0 ≤ u / exp ξ := by positivity
  have m (n : ℕ) : n < ⌊u / exp ξ⌋₊ ↔ exp ξ * (n + 1) ≤ u := by
    rw [← Nat.add_one_le_iff, Nat.le_floor_iff p, le_div_iff₀' (exp_pos _)]; simp
  simp only [HasLogShiftSum, exp_add, exp_log (Nat.cast_add_one_pos _), ← natCast_floor_eq_intCast_floor p]
  convert hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) (s := .range ⌊u / exp ξ⌋₊) fun n hn => ?_ using 1
  · rw [Finset.sum_congr rfl fun n hn => by rw [max_eq_left (sub_nonneg.2 ((m n).1 (Finset.mem_range.1 hn)))]]
    induction ⌊u / exp ξ⌋₊ with
    | zero => simp
    | succ k e => rw [Finset.sum_range_succ, ← e]; push_cast; ring
  · rw [Finset.mem_range, m] at hn; rw [max_eq_right (by linarith), mul_zero]

theorem teeth_posPart_sub_exp (h : 0 ≤ u) (ξ) : HasLogShiftSum (fun ξ => max (u - exp ξ) 0) ξ (u ^ 2 / 2 / exp ξ - u / 2 + rem u ξ) := by
  convert hasLogShiftSum_poly h 1 0 ξ using 1
  · simp
  · simp only [rem, saw, ← Int.self_sub_floor]; field_simp; ring

theorem hasLogShiftSum_ramps {k u : ℝ → ℝ} {a b : ℝ} (ck : Continuous k) (cu : Continuous u) (l : a ≤ b) (p : ∀ v ∈ Ioc a b, 0 ≤ u v) :
    ∃ R, Lip R ∧ ∀ ξ, |R ξ| ≤ (∫ v in a..b, |k v|) * exp ξ ∧ HasLogShiftSum (fun ξ => ∫ v in a..b, k v * max (u v - exp ξ) 0) ξ
      ((∫ v in a..b, k v * (u v ^ 2 / 2 / exp ξ - u v / 2)) + R ξ) := by
  have i {f : ℝ → ℝ} (c : Continuous f) : IntervalIntegrable f volume a b := c.intervalIntegrable ..
  have c (ξ) : Continuous fun v => rem (u v) ξ := by unfold rem; fun_prop
  refine ⟨fun ξ => ∫ v in a..b, k v * rem (u v) ξ, ⟨_, .of_dist_le' (K := ∫ v in a..b, |k v| * u v) fun ξ η => ?_⟩, fun ξ => ⟨?_, ?_⟩⟩
  · rw [dist_eq_norm, ← intervalIntegral.integral_sub (i (by fun_prop)) (i (by fun_prop)), ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.norm_integral_le_of_norm_le l (.of_forall fun v m => ?_) (i (by fun_prop))
    rw [← mul_sub, norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (abs_rem_sub_le (p v m) ..) (abs_nonneg _)
  · rw [← intervalIntegral.integral_mul_const, ← norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le l (.of_forall fun v m => ?_) (i (by fun_prop))
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (abs_rem_le ..) (abs_nonneg _)
  · rw [← uIoc_of_le l] at p
    have := c ξ
    dsimp only; rw [← intervalIntegral.integral_add (i (by fun_prop)) (i (by fun_prop))]
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun (n : ℕ) v => |k v| * max (u v - exp (ξ + log (n + 1))) 0)
      (fun _ => by fun_prop) (fun _ => .of_forall fun _ _ => by simp [abs_of_nonneg])
      (.of_forall fun v m => ((teeth_posPart_sub_exp (p v m) ξ).mul_left _).summable) ?_
      (.of_forall fun v m => by rw [← mul_add]; exact (teeth_posPart_sub_exp (p v m) ξ).mul_left _)
    exact (intervalIntegrable_congr fun v m => ((teeth_posPart_sub_exp (p v m) ξ).mul_left |k v|).tsum_eq).2 (i (by fun_prop))

theorem hasLogShiftSum_parabola (h : 0 < δ) : ∃ R, Lip R ∧ ∀ ξ, HasLogShiftSum (fun ξ => exp ξ * max (δ - exp ξ) 0) ξ (δ ^ 3 / 6 / exp ξ - R ξ) ∧
    R ξ ≤ δ * exp ξ / 6 ∧ (exp ξ ≤ δ → δ * exp ξ / 48 ≤ R ξ) := by
  obtain ⟨R, l, s⟩ := hasLogShiftSum_ramps (k := fun _ => 2) continuous_const continuous_id h.le fun _ m => m.1.le
  have t (ξ) : HasLogShiftSum (fun ξ => exp ξ * max (δ - exp ξ) 0) ξ (δ ^ 3 / 6 / exp ξ - (R ξ + -δ * rem δ ξ)) := by
    have e {x : ℝ} (p : 0 < x) : ∫ v in 0..δ, 2 * max (v - x) 0 = max (δ - x) 0 ^ 2 := by
      have z {b} (l : b ≤ x) : ∫ v in 0..b, 2 * max (v - x) 0 = 0 :=
        intervalIntegral.integral_zero_ae (.of_forall fun v m => by simp [m.2.trans (max_le p.le l)])
      rcases le_total δ x with l | l
      · rw [z l]; simp [l]
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := x) (Continuous.intervalIntegrable (by fun_prop) ..)
        (Continuous.intervalIntegrable (by fun_prop) ..), z le_rfl,
        intervalIntegral.integral_congr (g := fun v => 2 * (v - x)) fun v m => by simp [(uIcc_of_le l ▸ m).1]]
      simp [l]; ring
    convert ((teeth_posPart_sub_exp h.le ξ).mul_left δ).sub (s ξ).2 using 1
    · ext n; simp only [id, e (exp_pos _)]
      rcases le_total (δ - exp (ξ + log (n + 1))) 0 with l | l <;> simp only [max_eq_left, max_eq_right, l] <;> ring
    · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) ..)
        (Continuous.intervalIntegrable (by fun_prop) ..)]
      simp; ring
  refine ⟨_, l.add (Lip.mul ⟨_, .of_dist_le' (abs_rem_sub_le h.le)⟩ (-δ)), fun ξ => ⟨t ξ, ?_⟩⟩
  have e := (t ξ).unique (by simpa using hasLogShiftSum_poly h.le 0 1 ξ)
  obtain ⟨y, rfl⟩ : ∃ y, δ = y * exp ξ := ⟨δ / exp ξ, by simp⟩
  replace e : R ξ + -(y * exp ξ) * rem (y * exp ξ) ξ = (⌊y⌋ * (1 - 3 * saw y) + Int.fract y ^ 3) * exp ξ * exp ξ / 6 := by
    rw [sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', mul_div_cancel_right₀ _ (exp_ne_zero _)] at e
    rw [← e, saw, ← Int.self_sub_floor]; field_simp; ring
  have := Int.floor_add_fract y; have f := Int.fract_nonneg y; have g := Int.fract_lt_one y
  rw [e]; refine ⟨?_, fun l => ?_⟩
  · have : (0 : ℝ) ≤ ⌊y⌋ := mod_cast Int.floor_nonneg.2 (pos_of_mul_pos_left h (exp_pos _).le).le
    gcongr; nlinarith [sawtooth_nonneg y, pow_le_of_le_one f g.le three_ne_zero]
  · have : (1 : ℝ) ≤ ⌊y⌋ := mod_cast Int.le_floor.2 (by simpa using (le_mul_iff_one_le_left (exp_pos _)).1 l)
    calc _ = y / 8 * exp ξ * exp ξ / 6 := by ring
      _ ≤ _ := by gcongr; nlinarith [sawtooth_le_quarter y, pow_nonneg f 3]

theorem hasLogShiftSum_smooth {A g k : ℝ → ℝ} (d : ∀ v, HasDerivAt A (exp v * g v) v) (d' : ∀ v, HasDerivAt g (k v) v) (c : Continuous k)
    (n : 0 ≤ A) (p : 0 ≤ r) (z : ∀ v, r ≤ |v| → A v = 0) :
    ∃ R, Lip R ∧ ∀ ξ, |R ξ| ≤ (∫ v in -r..r, |k v|) * exp ξ ∧ HasLogShiftSum A ξ ((∫ v in -r..r, exp v * A v) / exp ξ + R ξ) := by
  obtain ⟨R, l, s⟩ := hasLogShiftSum_ramps c continuous_exp (neg_le_self p) fun v _ => (exp_pos v).le
  have cA : Continuous A := continuous_iff_continuousAt.2 fun v => (d v).continuousAt
  have cg : Continuous g := continuous_iff_continuousAt.2 fun v => (d' v).continuousAt
  have z' (v) (h : r ≤ |v|) : g v = 0 := by
    simpa using IsLocalMin.hasDerivAt_eq_zero (.of_forall fun x => (z v h).trans_le (n x)) (d v)
  have r₁ := le_abs_self r; have r₂ : r ≤ |-r| := by simpa using r₁
  have e (ξ) : ∫ v in -r..r, k v * max (exp v - exp ξ) 0 = A ξ := by
    rw [integral_eq_of_hasDerivAt_off_countable (fun v => g v * max (exp v - exp ξ) 0 - A (max v ξ)) _ (countable_singleton ξ)
      (by fun_prop) (fun v m => ?_) (Continuous.intervalIntegrable (by fun_prop) ..)]
    · rw [z' _ r₁, z' _ r₂, z (max r ξ) (by simp [le_abs])]
      rcases le_total (-r) ξ with l | l
      · simp [l]
      · simp [l, z _ r₂, z ξ (by rw [le_abs]; right; linarith)]
    rcases Ne.lt_or_gt m.2 with l | l
    · refine ((hasDerivAt_const v (-A ξ)).congr_deriv (by simp [l.le])).congr_of_eventuallyEq ?_
      filter_upwards [eventually_le_nhds l] with x l using by simp [l]
    · refine ((((d' v).mul ((hasDerivAt_exp v).sub_const (exp ξ))).sub (d v)).congr_deriv (by simp [l.le]; ring)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_ge_nhds l] with x l using by simp [l]
  refine ⟨R, l, fun ξ => ⟨(s ξ).1, ?_⟩⟩
  have t := (s ξ).2; simp only [e] at t
  convert t using 2
  rw [eq_comm, ← sub_eq_zero, ← intervalIntegral.integral_div, ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) ..)
    (Continuous.intervalIntegrable (by fun_prop) ..), intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ =>
      (((d' v).mul (((((hasDerivAt_exp v).pow 2).div_const 2).div_const (exp ξ)).sub ((hasDerivAt_exp v).div_const 2))).sub
        ((d v).mul (((hasDerivAt_exp v).div_const (exp ξ)).sub_const (1 / 2)))).congr_deriv (by simp; ring))
      (Continuous.intervalIntegrable (by fun_prop) ..)]
  simp [z _ r₁, z _ r₂, z' _ r₁, z' _ r₂]

end GaussianFoundations.Zeros.Binom
