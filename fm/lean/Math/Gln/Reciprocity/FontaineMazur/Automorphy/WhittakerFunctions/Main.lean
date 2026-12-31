import Gln.Reciprocity.FontaineMazur.Automorphy.WhittakerFunctions.PolynomialSizeVector
import Gln.Reciprocity.FontaineMazur.Automorphy.Hecke.RaisingLowering

open Filter Real

namespace FontaineMazurTheory.Automorphy

variable {K : Type} [Field K] [NumberField K] {n k : ℕ} {a : Place K → Fin n → ℂ} {θ : ℝ}

namespace Forms

variable (k) in
private theorem exists_change (ha : IsUnitary a) : ∃ C : ℕ, ∀ (N : ℕ) (f : ℝ → ℂ) (A X η : ℝ) (F F' : G K k → ℂ), 0 ≤ X →
    (∀ y, ‖f y‖ ≤ A) → (∀ y, f y ≠ 0 → y ≤ X) → Continuous F → Continuous F' → (∀ g, ‖F g - F' g‖ ≤ η) →
    ‖whittaker (raise (off N a) fun g => f (degree g) * F g) 1 - whittaker (raise (off N a) fun g => f (degree g) * F' g) 1‖ ≤
      A * exp (C * (X + 1)) * η := by
  obtain ⟨C, mass⟩ := Hecke.exists_hasMass_weighted (K := K) (n := k) (k := n)
  refine ⟨C, fun N f A X η F F' X0 bound top c c' close => ?_⟩
  have eq (F : G K k → ℂ) : whittaker (raise (off N a) fun g => f (degree g) * F g) 1 =
      whittaker (Hecke.act (Hecke.weighted k (off N a) f X) F) 1 := by
    simp only [whittaker, ← Hecke.raise_weight top, mul_one, degree_upper, sub_zero]
  rw [eq, eq, ← whittaker_sub (Hecke.continuous_act _ c) (Hecke.continuous_act _ c')]
  refine norm_whittaker_le fun x => ?_
  rw [← Hecke.act_fun_sub]
  exact (mass N _ f A X (Hecke.omits_off N a) (fun v i => by unfold off; split_ifs <;> simp [ha v i]) (fun y _ => bound y)
    X0).norm_act_le ((norm_nonneg _).trans (close 1)) fun _ _ => close _

private theorem exists_range (h : SmallPairing a k θ) (ha : IsUnitary a) (hk : 0 < k) (large : 2 ≤ θ * k) :
    ∃ A > (0 : ℕ), ∀ α, Weil.IsTest α → ∀ B : ℕ, ∃ m, ∀ᶠ N : ℕ in divisible, ∀ β (φ : G K k → ℂ), IsForm N β φ → HasOscillation N m N φ →
      whittaker φ 1 = 1 → ∀ x, A * log N ≤ x → x ≤ 2 * (A * log N) → ‖smoothSum α (tensor (off N a) β) x‖ ≤ exp (-B * x) := by
  obtain ⟨c₀, h⟩ := h
  obtain ⟨c, c0, truncate⟩ := exists_truncation K hk
  obtain ⟨C, change⟩ := exists_change k ha
  obtain ⟨A, A0, A₁, A₂⟩ := ((eventually_ge_nat 1).and
    ((eventually_ge (c₀ * (c + 1) + 1)).and (eventually_ge (c * k + 1)))).exists
  refine ⟨A, A0, fun α hα B => ?_⟩
  obtain ⟨m₀, pair⟩ := h (2 * A * B + 3) (2 * A + 1)
  obtain ⟨S, S0, hS⟩ := (hα.2.isCompact_range hα.1.continuous).isBounded.exists_pos_norm_le
  obtain ⟨R, -, hR⟩ := hα.2.exists_pos_le_norm
  obtain ⟨m, m0, m₁, m₂⟩ := ((eventually_ge_nat 1).and
    ((eventually_ge_nat m₀).and (eventually_ge (C * (2 * A + 2) + 2 * A * B + 3)))).exists
  rw [Set.forall_mem_range] at hS
  have logs : Tendsto (fun N : ℕ => log N) divisible atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).mono_left divisible_le_atTop
  use m
  filter_upwards [truncate m m0, (tendsto_pow_divisible c.succ_ne_zero).eventually pair,
    (eventually_oscillation_test (K := K) (n := k) hα S0 hS m).filter_mono divisible_le_atTop, eventually_ge S,
    eventually_ge_nat (3 ^ m), eventually_ge_nat 2, logs.eventually_ge_atTop R, logs.eventually_ge_atTop 1]
    with N truncate pair weight SN three two RL L1 β φ form osc one x lo hi
  obtain ⟨φ', aut, hasOscillation_comp_mean, close, stable⟩ := truncate φ N form.automorphic form.cuspidal osc
  have pos : 0 < N := by omega
  have N2 : (2 : ℝ) ≤ N := mod_cast two
  simp only [Nat.cast_pow, log_pow, Poles.off_pow c.succ_pos] at pair
  obtain ⟨L, hL⟩ : ∃ L, (N : ℝ) = exp L := ⟨_, (exp_log (by positivity)).symm⟩
  simp only [hL, log_exp] at RL L1 lo hi stable pair
  have L0 : 0 ≤ L := by linarith
  have cL : 0 ≤ c * L := by positivity
  have support {y} (ne : (α (x - y) : ℂ) ≠ 0) : x - L ≤ y ∧ y ≤ x + L := by
    have : |x - y| < R := not_le.1 fun k => ne (mod_cast hR _ k)
    constructor <;> linarith [abs_lt.1 this]
  have h1 := pair _ (fun γ g => by simp [aut γ g]) ((((weight x).mono SN).of_dvd (dvd_pow_self N c0.ne') (by positivity)
    |>.mul_of_le hasOscillation_comp_mean (by positivity) three).of_le m₁).normalize fun g ne => by
      obtain ⟨ne, ne'⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul ne)
      obtain ⟨d₁, d₂⟩ := support ne
      have k0 : (0 : ℝ) < k := mod_cast hk
      have big : c * L ≤ degree g / k := (le_div_iff₀ k0).2 (by linarith [mul_le_mul_of_nonneg_right A₂ L0])
      push_cast
      refine ⟨by linarith [mul_le_mul_of_nonneg_right A₁ L0], by linarith [mul_nonneg A.cast_nonneg cL], (stable g ne').1.mono ?_⟩
      have := mul_le_mul_of_nonneg_right large (cL.trans big)
      rw [mul_assoc, mul_div_cancel₀ _ k0.ne'] at this
      linarith
  rw [funext (Hecke.raise_const_mul _ _ _), whittaker_const_mul, norm_mul, norm_inv, Complex.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ (by positivity)] at h1
  have h2 := change N (fun y => α (x - y)) N (x + L) _ φ φ' (by linarith [mul_nonneg A.cast_nonneg L0])
    (fun y => (Complex.norm_real _).trans_le ((hS _).trans SN)) (fun y ne => (support ne).2) form.continuous
    (hasOscillation_comp_mean.continuous m0 (by positivity)) close
  rw [funext (Hecke.raise_eq_smoothSum (Hecke.omits_off N a) form.eigen hα.2 x),
    whittaker_fixed_mul (fun _ => by simp), one, degree_one, sub_zero, mul_one] at h2
  have Bx := mul_le_mul_of_nonneg_left hi B.cast_nonneg
  refine (norm_le_insert' _ _).trans ((add_le_add (h1.trans ?_) (h2.trans ?_)).trans (add_halves _).le)
  all_goals
    refine le_trans ?_ (div_le_div_of_nonneg_left (exp_nonneg _) two_pos N2)
    simp only [hL, ← exp_nat_mul, ← exp_neg, ← exp_sub, ← exp_add, exp_le_exp]
  · push_cast
    linarith [show 0 ≤ (A : ℝ) * B * (c * L) by positivity]
  · linarith [mul_le_mul_of_nonneg_right m₂ L0, mul_le_mul_of_nonneg_left (add_le_add hi L1) C.cast_nonneg]

end Forms

theorem SmallPairing.smallSums (h : SmallPairing a k θ) (ha : IsUnitary a) (large : 2 ≤ θ * k) :
    SmallSums (off · a) k := by
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; norm_num at large)
  obtain ⟨A, A0, range⟩ := Forms.exists_range h ha hk large
  obtain ⟨c', good⟩ := exists_good_vector K hk
  refine fun c c0 => ⟨A * c' * c, fun α hα B => ?_⟩
  obtain ⟨m, range⟩ := range α hα B
  use m + c'
  filter_upwards [(tendsto_pow_divisible c0.ne').eventually
    ((good (m + c') (by omega)).and (eventually_multiples (range.and (eventually_ge_nat 2))))] with N ⟨good, range⟩ β hβ x hx
  obtain ⟨N', pos, dvd, le, primes, φ, form, osc, one⟩ := good β hβ
  have L0 : 0 < log N' := log_pos (mod_cast (range N' pos dvd).2)
  have unit : 0 < A * log N' := by positivity
  have lo : A * log N' ≤ x := by
    grw [hx, log_le_log (by positivity) (Nat.cast_le.2 le)]
    push_cast [log_pow]; linarith
  obtain ⟨e, e0, e₁, e₂⟩ : ∃ e > (0 : ℕ), e ≤ x / (A * log N') ∧ x / (A * log N') < e + 1 :=
    ⟨_, Nat.floor_pos.2 ((one_le_div unit).2 lo), Nat.floor_le (div_pos (unit.trans_le lo) unit).le, Nat.lt_floor_add_one _⟩
  rw [le_div_iff₀ unit] at e₁
  rw [div_lt_iff₀ unit] at e₂
  have d := dvd_pow_self N' e0.ne'
  have eq : off N a = off (N' ^ e) a := funext fun v => by
    rw [off, off, Poles.divides_pow e0, primes, Poles.divides_pow c0]
  rw [eq]
  refine (range _ (by positivity) (dvd.trans d)).1 β φ (form.of_dvd (dvd.trans d))
    (((osc.of_le (by omega)).of_dvd d (by positivity)).mono (mod_cast Nat.le_self_pow e0.ne' N')) one x ?_ ?_
  all_goals
    rw [Nat.cast_pow, log_pow]
    linarith [mul_le_mul_of_nonneg_right (Nat.one_le_cast.2 e0) unit.le]

end FontaineMazurTheory.Automorphy
