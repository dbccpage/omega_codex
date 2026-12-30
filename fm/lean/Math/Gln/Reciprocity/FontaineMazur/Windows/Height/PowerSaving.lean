import Gln.Reciprocity.FontaineMazur.Windows.DigitProfiles
import Gln.Reciprocity.FontaineMazur.Windows.Height.Halving

open Filter Topology NumberField IsDedekindDomain Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open Real (exp log)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Window

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ α β : Type} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

open FontaineMazurTheory.Windows.Part

variable (X) in
theorem iterate_halving (w : ι → 𝓞 F) : ∃ C : ℕ, ∀ᶠ K : ℕ in atTop, ∀ l > 0, ∀ θ, ∀ j ≤ K, ∀ s ∈ Set.Icc (0 : ℝ) (2 ^ j), ∀ k : ℕ,
    k ≤ (76 * K) ^ 2 * exp s → Bound w k X l θ ((1 + 1 / K) ^ j * ((j + 1) * (l / K ^ 5)))
      ((1 + 1 / K) ^ j * ((len l θ ^ 2 + 16 * l ^ 2 / K) * s + (j + 1) * (l ^ 2 * K ^ C))) := by
  obtain ⟨c, C, base⟩ := small_height X w .univ
  refine ⟨5 * C + 6, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ((((isLittleO_pow_exp_pos_mul_atTop 5 (b := 8⁻¹) (by norm_num)).const_mul_left
    4).eventuallyLE.and (eventually_ge_atTop (c : ℝ)))), eventually_ge_atTop (2 ^ 21)] with K ⟨decay, hc⟩ hK l hl θ j hj
  have K21 : (2 : ℝ) ^ 21 ≤ K := mod_cast hK
  have K1 : (1 : ℝ) ≤ K := by linarith
  induction j with
  | zero =>
    rintro s ⟨s0, s1⟩ k hk
    refine Bound.mono (k := K ^ 5) (base _ (Nat.one_le_pow _ _ (by omega)) l hl θ) ?_ (by simp) ?_
    · rify
      grw [hk, s1, pow_zero, Real.exp_one_lt_d9, ← pow_le_pow_right₀ K1 (show 3 ≤ 5 by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_left K21 (sq_nonneg (K : ℝ))]
    · grw [← s0, hc.trans (le_self_pow₀ K1 (show 6 ≠ 0 by norm_num))]
      exact le_of_eq (by push_cast; ring)
  | succ j ih =>
    rintro s ⟨s0, s1⟩ k hk
    have e1 := Real.one_le_exp (show 0 ≤ s / 2 by positivity)
    obtain ⟨q, above, below⟩ : ∃ q : ℕ, 76 * K * exp (s / 2) ≤ q ∧ q ≤ 2 * (76 * K * exp (s / 2)) :=
      ⟨_, Nat.le_ceil _, Nat.ceil_le_two_mul (by nlinarith)⟩
    have q2 : 2 ≤ q := by rify; nlinarith
    have p1 (j : ℕ) : (1 : ℝ) ≤ (1 + 1 / K) ^ j := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
    refine (halve (K := K) (ε := l / K ^ 5) hl (by omega) q2 (ih (by omega) (s / 2) ⟨by positivity, by rw [pow_succ] at s1; linarith⟩ _ ?_)
      (fun U full => (tails_le hl full (R := K) K21).trans ?_) ?_ (Windows.radius_le (by omega) hj)).mono ?_ le_rfl ?_
    · push_cast; grw [below]; linarith
    · replace decay : 4 * (K : ℝ) ^ 5 ≤ exp (K / 8) := by simpa [inv_mul_eq_div] using decay
      grw [NNReal.coe_natCast, Real.exp_neg, ← decay]
      exact le_of_eq (by field_simp)
    · push_cast
      linear_combination (1 + 1 / K : ℝ) * (l / K ^ 5) * p1 j
    · rify
      grw [hk, ← above, ← above]
      nth_rw 1 [← add_halves s]
      rw [Real.exp_add]; linarith
    have logq : log q ≤ s / 2 + 152 * K := by
      grw [Real.log_le_iff_le_exp (by positivity), below, Real.exp_add, ← Real.add_one_le_exp (152 * K)]
      linarith
    have extra : (len l θ ^ 2 + 16 * l ^ 2 / K) * (152 * K) + 312 * l ^ 2 * K ^ 5 ≤ l ^ 2 * K ^ (5 * C + 6) := by
      have := len_nonneg (l := l) (θ := θ)
      grw [len_le hl, div_le_self (by positivity) K1, ← pow_le_pow_right₀ K1 (Nat.le_add_left 6 (5 * C))]
      have h1 : (K : ℝ) ≤ K ^ 5 := le_self_pow₀ K1 (by norm_num)
      have h2 : (3352 : ℝ) ≤ K := by linarith
      linear_combination (l : ℝ) ^ 2 * (3040 * h1 + (K : ℝ) ^ 5 * h2)
    push_cast
    linear_combination (len l θ ^ 2 + 16 * l ^ 2 / K) * logq + extra +
      ((len l θ ^ 2 + 16 * l ^ 2 / K) * (s / 2) + l ^ 2 * K ^ (5 * C + 6)) * p1 (j + 1)

variable (F) in
theorem exists_mem_combos : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : 𝓞 F) (B : ℝ), C * house (x : F) ≤ B →
    x ∈ Windows.smallCombinations (RingOfIntegers.basis F) .univ ⌊B⌋₊ := by
  obtain ⟨C, pos, le⟩ := (canonicalEmbedding.latticeBasis F).equivFunL.toContinuousLinearMap.bound
  refine ⟨C, pos.le, fun x B h => ⟨0, (RingOfIntegers.basis F).repr x, by simp, fun j => ?_,
    by simpa using ((RingOfIntegers.basis F).sum_repr x).symm⟩⟩
  rw [Int.abs_eq_natAbs, Nat.cast_le]
  refine Nat.le_floor (le_trans ?_ (((norm_le_pi_norm _ j).trans (le (canonicalEmbedding F x))).trans h))
  simp [canonicalEmbedding.integralBasis_repr_apply, integralBasis_repr_apply]

variable (X) in
def RampSharpHeightBound (s ε : ℝ) : Prop := ∀ (lo hi : ℝ) (U : SampleSpace → Unit → 𝓞 F), 0 < lo → lo ≤ hi → hi ≤ 2 * lo →
  X.HasFullNorm (fun _ => firstDigitRamp lo hi) U → (∀ o k, house (U o k : F) ≤ exp s) →
  NearHeightLE (ε * hi) (X.digitPoint (fun _ => firstDigitRamp lo hi) U) (s * (logInner (firstDigitRamp lo hi) (firstDigitRamp lo hi) + ε * hi ^ 2))

variable (X) in
theorem exists_rampSharpHeightBound : ∃ c > (0 : ℝ), ∀ᶠ s : ℝ in atTop, RampSharpHeightBound X s (s ^ (-c)) := by
  classical
  obtain ⟨B, B0, mem⟩ := exists_mem_combos F
  obtain ⟨C, main⟩ := iterate_halving X (RingOfIntegers.basis F)
  let M := 3 * C + 3
  refine ⟨(M : ℝ)⁻¹, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0, (tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop (show 0 < (M : ℝ)⁻¹ by positivity))).eventually <|
    ((tendsto_pow_atTop three_ne_zero).eventually main).and <| (tendsto_natCast_atTop_atTop.eventually_ge_atTop (100 + B)).and
    ((isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) M one_lt_two).const_mul_left (2 ^ M)).eventuallyLE]
    with s s0 ⟨main, large, growth⟩ lo hi U pos le ratio full small
  have below := Nat.floor_le (Real.rpow_nonneg s0.le (M : ℝ)⁻¹)
  have above := (Nat.lt_floor_add_one (s ^ (M : ℝ)⁻¹)).le
  simp only [Function.comp_apply] at main large growth
  generalize ⌊s ^ (M : ℝ)⁻¹⌋₊ = n at *
  have n1 : (1 : ℝ) ≤ n := by linarith
  have obj575 : 100 ≤ n := by rify; linarith
  replace above : s ^ (M : ℝ)⁻¹ ≤ 2 * n := by linarith
  have root := Real.rpow_inv_natCast_pow s0.le (show M ≠ 0 by omega)
  have cube := Nat.le_self_pow three_ne_zero n
  obtain ⟨l, hl, rfl⟩ : ∃ l : ℝ≥0, 0 < l ∧ 2 * (l : ℝ) = hi :=
    ⟨(hi / 2).toNNReal, Real.toNNReal_pos.2 (by linarith), by rw [Real.coe_toNNReal _ (by linarith)]; ring⟩
  have eq : firstDigitRamp lo (2 * l) = rampOn l lo := profile_ext fun j μ => NNReal.eq (by rw [firstDigitRamp_apply pos.le, rampOn_apply]; grind)
  have norm : logInner (rampOn l lo) (rampOn l lo) = len l lo ^ 2 := by
    rw [len, Real.sq_sqrt (profileInner_nonneg ..)]; simp [profileInner]
  rw [eq] at full ⊢
  refine (main l hl lo n cube s ⟨s0.le, ?_⟩ _ (Nat.floor_le (by positivity)) (U · ()) (fun o => mem _ _ ?_) full).mono
    ((Windows.radius_le (by omega) cube).trans ?_) ?_
  · grw [← root, above, mul_pow]
    simpa using growth
  · grw [small, ← cube]
    gcongr
    nlinarith
  · grw [Real.rpow_neg s0.le, above, ← cube, ← le_self_pow₀ n1 three_ne_zero]
    exact le_of_eq (by field_simp)
  have inv : (1 / n : ℝ) ≤ 1 / 100 := by gcongr; linarith
  have tiny : (1 / n : ℝ) ^ 2 ≤ 1 / n / 100 := by linear_combination (1 / n : ℝ) * inv
  have factor : (1 + 1 / (n ^ 3 : ℕ) : ℝ) ^ n ≤ 1 + 2 * (1 / n) ^ 2 := by
    grw [Windows.pow_le_exp (by omega), show (n / (n ^ 3 : ℕ) : ℝ) = (1 / n) ^ 2 by push_cast; field_simp]
    have := Real.abs_exp_sub_one_le (x := (1 / n) ^ 2) (by rw [abs_sq]; linarith)
    rw [abs_sq] at this
    linarith [(abs_le.1 this).2]
  have h1 : (16 * l ^ 2 / (n ^ 3 : ℕ) : ℝ) ≤ 16 * l ^ 2 * (1 / n) ^ 2 := by
    grw [Nat.cast_pow, ← pow_le_pow_right₀ n1 (show 2 ≤ 3 by norm_num)]
    exact le_of_eq (by ring)
  have h2 : ((n + 1) * (l ^ 2 * (n ^ 3 : ℕ) ^ C) : ℝ) ≤ 2 * l ^ 2 * (1 / n) ^ 2 * s := by
    grw [← root, ← below, show (n + 1 : ℝ) ≤ 2 * n by linarith]
    exact le_of_eq (by simp only [M]; push_cast; field_simp; ring)
  have short := pow_le_pow_left₀ len_nonneg (len_le (θ := lo) hl) 2
  have h3 : 26 / 100 + 36 / 100 ^ 2 * (1 / n : ℝ) ≤ 2 := by linarith
  grw [factor, h1, h2, tiny, tiny, norm, Real.rpow_neg s0.le, above]
  linear_combination s * (1 / n) * (short / 50 + (l : ℝ) ^ 2 * h3)

end FontaineMazurTheory.Window
