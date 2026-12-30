import Gln.GaussianModel.RankTwo.Automorphic.Ideals.Counting
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.DegreeOnePrimes
import Gln.GaussianModel.RankTwo.Automorphic.Reflection.LongMeans
import Gln.GaussianModel.RankTwo.Automorphic.Reflection.ShortMeans

noncomputable section
namespace Automorphic.Reflection
open NumberField Finset ComplexConjugate Filter MeasureTheory
variable {F : Type} [Field F] [NumberField F] {a b a' b' : Ideal (𝓞 F) → ℂ} {S : Finset (Place F)}
attribute [local irreducible] ideals

theorem slow (n : ℕ) : ∃ ε > (0 : ℝ), ∀ C ≥ 0, ∀ᶠ t : ℝ in atTop, ∀ X ≥ 0, X ≤ t ^ n → C * X ^ ε ≤ t := by
  refine ⟨(n + 1)⁻¹, by positivity, fun C c => ?_⟩
  filter_upwards [(tendsto_rpow_atTop (y := (n + 1)⁻¹) (by positivity)).eventually_ge_atTop C, eventually_ge_atTop 0] with t l p X x le
  grw [le, l, ← Real.mul_rpow p (by positivity), ← pow_succ']
  exact (mod_cast Real.pow_rpow_inv_natCast p n.succ_ne_zero : (t ^ (n + 1)) ^ (n + 1 : ℝ)⁻¹ = t).le

theorem eventually_moment {j} (m : Moment b j) (n : ℕ) : ∀ᶠ t : ℝ in atTop, ∑ 𝔫 ∈ ideals F (t ^ n), ‖b 𝔫‖ ^ j * wt 𝔫 ≤ t := by
  obtain ⟨ε, p, h⟩ := slow n
  obtain ⟨C, c, le⟩ := m.exists_pos p
  filter_upwards [h C c.le, eventually_ge_atTop 1] with t h l using (le _ (one_le_pow₀ l)).trans (h _ (by positivity) le_rfl)

theorem eventually_fourth (m : Moment b 4) (n : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∑ 𝔪 ∈ ideals F (t ^ n), ∑ 𝔤 ∈ ideals F (t ^ n), ‖b (𝔤 * 𝔪)‖ ^ 4 * wt (𝔤 * 𝔪) ≤ t := by
  classical
  obtain ⟨ε, p, h⟩ := slow (n * 2)
  obtain ⟨C, c, le⟩ := m.exists_pos (half_pos p)
  obtain ⟨D, d, le'⟩ := card_divisors_le F (half_pos p)
  filter_upwards [h (D * C) (by positivity), eventually_ge_atTop 1] with t h l
  have one : 1 ≤ (t ^ n) ^ 2 := one_le_pow₀ (one_le_pow₀ l)
  refine le_trans ?_ (h _ (zero_le_one.trans one) (pow_mul ..).ge)
  rw [← add_halves ε, Real.rpow_add (by positivity), mul_mul_mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le _ one) (by positivity))
  rw [← sum_product', ← sum_fiberwise_of_maps_to' (g := fun x : _ × _ => x.2 * x.1)
    (fun x m => mul_mem_ideals (mem_product.1 m).2 (mem_product.1 m).1) fun 𝔫 => ‖b 𝔫‖ ^ 4 * wt 𝔫, mul_sum]
  refine sum_le_sum fun 𝔫 m => ?_
  rw [mem_ideals] at m; rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity) (wt_nonneg _))
  refine le_trans (Nat.cast_le.2 ?_) ((le' 𝔫).trans (by gcongr; exact m.2))
  refine card_le_card_of_injOn Prod.fst (fun x k => (mem_divisors m.1).2 (Dvd.intro_left _ (mem_filter.1 k).2)) fun x k y l e => Prod.ext e ?_
  have k := (mem_filter.1 k).2
  exact mul_right_cancel₀ (right_ne_zero_of_mul (k.trans_ne m.1)) (by rw [k, e, (mem_filter.1 l).2])

theorem eventually_small {c : Place F → ℕ → ℂ} (one : ∀ v, c v 0 = 1) (le : ∀ v (k : ℕ), ‖c v k‖ ≤ k + 1) (P) (m : Moment b 4) (n : ℕ) :
    ∀ᶠ t : ℝ in atTop, Small (euler (without P c)) b (t ^ n) t := by
  obtain ⟨ε, p, h⟩ := slow n
  obtain ⟨C, c, l₁⟩ := norm_euler_le F p
  obtain ⟨D, d, l₂⟩ := card_ofNorm_le F p
  obtain ⟨E, e, l₃⟩ := sum_inv_absNorm_le F p
  filter_upwards [h C c.le, h D d.le, h E e.le, eventually_ge_atTop 1, eventually_moment (m.of_le (i := 2) (by norm_num)) n,
    eventually_fourth m n] with t c d e l second fourth
  refine ⟨l, fun k => ?_, (l₃ _ (one_le_pow₀ l)).trans (e _ (by positivity) le_rfl), fun 𝔫 m => ?_, second, fourth⟩
  · obtain z | ⟨𝔫, mem⟩ := eq_empty_or_nonempty {𝔫 ∈ ideals F (t ^ n) | 𝔫.absNorm = k}
    · rw [z, card_empty, Nat.cast_zero]; linarith
    obtain ⟨m, rfl⟩ := mem_filter.1 mem
    rw [mem_ideals] at m
    exact le_trans (Nat.cast_le.2 (card_le_card fun _ k => mem_ofNorm.2 (mem_filter.1 k).2))
      ((l₂ _ (mt Ideal.absNorm_eq_zero_iff.1 m.1)).trans (d _ (Nat.cast_nonneg _) m.2))
  · rw [mem_ideals] at m; exact ((norm_euler_without one m.1).trans (l₁ _ one le _ m.1)).trans (c _ (Nat.cast_nonneg _) m.2)

def Setup.Mirrors (o : Setup S) (a : Ideal (𝓞 F) → ℂ) (ε : o.X.ι → ℂ) (κ Z x : ℝ) : Prop :=
  (κ - x + 1).exp ≤ Z ∧ o.Close (o.waves a) (Setup.mirror ε κ (o.waves a)) x

structure Setup.Fits (o : Setup S) (a b a' b' : Ideal (𝓞 F) → ℂ) (m n : ℕ) (K : Finset ((Place F → ℤ) × ℝ)) : Prop where
  eq : o.u = m * (o.t ^ 50).log
  big : o.t ^ 10 * (o.t ^ n) ^ 4 ≤ pnorm o.𝔮
  near {x} : |x - o.u| + 3 ≤ (o.t ^ 50).log → o.Mirrors a' o.ε o.κ (o.t ^ n) x ∧ o.Mirrors b' o.ε' o.κ' (o.t ^ n) x
  error : ∀ g ∈ K, o.t ^ 50 * ‖error a b S o.X o.T o.u o.h g‖ ≤ 1 / o.t ^ 2

theorem sum_error (d : Diagonal b) (small : ∀ n : ℕ, ∀ᶠ t : ℝ in atTop, Small a b (t ^ n) t) (S) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ l : ℕ in atTop, ∀ K : Finset _, ∀ᶠ B : ℝ in atTop, ∃ X : ∀ 𝔮 : Place F, Family 𝔮 B, ∀ T ∈ Set.Icc (B ^ k) (2 * B ^ k),
      ∀ h ∈ Set.Icc 0 1, ∀ g ∈ K, ∑ 𝔮 ∈ moduli F (B ^ l), ‖error a b S (X 𝔮) T ((2 * l - 2 * k ^ 2) * B.log) h g‖ ≤ B ^ l / B ^ 8 * B := by
  filter_upwards [d, eventually_ge_atTop 1] with k d hk
  filter_upwards [d, eventually_ge_atTop (3 * k ^ 2)] with l d hl K
  have hk : (1 : ℝ) ≤ k ^ 2 := mod_cast one_le_pow₀ hk
  have hl : 3 * (k : ℝ) ^ 2 ≤ l := mod_cast hl
  obtain ⟨R, hR⟩ := (K.eventually_all.2 fun g _ => eventually_ge_atTop ((numerator S (-g.1)).absNorm : ℝ)).exists
  filter_upwards [d R, small (2 * l), K.eventually_all.2 fun g _ => Real.tendsto_log_atTop.eventually_ge_atTop (|g.2| + lg (numerator S (-g.1)) + 2)]
    with B ⟨X, d⟩ small range
  have one := small.one
  refine ⟨X, fun T hT h m g mem => ?_⟩
  have c (𝔮) := (((continuous_mean (c := dilate (numerator S g.1) a) (b := b) (T := T) (𝔯 := numerator S (-g.1)) one (X 𝔮)).sub
    (continuous_diag (c := dilate (numerator S g.1) a) (b := b) (T := T) (𝔯 := numerator S (-g.1)) one)).comp
      (continuous_const_add ((2 * l - 2 * k ^ 2) * B.log + g.2))).norm
  refine (sum_le_sum fun _ _ => intervalIntegral.norm_integral_le_integral_norm m.1).trans ?_
  refine (intervalIntegral.integral_finsetSum fun 𝔮 _ => (c 𝔮).intervalIntegrable ..).ge.trans ?_
  refine (intervalIntegral.integral_mono_on m.1 ((continuous_finsetSum _ fun 𝔮 _ => c 𝔮).intervalIntegrable ..)
    (intervalIntegrable_const (c := B ^ l / B ^ 8 * B)) fun x n => ?_).trans ?_; swap
  · rw [intervalIntegral.integral_const, sub_zero]; exact mul_le_of_le_one_left (by positivity) m.2
  have range := range g mem
  have p := Real.log_nonneg one
  have := abs_le.1 (le_refl |g.2|); have := logAbsNorm_nonneg (numerator S (-g.1))
  have := mul_le_mul_of_nonneg_right hk p; have := mul_le_mul_of_nonneg_right hl p
  have d := d T hT ((2 * l - 2 * k ^ 2) * B.log + g.2 + x) ⟨by linarith [n.1], by linarith [n.2, m.2]⟩ _ (mem_ideals.2 ⟨numerator_ne _, hR g mem⟩)
    (dilate (numerator S g.1) a)
  rw [show ∀ x : ℝ, (numerator S (-g.1)).absNorm * (x + 1).exp = (x + lg (numerator S (-g.1)) + 1).exp from fun x => by
    rw [add_right_comm, Real.exp_add (x + 1), exp_logAbsNorm (numerator_ne _), mul_comm]] at d
  refine d.trans (mul_le_mul_of_nonneg_left (Real.iSup_le ?_ (by positivity)) (by positivity))
  clear d
  rintro ⟨𝔫, k⟩
  by_cases d : numerator S g.1 ∣ 𝔫; swap
  · rw [dilate_of_not_dvd d, norm_zero]; positivity
  obtain ⟨𝔪, rfl⟩ := d
  rw [dilate_mul (numerator_ne _)]
  refine small.le _ (ideals_mono ?_ (mem_of_dvd k (dvd_mul_left ..)))
  rw [← Real.le_log_iff_exp_le (by positivity), Real.log_pow]; push_cast; linarith [n.2, m.2]

theorem exists_fits (d : Diagonal b) (small : ∀ n : ℕ, ∀ᶠ t : ℝ in atTop, Small a b (t ^ n) t) (rough : RoughTwists a') (smooth : SmoothTwists b')
    (ma : Moment a' 2) (mb : Moment b' 2) (S) :
    ∃ m ≥ 2, ∃ n, ∀ K, ∀ᶠ t in atTop, ∀ h ∈ Set.Icc 0 1, ∃ o : Setup S, o.t = t ∧ o.h = h ∧ o.Fits a b a' b' m n K := by
  classical
  obtain ⟨k, hk, d, rough, smooth⟩ := ((eventually_ge_atTop 1).and ((sum_error d small S).and (rough.and smooth))).exists
  obtain ⟨l, hl, d, rough, smooth⟩ := ((eventually_ge_atTop (16 * k ^ 2 + k + 3)).and (d.and (rough.and smooth))).exists
  refine ⟨2 * l - 2 * k ^ 2, by omega, 50 * (4 * k ^ 2), fun K => ?_⟩
  have tend : Tendsto (fun t : ℝ => t ^ 50) atTop atTop := tendsto_pow_atTop (by norm_num)
  have l₀ : l ≠ 0 := by omega
  have many : ∀ᶠ B : ℝ in atTop, B ^ l / B ^ 2 + B ^ k + #S ≤ #(moduli F (B ^ l)) := by
    filter_upwards [(tendsto_pow_atTop l₀).eventually (le_card_moduli F (ε := (l : ℝ)⁻¹) (by positivity)), eventually_ge_atTop (#S + 2 : ℝ),
      eventually_ge_atTop 1] with B h le one
    rw [Real.rpow_sub (by positivity), Real.rpow_one, Real.pow_rpow_inv_natCast (by positivity) l₀] at h
    have : B ^ k ≤ B ^ l / B ^ 2 := by rw [le_div_iff₀ (by positivity), ← pow_add]; exact pow_le_pow_right₀ one (by omega)
    rw [show B ^ l / B = B ^ l / B ^ 2 * B by field_simp] at h
    nlinarith [one_le_pow₀ (n := k) one, (#S).cast_nonneg (α := ℝ)]
  filter_upwards [tend.eventually ((d K).and (rough.and (smooth.and (many.and (eventually_ge_atTop (#K : ℝ)))))), eventually_ge_atTop 1,
    eventually_moment ma (50 * (4 * k ^ 2)), eventually_moment mb (50 * (4 * k ^ 2))] with t ⟨⟨X, d⟩, ⟨T, hT, bad, few, rough⟩, smooth, many, hK⟩ one ma mb h m
  have big : 1 ≤ t ^ 50 := one_le_pow₀ one
  have left : (t ^ 50) ^ l / (t ^ 50) ^ 2 ≤ #(moduli F ((t ^ 50) ^ l) \ (bad ∪ S)) := by
    have := Nat.cast_le (α := ℝ).2 ((card_le_card_sdiff_add_card (s := moduli F ((t ^ 50) ^ l))).trans (Nat.add_le_add_left (card_union_le bad S) _))
    rw [Nat.cast_add, Nat.cast_add] at this; linarith only [this, few, many]
  obtain ⟨𝔮, mem, err⟩ := exists_le_of_sum_le (card_pos.1 (Nat.cast_pos.1 (left.trans_lt' (by positivity))))
      (f := fun 𝔮 => ∑ g ∈ K, ‖error a b S (X 𝔮) T ((2 * l - 2 * k ^ 2) * (t ^ 50).log) h g‖) (g := fun _ => (t ^ 200)⁻¹) <| by
    refine (sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => sum_nonneg fun _ _ => norm_nonneg _).trans (sum_comm.trans_le ((sum_le_sum (d T hT h m)).trans ?_))
    simp only [sum_const, nsmul_eq_mul]; grw [← left, hK]; apply le_of_eq; field_simp
  rw [Finset.mem_sdiff, mem_union, not_or] at mem
  obtain ⟨κ, hκ, r⟩ := rough 𝔮 mem.1 mem.2.1
  obtain ⟨κ', hκ', r'⟩ := smooth T hT 𝔮 mem.1
  obtain ⟨ε, hε, r⟩ := r (X 𝔮)
  obtain ⟨ε', hε', r'⟩ := r' (X 𝔮)
  obtain ⟨-, low, high⟩ := mem_moduli.1 mem.1
  let o : Setup S := ⟨t, T, (2 * l - 2 * k ^ 2) * (t ^ 50).log, h, κ, κ', 𝔮, X 𝔮, ε, ε', one, m, mem.2.2, hε, hε'⟩
  refine ⟨o, rfl, rfl, ?_, low.trans' ?_, fun {x} (hx : |x - (2 * l - 2 * k ^ 2) * (t ^ 50).log| + 3 ≤ (t ^ 50).log) => ?_, fun g m => ?_⟩
  · rw [Nat.cast_sub (by omega)]; push_cast; rfl
  · simp only [o, ← pow_mul, ← pow_add]; exact pow_le_pow_right₀ one (by omega)
  · have l₁ := Real.log_le_log (by positivity) low
    have l₂ := Real.log_le_log (pnorm_pos _) high
    rw [Real.log_mul two_ne_zero (by positivity)] at l₂; rw [Real.log_pow] at l₁ l₂
    have l₃ := mul_le_mul_of_nonneg_right (mod_cast one_le_pow₀ hk : (1 : ℝ) ≤ k ^ 2) (Real.log_nonneg big)
    have l₄ := abs_le.1 (le_sub_iff_add_le.2 hx)
    have l₅ := Real.log_two_lt_d9
    have range : |x - 2 * Real.log (pnorm 𝔮)| ≤ 4 * k ^ 2 * (t ^ 50).log := abs_le.2 ⟨by linarith only [l₂, l₃, l₄, l₅], by linarith only [l₁, l₃, l₄]⟩
    have short {κ} (h : |κ - 2 * Real.log (pnorm 𝔮)| ≤ k ^ 2 * (t ^ 50).log) : (κ - x + 1).exp ≤ t ^ (50 * (4 * k ^ 2)) := by
      rw [← Real.le_log_iff_exp_le (by positivity), pow_mul, Real.log_pow]; push_cast; linarith only [abs_le.1 h, l₂, l₃, l₄, l₅]
    have sq : (t ^ (50 * (4 * k ^ 2))) ^ 2 ≤ pnorm 𝔮 := low.trans' (by simp only [← pow_mul]; exact pow_le_pow_right₀ one (by omega))
    have le {ε : _ → ℂ} (h : ∀ i, ‖ε i‖ ≤ 1) (f κ) : ∑ i, o.X.w i * ‖Setup.mirror (o := o) ε κ f i x‖ ^ 2 ≤ ∑ i, o.X.w i * ‖f i (κ - x)‖ ^ 2 :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by grw [Setup.mirror, ContinuousMap.coe_mk, norm_mul, h, one_mul, Complex.norm_conj]) (o.X.nonneg i)
    exact ⟨⟨short hκ, r x range, (le hε ..).trans (o.square (short hκ) sq ma)⟩, short hκ', r' x range, (le hε' ..).trans (o.square (short hκ') sq mb)⟩
  · refine (mul_le_mul_of_nonneg_left (((single_le_sum (fun _ _ => norm_nonneg _) m).trans err).trans
      (inv_pow_le_inv_pow_of_le one (show 52 ≤ 200 by norm_num))) (zero_le_one.trans big)).trans_eq ?_
    change _ = 1 / t ^ 2; field_simp

end Automorphic.Reflection
