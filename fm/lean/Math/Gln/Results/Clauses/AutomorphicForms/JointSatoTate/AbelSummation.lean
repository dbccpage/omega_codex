import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.RealDeriv

set_option autoImplicit false

noncomputable section

open Filter Topology Complex Asymptotics MeasureTheory Finset

namespace MainClauses.ArithmeticGeometry.Joint.PartialSummation

def expImaginaryMul (u y : ℝ) : ℂ := exp ((u * y : ℝ) * I)
def main (T : Multiset ℝ) (x : ℝ) : ℂ := (T.map fun u : ℝ => x * expImaginaryMul u (Real.log x) / (1 + u * I)).sum

theorem expImaginaryMul_add (u y h : ℝ) : expImaginaryMul u (y + h) = expImaginaryMul u h * expImaginaryMul u y := by
  simp only [expImaginaryMul, ← exp_add]
  congr 1
  push_cast
  ring

theorem norm_expImaginaryMul (u y : ℝ) : ‖expImaginaryMul u y‖ = 1 := norm_exp_ofReal_mul_I _

theorem expImaginaryMul_zero_left (y : ℝ) : expImaginaryMul 0 y = 1 := by simp [expImaginaryMul]

theorem exists_ne {u w : ℝ} (ne : u ≠ w) : ∃ h, expImaginaryMul u h - expImaginaryMul w h ≠ 0 := by
  refine ⟨Real.pi / (u - w), ?_⟩
  have : expImaginaryMul u (Real.pi / (u - w)) = expImaginaryMul w (Real.pi / (u - w)) * exp (Real.pi * I) := by
    have e : u * (Real.pi / (u - w)) = w * (Real.pi / (u - w)) + Real.pi := by
      have := sub_ne_zero.2 ne
      field_simp
      ring
    rw [expImaginaryMul, expImaginaryMul, ← exp_add, e, ofReal_add, add_mul]
  rw [this, exp_pi_mul_I, ← mul_sub_one]
  exact mul_ne_zero (exp_ne_zero _) (by norm_num)

theorem one_add_ne (u : ℝ) : (1 + u * I : ℂ) ≠ 0 := fun h => by simpa using congrArg re h

theorem shift {s : Finset ℝ} {c : ℝ → ℂ} {m : ℂ} (t : Tendsto (fun y => ∑ u ∈ s, c u * expImaginaryMul u y) atTop (𝓝 m)) (w h : ℝ) :
    Tendsto (fun y => ∑ u ∈ s, c u * (expImaginaryMul u h - expImaginaryMul w h) * expImaginaryMul u y) atTop (𝓝 (m - expImaginaryMul w h * m)) := by
  refine ((t.comp (tendsto_atTop_add_const_right _ h tendsto_id)).sub (t.const_mul (expImaginaryMul w h))).congr fun y => ?_
  simp only [Function.comp, id, expImaginaryMul_add, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun u _ => by ring

theorem coeff_zero (s : Finset ℝ) : ∀ c : ℝ → ℂ, Tendsto (fun y => ∑ u ∈ s, c u * expImaginaryMul u y) atTop (𝓝 0) → ∀ u ∈ s, c u = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert w s no ih =>
    intro c t
    have rest : ∀ u ∈ s, c u = 0 := fun u m => by
      obtain ⟨h, ne⟩ := exists_ne (ne_of_mem_of_not_mem m no)
      have := shift t w h
      simp only [sum_insert no, sub_self, mul_zero, zero_mul, zero_add] at this
      exact (mul_eq_zero.1 (ih _ this u m)).resolve_right ne
    have e (y : ℝ) : ∑ u ∈ insert w s, c u * expImaginaryMul u y = c w * expImaginaryMul w y := by
      rw [sum_insert no, sum_eq_zero fun u m => by rw [rest u m, zero_mul], add_zero]
    have := t.norm
    simp only [e, norm_mul, norm_expImaginaryMul, mul_one, norm_zero, tendsto_const_nhds_iff, norm_eq_zero] at this
    exact forall_mem_insert _ _ _ |>.2 ⟨this, rest⟩

theorem main_zero {T : Multiset ℝ} {m : ℂ} (t : Tendsto (fun x : ℝ => main T x / x) atTop (𝓝 m)) : ∀ u ∈ T, u = 0 := fun u mem => by
  by_contra ne
  obtain ⟨h, ne⟩ := exists_ne ne
  have t' : Tendsto (fun y => ∑ u ∈ T.toFinset, (T.count u / (1 + u * I) : ℂ) * expImaginaryMul u y) atTop (𝓝 m) := by
    refine (t.comp Real.tendsto_exp_atTop).congr fun y => ?_
    simp only [Function.comp, main, sum_multiset_map_count, Real.log_exp, sum_div, nsmul_eq_mul]
    refine sum_congr rfl fun u _ => ?_
    have : ((Real.exp y : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.exp_ne_zero y)
    have := one_add_ne u
    field_simp
  have := shift t' 0 h
  rw [show m - expImaginaryMul 0 h * m = 0 by rw [expImaginaryMul_zero_left, one_mul, sub_self]] at this
  exact mul_ne_zero (div_ne_zero (Nat.cast_ne_zero.2 (Multiset.count_ne_zero.2 mem)) (one_add_ne u)) ne
    (coeff_zero _ _ this u (Multiset.mem_toFinset.2 mem))

theorem error_big : (fun x : ℝ => √x * Real.log x ^ 2) =O[atTop] fun x : ℝ => x ^ (3 / 4 : ℝ) := by
  have := (isBigO_refl (fun x : ℝ => √x) atTop).mul ((isLittleO_log_rpow_atTop (r := 1 / 8) (by norm_num)).isBigO.pow 2)
  refine this.congr' .rfl ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [Real.sqrt_eq_rpow, sq, ← Real.rpow_add hx, ← Real.rpow_add hx]
  norm_num

theorem error_div {E : ℝ → ℂ} (h : E =O[atTop] fun x : ℝ => √x * Real.log x ^ 2) (n : ℕ) : (fun x : ℝ => E x / x ^ n) =O[atTop] fun x : ℝ => x ^ (3 / 4 - n : ℝ) := by
  have := (h.trans error_big).norm_left.mul (isBigO_refl (fun x : ℝ => (x ^ n)⁻¹) atTop)
  refine IsBigO.of_norm_left (this.congr' ?_ ?_) <;> filter_upwards [eventually_gt_atTop 0] with x hx
  · rw [norm_div, norm_pow, norm_real, Real.norm_of_nonneg hx.le, div_eq_mul_inv]
  · rw [Real.rpow_sub hx, Real.rpow_natCast, div_eq_mul_inv (x ^ _)]

theorem error_small {E : ℝ → ℂ} (h : E =O[atTop] fun x : ℝ => √x * Real.log x ^ 2) : Tendsto (fun x : ℝ => E x / x) atTop (𝓝 0) := by
  have := (error_div h 1).trans_tendsto (by simpa [show (3 / 4 - 1 : ℝ) = -(1 / 4) by norm_num] using tendsto_rpow_neg_atTop (y := 1 / 4) (by norm_num))
  simpa using this

theorem div_log {F : ℝ → ℂ} (h : F =O[atTop] fun _ : ℝ => (1 : ℝ)) : Tendsto (fun x : ℝ => F x / Real.log x) atTop (𝓝 0) := by
  have : (fun _ : ℝ => (1 : ℝ)) =o[atTop] fun x : ℝ => (Real.log x : ℂ) :=
    isLittleO_const_left.2 (.inr ((tendsto_norm_atTop_atTop.comp Real.tendsto_log_atTop).congr fun x => (norm_real _).symm))
  exact (h.trans_isLittleO this).tendsto_div_nhds_zero

theorem hasDerivAt_expImaginaryMul_log (u : ℝ) {t : ℝ} (h : t ≠ 0) : HasDerivAt (fun t => expImaginaryMul u (Real.log t)) (expImaginaryMul u (Real.log t) * ((u * t⁻¹ : ℝ) * I)) t :=
  ((((Real.hasDerivAt_log h).const_mul u).ofReal_comp).mul_const I).cexp

theorem primitive (T : Multiset ℝ) : ∃ Φ : ℝ → ℂ, (∀ t : ℝ, t ≠ 0 → HasDerivAt Φ (main T t / t ^ 2) t ∧ ContinuousAt (main T) t) ∧
    Tendsto (fun x : ℝ => (main T x / x + Φ x) / Real.log x) atTop (𝓝 (T.count 0)) := by
  induction T using Multiset.induction_on with
  | empty => exact ⟨fun _ => 0, fun t _ => ⟨by simpa [main] using hasDerivAt_const t (0 : ℂ), (continuousAt_const (y := (0 : ℂ)))⟩, by simp [main]⟩
  | cons u T ih =>
    obtain ⟨Φ, d, l⟩ := ih
    have e : main (u ::ₘ T) = fun x : ℝ => x * expImaginaryMul u (Real.log x) / (1 + u * I) + main T x := funext fun x => by
      rw [main, Multiset.map_cons, Multiset.sum_cons, main]
    have bd (c : ℂ) : Tendsto (fun x : ℝ => c * expImaginaryMul u (Real.log x) / Real.log x) atTop (𝓝 0) :=
      div_log (IsBigO.of_bound ‖c‖ (.of_forall fun x => by simp [norm_expImaginaryMul]))
    have cont (t : ℝ) (h : t ≠ 0) : ContinuousAt (main (u ::ₘ T)) t := by
      rw [e]
      exact ((continuous_ofReal.continuousAt.mul (hasDerivAt_expImaginaryMul_log u h).continuousAt).div_const _).add (d t h).2
    have ne := one_add_ne u
    by_cases z : u = 0
    · subst z
      refine ⟨fun t => Real.log t + Φ t, fun t h => ⟨?_, cont t h⟩, ?_⟩
      · convert (Real.hasDerivAt_log h).ofReal_comp.add (d t h).1 using 1
        have : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 h
        simp only [e, expImaginaryMul_zero_left]
        push_cast
        field_simp
        ring
      · have := ((bd 1).add l).add_const 1
        rw [zero_add] at this
        rw [Multiset.count_cons_self, Nat.cast_succ]
        refine this.congr' ?_
        filter_upwards [eventually_gt_atTop 1] with x hx
        have : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 (one_pos.trans hx).ne'
        have : (Real.log x : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.log_pos hx).ne'
        simp only [e, expImaginaryMul_zero_left, ofReal_zero, zero_mul, add_zero]
        field_simp
        ring
    · have zu : (u : ℂ) ≠ 0 := ofReal_ne_zero.2 z
      refine ⟨fun t => (u * I * (1 + u * I))⁻¹ * expImaginaryMul u (Real.log t) + Φ t, fun t h => ⟨?_, cont t h⟩, ?_⟩
      · convert ((hasDerivAt_expImaginaryMul_log u h).const_mul (u * I * (1 + u * I) : ℂ)⁻¹).add (d t h).1 using 1
        have : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 h
        have := I_ne_zero
        simp only [e]
        push_cast
        field_simp
      · have := ((bd (1 + u * I)⁻¹).add (bd (u * I * (1 + u * I))⁻¹)).add l
        rw [zero_add, zero_add] at this
        rw [Multiset.count_cons_of_ne (Ne.symm z)]
        refine this.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with x hx
        have : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
        simp only [e, ← add_div]
        congr 1
        generalize (u * I * (1 + u * I) : ℂ)⁻¹ = c
        field_simp
        ring

theorem log_mean_seq (c : ℕ → ℂ) (c0 : c 0 = 0) (T : Multiset ℝ)
    (h : (fun x : ℝ => ∑ k ∈ Icc 0 ⌊x⌋₊, c k - main T x) =O[atTop] fun x : ℝ => √x * Real.log x ^ 2) :
    Tendsto (fun x : ℝ => (∑ k ∈ Icc 0 ⌊x⌋₊, (k : ℂ)⁻¹ * c k) / Real.log x) atTop (𝓝 (T.count 0)) := by
  obtain ⟨Φ, d, l⟩ := primitive T
  set S := fun x : ℝ => ∑ k ∈ Icc 0 ⌊x⌋₊, c k with hS
  let f := fun t : ℝ => ((t⁻¹ : ℝ) : ℂ)
  have ne {t : ℝ} (h : 1 ≤ t) : t ≠ 0 := (one_pos.trans_le h).ne'
  have df (t : ℝ) (h : 1 ≤ t) : HasDerivAt f (-((t : ℂ) ^ 2)⁻¹) t := by
    simpa [f] using (hasDerivAt_inv (ne h)).ofReal_comp
  have c1 : ContinuousOn (fun t : ℝ => ((t : ℂ) ^ 2)⁻¹) (Set.Ici 1) :=
    (continuous_ofReal.pow 2).continuousOn.inv₀ fun t h => pow_ne_zero 2 (ofReal_ne_zero.2 (ne h))
  have c2 : ContinuousOn (fun t : ℝ => main T t / t ^ 2) (Set.Ici 1) :=
    ContinuousOn.mul (fun t h => (d t (ne h)).2.continuousWithinAt) c1
  have i1 : LocallyIntegrableOn (fun t : ℝ => (S t - main T t) / t ^ 2) (Set.Ici 1) := by
    convert (locallyIntegrableOn_mul_sum_Icc c (m := 0) zero_le_one (c1.locallyIntegrableOn measurableSet_Ici)).sub (c2.locallyIntegrableOn measurableSet_Ici) using 1
    funext t
    simp only [Pi.sub_apply, hS]
    ring
  have i2 : IntegrableOn (fun t : ℝ => (S t - main T t) / t ^ 2) (Set.Ici 1) :=
    i1.integrableOn_of_isBigO_atTop (error_div h 2) ⟨Set.Ioi 1, Ioi_mem_atTop 1, integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos⟩
  have t1 := div_log (((error_small h).add (intervalIntegral_tendsto_integral_Ioi 1 (i2.mono_set Set.Ioi_subset_Ici_self) tendsto_id)).sub_const (Φ 1) |>.isBigO_one ℝ)
  have := t1.add l
  rw [zero_add] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  have sub : Set.uIcc 1 x ⊆ Set.Ici 1 := by rw [Set.uIcc_of_le hx]; exact Set.Icc_subset_Ici_self
  have a := sum_mul_eq_sub_integral_mul₀ c (f := f) c0 x (fun t h => (df t h.1).differentiableAt)
    (((c1.mono Set.Icc_subset_Ici_self).neg.integrableOn_Icc).congr_fun (fun t h => (df t h.1).deriv.symm) measurableSet_Icc)
  have j2 : IntervalIntegrable (fun t : ℝ => main T t / t ^ 2) volume 1 x := (c2.mono sub).intervalIntegrable
  have b := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t h => (d t (ne (sub h))).1) j2
  rw [← intervalIntegral.integral_of_le hx, intervalIntegral.integral_congr (g := fun t : ℝ => -((S t - main T t) / t ^ 2 + main T t / t ^ 2))
    (fun t h => by simp only [(df t (sub h)).deriv, hS]; ring), intervalIntegral.integral_neg, intervalIntegral.integral_add (i2.mono_set sub).intervalIntegrable j2, b] at a
  simp only [f, ofReal_inv, ofReal_natCast] at a
  rw [← add_div, a]
  simp only [id, hS]
  ring

variable {P : Type} {q : P → ℕ} {s : ℝ → Finset P} (hs : ∀ x v, v ∈ s x ↔ (q v : ℝ) ≤ x) (two : ∀ v, 2 ≤ q v)
include hs two

omit two in
theorem sum_fiber (b : P → ℂ) (f : ℕ → ℂ) {x : ℝ} (hx : 0 ≤ x) : ∑ k ∈ Icc 0 ⌊x⌋₊, f k * ∑ v ∈ s k with q v = k, b v = ∑ v ∈ s x, f (q v) * b v := by
  rw [← sum_fiberwise_of_maps_to (g := q) (t := Icc 0 ⌊x⌋₊) fun v m => mem_Icc.2 ⟨Nat.zero_le _, Nat.le_floor ((hs x v).1 m)⟩]
  refine sum_congr rfl fun k m => ?_
  rw [mul_sum]
  refine sum_congr ?_ fun v m => by rw [(mem_filter.1 m).2]
  ext v
  simp only [mem_filter, hs, and_congr_left_iff]
  rintro rfl
  exact iff_of_true le_rfl ((Nat.le_floor_iff hx).1 (mem_Icc.1 m).2)

theorem log_mean (b : P → ℂ) (T : Multiset ℝ) (h : (fun x : ℝ => ∑ v ∈ s x, b v - main T x) =O[atTop] fun x : ℝ => √x * Real.log x ^ 2) :
    Tendsto (fun x : ℝ => (∑ v ∈ s x, b v / (q v : ℝ)) / Real.log x) atTop (𝓝 (T.count 0)) := by
  refine (log_mean_seq (fun k => ∑ v ∈ s k with q v = k, b v) (sum_eq_zero fun v m => absurd ((mem_filter.1 m).2 ▸ two v) (by norm_num)) T
    (h.congr' ?_ .rfl)).congr' ?_ <;> filter_upwards [eventually_ge_atTop 0] with x hx
  · have := sum_fiber hs b (fun _ => 1) hx
    simp only [one_mul] at this
    rw [this]
  · rw [sum_fiber hs b (fun k => (k : ℂ)⁻¹) hx]
    simp only [ofReal_natCast, inv_mul_eq_div]

theorem count (h : Tendsto (fun x : ℝ => (∑ v ∈ s x, Real.log (q v)) / x) atTop (𝓝 1)) : Tendsto (fun x : ℝ => #(s x) * Real.log x / x) atTop (𝓝 1) := by
  have q2 (v) : (2 : ℝ) ≤ q v := by exact_mod_cast two v
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have lq (v) : Real.log 2 ≤ Real.log (q v) := Real.log_le_log two_pos (q2 v)
  let y := fun x : ℝ => x / Real.log x ^ 2
  have ty : Tendsto y atTop atTop := ((Real.tendsto_exp_div_pow_atTop 2).comp Real.tendsto_log_atTop).congr' (by
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [Function.comp, Real.exp_log hx, y])
  have t1 := ((h.comp ty).mul (Real.tendsto_log_atTop.inv_tendsto_atTop)).div_const (Real.log 2)
  have t2 := (((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop).const_mul 2).const_sub 1).inv₀ (by norm_num)
  have t3 := t1.add (h.mul t2)
  simp only [mul_zero, zero_div, zero_add, sub_zero, inv_one, mul_one] at t3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h t3 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx
    refine div_le_div_of_nonneg_right ?_ hx.le
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun v m => Real.log_le_log (two_pos.trans_le (q2 v)) ((hs x v).1 m)
  · filter_upwards [eventually_gt_atTop 1, ty.eventually_gt_atTop 1] with x hx hy
    classical
    have lx := Real.log_pos hx
    have ly := Real.log_pos hy
    have x0 := one_pos.trans hx
    have a : #(s (y x)) * Real.log 2 ≤ ∑ v ∈ s (y x), Real.log (q v) := by
      rw [← nsmul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun v _ => lq v
    have b : #(s x \ s (y x)) * Real.log (y x) ≤ ∑ v ∈ s x, Real.log (q v) := by
      rw [← nsmul_eq_mul]
      exact (card_nsmul_le_sum _ _ _ fun v m => Real.log_le_log (one_pos.trans hy) (not_le.1 (mt (hs _ v).2 (mem_sdiff.1 m).2)).le).trans
        (sum_le_sum_of_subset_of_nonneg sdiff_subset fun v _ _ => l2.le.trans (lq v))
    have c : (#(s x) : ℝ) ≤ #(s x \ s (y x)) + #(s (y x)) := by exact_mod_cast card_le_card_sdiff_add_card
    have e : 1 - 2 * (Real.log (Real.log x) / Real.log x) = Real.log (y x) / Real.log x := by
      simp only [y]
      rw [Real.log_div x0.ne' (pow_pos lx 2).ne', Real.log_pow]
      field_simp
      push_cast
      ring
    simp only [Function.comp, id, Pi.inv_apply, e]
    rw [← le_div_iff₀ l2] at a
    rw [← le_div_iff₀ ly] at b
    calc _ ≤ ((∑ v ∈ s x, Real.log (q v)) / Real.log (y x) + (∑ v ∈ s (y x), Real.log (q v)) / Real.log 2) * Real.log x / x := by
          gcongr
          exact c.trans (add_le_add b a)
      _ = _ := by
          generalize Real.log (y x) = L at ly
          generalize ∑ v ∈ s (y x), Real.log (q v) = B
          simp only [y]
          field_simp
          ring

theorem natural (h : Tendsto (fun x : ℝ => (∑ v ∈ s x, Real.log (q v)) / x) atTop (𝓝 1)) {a : P → ℂ} {C : ℝ} (bd : ∀ v, ‖a v‖ ≤ C) (m : ℂ) :
    Tendsto (fun x : ℝ => (∑ v ∈ s x, a v * Real.log (q v)) / x) atTop (𝓝 m) ↔ Tendsto (fun x : ℝ => (∑ v ∈ s x, a v) / #(s x)) atTop (𝓝 m) := by
  have c := count hs two h
  have c' : Tendsto (fun x : ℝ => ((#(s x) * Real.log x / x : ℝ) : ℂ)) atTop (𝓝 1) := (continuous_ofReal.tendsto 1).comp c
  have d : Tendsto (fun x : ℝ => (∑ v ∈ s x, a v) / #(s x) * (#(s x) * Real.log x / x : ℝ) - (∑ v ∈ s x, a v * Real.log (q v)) / x) atTop (𝓝 0) := by
    have := (c.sub h).const_mul C
    rw [sub_self, mul_zero] at this
    refine squeeze_zero_norm' ?_ this
    filter_upwards [eventually_gt_atTop 0, c.eventually_ne one_ne_zero] with x hx ne
    have : (#(s x) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 fun z => ne (by simp [z])
    have e : (∑ v ∈ s x, a v) / #(s x) * (#(s x) * Real.log x / x : ℝ) - (∑ v ∈ s x, a v * Real.log (q v)) / x =
        (∑ v ∈ s x, a v * (Real.log x - Real.log (q v) : ℝ)) / x := by
      simp only [ofReal_sub, mul_sub, sum_sub_distrib, ← sum_mul, ofReal_div, ofReal_mul, ofReal_natCast]
      field_simp
    rw [e, norm_div, norm_real, Real.norm_of_nonneg hx.le, ← sub_div, ← mul_div_assoc, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib, mul_sum]
    refine div_le_div_of_nonneg_right (norm_sum_le_of_le _ fun v m => ?_) hx.le
    have p : 0 ≤ Real.log x - Real.log (q v) := sub_nonneg.2 (Real.log_le_log (Nat.cast_pos.2 (two_pos.trans_le (two v))) ((hs x v).1 m))
    rw [norm_mul, norm_real, Real.norm_of_nonneg p]
    exact mul_le_mul_of_nonneg_right (bd v) p
  refine ⟨fun t => ?_, fun t => ?_⟩
  · have := (d.add t).div c' one_ne_zero
    rw [zero_add, div_one] at this
    refine this.congr' ?_
    filter_upwards [c'.eventually_ne one_ne_zero] with x ne
    rw [Pi.div_apply, sub_add_cancel, mul_div_cancel_right₀ _ ne]
  · simpa only [mul_one, sub_zero, sub_sub_cancel] using (t.mul c').sub d

omit hs two in
theorem near {w : P → ℝ} (pos : ∀ v, 0 ≤ w v) {d : ℝ → ℂ} (one : Tendsto (fun x => (∑ v ∈ s x, (w v : ℂ)) / d x) atTop (𝓝 1)) {a : P → ℂ} {m : ℂ}
    (h : ∀ ε > 0, ∃ (b : P → ℂ) (t : ℂ), Tendsto (fun x => (∑ v ∈ s x, b v * w v) / d x) atTop (𝓝 t) ∧ ‖m - t‖ ≤ ε ∧ ∀ v, ‖a v - b v‖ ≤ ε) :
    Tendsto (fun x => (∑ v ∈ s x, a v * w v) / d x) atTop (𝓝 m) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨b, t, l, n, u⟩ := h (ε / 4) (by positivity)
  filter_upwards [Metric.tendsto_nhds.1 l (ε / 4) (by positivity), one.norm.eventually_lt_const (show ‖(1 : ℂ)‖ < 2 by norm_num)] with x l one
  have e : dist ((∑ v ∈ s x, a v * w v) / d x) ((∑ v ∈ s x, b v * w v) / d x) ≤ ε / 4 * ‖(∑ v ∈ s x, (w v : ℂ)) / d x‖ := by
    rw [dist_eq_norm, ← sub_div, ← sum_sub_distrib, norm_div, norm_div, ← ofReal_sum, norm_real, Real.norm_of_nonneg (sum_nonneg fun v _ => pos v), ← mul_div_assoc, mul_sum]
    refine div_le_div_of_nonneg_right (norm_sum_le_of_le _ fun v _ => ?_) (norm_nonneg _)
    rw [← sub_mul, norm_mul, norm_real, Real.norm_of_nonneg (pos v)]
    exact mul_le_mul_of_nonneg_right (u v) (pos v)
  have := dist_triangle4 ((∑ v ∈ s x, a v * w v) / d x) ((∑ v ∈ s x, b v * w v) / d x) t m
  rw [← dist_eq_norm, dist_comm] at n
  nlinarith

end MainClauses.ArithmeticGeometry.Joint.PartialSummation
