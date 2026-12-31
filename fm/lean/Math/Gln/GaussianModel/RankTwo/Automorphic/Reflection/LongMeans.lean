import Gln.GaussianModel.RankTwo.Automorphic.Reflection.Means

noncomputable section
namespace Automorphic.Reflection
open NumberField Finset ComplexConjugate Filter MeasureTheory
open Complex (I)
variable {F : Type} [Field F] [NumberField F] {a b c : Ideal (𝓞 F) → ℂ} {Z B T x t : ℝ} {S : Finset (Place F)} {𝔮 w : Place F} {𝔯 : Ideal (𝓞 F)}
attribute [local irreducible] ideals

def diag (c b : Ideal (𝓞 F) → ℂ) (B T : ℝ) (𝔯 : Ideal (𝓞 F)) (x : ℝ) : ℂ :=
  ∑ 𝔪 ∈ ideals F (x + 1).exp, term c B T (x + lg 𝔯) (𝔯 * 𝔪) * conj (term b B T x 𝔪)

def mean (c b : Ideal (𝓞 F) → ℂ) (X : Family 𝔮 B) (T : ℝ) (𝔯 : Ideal (𝓞 F)) (x : ℝ) : ℂ :=
  ∑ i, X.w i * twistedIdealSum c B T (X.ψ i) (x + lg 𝔯) * conj ((X.ψ i).χ 𝔯 * twistedIdealSum b B T (X.ψ i) x)

theorem diag_eq : diag c b B T 𝔯 = fun x => conj (∑ 𝔪 ∈ ideals F (x + 1).exp, term b B T x 𝔪 * conj (term c B T (x + lg 𝔯) (𝔯 * 𝔪))) := by
  ext; simp [diag, mul_comm]

theorem continuous_diag (l : 1 ≤ B) : Continuous (diag c b B T 𝔯) := by
  rw [diag_eq]; exact (continuous_sum l fun _ => (continuous_term.comp (continuous_add_const _)).star).star

theorem continuous_mean (l : 1 ≤ B) (X : Family 𝔮 B) : Continuous (mean c b X T 𝔯) := by
  have c (a ψ) := continuous_twistedIdealSum (F := F) (a := a) (T := T) (ψ := ψ) l
  unfold mean; fun_prop

variable (S) in
def numerator (k : Place F → ℤ) : Ideal (𝓞 F) := ∏ w ∈ S, w.asIdeal ^ (k w).toNat

theorem numerator_ne (k) : numerator S k ≠ ⊥ := prod_ne_zero_iff.2 fun w _ => pow_ne_zero _ w.ne_bot

theorem dvd_numerator (m : w ∈ S) {k} : w.asIdeal ∣ numerator S k ↔ 0 < k w := by
  rw [numerator, w.prime.dvd_finsetProd_iff]
  refine ⟨fun ⟨v, _, d⟩ => not_le.1 fun l => ?_, fun p => ⟨w, m, dvd_pow_self _ (by omega)⟩⟩
  cases eq_of_dvd_pow d
  rw [Int.toNat_of_nonpos l, pow_zero] at d; exact w.prime.not_dvd_one d

theorem form_eq {R} [CommRing R] (g : Ideal (𝓞 F) → R) (mul : ∀ {𝔫 𝔪}, 𝔫 ≠ ⊥ → 𝔪 ≠ ⊥ → g (𝔫 * 𝔪) = g 𝔫 + g 𝔪) (k) :
    form S (g ·.asIdeal) k = g (numerator S k) - g (numerator S (-k)) := by
  classical
  have one : g 1 = 0 := by simpa using mul (one_ne_zero' (Ideal (𝓞 F))) (one_ne_zero' (Ideal (𝓞 F)))
  have pow (w : Place F) (n : ℕ) : g (w.asIdeal ^ n) = n * g w.asIdeal := by
    induction n with
    | zero => simpa using one
    | succ n ih => rw [pow_succ, mul (pow_ne_zero _ w.ne_bot) w.ne_bot, ih]; push_cast; ring
  have this (k) : g (numerator S k) = ∑ w ∈ S, (k w).toNat * g w.asIdeal := by
    induction S using Finset.induction with
    | empty => exact one
    | insert w S n ih => rw [sum_insert n, ← ih, ← pow, ← mul (pow_ne_zero _ w.ne_bot) (numerator_ne k), numerator, prod_insert n]; rfl
  rw [this, this, ← sum_sub_distrib]
  exact sum_congr rfl fun w _ => by nth_rw 1 [← (k w).toNat_sub_toNat_neg]; simp only [Int.cast_sub, Int.cast_natCast, sub_mul, Pi.neg_apply]

variable (a b S) in
def error (X : Family 𝔮 B) (T u h : ℝ) (k : (Place F → ℤ) × ℝ) : ℂ := ∫ x in 0..h,
  (mean (dilate (numerator S k.1) a) b X T (numerator S (-k.1)) - diag (dilate (numerator S k.1) a) b B T (numerator S (-k.1))) (u + k.2 + x)

variable (o : Setup S)

theorem Setup.norm_long {v} (mem : v ∈ S) (za : ∀ 𝔫 ≠ ⊥, v.asIdeal ∣ 𝔫 → a 𝔫 = 0) (zb : ∀ 𝔫 ≠ ⊥, ∀ w ∈ S, w.asIdeal ∣ 𝔫 → b 𝔫 = 0) {k : (Place F → ℤ) × ℝ}
    (h : (∃ w ∈ S, 0 < k.1 w) ∨ k.1 v < 0) : ‖o.long a b k‖ = (√(wt (numerator S k.1)))⁻¹ * (o.t ^ 50 * ‖error a b S o.X o.T o.u o.h k‖) := by
  have z (x) : diag (dilate (numerator S k.1) a) b (o.t ^ 50) o.T (numerator S (-k.1)) x = 0 := sum_eq_zero fun 𝔪 _ => by
    by_contra n
    obtain ⟨⟨c, n, -⟩, d, m, -⟩ := (mul_ne_zero_iff.1 n).imp (term_ne_zero o.big) fun h => term_ne_zero o.big ((map_ne_zero _).1 h)
    obtain ⟨𝔫, e⟩ := not_not.1 (mt (dilate_of_not_dvd · a) c)
    rw [e] at c n; rw [dilate_mul (numerator_ne _)] at c
    obtain ⟨w, s, p⟩ | p := h
    · exact d (zb _ m w s ((w.prime.dvd_or_dvd ((((dvd_numerator s).2 p).mul_right 𝔫).trans e.symm.dvd)).resolve_left (by simp [dvd_numerator s, p.le])))
    · exact c (za _ (right_ne_zero_of_mul n) ((v.prime.dvd_or_dvd ((((dvd_numerator mem (k := -k.1)).2 (neg_pos.2 p)).mul_right 𝔪).trans e.dvd)).resolve_left
        (by simp [dvd_numerator mem, p.le])))
  have p : 0 < √(wt (numerator S k.1)) := Real.sqrt_pos.2 (inv_pos.2 (norm_pos (numerator_ne _)))
  have : (o.t ^ 50 : ℝ) * error a b S o.X o.T o.u o.h k =
      √(wt (numerator S k.1)) / conj (Complex.exp ((-o.T * lg (numerator S (-k.1)) : ℝ) * I)) * o.long a b k := by
    rw [long, pair, mul_left_comm, ← intervalIntegral.integral_const_mul (_ / _), error]
    simp only [Pi.sub_apply, z, sub_zero, mean, mul_sum, characterSum_dilate_eq_shift (numerator_ne _), form_eq lg logAbsNorm_mul, sub_sub_eq_add_sub]
    refine congrArg _ (intervalIntegral.integral_congr fun x _ => sum_congr rfl fun i _ => ?_)
    have e (k : Place F → ℤ) : twist (o.X.ψ i) o.T (numerator S k) = o.z i fun w => (k w).toNat := by simp only [numerator, Setup.z, map_prod, map_pow, zpow_natCast]
    have : o.z i k.1 = twist (o.X.ψ i) o.T (numerator S k.1) * conj (twist (o.X.ψ i) o.T (numerator S (-k.1))) := by
      rw [e, e, ← z_neg, ← z_add]; exact congrArg _ (funext fun w => (k.1 w).toNat_sub_toNat_neg.symm)
    have n := (map_ne_zero (starRingEnd ℂ)).2 (Complex.exp_ne_zero ((-o.T * lg (numerator S (-k.1)) : ℝ) * I))
    rw [this, div_mul_eq_mul_div, eq_div_iff n]; simp only [twist, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, waves, ContinuousMap.coe_mk]; ring
  apply congrArg norm at this
  rw [norm_mul, norm_mul, norm_div, Complex.norm_conj, Complex.norm_exp_ofReal_mul_I, Complex.norm_of_nonneg p.le, Complex.norm_of_nonneg (by positivity)] at this
  rw [this]; field_simp

def ramp (x : ℝ) : ℝ := ∫ y in -1..x, bump y ^ 2

theorem bumpSqIntegral_sub (x y) : ramp y - ramp x = ∫ y in x..y, bump y ^ 2 :=
  intervalIntegral.integral_interval_sub_left (Continuous.intervalIntegrable (by fun_prop) ..) (Continuous.intervalIntegrable (by fun_prop) ..)

theorem ramp_one_pos : 0 < ramp 1 := intervalIntegral.intervalIntegral_pos_of_pos_on (Continuous.intervalIntegrable (by fun_prop) ..)
  (fun x m => pow_pos (expNegInvGlue.pos_of_pos (by nlinarith [m.1, m.2])) 2) (by norm_num)

theorem abs_ramp_sub_step_le (x) : |ramp x - if 0 ≤ x then ramp 1 else 0| ≤ if |x| ≤ 1 then ramp 1 else 0 := by
  have mono {x y} (l : x ≤ y) : ramp x ≤ ramp y := sub_nonneg.1 (bumpSqIntegral_sub x y ▸ intervalIntegral.integral_nonneg l fun _ _ => sq_nonneg _)
  have flat {x y} (l : x ≤ y) (h : y ≤ -1 ∨ 1 ≤ x) : ramp y = ramp x := sub_eq_zero.1 <| by
    rw [bumpSqIntegral_sub, intervalIntegral.integral_of_le l]; exact setIntegral_eq_zero_of_forall_eq_zero fun z m => by simp [bump_eq_zero (x := z) (by grind)]
  have : ramp (-1) = 0 := intervalIntegral.integral_same
  have := @mono (-1) x; have := @mono x 1; have := @flat x (-1); have := @flat 1 x
  clear mono flat; grind

theorem Small.edge (h : Small a b Z t) (le : (t ^ 50).log + 1 ≤ x) :
    ‖∑ 𝔫 ∈ ideals F Z, a 𝔫 * conj (b 𝔫) * wt 𝔫 * (ramp (t ^ 50 * (x - lg 𝔫)) - if lg 𝔫 ≤ x then ramp 1 else 0 : ℝ)‖ ≤ 2 * ramp 1 / t ^ 2 := by
  have pos := one_pos.trans_le h.one
  have p : 0 < t ^ 50 := by positivity
  have r := ramp_one_pos
  have i := h.interval p (inv_pos.2 p).le x
  rw [sum_filter] at i
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left i (pow_pos pos 4).le)
    (mul_le_mul_of_nonneg_left h.second (inv_pos.2 (pow_pos pos 4)).le)) (by positivity : 0 ≤ t * ramp 1 / 2)).trans ?_)
  · simp only [mul_sum, ← sum_add_distrib]
    refine norm_sum_le_of_le _ fun 𝔫 m => ?_
    have w := wt_nonneg 𝔫
    have near := abs_ramp_sub_step_le (t ^ 50 * (x - lg 𝔫))
    simp only [mul_nonneg_iff_of_pos_left p, abs_mul, abs_of_pos p, ← le_inv_mul_iff₀ p, mul_one, abs_sub_comm x, sub_nonneg] at near
    simp only [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg w]
    grw [h.le _ m, near]
    by_cases l : |lg 𝔫 - x| ≤ (t ^ 50)⁻¹; swap
    · simp only [l, and_false, ↓reduceIte, mul_zero]; positivity
    have : t ^ 50 ≤ 𝔫.absNorm := (Real.log_le_log_iff p (norm_pos (mem_ideals.1 m).1)).1 (by
      change _ ≤ lg 𝔫; linarith [abs_le.1 l, inv_le_one_of_one_le₀ (one_le_pow₀ (n := 50) h.one)])
    simp only [l, this, and_true, ↓reduceIte]; field_simp; nlinarith [mul_nonneg w (sq_nonneg (‖b 𝔫‖ - t ^ 4))]
  · grw [inv_pow_le_inv_pow_of_le h.one (show 8 ≤ 50 by norm_num)]; apply le_of_eq; field_simp; ring

theorem Setup.long_zero (h : Small a b Z o.t) {y} (low : (o.t ^ 50).log + 1 ≤ o.u + y) (high : (o.u + y + 2).exp ≤ Z) :
    ‖o.long a b (0, y) - ramp 1 * ∑ 𝔫 ∈ block F (o.u + y) o.h, a 𝔫 * conj (b 𝔫) * wt 𝔫‖ ≤
      o.t ^ 50 * ‖error a b S o.X o.T o.u o.h (0, y)‖ + 4 * ramp 1 / o.t ^ 2 := by
  have one : numerator S 0 = 1 := by simp only [numerator, Pi.zero_apply, Int.toNat_zero, pow_zero, prod_const_one]
  have same : dilate 1 a = a := funext fun 𝔫 => by simpa using dilate_mul (one_ne_zero' (Ideal (𝓞 F))) a 𝔫
  have zero : lg (1 : Ideal (𝓞 F)) = 0 := by simp [lg]
  have e₁ : o.long a b (0, y) = (o.t ^ 50 : ℝ) * error a b S o.X o.T o.u o.h (0, y) +
      (o.t ^ 50 : ℝ) * ∫ x in 0..o.h, diag a b (o.t ^ 50) o.T 1 (o.u + y + x) := by
    rw [← mul_add, error, ← intervalIntegral.integral_add]
    · simp [long, pair, one, same, zero, mean, z, waves, mul_assoc, -Ideal.one_eq_top]
    · exact (((continuous_mean o.big _).sub (continuous_diag o.big)).comp (continuous_const_add _)).intervalIntegrable ..
    · exact ((continuous_diag o.big).comp (continuous_const_add _)).intervalIntegrable ..
  have e₂ : (o.t ^ 50 : ℝ) * ∫ x in 0..o.h, diag a b (o.t ^ 50) o.T 1 (o.u + y + x) = ∑ 𝔫 ∈ ideals F Z,
      a 𝔫 * conj (b 𝔫) * wt 𝔫 * (ramp (o.t ^ 50 * (o.u + y + o.h - lg 𝔫)) - ramp (o.t ^ 50 * (o.u + y - lg 𝔫)) : ℝ) := by
    have this (B u l) : ramp (B * (u + o.h - l)) - ramp (B * (u - l)) = B * ∫ x in 0..o.h, bump (B * x + B * (u - l)) ^ 2 := by
      rw [bumpSqIntegral_sub, intervalIntegral.mul_integral_comp_mul_add (f := (bump · ^ 2))]; congr 1 <;> ring
    simp only [this, Complex.ofReal_mul, mul_left_comm _ ((o.t ^ 50 : ℝ) : ℂ), ← mul_sum]; congr 1
    simp only [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_finsetSum fun _ _ => Continuous.intervalIntegrable (by fun_prop) ..]
    refine intervalIntegral.integral_congr fun x m => ?_
    rw [Set.uIcc_of_le o.mem.1] at m
    simp only [diag_eq]
    rw [sum_term o.big (high.trans' (Real.exp_le_exp.2 (by linarith [m.2, o.mem.2]))), map_sum]
    refine sum_congr rfl fun 𝔫 _ => ?_
    have e := Complex.exp_ne_zero ((-o.T * Real.log 𝔫.absNorm : ℝ) * I)
    simp only [term, map_mul, Complex.conj_conj, zero, add_zero, one_mul, Complex.conj_ofReal, map_div₀]
    rw [← Complex.inv_eq_conj (Complex.norm_exp_ofReal_mul_I _), show wt 𝔫 = (√𝔫.absNorm ^ 2)⁻¹ by simp [wt], lg]
    generalize Complex.exp _ = z at e; generalize o.t ^ 50 = B; push_cast; field_simp; ring_nf
  have l := h.edge low
  have l' := h.edge (low.trans (le_add_of_nonneg_right o.mem.1))
  rw [e₁, e₂, add_sub_assoc]
  refine norm_add_le_of_le (by rw [norm_mul, Complex.norm_of_nonneg (by positivity)]) (((norm_sub_le_of_le l' l).trans_eq (by ring)).trans_eq' (congrArg _ ?_))
  rw [show block F (o.u + y) o.h = {𝔫 ∈ ideals F Z | lg 𝔫 ≤ o.u + y + o.h ∧ o.u + y < lg 𝔫} from Finset.ext fun 𝔫 => by
    rw [mem_block, mem_filter, mem_ideals]
    refine and_congr_left fun l => iff_self_and.2 fun n => exp_logAbsNorm n ▸ high.trans' (Real.exp_le_exp.2 (by linarith [l.1, o.mem.2]))]
  simp only [sum_filter, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun 𝔫 _ => ?_
  have := o.mem.1
  split_ifs <;> first | (push_cast; ring1) | (clear l l' e₁ e₂; exfalso; grind)

end Automorphic.Reflection
