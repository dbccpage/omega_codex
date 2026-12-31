import Gln.Reciprocity.FontaineMazur.WeilPairing.MellinTransform

open MeasureTheory Real Set Filter Topology
open scoped ContDiff

namespace FontaineMazurTheory.Weil

variable {a b : ℝ} {D E g : ℝ → ℝ}

namespace IsTest

theorem of_eq_zero (h : ContDiff ℝ ∞ D) (ha : ∀ u < a, D u = 0) (hb : ∀ u, b < u → D u = 0) :
    IsTest D :=
  ⟨h, .intro (isCompact_Icc (a := a) (b := b)) fun u hu => by grind⟩

theorem exists_eq_zero (hD : IsTest D) : ∃ R > 0, ∀ u, R ≤ |u| → D u = 0 :=
  hD.hasCompactSupport.exists_pos_le_norm

theorem eventually_atTop (hD : IsTest D) : ∀ᶠ u in atTop, D u = 0 :=
  have ⟨R, _, h⟩ := hD.exists_eq_zero
  (tendsto_abs_atTop_atTop.eventually_ge_atTop R).mono h

theorem eventually_atBot (hD : IsTest D) : ∀ᶠ u in atBot, D u = 0 :=
  have ⟨R, _, h⟩ := hD.exists_eq_zero
  (tendsto_abs_atBot_atTop.eventually_ge_atTop R).mono h

protected theorem continuous (hD : IsTest D) : Continuous D := hD.contDiff.continuous

protected theorem differentiable (hD : IsTest D) : Differentiable ℝ D :=
  hD.contDiff.differentiable (by simp)

protected theorem integrable (hD : IsTest D) : Integrable D :=
  hD.continuous.integrable_of_hasCompactSupport hD.hasCompactSupport

theorem integrable_mul (hD : IsTest D) (hg : Continuous g) : Integrable fun u => D u * g u :=
  (hD.continuous.mul hg).integrable_of_hasCompactSupport hD.hasCompactSupport.mul_right

theorem exists_abs_le (hD : IsTest D) : ∃ C, ∀ u, |D u| ≤ C :=
  hD.continuous.bounded_above_of_compact_support hD.hasCompactSupport

theorem exists_lipschitzWith (hD : IsTest D) : ∃ K, LipschitzWith K D :=
  hD.contDiff.lipschitzWith_of_hasCompactSupport hD.hasCompactSupport (by simp)

theorem zero : IsTest 0 := ⟨contDiff_const, .zero⟩

theorem add (hD : IsTest D) (hE : IsTest E) : IsTest (D + E) :=
  ⟨hD.1.add hE.1, hD.2.add hE.2⟩

theorem neg (hD : IsTest D) : IsTest (-D) := ⟨hD.1.neg, hD.2.neg⟩

theorem sub (hD : IsTest D) (hE : IsTest E) : IsTest (D - E) :=
  sub_eq_add_neg D E ▸ hD.add hE.neg

theorem mul_right (hD : IsTest D) (hg : ContDiff ℝ ∞ g) : IsTest (D * g) :=
  ⟨hD.1.mul hg, hD.2.mul_right⟩

theorem mul_left (hD : IsTest D) (hg : ContDiff ℝ ∞ g) : IsTest (g * D) :=
  ⟨hg.mul hD.1, hD.2.mul_left⟩

theorem mul (hD : IsTest D) (hE : IsTest E) : IsTest (D * E) := hD.mul_right hE.1

theorem smul (hD : IsTest D) (c : ℝ) : IsTest (c • D) := hD.mul_left contDiff_const

theorem sum {ι : Type*} (s : Finset ι) {D : ι → ℝ → ℝ} (h : ∀ i ∈ s, IsTest (D i)) :
    IsTest (∑ i ∈ s, D i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

protected theorem translate (hD : IsTest D) (a : ℝ) : IsTest (translate a D) :=
  ⟨hD.1.comp (contDiff_id.sub contDiff_const), hD.2.comp_homeomorph (.subRight a)⟩

theorem comp_add (hD : IsTest D) (a : ℝ) : IsTest fun u => D (u + a) :=
  ⟨hD.1.comp (contDiff_id.add contDiff_const), hD.2.comp_homeomorph (.addRight a)⟩

theorem comp_mul (hD : IsTest D) (ha : a ≠ 0) : IsTest fun u => D (a * u) :=
  ⟨hD.1.comp (contDiff_const.mul contDiff_id), hD.2.comp_homeomorph (.mulLeft₀ a ha)⟩

theorem comp_neg (hD : IsTest D) : IsTest fun u => D (-u) := by
  simpa using hD.comp_mul (a := -1) (by simp)

protected theorem reflect (hD : IsTest D) : IsTest (reflect D) :=
  hD.comp_neg.mul_left (g := fun u => exp (-u)) (by fun_prop)

protected theorem deriv (hD : IsTest D) : IsTest (deriv D) :=
  ⟨(contDiff_infty_iff_deriv.1 hD.1).2, hD.2.deriv⟩

protected theorem iteratedDeriv (hD : IsTest D) (k : ℕ) : IsTest (iteratedDeriv k D) := by
  induction k with
  | zero => simpa
  | succ k ih => simpa [iteratedDeriv_succ] using ih.deriv

end IsTest

theorem abs_iteratedDeriv_mul_le (hg : ContDiff ℝ ∞ g) (hD : ContDiff ℝ ∞ D) {k : ℕ} {u : ℝ}
    (ha : ∀ i ≤ k, |iteratedDeriv i g u| ≤ a) (hb : ∀ i ≤ k, |iteratedDeriv i D u| ≤ b) :
    |iteratedDeriv k (g * D) u| ≤ 2 ^ k * a * b := by
  have h := norm_iteratedFDeriv_mul_le hg hD u (n := k) (mod_cast le_top)
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at h
  have a0 : 0 ≤ a := (abs_nonneg _).trans (ha 0 k.zero_le)
  refine h.trans ?_
  calc _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * a * b := by
        gcongr with i hi
        exacts [ha i (by grind), hb _ (by omega)]
    _ = _ := by simp [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]

theorem exists_common_bound {f : ℕ → ℝ → ℝ} (hg : ∀ u, 0 ≤ g u)
    (h : ∀ k, ∃ C, ∀ u, f k u ≤ C * g u) (n : ℕ) : ∃ C > 0, ∀ k ≤ n, ∀ u, f k u ≤ C * g u := by
  choose C hC using h
  obtain ⟨K, hK⟩ := ((finite_Iic n).image C).bddAbove
  exact ⟨max K 1, by positivity, fun k hk u => (hC k u).trans <|
    mul_le_mul_of_nonneg_right (le_max_of_le_left (hK ⟨k, hk, rfl⟩)) (hg u)⟩

namespace IsSmooth

theorem coinduction (P : (ℝ → ℝ) → Prop) (hD : P D)
    (step : ∀ D, P D → (∃ C, ∀ u, |D u| ≤ C * envelope u) ∧
      ∃ D', P D' ∧ ∀ u, HasDerivAt D (D' u) u) : IsSmooth D := by
  have all (k : ℕ) : P (iteratedDeriv k D) := by
    induction k with
    | zero => simpa
    | succ k ih =>
      obtain ⟨-, D', hP, h⟩ := step _ ih
      rwa [iteratedDeriv_succ, deriv_eq h]
  refine ⟨contDiff_of_differentiable_iteratedDeriv fun k _ u => ?_, fun k => (step _ (all k)).1⟩
  obtain ⟨-, D', -, h⟩ := step _ (all k)
  exact (h u).differentiableAt

protected theorem continuous (hD : IsSmooth D) : Continuous D := hD.contDiff.continuous

protected theorem differentiable (hD : IsSmooth D) : Differentiable ℝ D :=
  hD.contDiff.differentiable (by simp)

protected theorem hasDerivAt (hD : IsSmooth D) (u : ℝ) : HasDerivAt D (deriv D u) u :=
  (hD.differentiable u).hasDerivAt

theorem exists_le_envelope (hD : IsSmooth D) (n : ℕ) :
    ∃ C > 0, ∀ k ≤ n, ∀ u, |iteratedDeriv k D u| ≤ C * envelope u :=
  exists_common_bound (fun u => (envelope_pos u).le) hD.decay n

theorem exists_abs_le_envelope (hD : IsSmooth D) : ∃ C > 0, ∀ u, |D u| ≤ C * envelope u := by
  simpa using hD.exists_le_envelope 0

protected theorem deriv (hD : IsSmooth D) : IsSmooth (deriv D) :=
  ⟨(contDiff_infty_iff_deriv.1 hD.1).2, fun k => by
    simpa [iteratedDeriv_succ'] using hD.decay (k + 1)⟩

protected theorem iteratedDeriv (hD : IsSmooth D) (k : ℕ) : IsSmooth (iteratedDeriv k D) := by
  induction k with
  | zero => simpa
  | succ k ih => simpa [iteratedDeriv_succ] using ih.deriv

theorem regular (hD : IsSmooth D) : Regular D :=
  have ⟨_, _, h⟩ := hD.exists_abs_le_envelope
  have ⟨_, _, h'⟩ := hD.deriv.exists_abs_le_envelope
  .of_hasDerivAt hD.hasDerivAt h h'

protected theorem integrable (hD : IsSmooth D) : Integrable D := hD.regular.integrable

theorem variationLE (hD : IsSmooth D) : VariationLE (∫ u, |deriv D u|) D :=
  .of_hasDerivAt hD.hasDerivAt hD.deriv.integrable

theorem exists_lipschitzWith (hD : IsSmooth D) : ∃ K, LipschitzWith K D := by
  obtain ⟨C, h⟩ := hD.deriv.regular.exists_abs_le
  exact ⟨C.toNNReal, lipschitzWith_of_nnnorm_deriv_le hD.differentiable fun u => by
    simp [← NNReal.coe_le_coe, h u]⟩

theorem _root_.FontaineMazurTheory.Weil.IsTest.isSmooth (hD : IsTest D) : IsSmooth D := by
  refine ⟨hD.1, fun k => ?_⟩
  have h := hD.iteratedDeriv k
  obtain ⟨K, hK⟩ := h.exists_lipschitzWith
  obtain ⟨C, hC⟩ := Regular.of_lipschitzWith hK h.2
  exact ⟨C, hC.abs_le⟩

theorem _root_.FontaineMazurTheory.Weil.IsTest.regular (hD : IsTest D) : Regular D := hD.isSmooth.regular

theorem zero : IsSmooth 0 := IsTest.zero.isSmooth

theorem add (hD : IsSmooth D) (hE : IsSmooth E) : IsSmooth (D + E) := by
  refine coinduction (fun F => ∃ D E, IsSmooth D ∧ IsSmooth E ∧ F = D + E) ⟨D, E, hD, hE, rfl⟩ ?_
  rintro _ ⟨D, E, hD, hE, rfl⟩
  exact ⟨(hD.regular.add hE.regular).imp fun _ h => h.abs_le, _,
    ⟨_, _, hD.deriv, hE.deriv, rfl⟩, fun u => (hD.hasDerivAt u).add (hE.hasDerivAt u)⟩

theorem smul (hD : IsSmooth D) (c : ℝ) : IsSmooth (c • D) := by
  refine coinduction (fun F => ∃ D, IsSmooth D ∧ F = c • D) ⟨D, hD, rfl⟩ ?_
  rintro _ ⟨D, hD, rfl⟩
  exact ⟨(hD.regular.smul c).imp fun _ h => h.abs_le, _, ⟨_, hD.deriv, rfl⟩,
    fun u => (hD.hasDerivAt u).const_mul c⟩

theorem neg (hD : IsSmooth D) : IsSmooth (-D) := by simpa using hD.smul (-1)

theorem sub (hD : IsSmooth D) (hE : IsSmooth E) : IsSmooth (D - E) :=
  sub_eq_add_neg D E ▸ hD.add hE.neg

theorem sum {ι : Type*} (s : Finset ι) {D : ι → ℝ → ℝ} (h : ∀ i ∈ s, IsSmooth (D i)) :
    IsSmooth (∑ i ∈ s, D i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

protected theorem translate (hD : IsSmooth D) (a : ℝ) : IsSmooth (translate a D) := by
  refine coinduction (fun F => ∃ D, IsSmooth D ∧ F = translate a D) ⟨D, hD, rfl⟩ ?_
  rintro _ ⟨D, hD, rfl⟩
  exact ⟨(hD.regular.translate a).imp fun _ h => h.abs_le, _, ⟨_, hD.deriv, rfl⟩,
    fun u => (hD.hasDerivAt (u - a)).comp_sub_const u a⟩

protected theorem reflect (hD : IsSmooth D) : IsSmooth (reflect D) := by
  refine coinduction (fun F => ∃ D, IsSmooth D ∧ F = reflect D) ⟨D, hD, rfl⟩ ?_
  rintro _ ⟨D, hD, rfl⟩
  refine ⟨hD.regular.reflect.imp fun _ h => h.abs_le, _, ⟨_, hD.neg.sub hD.deriv, rfl⟩, fun u => ?_⟩
  refine ((hasDerivAt_neg u).exp.mul ((hD.hasDerivAt (-u)).comp u (hasDerivAt_neg u))).congr_deriv ?_
  simp [reflect]
  ring

theorem mul_left (hD : IsSmooth D) (hg : ContDiff ℝ ∞ g)
    (hb : ∀ k, ∃ C, ∀ u, |iteratedDeriv k g u| ≤ C) : IsSmooth (g * D) := by
  refine ⟨hg.mul hD.1, fun k => ?_⟩
  obtain ⟨A, -, hA⟩ := exists_common_bound (g := fun _ => 1) (f := fun k u => |iteratedDeriv k g u|)
    (by simp) (by simpa) k
  obtain ⟨B, -, hB⟩ := hD.exists_le_envelope k
  exact ⟨2 ^ k * A * B, fun u =>
    (abs_iteratedDeriv_mul_le hg hD.1 (hA · · u) (hB · · u)).trans_eq (by ring)⟩

theorem mul (hD : IsSmooth D) (hE : IsSmooth E) : IsSmooth (D * E) :=
  hE.mul_left hD.1 fun k => (hD.iteratedDeriv k).regular.exists_abs_le

theorem transform_deriv (hD : IsSmooth D) {s : ℂ} (hs : s.re ∈ Ioo (-(1 / 2)) (3 / 2)) :
    transform (deriv D) s = -s * transform D s := by
  have h₀ := hD.regular.integrable_mul_cexp hs
  have h₁ := hD.deriv.regular.integrable_mul_cexp hs
  have h := integral_eq_zero_of_hasDerivAt_of_integrable (fun u =>
    ((hD.hasDerivAt u).ofReal_comp.fun_mul
      ((hasDerivAt_id' u).ofReal_comp.const_mul s).cexp).congr_deriv (by simp; ring))
    (h₁.add (h₀.const_mul s)) h₀
  rw [integral_add' h₁ (h₀.const_mul s), integral_const_mul] at h
  simp only [transform]
  linear_combination h

theorem hat_deriv (hD : IsSmooth D) (t : ℝ) :
    hat (deriv D) t = -(1 / 2 + t * Complex.I) * hat D t :=
  hD.transform_deriv (by norm_num)

theorem deg_deriv (hD : IsSmooth D) : deg (deriv D) = 0 := by
  simpa [transform_at_zero] using hD.transform_deriv (s := 0) (by norm_num)

theorem wt_deriv (hD : IsSmooth D) : wt (deriv D) = -wt D := by
  have h := hD.transform_deriv (s := 1) (by norm_num)
  simp only [transform_at_one, neg_mul, one_mul] at h
  exact mod_cast h

theorem norm_hat_le_deriv (hD : IsSmooth D) (t : ℝ) :
    (1 + |t|) ^ 2 * ‖hat D t‖ ≤ 5 * ∫ v, exp (v / 2) * |deriv (deriv D) v| := by
  have h := Weil.norm_hat_le (deriv (deriv D)) t
  have norm : ‖(1 / 2 + t * Complex.I)‖ ^ 2 = 1 / 4 + |t| ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num [sq]
  rw [hD.deriv.hat_deriv, hD.hat_deriv, ← mul_assoc, ← sq, norm_mul, norm_pow, norm_neg, norm] at h
  nlinarith [mul_nonneg (sq_nonneg (2 * |t| - 1 / 2)) (norm_nonneg (hat D t))]

theorem integrable_exp_half_mul_abs (hD : IsSmooth D) :
    Integrable fun v => exp (v / 2) * |D v| := by
  simpa [div_eq_inv_mul] using hD.regular.abs.integrable_exp_const_mul (σ := 2⁻¹) (by norm_num)

theorem integrable_derivs (hD : IsSmooth D) :
    Integrable fun v => exp (v / 2) * (|D v| + |deriv D v| + |deriv (deriv D) v|) := by
  simp only [mul_add]
  exact (hD.integrable_exp_half_mul_abs.add hD.deriv.integrable_exp_half_mul_abs).add
    hD.deriv.deriv.integrable_exp_half_mul_abs

theorem norm_hat_le (hD : IsSmooth D) (t : ℝ) : (1 + |t|) ^ 2 * ‖hat D t‖ ≤
    8 * ∫ v, exp (v / 2) * (|D v| + |deriv D v| + |deriv (deriv D) v|) := by
  refine (hD.norm_hat_le_deriv t).trans (mul_le_mul (by norm_num) ?_ (by positivity) (by simp))
  exact integral_mono hD.deriv.deriv.integrable_exp_half_mul_abs hD.integrable_derivs fun v =>
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (exp_nonneg _)

end IsSmooth

end FontaineMazurTheory.Weil
