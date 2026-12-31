import Gln.Reciprocity.FontaineMazur.WeilPairing.MellinTransform
import Gln.Reciprocity.FontaineMazur.WeilPairing.ZetaZeros

open MeasureTheory Real Set Filter Topology
open scoped ComplexConjugate

namespace FontaineMazurTheory.Weil

variable {C : ℝ} {D E N : ℝ → ℝ}

private theorem norm_hat_rpow_le (hD : RegularBy C D) {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    ‖hat D t‖ ^ a ≤ (4 * C) ^ a * (1 + |t|) ^ (-a) := by
  have := hD.nonneg
  rw [rpow_neg (by positivity), ← div_eq_mul_inv, ← div_rpow (by positivity) (by positivity)]
  exact rpow_le_rpow (norm_nonneg _) (hD.norm_hat_le t) ha

theorem Regular.integrable_norm_hat_sq (hD : Regular D) : Integrable (fun t => ‖hat D t‖ ^ 2) zeros := by
  have := hD.continuous_hat
  obtain ⟨C, hD⟩ := hD
  refine ((integrable_zeros one_lt_two).const_mul ((4 * C) ^ (2 : ℝ))).mono' (by fun_prop) (.of_forall fun t => ?_)
  simpa using norm_hat_rpow_le hD zero_le_two t

theorem integrable_hat_mul_conj (hD : Regular D) (hE : Regular E) :
    Integrable (fun t => hat D t * conj (hat E t)) zeros := by
  refine (hD.integrable_norm_hat_sq.add hE.integrable_norm_hat_sq).mono'
    (hD.continuous_hat.mul hE.continuous_hat.star).aestronglyMeasurable (.of_forall fun t => ?_)
  rw [norm_mul, Complex.norm_conj, Pi.add_apply]
  nlinarith [sq_nonneg (‖hat D t‖ - ‖hat E t‖)]

theorem Q_nonneg (D : ℝ → ℝ) : 0 ≤ Q D := by
  unfold Q; positivity

@[simp] theorem polar_self (D : ℝ → ℝ) : polar D D = Q D := by
  simp only [polar, Q, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

theorem polar_comm (D E : ℝ → ℝ) : polar D E = polar E D := by
  simp [polar, mul_comm]

@[simp] theorem polar_zero_left (D : ℝ → ℝ) : polar 0 D = 0 := by simp [polar]

@[simp] theorem polar_zero_right (D : ℝ → ℝ) : polar D 0 = 0 := by simp [polar]

@[simp] theorem polar_smul_left (c : ℝ) (D E : ℝ → ℝ) : polar (c • D) E = c * polar D E := by
  simp only [polar, hat_smul, mul_assoc, Complex.re_ofReal_mul, integral_const_mul, mul_div_assoc]

@[simp] theorem polar_smul_right (c : ℝ) (D E : ℝ → ℝ) : polar D (c • E) = c * polar D E := by
  rw [polar_comm, polar_smul_left, polar_comm]

@[simp] theorem polar_neg_left (D E : ℝ → ℝ) : polar (-D) E = -polar D E := by
  simpa using polar_smul_left (-1) D E

@[simp] theorem polar_neg_right (D E : ℝ → ℝ) : polar D (-E) = -polar D E := by
  simpa using polar_smul_right (-1) D E

@[simp] theorem polar_translate (a : ℝ) (D E : ℝ → ℝ) : polar (translate a D) (translate a E) = exp a * polar D E := by
  have h (t : ℝ) : hat (translate a D) t * conj (hat (translate a E) t) = exp a * (hat D t * conj (hat E t)) := by
    rw [hat_translate, hat_translate, map_mul, mul_mul_mul_comm, ← Complex.exp_conj, ← Complex.exp_add,
      Complex.add_conj]
    simp
  simp only [polar, h, Complex.re_ofReal_mul, integral_const_mul, mul_div_assoc]

@[simp] theorem polar_reflect (D E : ℝ → ℝ) : polar (reflect D) (reflect E) = polar D E := by
  simp [polar, hat_reflect]

@[simp] theorem Q_zero : Q 0 = 0 := by simp [Q]

@[simp] theorem Q_smul (c : ℝ) (D : ℝ → ℝ) : Q (c • D) = c ^ 2 * Q D := by
  rw [← polar_self, polar_smul_left, polar_smul_right, polar_self]; ring

@[simp] theorem Q_neg (D : ℝ → ℝ) : Q (-D) = Q D := by simp [Q]

@[simp] theorem Q_translate (a : ℝ) (D : ℝ → ℝ) : Q (translate a D) = exp a * Q D := by
  rw [← polar_self, polar_translate, polar_self]

@[simp] theorem Q_reflect (D : ℝ → ℝ) : Q (reflect D) = Q D := by simp [Q, hat_reflect]

theorem polar_add_left (hD : Regular D) (hE : Regular E) (hN : Regular N) : polar (D + E) N = polar D N + polar E N := by
  simp only [polar, hat_add hD hE, add_mul, Complex.add_re, ← add_div]
  congr 1
  exact integral_add (integrable_hat_mul_conj hD hN).re (integrable_hat_mul_conj hE hN).re

theorem polar_add_right (hN : Regular N) (hD : Regular D) (hE : Regular E) : polar N (D + E) = polar N D + polar N E := by
  simp only [polar_comm N, polar_add_left hD hE hN]

theorem polar_sub_left (hD : Regular D) (hE : Regular E) (hN : Regular N) : polar (D - E) N = polar D N - polar E N := by
  simp [sub_eq_add_neg, polar_add_left hD hE.neg hN]

theorem polar_sub_right (hN : Regular N) (hD : Regular D) (hE : Regular E) : polar N (D - E) = polar N D - polar N E := by
  simp only [polar_comm N, polar_sub_left hD hE hN]

theorem polar_sum_left {ι : Type*} (s : Finset ι) {D : ι → ℝ → ℝ} (h : ∀ i ∈ s, Regular (D i)) (hN : Regular N) :
    polar (∑ i ∈ s, D i) N = ∑ i ∈ s, polar (D i) N := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.forall_mem_cons] at h
    rw [Finset.sum_cons, Finset.sum_cons, polar_add_left h.1 (.sum s h.2) hN, ih h.2]

theorem polar_sum_right {ι : Type*} (s : Finset ι) {D : ι → ℝ → ℝ} (hN : Regular N) (h : ∀ i ∈ s, Regular (D i)) :
    polar N (∑ i ∈ s, D i) = ∑ i ∈ s, polar N (D i) := by
  simp only [polar_comm N, polar_sum_left s h hN]

theorem Q_add (hD : Regular D) (hE : Regular E) : Q (D + E) = Q D + 2 * polar D E + Q E := by
  rw [← polar_self, polar_add_left hD hE (hD.add hE), polar_add_right hD hD hE, polar_add_right hE hD hE,
    polar_self, polar_self, polar_comm E]
  ring

theorem Q_sub (hD : Regular D) (hE : Regular E) : Q (D - E) = Q D - 2 * polar D E + Q E := by
  simp [sub_eq_add_neg, Q_add hD hE.neg]

theorem Q_add_le (hD : Regular D) (hE : Regular E) : Q (D + E) ≤ 2 * Q D + 2 * Q E := by
  linarith [Q_add hD hE, Q_sub hD hE, Q_nonneg (D - E)]

theorem abs_polar_le (hD : Regular D) (hE : Regular E) : |polar D E| ≤ √(Q D) * √(Q E) := by
  rw [← sqrt_mul (Q_nonneg D)]
  have h := discrim_le_zero (a := Q D) (b := 2 * polar D E) (c := Q E) fun x => by
    have := Q_nonneg (x • D + E)
    rw [Q_add (hD.smul x) hE, Q_smul, polar_smul_left] at this
    linarith
  exact abs_le_sqrt (by unfold discrim at h; linarith)

theorem sqrt_Q_add_le (hD : Regular D) (hE : Regular E) : √(Q (D + E)) ≤ √(Q D) + √(Q E) := by
  rw [sqrt_le_left (by positivity), Q_add hD hE, add_sq, sq_sqrt (Q_nonneg D), sq_sqrt (Q_nonneg E)]
  linarith [le_of_abs_le (abs_polar_le hD hE)]

theorem sqrt_Q_sum_le {ι : Type*} (s : Finset ι) {D : ι → ℝ → ℝ} (h : ∀ i ∈ s, Regular (D i)) :
    √(Q (∑ i ∈ s, D i)) ≤ ∑ i ∈ s, √(Q (D i)) :=
  Finset.le_sum_of_subadditive_on_pred (fun D => √(Q D)) Regular (by simp) (fun _ _ => sqrt_Q_add_le)
    (fun _ _ => .add) D h

theorem exists_Q_le_rpow {θ : ℝ} (hθ : θ ∈ Ico 0 1) :
    ∃ K > 0, ∀ C D, RegularBy C D → Q D ≤ K * C ^ (2 - θ) * (∫ u, exp (u / 2) * |D u|) ^ θ := by
  have ha : 1 < 2 - θ := by linarith [hθ.2]
  refine ⟨4 ^ (2 - θ) * (∫ t, (1 + |t|) ^ (-(2 - θ)) ∂zeros) / 2 + 1, by positivity, fun C D hD => ?_⟩
  have hC := hD.nonneg
  have h := integral_mono hD.regular.integrable_norm_hat_sq
    (((integrable_zeros ha).const_mul ((4 * C) ^ (2 - θ))).mul_const ((∫ u, exp (u / 2) * |D u|) ^ θ)) fun t => by
      refine le_trans ?_ (mul_le_mul (norm_hat_rpow_le hD (by linarith) t)
        (rpow_le_rpow (norm_nonneg _) (norm_hat_le D t) hθ.1) (by positivity) (by positivity))
      rw [← rpow_add' (norm_nonneg _) (by simp)]; simp
  rw [integral_mul_const, integral_const_mul, mul_rpow (by norm_num) hC] at h
  have : 0 ≤ C ^ (2 - θ) * (∫ u, exp (u / 2) * |D u|) ^ θ := by positivity
  unfold Q; linarith

theorem exists_Q_le_sq : ∃ K > 0, ∀ C D, RegularBy C D → Q D ≤ K * C ^ 2 := by
  simpa using exists_Q_le_rpow (θ := 0) (by simp)

theorem isNull_iff : IsNull D ↔ Regular D ∧ ∀ᵐ t ∂zeros, hat D t = 0 := by
  have h (hD : Regular D) : Q D = 0 ↔ ∀ᵐ t ∂zeros, hat D t = 0 := by
    simp [Q, integral_eq_zero_iff_of_nonneg (fun t => sq_nonneg _) hD.integrable_norm_hat_sq, EventuallyEq]
  exact ⟨fun k => ⟨k.1, (h k.1).1 k.2⟩, fun k => ⟨k.1, (h k.1).2 k.2⟩⟩

namespace IsNull

theorem polar_left (hN : IsNull N) (D : ℝ → ℝ) : polar N D = 0 := by
  rw [polar, integral_eq_zero_of_ae ((isNull_iff.1 hN).2.mono fun t h => by simp [h]), zero_div]

theorem polar_right (hN : IsNull N) (D : ℝ → ℝ) : polar D N = 0 := (polar_comm ..).trans (hN.polar_left D)

theorem Q_add_right (hN : IsNull N) (hD : Regular D) : Q (D + N) = Q D := by
  simp [Q_add hD hN.1, hN.polar_right, hN.2]

theorem Q_add_left (hN : IsNull N) (hD : Regular D) : Q (N + D) = Q D := by rw [add_comm, hN.Q_add_right hD]

theorem zeroTerm_eq (hN : IsNull N) (u : ℝ) : zeroTerm N u = 0 :=
  integral_eq_zero_of_ae ((isNull_iff.1 hN).2.mono fun t h => by simp [h])

theorem zero : IsNull 0 := ⟨.zero, Q_zero⟩

theorem add (hD : IsNull D) (hE : IsNull E) : IsNull (D + E) := ⟨hD.1.add hE.1, (hE.Q_add_right hD.1).trans hD.2⟩

theorem smul (hD : IsNull D) (c : ℝ) : IsNull (c • D) := ⟨hD.1.smul c, by simp [hD.2]⟩

theorem sub (hD : IsNull D) (hE : IsNull E) : IsNull (D - E) := by
  simpa [sub_eq_add_neg] using hD.add (hE.smul (-1))

theorem sum {ι : Type*} (s : Finset ι) {D : ι → ℝ → ℝ} (h : ∀ i ∈ s, IsNull (D i)) : IsNull (∑ i ∈ s, D i) :=
  Finset.sum_induction _ IsNull (fun _ _ => add) zero h

protected theorem translate (hD : IsNull D) (a : ℝ) : IsNull (translate a D) := ⟨hD.1.translate a, by simp [hD.2]⟩

protected theorem reflect (hD : IsNull D) : IsNull (reflect D) := ⟨hD.1.reflect, by simp [hD.2]⟩

end IsNull

theorem weilNorm_nonneg (D : ℝ → ℝ) : 0 ≤ weilNorm D := by unfold weilNorm; positivity

@[simp] theorem weilNorm_zero : weilNorm 0 = 0 := by simp [weilNorm]

@[simp] theorem weilNorm_smul (c : ℝ) (D : ℝ → ℝ) : weilNorm (c • D) = |c| * weilNorm D := by
  simp only [weilNorm, Q_smul, sqrt_mul (sq_nonneg c), sqrt_sq_eq_abs, Pi.smul_apply, smul_eq_mul, abs_mul,
    mul_left_comm _ |c|, integral_const_mul, mul_add]

theorem weilNorm_sub_comm (D E : ℝ → ℝ) : weilNorm (D - E) = weilNorm (E - D) := by
  simpa using weilNorm_smul (-1) (E - D)

theorem weilNorm_add_le (hD : Regular D) (hE : Regular E) : weilNorm (D + E) ≤ weilNorm D + weilNorm E := by
  have eq (D) : weilNorm D = deg |D| + wt |D| + √(Q D) := rfl
  have le : |D + E| ≤ |D| + |E| := fun u => abs_add_le (D u) (E u)
  simp only [eq]
  linarith [sqrt_Q_add_le hD hE, deg_mono (hD.add hE).abs (hD.abs.add hE.abs) le, deg_add hD.abs hE.abs,
    wt_mono (hD.add hE).abs (hD.abs.add hE.abs) le, wt_add hD.abs hE.abs]

theorem weilNorm_sub_le (hD : Regular D) (hE : Regular E) (hN : Regular N) :
    weilNorm (D - N) ≤ weilNorm (D - E) + weilNorm (E - N) := by
  simpa using weilNorm_add_le (hD.sub hE) (hE.sub hN)

theorem integral_abs_le_weilNorm (D : ℝ → ℝ) : ∫ u, |D u| ≤ weilNorm D :=
  le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (sqrt_nonneg _)

theorem integral_exp_mul_abs_le_weilNorm (D : ℝ → ℝ) : ∫ u, exp u * |D u| ≤ weilNorm D :=
  le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (sqrt_nonneg _)

theorem abs_deg_le_weilNorm (D : ℝ → ℝ) : |deg D| ≤ weilNorm D :=
  abs_integral_le_integral_abs.trans (integral_abs_le_weilNorm D)

theorem abs_wt_le_weilNorm (D : ℝ → ℝ) : |wt D| ≤ weilNorm D :=
  abs_integral_le_integral_abs.trans (by simpa using integral_exp_mul_abs_le_weilNorm D)

theorem sqrt_Q_le_weilNorm (D : ℝ → ℝ) : √(Q D) ≤ weilNorm D := le_add_of_nonneg_left (by positivity)

theorem Q_le_weilNorm_sq (D : ℝ → ℝ) : Q D ≤ weilNorm D ^ 2 := (sqrt_le_iff.1 (sqrt_Q_le_weilNorm D)).2

section

variable {ι : Type*} {F : ι → ℝ → ℝ} {l : Filter ι}

private theorem tendsto_weighted (hF : ∀ᶠ i in l, RegularBy C (F i)) (h : Tendsto (fun i => ∫ u, |F i u|) l (𝓝 0))
    {σ : ℝ} (hσ : σ ∈ Icc 0 1) : Tendsto (fun i => ∫ u, exp (σ * u) * |F i u|) l (𝓝 0) := by
  have int := (integrable_exp_mul_envelope (σ := σ + 1 / 4) (by grind)).const_mul C
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun i => ha.trans_le (by positivity), fun ε hε => ?_⟩
  obtain ⟨R, hR⟩ := ((tendsto_exp_neg_atTop_nhds_zero.mul_const
    (∫ u, C * (exp ((σ + 1 / 4) * u) * envelope u))).eventually_lt_const (u := ε / 2) (by simpa)).exists
  filter_upwards [hF, (h.const_mul (exp (σ * (4 * R)))).eventually_lt_const (u := ε / 2) (by simpa)] with i hi lt
  have i1 := hi.regular.integrable.abs.const_mul (exp (σ * (4 * R)))
  have i2 := int.const_mul (exp (-R))
  refine (integral_mono_of_nonneg (.of_forall fun u => by simp only [Pi.zero_apply]; positivity) (i1.add i2)
    (.of_forall fun u => ?_)).trans_lt ?_
  · have := hi.nonneg; have := envelope_pos u; have := hσ.1
    simp only [Pi.add_apply]
    rcases le_total u (4 * R) with hu | hu
    · exact le_add_of_le_of_nonneg (by gcongr) (by positivity)
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      grw [hi.abs_le u, show σ * u ≤ -R + (σ + 1 / 4) * u by linarith, exp_add]
      linarith
  · rw [integral_add' i1 i2, integral_const_mul, integral_const_mul]; linarith

private theorem tendsto_weilNorm_zero (hF : ∀ᶠ i in l, RegularBy C (F i))
    (h : Tendsto (fun i => ∫ u, |F i u|) l (𝓝 0)) : Tendsto (fun i => weilNorm (F i)) l (𝓝 0) := by
  obtain ⟨K, -, hK⟩ := exists_Q_le_rpow (θ := 2⁻¹) (by norm_num)
  have hQ : Tendsto (fun i => Q (F i)) l (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun i => Q_nonneg _) (hF.mono fun i => hK C _) ?_
    simpa [div_eq_inv_mul] using ((tendsto_weighted hF h (σ := 2⁻¹) (by norm_num)).rpow_const (p := 2⁻¹)
      (by norm_num)).const_mul (K * C ^ (2 - 2⁻¹ : ℝ))
  simpa [weilNorm] using (h.add (tendsto_weighted hF h (σ := 1) (by simp))).add hQ.sqrt

end

theorem exists_weilNorm_le (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ D, RegularBy C D → ∫ u, |D u| ≤ δ → weilNorm D ≤ ε := by
  by_contra! h
  choose F hF le lt using fun n : ℕ => h (1 / (n + 1)) (by positivity)
  exact hε.not_ge (ge_of_tendsto' (tendsto_weilNorm_zero (.of_forall hF)
    (squeeze_zero (fun _ => by positivity) le tendsto_one_div_add_atTop_nhds_zero_nat)) fun n => (lt n).le)

structure Converges {ι : Type*} (F : ι → ℝ → ℝ) (l : Filter ι) (D : ℝ → ℝ) : Prop where
  eventually_regular : ∀ᶠ i in l, Regular (F i)
  regular : Regular D
  tendsto_weilNorm : Tendsto (fun i => weilNorm (F i - D)) l (𝓝 0)

namespace Converges

variable {ι : Type*} {F G : ι → ℝ → ℝ} {l : Filter ι}

theorem of_integral (hF : ∀ᶠ i in l, RegularBy C (F i)) (hD : Regular D)
    (h : Tendsto (fun i => ∫ u, |F i u - D u|) l (𝓝 0)) : Converges F l D :=
  ⟨hF.mono fun _ h => h.regular, hD, tendsto_weilNorm_zero (hF.mono fun _ h => h.sub hD.choose_spec) h⟩

theorem of_ae [l.IsCountablyGenerated] (hF : ∀ᶠ i in l, RegularBy C (F i)) (hD : Regular D)
    (h : ∀ᵐ u, Tendsto (F · u) l (𝓝 (D u))) : Converges F l D := by
  refine of_integral hF hD ?_
  simpa using tendsto_integral_filter_of_dominated_convergence (F := fun i u => |F i u - D u|)
    (fun u => (C + hD.choose) * envelope u) (hF.mono fun i hi => (hi.regular.sub hD).abs.integrable.1)
    (hF.mono fun i hi => .of_forall fun u => by simpa using (hi.sub hD.choose_spec).abs_le u)
    (integrable_envelope.const_mul _) (h.mono fun u hu => (hu.sub_const (D u)).abs)

theorem const (hD : Regular D) : Converges (fun _ => D) l D :=
  ⟨.of_forall fun _ => hD, hD, by simpa using tendsto_const_nhds⟩

theorem add (hF : Converges F l D) (hG : Converges G l E) : Converges (fun i => F i + G i) l (D + E) := by
  refine ⟨(hF.1.and hG.1).mono fun _ h => h.1.add h.2, hF.2.add hG.2,
    squeeze_zero' (.of_forall fun _ => weilNorm_nonneg _) ?_ (add_zero (0 : ℝ) ▸ hF.3.add hG.3)⟩
  filter_upwards [hF.1, hG.1] with i h h'
  rw [add_sub_add_comm]
  exact weilNorm_add_le (h.sub hF.2) (h'.sub hG.2)

theorem smul {c : ι → ℝ} {a : ℝ} (hF : Converges F l D) (hc : Tendsto c l (𝓝 a)) :
    Converges (fun i => c i • F i) l (a • D) := by
  refine ⟨hF.1.mono fun _ h => h.smul _, hF.2.smul a, squeeze_zero' (.of_forall fun _ => weilNorm_nonneg _)
    (hF.1.mono fun i h => weilNorm_sub_le (h.smul (c i)) (hF.2.smul (c i)) (hF.2.smul a)) ?_⟩
  simpa [← smul_sub, ← sub_smul] using (hc.abs.mul hF.3).add ((hc.sub_const a).abs.mul_const (weilNorm D))

theorem sub (hF : Converges F l D) (hG : Converges G l E) : Converges (fun i => F i - G i) l (D - E) := by
  simpa [sub_eq_add_neg] using hF.add (hG.smul (tendsto_const_nhds (x := -1)))

theorem comp {κ : Type*} {l' : Filter κ} {φ : κ → ι} (hF : Converges F l D) (h : Tendsto φ l' l) :
    Converges (fun k => F (φ k)) l' D :=
  ⟨h.eventually hF.1, hF.2, hF.3.comp h⟩

theorem tendsto_integral_abs (hF : Converges F l D) : Tendsto (fun i => ∫ u, |F i u - D u|) l (𝓝 0) :=
  squeeze_zero (fun _ => by positivity) (fun i => integral_abs_le_weilNorm (F i - D)) hF.3

private theorem tendsto_of_le (hF : Converges F l D) {φ : (ℝ → ℝ) → ℝ}
    (h : ∀ E, Regular E → |φ E - φ D| ≤ weilNorm (E - D)) : Tendsto (fun i => φ (F i)) l (𝓝 (φ D)) :=
  tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' (hF.1.mono fun _ => h _) hF.3)

theorem tendsto_deg (hF : Converges F l D) : Tendsto (fun i => deg (F i)) l (𝓝 (deg D)) :=
  tendsto_of_le hF fun _ hE => deg_sub hE hF.2 ▸ abs_deg_le_weilNorm _

theorem tendsto_wt (hF : Converges F l D) : Tendsto (fun i => wt (F i)) l (𝓝 (wt D)) :=
  tendsto_of_le hF fun _ hE => wt_sub hE hF.2 ▸ abs_wt_le_weilNorm _

theorem tendsto_Q (hF : Converges F l D) : Tendsto (fun i => Q (F i)) l (𝓝 (Q D)) := by
  have le {D E} (hD : Regular D) (hE : Regular E) : √(Q E) - √(Q D) ≤ weilNorm (E - D) := by
    have := sqrt_Q_add_le (hE.sub hD) hD
    rw [sub_add_cancel] at this
    linarith [sqrt_Q_le_weilNorm (E - D)]
  simpa only [sq_sqrt (Q_nonneg _)] using (tendsto_of_le hF (φ := fun D => √(Q D)) fun E hE =>
    abs_sub_le_iff.2 ⟨le hF.2 hE, weilNorm_sub_comm D E ▸ le hE hF.2⟩).pow 2

theorem tendsto_polar (hF : Converges F l D) (hG : Converges G l E) :
    Tendsto (fun i => polar (F i) (G i)) l (𝓝 (polar D E)) := by
  have eq {D E} (hD : Regular D) (hE : Regular E) : (Q (D + E) - Q D - Q E) / 2 = polar D E := by
    linarith [Q_add hD hE]
  rw [← eq hF.2 hG.2]
  exact ((((hF.add hG).tendsto_Q.sub hF.tendsto_Q).sub hG.tendsto_Q).div_const 2).congr'
    ((hF.1.and hG.1).mono fun _ h => eq h.1 h.2)

end Converges

theorem Regular.converges_indicator {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {s : ι → Set ℝ}
    (hD : Regular D) (hs : ∀ i, (s i).OrdConnected) (h : ∀ u, ∀ᶠ i in l, u ∈ s i) :
    Converges (fun i => (s i).indicator D) l D := by
  refine .of_ae (C := (1 + 2) * hD.choose) (.of_forall fun i => ?_) hD
    (.of_forall fun u => tendsto_nhds_of_eventually_eq ((h u).mono fun i hi => indicator_of_mem hi D))
  convert hD.choose_spec.mul (.indicator_one (hs i)) (b := 1) fun u => by by_cases h : u ∈ s i <;> simp [h] using 1
  ext u; by_cases h : u ∈ s i <;> simp [h]

theorem Regular.converges_indicator_Iic (hD : Regular D) : Converges (fun b => (Iic b).indicator D) atTop D :=
  hD.converges_indicator (fun _ => ordConnected_Iic) eventually_ge_atTop

theorem Regular.converges_indicator_Ioi (hD : Regular D) : Converges (fun a => (Ioi a).indicator D) atBot D :=
  hD.converges_indicator (fun _ => ordConnected_Ioi) eventually_lt_atBot

theorem Regular.converges_indicator_Ioc (hD : Regular D) : Converges (fun R => (Ioc (-R) R).indicator D) atTop D :=
  hD.converges_indicator (fun _ => ordConnected_Ioc) fun u => (eventually_gt_atTop |u|).mono fun _ _ => by grind

theorem Regular.converges_translate (hD : Regular D) (a : ℝ) : Converges (translate · D) (𝓝 a) (translate a D) := by
  refine .of_ae (C := exp (3 / 2 * (|a| + 1)) * hD.choose) ?_ (hD.translate a) ?_
  · filter_upwards [(continuous_abs.tendsto a).eventually_le_const (lt_add_one _)] with b hb
    have := hD.choose_spec.nonneg
    exact (hD.choose_spec.translate b).mono (by gcongr)
  · filter_upwards [(measurePreserving_sub_right volume a).quasiMeasurePreserving.ae hD.ae_continuousAt] with u hu
    exact hu.tendsto.comp (tendsto_id.const_sub u)

end FontaineMazurTheory.Weil
