import Gln.GaussianModel.Foundations.Zeros.ExplicitFormula.FlatEnvelopes
import Gln.GaussianModel.Foundations.Zeros.HarmonicAnalysis.Convolution
import Gln.GaussianModel.Foundations.Zeros.HarmonicAnalysis.Haar

noncomputable section
namespace GaussianFoundations.Zeros.Formula
open MeasureTheory Filter Topology Set Function
open Complex (I)
variable {Z : Flow} {L : ℕ} {r c : ℝ} {w : ℝ → ℝ} {u : Z → ℝ} {V W : Z → ℂ} {Φ : Z → Z → ℂ}

def mean (w : ℝ → ℝ) (V : Z → ℂ) : ℂ := ∫ z, w (Z.pos z) * V z

theorem mean_const_mul (w) (a : ℂ) (V : Z → ℂ) : mean w (fun z => a * V z) = a * mean w V := by
  simp only [mean, mul_left_comm _ a, integral_const_mul]

namespace IsFlat
variable (h : IsFlat L r w)
include h

theorem isBdd : IsBdd fun z => w (Z.pos z) := .of_continuous (h.1.comp Z.continuous_pos) (hasCompactSupport_comp_pos h.2)

theorem integrable_mul (v : Continuous V) : Integrable fun z => w (Z.pos z) * V z := h.isBdd.integrable_smul v

theorem mean_sub (v : Continuous V) (k : Continuous W) : mean w (fun z => V z - W z) = mean w V - mean w W := by
  simp only [mean, mul_sub, integral_sub (h.integrable_mul v) (h.integrable_mul k)]

theorem mean_sum {ι : Type*} (s : Finset ι) {V : ι → Z → ℂ} (v : ∀ i, Continuous (V i)) :
    mean w (fun z => ∑ i ∈ s, V i z) = ∑ i ∈ s, mean w (V i) := by
  simp only [mean, Finset.mul_sum, integral_finsetSum s fun i _ => h.integrable_mul (v i)]

theorem norm_mean_le (b : ∀ z, ‖V z‖ ≤ c) : ‖mean w V‖ ≤ r * c := by
  rw [← h.integral, ← integral_comp_pos (Z := Z), ← integral_mul_const]
  exact norm_integral_le_of_norm_le (h.isBdd.integrable.mul_const c) (.of_forall fun z => norm_mul_le_of_le (Complex.norm_of_nonneg (h.3 _)).le (b z))

theorem mean_integral (a : IsBdd u) (k : Continuous (uncurry Φ)) :
    Integrable (fun y => u y * mean w (Φ y)) ∧ mean w (fun z => ∫ y, u y * Φ y z) = ∫ y, u y * mean w (Φ y) := by
  have i : Integrable (uncurry fun y z => u y * (w (Z.pos z) * Φ y z)) (volume.prod volume) := by
    simpa [uncurry_def, mul_assoc] using a.integrable_pair h.isBdd k
  simp only [mean, ← integral_const_mul]
  exact ⟨i.integral_prod_left, by rw [integral_integral_swap i]; simp only [mul_left_comm]⟩

end IsFlat

theorem exists_mean (b : ∀ z, ‖V z‖ ≤ c) : ∃ x, Tendsto (mean · V) far (𝓝 x) :=
  ((isCompact_closedBall (0 : ℂ) c).ultrafilter_le_nhds' (far.map (mean · V))
    (far_le ((eventually_flat 0).mono fun _ h => by simpa using h.norm_mean_le b))).imp fun _ h => h.2

theorem mean_translate (v : Continuous V) (b : ∀ z, ‖V z‖ ≤ c) (y : Z) : Tendsto (mean · fun z => V (y * z) - V z) flat (𝓝 0) := by
  have t := (tendsto_flat (Z.pos y)).mul_const c
  rw [zero_mul] at t
  refine squeeze_zero_norm' ((eventually_flat 0).mono fun w h => ?_) t
  have e : mean w (fun z => V (y * z)) = ∫ z, w (Z.pos z - Z.pos y) * V z := by rw [← integral_mul_left_eq_self _ y]; simp [mean]
  have i : Integrable fun z => w (Z.pos z - Z.pos y) * V z := by
    simpa [shift, sub_eq_add_neg] using (h.isBdd.shift y).integrable_smul (μ := volume) v
  rw [h.mean_sub (V := fun z => V (y * z)) (by fun_prop) v, e, mean, ← integral_sub i (h.integrable_mul v), ← integral_mul_const, ← integral_comp_pos (Z := Z)]
  have j := integrable_comp_pos (Z := Z) ((h.integrable_abs_translate_sub (Z.pos y)).mul_const c)
  refine norm_integral_le_of_norm_le j (.of_forall fun z => ?_)
  rw [← sub_mul, ← Complex.ofReal_sub]
  exact norm_mul_le_of_le (Complex.norm_real _).le (b z)

theorem tendsto_mean_integral (a : IsBdd u) (k : Continuous (uncurry Φ)) (b : ∀ y z, ‖Φ y z‖ ≤ c)
    (t : ∀ y, Tendsto (mean · (Φ y)) flat (𝓝 0)) : Tendsto (mean · fun z => ∫ y, u y * Φ y z) flat (𝓝 0) := by
  have f := eventually_flat 0
  refine .congr' (f.mono fun w h => (h.mean_integral a k).2.symm) ?_
  simpa using tendsto_integral_filter_of_dominated_convergence (fun y => ‖u y‖ * (1 * c)) (f.mono fun w h => (h.mean_integral a k).1.1)
    (f.mono fun w h => .of_forall fun y => norm_mul_le_of_le (Complex.norm_real _).le (h.norm_mean_le (b y)))
    (a.integrable.norm.mul_const _) (.of_forall fun y => (t y).const_mul _)

theorem mean_adjoint (a : IsBdd u) (v : Continuous V) (k : Continuous W) (b : ∀ z, ‖V z‖ ≤ c) (d : ∀ z, ‖W z‖ ≤ r) {x}
    (t : Tendsto (mean · fun z => ∫ y, u y * (V z * W (y⁻¹ * z))) far (𝓝 x)) :
    Tendsto (mean · fun z => ∫ y, u y * (V (y * z) * W z)) far (𝓝 x) := by
  have n (z z') := norm_mul_le_of_le (b z) (d z')
  have := tendsto_mean_integral (Φ := fun y z => V (y * z) * W z - V z * W (y⁻¹ * z)) a (by fun_prop)
    (fun y z => norm_sub_le_of_le (n ..) (n ..)) fun y => by
      simpa using mean_translate (V := fun z => V z * W (y⁻¹ * z)) (by fun_prop) (fun _ => n ..) y
  refine (zero_add x ▸ (this.mono_left far_le).add t).congr' (((eventually_flat 0).filter_mono far_le).mono fun w h => ?_)
  have i := h.mean_integral (Φ := fun y z => V (y * z) * W z) a (by fun_prop)
  have j := h.mean_integral (Φ := fun y z => V z * W (y⁻¹ * z)) a (by fun_prop)
  beta_reduce
  rw [i.2, j.2, (h.mean_integral a (by fun_prop)).2, ← eq_sub_iff_add_eq, ← integral_sub i.1 j.1]
  congr 1; ext y
  rw [h.mean_sub (by fun_prop) (by fun_prop), mul_sub]

theorem mean_exp (s : ℝ) (h : ∀ t z, V (Z.real t * z) = V z) :
    Tendsto (mean · fun z => Complex.exp (s * Z.pos z * I) * V z) flat (𝓝 (if s = 0 then ∫ g, V g ∂haar Z else 0)) := by
  have f := eventually_flat 0
  have e (w) : mean w (fun z => Complex.exp (s * Z.pos z * I) * V z) = mean w (fun z => Complex.exp (s * Z.pos z * I)) * ∫ g, V g ∂haar Z := by
    simp only [mean, ← mul_assoc]
    rw [integral_pos_mul (fun ξ => w ξ * Complex.exp (s * ξ * I)) h, ← integral_comp_pos (Z := Z)]
  simp only [e]
  split_ifs with n
  · refine tendsto_const_nhds.congr' (f.mono fun w k => ?_)
    simp [n, mean, integral_complex_ofReal, integral_comp_pos, k.integral]
  have := mean_translate (V := fun z => Complex.exp (s * Z.pos z * I)) (c := 1) (by fun_prop) (by simp [Complex.norm_exp]) (Z.real (.pi / s))
  have k (z : Z) : Complex.exp (s * Z.pos (Z.real (.pi / s) * z) * I) - Complex.exp (s * Z.pos z * I) = -2 * Complex.exp (s * Z.pos z * I) := by
    simp [mul_add, add_mul, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 n), Complex.exp_add]; ring
  simp only [k, mean_const_mul] at this
  simpa using (this.const_mul (-2)⁻¹).mul_const (∫ g, V g ∂haar Z)

theorem mean_null (k : Continuous u) (p : ∀ ε > 0, ∃ L : ℕ, ∀ z, L ≤ Z.pos z → -ε ≤ u z) {x} (t : Tendsto (mean · fun z => u z) far (𝓝 x))
    (n : x.re ≤ 0) (b : ∀ z, ‖V z‖ ≤ 1) : Tendsto (mean · fun z => u z * V z) far (𝓝 0) := by
  refine NormedAddGroup.tendsto_nhds_zero.2 fun ε q => ?_
  obtain ⟨L, p⟩ := p (ε / 4) (by positivity)
  filter_upwards [far_le (eventually_flat L), ((Complex.continuous_re.tendsto _).comp t).eventually_lt_const (n.trans_lt (half_pos q))] with w (h : IsFlat ..) l
  have i : Integrable fun z => w (Z.pos z) * u z := h.isBdd.integrable_smul k
  have j : Integrable fun z => w (Z.pos z) * (ε / 2) := h.isBdd.integrable.mul_const _
  refine (norm_integral_le_of_norm_le (i.add j) (.of_forall fun z => ?_)).trans_lt ?_
  · rcases lt_or_ge (Z.pos z) L with l | l
    · simp [h.far l]
    rw [Pi.add_apply, ← mul_add]
    refine norm_mul_le_of_le (Complex.norm_of_nonneg (h.3 _)).le ?_
    grw [norm_mul, b, mul_one, Complex.norm_real]
    exact abs_le.2 ⟨by linarith [p z l], by linarith⟩
  simp only [comp, mean, ← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_re] at l
  rw [integral_add' i j, integral_mul_const, integral_comp_pos, h.integral]; linarith

end GaussianFoundations.Zeros.Formula
