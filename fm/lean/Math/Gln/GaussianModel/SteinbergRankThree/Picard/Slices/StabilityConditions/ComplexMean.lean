import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.StabilityConditions.Deformation
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.StabilityConditions.DeformedMass
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.StabilityConditions.LocalInjectivity

noncomputable section

namespace SteinbergRankThree.Picard.Slices.Angles
open Filter Real Set Triangles Topology

variable {C : Type*} [Triangles C] {σ₀ σ₁ ρ : Angles C} {τ : ℂ} {a b K : ℝ}

def Close (σ ρ : Angles C) (a : ℝ) : Prop := Moves σ ρ (-a) a ∧ Moves ρ σ (-a) a

theorem Close.refl (σ : Angles C) : Close σ σ 0 := ⟨(Moves.of_le le_rfl).mono, (Moves.of_le le_rfl).mono⟩
theorem Close.mono (H : Close σ₀ σ₁ a) (l : a ≤ b) : Close σ₀ σ₁ b := ⟨H.1.mono, H.2.mono⟩
theorem Close.trans (H : Close σ₀ σ₁ a) (K : Close σ₁ ρ b) : Close σ₀ ρ (a + b) := ⟨(H.1.trans K.1).mono, (K.2.trans H.2).mono⟩

theorem Close.of_local {f : ℝ → Angles C} (H : ∀ x, ∀ᶠ y in 𝓝 x, Close (f x) (f y) (K * |y - x|)) : Close (f 0) (f 1) K := by
  obtain ⟨c, hc⟩ := Real.exists_isLUB (s := {x | x ≤ 1 ∧ Close (f 0) (f x) (K * x)}) ⟨0, by simpa using Close.refl _⟩ ⟨1, fun _ h => h.1⟩
  obtain ⟨r, p, H⟩ := Metric.eventually_nhds_iff.1 (H c)
  obtain ⟨x, hx, _, l⟩ := hc.exists_between (sub_lt_self c p)
  have key (y) (u : c ≤ y) (_ : y < c + r) : Close (f 0) (f y) (K * y) := by
    refine ((hx.2.trans (H (y := x) ?_).symm).trans (H ?_)).mono ?_ <;>
      simp only [dist_eq, abs_of_nonpos (sub_nonpos.2 l), abs_of_nonneg (sub_nonneg.2 u)] <;> linarith
  obtain u | u := le_total (c + r / 2) 1
  · linarith [hc.1 ⟨u, key _ (by linarith) (by linarith)⟩]
  · simpa using key 1 (hc.2 fun _ h => h.1) (by linarith)

def weights : Set ℂ := {τ | 0 < τ.im ∨ τ = 1 / 2}

theorem mem_slitPlane (m : τ ∈ weights) : τ ∈ Complex.slitPlane ∧ 1 - τ ∈ Complex.slitPlane := by
  obtain p | rfl := m
  · simp [Complex.mem_slitPlane_iff, p.ne']
  · norm_num [Complex.mem_slitPlane_iff]

theorem arg_one_sub_nonpos (m : τ ∈ weights) : (1 - τ).arg ≤ 0 := by
  obtain p | rfl := m
  · exact (Complex.arg_neg_iff.2 (by simpa)).le
  · exact (Complex.arg_eq_zero_iff.2 (by norm_num)).le

theorem arg_nonneg (m : τ ∈ weights) : 0 ≤ τ.arg := Complex.arg_nonneg_iff.2 (m.elim le_of_lt fun e => by simp [e])

theorem sin_arg_sub (τ : ℂ) : ‖τ‖ * ‖1 - τ‖ * sin (τ.arg - (1 - τ).arg) = τ.im := by
  trans ‖τ‖ * sin τ.arg * (‖1 - τ‖ * cos (1 - τ).arg) - ‖τ‖ * cos τ.arg * (‖1 - τ‖ * sin (1 - τ).arg)
  · rw [sin_sub]; ring
  · simp; ring

theorem arg_sub_lt (m : τ ∈ weights) : τ.arg - (1 - τ).arg < π := by
  obtain p | rfl := m
  · contrapose! p
    rw [← sin_arg_sub, ← sin_sub_two_pi]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [τ.arg_le_pi, (1 - τ).neg_pi_lt_arg]) (by linarith))
  · norm_num [pi_pos]

theorem cos_arg_sub_pos (m : τ ∈ weights) : 0 < cos ((τ.arg - (1 - τ).arg) / 2) :=
  cos_pos_of_mem_Ioo ⟨by linarith [arg_nonneg m, arg_one_sub_nonpos m, pi_pos], by linarith [arg_sub_lt m]⟩

theorem moves_mean (σ₀ σ₁ : Angles C) (m : τ ∈ weights) : Moves (σ₀ + σ₁) ((1 - τ) • σ₀ + τ • σ₁) (1 - τ).arg τ.arg :=
  have := (arg_one_sub_nonpos m).trans (arg_nonneg m)
  have r := Moves.of_le (le_refl (σ₀ + σ₁))
  .add (r.left.smul (1 - τ)).mono (r.right.smul τ).mono

open Classical in
def blend (σ₀ σ₁ : Angles C) (τ : ℂ) : Angles C := if h : ∃ σ ≤ (1 - τ) • σ₀ + τ • σ₁, σ.HasCuts then h.choose else σ₀

variable (H : (σ₀ + σ₁).HasCuts)
include H

theorem blend_spec (m : τ ∈ weights) : blend σ₀ σ₁ τ ≤ (1 - τ) • σ₀ + τ • σ₁ ∧ (blend σ₀ σ₁ τ).HasCuts := by
  have h := H.exists_le (moves_mean σ₀ σ₁ m) (arg_sub_lt m)
  simpa only [blend, h, ↓reduceDIte] using h.choose_spec

theorem blend_le (m : τ ∈ weights) : blend σ₀ σ₁ τ ≤ (1 - τ) • σ₀ + τ • σ₁ := (blend_spec H m).1
theorem blend_cuts (m : τ ∈ weights) : (blend σ₀ σ₁ τ).HasCuts := (blend_spec H m).2
theorem blend_Z (m : τ ∈ weights) (E : C) : (blend σ₀ σ₁ τ).Z E = (1 - τ) * σ₀.Z E + τ * σ₁.Z E := (blend_le H m).1 E
theorem moves_blend (m : τ ∈ weights) : Moves (σ₀ + σ₁) (blend σ₀ σ₁ τ) (1 - τ).arg τ.arg := (moves_mean σ₀ σ₁ m).le (blend_le H m)

theorem mass_le_blend (m : τ ∈ weights) : ∃ M > 0, ∀ E, (σ₀ + σ₁).mass E ≤ M * (blend σ₀ σ₁ τ).mass E := by
  have := cos_arg_sub_pos m
  have := Complex.slitPlane_ne_zero (mem_slitPlane m).1
  have := Complex.slitPlane_ne_zero (mem_slitPlane m).2
  refine ⟨(cos ((τ.arg - (1 - τ).arg) / 2) * min ‖1 - τ‖ ‖τ‖)⁻¹, by positivity, fun E => (le_inv_mul_iff₀ (by positivity)).2 ?_⟩
  grw [← H.cos_mul_mass_le (blend_le H m) (abs_lt.2 ⟨by linarith [arg_nonneg m, arg_one_sub_nonpos m, pi_pos], arg_sub_lt m⟩)]
  rw [add_mass, mul_assoc, mul_add (min _ _)]
  gcongr <;> simp [mass_nonneg]

theorem blend_moves (m : τ ∈ weights) : Moves (blend σ₀ σ₁ τ) (σ₀ + σ₁) (-τ.arg) (-(1 - τ).arg) :=
  (moves_blend H m).symm H (arg_sub_lt m) (mass_le_blend H m).choose_spec.2

theorem blend_local (m : τ ∈ weights) (p : 0 < K) (l : ∀ E, ‖σ₀.Z E - σ₁.Z E‖ ≤ K * (blend σ₀ σ₁ τ).mass E) :
    ∀ᶠ z in 𝓝 τ, z ∈ weights → Close (blend σ₀ σ₁ τ) (blend σ₀ σ₁ z) (2 * K * ‖z - τ‖) := by
  obtain ⟨s, q, e⟩ : ∃ s > 0, τ.arg - (1 - τ).arg + 2 * s = π := ⟨(π - (τ.arg - (1 - τ).arg)) / 2, by linarith [arg_sub_lt m], by ring⟩
  have := (arg_one_sub_nonpos m).trans (arg_nonneg m)
  filter_upwards [(Complex.continuousAt_arg (mem_slitPlane m).1).eventually_lt_const (lt_add_of_pos_right _ q),
    ((Complex.continuousAt_arg (mem_slitPlane m).2).comp' (f := fun z => 1 - z) (by fun_prop)).eventually_const_lt (sub_lt_self _ q),
    (Continuous.tendsto' (f := fun z => 2 * K * ‖z - τ‖) (by fun_prop) τ 0 (by simp)).eventually_lt_const q] with z _ _ _ n
  obtain rfl | ne := eq_or_ne z τ
  · simpa using Close.refl _
  rw [← sub_ne_zero] at ne
  have c : Close (blend σ₀ σ₁ τ) (blend σ₀ σ₁ z) (π - s) :=
    ⟨((blend_moves H m).trans (moves_blend H n)).mono, ((blend_moves H n).trans (moves_blend H m)).mono⟩
  have i : 2 * K * ‖z - τ‖ ∈ Ioo 0 (π / 2) := ⟨by positivity, by linarith⟩
  have h := (blend_cuts H m).moves (δ := 2 / 4 * (2 * K * ‖z - τ‖)) c.1 c.2 i (by linarith)
    (lt_of_le_of_lt (by gcongr; exact pi_le_four) (mul_lt_sin i.1 i.2)) fun E => by
      have : (blend σ₀ σ₁ τ).Z E - (blend σ₀ σ₁ z).Z E = (z - τ) * (σ₀.Z E - σ₁.Z E) := by rw [blend_Z H m, blend_Z H n]; ring
      grw [this, norm_mul, l]; linarith
  exact ⟨(h.symm (blend_cuts H n) (by linarith) c.1.mass_le.choose_spec.2).mono, h⟩

theorem blend_continuous (m : τ ∈ weights) {η : ℝ} (p : 0 < η) :
    ∀ᶠ z in 𝓝[weights] τ, Moves (blend σ₀ σ₁ τ) (blend σ₀ σ₁ z) (-η) η ∧ Moves (blend σ₀ σ₁ z) (blend σ₀ σ₁ τ) (-η) η := by
  obtain ⟨K, q, l⟩ := mass_le_blend H m
  rw [eventually_nhdsWithin_iff]
  filter_upwards [blend_local H m q fun E => by grw [norm_sub_le, norm_Z_le_mass, norm_Z_le_mass, ← l, add_mass],
    (Continuous.tendsto' (f := fun z => 2 * K * ‖z - τ‖) (by fun_prop) τ 0 (by simp)).eventually_le_const p] with z h u n using (h n).mono u

theorem norm_sub_le_blend (p : 0 < τ.im) (E : C) : ‖σ₀.Z E - σ₁.Z E‖ ≤ 3 / τ.im * (blend σ₀ σ₁ τ).mass E := by
  have m : τ ∈ weights := .inl p
  have := cos_arg_sub_pos m
  have := σ₀.mass_nonneg E
  have := (blend σ₀ σ₁ τ).mass_nonneg E
  have l := H.cos_mul_mass_le (blend_le H m) (abs_lt.2 ⟨by linarith [arg_nonneg m, arg_one_sub_nonpos m, pi_pos], arg_sub_lt m⟩) E
  have s := sin_two_mul ((τ.arg - (1 - τ).arg) / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at s
  generalize (τ.arg - (1 - τ).arg) / 2 = φ at *
  have v : τ.im ≤ ‖τ‖ * ‖1 - τ‖ * (2 * 1 * cos φ) := by grw [← sin_arg_sub, s, sin_le_one]
  have z : ‖τ‖ * ‖σ₀.Z E - σ₁.Z E‖ ≤ σ₀.mass E + (blend σ₀ σ₁ τ).mass E := by
    grw [← norm_Z_le_mass, ← norm_Z_le_mass, ← norm_sub_le, ← norm_mul, blend_Z H m]
    exact le_of_eq (congrArg _ (by ring))
  rw [div_mul_eq_mul_div, le_div_iff₀ p]
  refine le_of_mul_le_mul_left ?_ (p.trans_le τ.im_le_norm)
  linear_combination τ.im * z + σ₀.mass E * v + 2 * ‖τ‖ * l + (blend σ₀ σ₁ τ).mass E * τ.im_le_norm + 2 * ‖τ‖ ^ 2 * cos φ * σ₁.mass_nonneg E

theorem blend_turn {v : ℝ} (l : 1 ≤ v) :
    Moves (blend σ₀ σ₁ (v * Complex.I)) (blend σ₀ σ₁ (v * Complex.I + 1)) (-(10 / v)) (10 / v) ∧
      Moves (blend σ₀ σ₁ (v * Complex.I + 1)) (blend σ₀ σ₁ (v * Complex.I)) (-(10 / v)) (10 / v) := by
  have p (x : ℝ) : 0 < (v * Complex.I + x).im := by simp; positivity
  have := Close.of_local (f := fun x => blend σ₀ σ₁ (v * Complex.I + x)) (K := 2 * (3 / v)) fun x => by
    filter_upwards [(Continuous.tendsto (f := fun y : ℝ => v * Complex.I + y) (by fun_prop) x).eventually
      (blend_local H (.inl (p x)) (div_pos three_pos (p x)) (norm_sub_le_blend H (p x)))] with y h
    simpa [← Complex.ofReal_sub] using h (.inl (p y))
  simpa [Close] using this.mono (b := 10 / v) (by rw [mul_div]; gcongr; norm_num)

end SteinbergRankThree.Picard.Slices.Angles
