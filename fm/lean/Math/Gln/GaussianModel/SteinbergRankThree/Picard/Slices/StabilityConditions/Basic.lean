import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.StabilityConditions.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Group.Integral

noncomputable section

namespace SteinbergRankThree.Picard.Slices
open Filter Real Set Triangles MeasureTheory

variable {C : Type*} [Triangles C] {A B E P Q : C}

namespace Triangles

theorem Tri.next (T : Tri A E Q) : Tri E Q (shift A) := rotate.1 T
theorem Tri.prev (T : Tri A E Q) : Tri (shift.symm Q) A E := rotate.2 (by simpa using T)
theorem tri_shift : Tri (shift A) (shift E) (shift Q) ↔ Tri A E Q := (rotate.trans (rotate.trans rotate)).symm

theorem coassoc {R : C} (S : Tri A E R) (T : Tri P R Q) : ∃ B, Tri A B P ∧ Tri B E Q := by
  obtain ⟨X, U, V⟩ := assoc S.next T.next
  obtain ⟨B, rfl⟩ := shift.surjective X
  exact ⟨B, tri_shift.1 V, rotate.2 U⟩

end Triangles

namespace Angles

variable (σ : Angles C) (θ : ℝ) (E : C)

def lin : ℝ := sin θ * (σ.Z E).re - cos θ * (σ.Z E).im

theorem Z_zero : σ.Z zero = 0 := by linear_combination -σ.Z_add (tri_zero zero)
theorem Z_shift : σ.Z (shift E) = -σ.Z E := by linear_combination -σ.Z_add (tri_zero E).next - σ.Z_add (tri_zero E).next.next
theorem lin_add_pi : σ.lin (θ + π) E = -σ.lin θ E := by rw [lin, lin, sin_add_pi, cos_add_pi]; ring
theorem lin_sub_pi : σ.lin (θ - π) E = -σ.lin θ E := by rw [lin, lin, sin_sub_pi, cos_sub_pi]; ring
theorem lin_shift : σ.lin θ (shift E) = -σ.lin θ E := by rw [lin, lin, Z_shift, Complex.neg_re, Complex.neg_im]; ring

theorem lin_three (a b c : ℝ) : sin (c - a) * σ.lin b E = sin (c - b) * σ.lin a E + sin (b - a) * σ.lin c E := by
  simp only [lin, sin_sub]; ring

theorem lin_eq : σ.lin θ E = ‖σ.Z E‖ * sin (θ - (σ.Z E).arg) := by
  rw [lin, sin_sub, ← Complex.norm_mul_cos_arg, ← Complex.norm_mul_sin_arg]; ring

theorem abs_lin_sub_le (ρ : Angles C) : |σ.lin θ E - ρ.lin θ E| ≤ ‖σ.Z E - ρ.Z E‖ := by
  have : σ.lin θ E - ρ.lin θ E = ‖σ.Z E - ρ.Z E‖ * sin (θ - (σ.Z E - ρ.Z E).arg) := by
    have p := (σ.Z E - ρ.Z E).norm_mul_cos_arg.trans (Complex.sub_re _ _)
    have q := (σ.Z E - ρ.Z E).norm_mul_sin_arg.trans (Complex.sub_im _ _)
    rw [lin, lin, sin_sub]; linear_combination cos θ * q - sin θ * p
  grw [this, abs_mul, abs_sin_le_one, abs_norm, mul_one]

theorem convex' {x y : ℝ} (p : 0 ≤ x) (q : 0 ≤ y) (l : x + y ≤ π) : sin (x + y) * σ.χ θ E ≤ sin y * σ.χ (θ - x) E + sin x * σ.χ (θ + y) E := by
  simpa [add_comm x] using σ.convex E (a := θ - x) (b := θ) (c := θ + y) (by linarith) (by linarith) (by linarith)

theorem h_nonneg : 0 ≤ σ.h θ E := by
  simpa [h, add_assoc] using σ.convex' (θ + π / 2) E pi_div_two_pos.le pi_div_two_pos.le (add_halves π).le

theorem convex_h {a b c : ℝ} (p : a ≤ b) (q : b ≤ c) (r : c ≤ a + π) :
    sin (c - a) * σ.h b E ≤ sin (c - b) * σ.h a E + sin (b - a) * σ.h c E := by
  simp only [h, ← χ_shift]; linarith [σ.convex E p q r, σ.convex (shift E) p q r]

theorem abs_χ_sub_le_of {K t : ℝ} (l : |σ.χ (θ - π / 2) E| ≤ K) (m : |σ.χ θ E| ≤ K) (r : |σ.χ (θ + π / 2) E| ≤ K) (s : |t - θ| ≤ π / 2) :
    |σ.χ t E - σ.χ θ E| ≤ 2 * K * |t - θ| := by
  have := pi_div_two_pos.le
  have k := (abs_nonneg _).trans m
  obtain ⟨d, e⟩ : ∃ d, |t - θ| = d := ⟨_, rfl⟩
  have p : 0 ≤ d := e ▸ abs_nonneg _
  rw [e] at s ⊢
  have n : 0 ≤ sin d := sin_nonneg_of_nonneg_of_le_pi p (by linarith)
  have l := mul_le_mul_of_nonneg_left (le_of_abs_le l) n
  have r := mul_le_mul_of_nonneg_left (le_of_abs_le r) n
  have c : |(cos d - 1) * σ.χ θ E| ≤ d * K := by
    grw [abs_mul, m, ← cos_zero, abs_cos_sub_cos_le, sub_zero, abs_of_nonneg p]
  have u := mul_le_mul_of_nonneg_right (sin_le p) k
  rw [abs_le] at c ⊢
  obtain e | e := (abs_eq p).1 e
  · obtain rfl : t = θ + d := by linarith
    have x := σ.convex' θ E this p (by linarith)
    have y := σ.convex' (θ + d) E p (sub_nonneg.2 s) (by linarith)
    simp [sin_add, sin_sub] at x y
    constructor <;> linarith [c.1, c.2]
  · obtain rfl : t = θ - d := by linarith
    have x := σ.convex' θ E p this (by linarith)
    have y := σ.convex' (θ - d) E (sub_nonneg.2 s) p (by linarith)
    simp [sin_add, sin_sub] at x y
    constructor <;> linarith [c.1, c.2]

theorem continuous_χ : Continuous (σ.χ · E) := continuous_iff_continuousAt.2 fun θ =>
  continuousAt_of_locally_lipschitz pi_div_two_pos (2 * (|σ.χ (θ - π / 2) E| ⊔ |σ.χ θ E| ⊔ |σ.χ (θ + π / 2) E|)) fun _ s =>
    σ.abs_χ_sub_le_of θ E (by simp) (by simp) (by simp) s.le

theorem continuous_h : Continuous (σ.h · E) := (σ.continuous_χ E).add ((σ.continuous_χ E).comp (continuous_add_const π))

theorem h_atBot : ∀ᶠ θ in atBot, σ.h θ E = 0 := by
  filter_upwards [σ.χ_atBot E, σ.χ_atBot (shift E)] with θ p q
  rw [h, ← χ_shift, p, q, add_zero]

theorem h_atTop : ∀ᶠ θ in atTop, σ.h θ E = 0 := by
  filter_upwards [σ.χ_atTop E, σ.χ_atTop (shift E)] with θ p q
  rw [h, ← χ_shift, p, q, ← lin, ← lin, lin_shift, add_neg_cancel]

theorem integrable_h : Integrable (σ.h · E) := (σ.continuous_h E).integrable_of_hasCompactSupport <| by
  rw [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact, cocompact_eq_atBot_atTop]
  exact ⟨σ.h_atBot E, σ.h_atTop E⟩

theorem above_atTop : ∀ᶠ θ in atTop, σ.above θ E = 0 :=
  (eventually_forall_ge_atTop.2 (σ.h_atTop E)).mono fun _ p => setIntegral_eq_zero_of_forall_eq_zero fun t l => p t (le_of_lt l)

theorem below_atBot : ∀ᶠ θ in atBot, σ.below θ E = 0 :=
  (eventually_forall_le_atBot.2 (σ.h_atBot E)).mono fun _ p =>
    setIntegral_eq_zero_of_forall_eq_zero fun t l => p t (by linarith [mem_Iio.1 l, pi_pos])

theorem mass_nonneg : 0 ≤ σ.mass E := div_nonneg (integral_nonneg (σ.h_nonneg · E)) two_pos.le
theorem above_nonneg : 0 ≤ σ.above θ E := integral_nonneg (σ.h_nonneg · E)
theorem below_nonneg : 0 ≤ σ.below θ E := integral_nonneg (σ.h_nonneg · E)
theorem mass_zero : σ.mass zero = 0 := by simp [mass, h, χ_zero]
theorem h_shift : σ.h θ (shift E) = σ.h (θ + π) E := by simp only [h, χ_shift]
theorem mass_shift : σ.mass (shift E) = σ.mass E := by simp only [mass, h_shift, integral_add_right_eq_self (σ.h · E)]

theorem above_add_below : σ.above θ E + σ.below (θ + π) E = 2 * σ.mass E := by
  rw [above, below, mass, add_sub_cancel_right, ← integral_Iic_eq_integral_Iio, ← compl_Ioi,
    integral_add_compl measurableSet_Ioi (σ.integrable_h E)]
  ring

theorem above_shift : σ.above θ (shift E) = σ.above (θ + π) E := by
  simp only [above, h_shift]
  rw [← (measurePreserving_add_right volume π).setIntegral_preimage_emb (measurableEmbedding_addRight _) (σ.h · E)]
  simp

theorem below_shift : σ.below θ (shift E) = σ.below (θ + π) E := by
  have := σ.above_add_below (θ - π) (shift E)
  rw [above_shift, mass_shift, sub_add_cancel] at this
  linarith [σ.above_add_below θ E]

theorem χ_unshift : σ.χ θ (shift.symm E) = σ.χ (θ - π) E := by simpa using (σ.χ_shift (θ - π) (shift.symm E)).symm
theorem h_unshift : σ.h θ (shift.symm E) = σ.h (θ - π) E := by simpa using (σ.h_shift (θ - π) (shift.symm E)).symm
theorem mass_unshift : σ.mass (shift.symm E) = σ.mass E := by simpa using (σ.mass_shift (shift.symm E)).symm
theorem above_unshift : σ.above θ (shift.symm E) = σ.above (θ - π) E := by simpa using (σ.above_shift (θ - π) (shift.symm E)).symm
theorem below_unshift : σ.below θ (shift.symm E) = σ.below (θ - π) E := by simpa using (σ.below_shift (θ - π) (shift.symm E)).symm

theorem above_anti : Antitone (σ.above · E) := fun _ _ l =>
  setIntegral_mono_set (σ.integrable_h E).integrableOn (.of_forall (σ.h_nonneg · E)) (Ioi_subset_Ioi l).eventuallyLE

theorem below_mono : Monotone (σ.below · E) := fun _ _ l =>
  setIntegral_mono_set (σ.integrable_h E).integrableOn (.of_forall (σ.h_nonneg · E)) (Iio_subset_Iio (sub_le_sub_right l _)).eventuallyLE

theorem above_le_mass : σ.above θ E ≤ 2 * σ.mass E := by linarith [σ.above_add_below θ E, σ.below_nonneg (θ + π) E]

theorem below_le_mass : σ.below θ E ≤ 2 * σ.mass E := by
  simpa [← σ.above_add_below (θ - π) E] using σ.above_nonneg (θ - π) E

theorem above_sub_above (t : ℝ) : σ.above θ E - σ.above t E = ∫ s in θ..t, σ.h s E :=
  intervalIntegral.integral_Ioi_sub_Ioi' (σ.integrable_h E).integrableOn (σ.integrable_h E).integrableOn

variable {E}

theorem lin_add (T : Tri A E Q) (θ : ℝ) : σ.lin θ E = σ.lin θ A + σ.lin θ Q := by
  simp only [lin, σ.Z_add T, Complex.add_re, Complex.add_im]; ring

theorem h_le (T : Tri A E Q) (θ : ℝ) : σ.h θ E ≤ σ.h θ A + σ.h θ Q := by
  unfold h; linarith [σ.χ_le T θ, σ.χ_le T (θ + π)]

theorem integral_h_le (T : Tri A E Q) (s : Set ℝ) : ∫ t in s, σ.h t E ≤ (∫ t in s, σ.h t A) + ∫ t in s, σ.h t Q := by
  rw [← integral_add (σ.integrable_h A).integrableOn (σ.integrable_h Q).integrableOn]
  exact integral_mono (σ.integrable_h E).integrableOn ((σ.integrable_h A).add (σ.integrable_h Q)).integrableOn (σ.h_le T)

theorem above_le (T : Tri A E Q) (θ : ℝ) : σ.above θ E ≤ σ.above θ A + σ.above θ Q := σ.integral_h_le T _
theorem below_le (T : Tri A E Q) (θ : ℝ) : σ.below θ E ≤ σ.below θ A + σ.below θ Q := σ.integral_h_le T _

theorem mass_le (T : Tri A E Q) : σ.mass E ≤ σ.mass A + σ.mass Q := by
  linarith [σ.above_le T 0, σ.below_le T (0 + π), σ.above_add_below 0 A, σ.above_add_below 0 E, σ.above_add_below 0 Q]

theorem lin_le (T : Tri A E Q) (θ : ℝ) : σ.lin θ A ≤ σ.χ θ E + |σ.χ (θ + π) A - σ.lin (θ + π) A| + |σ.χ (θ - π) Q| := by
  have : 0 ≤ σ.χ θ A + σ.χ (θ + π) A := σ.h_nonneg θ A
  linarith [σ.χ_le T.prev θ, σ.χ_unshift θ Q, σ.lin_add_pi θ A, le_abs_self (σ.χ (θ - π) Q), le_abs_self (σ.χ (θ + π) A - σ.lin (θ + π) A)]

end Angles

end SteinbergRankThree.Picard.Slices
