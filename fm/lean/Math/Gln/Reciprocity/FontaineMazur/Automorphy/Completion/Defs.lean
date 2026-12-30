import Gln.Reciprocity.FontaineMazur.Automorphy.Completion.PlaceMeasure

noncomputable section

open MeasureTheory Complex Set Filter Topology

namespace FontaineMazurTheory.Automorphy.Completion

def laplace (B : ℝ → ℂ) (s : ℂ) : ℂ := ∫ u : ℝ, (exp (-2 * u) - exp (-s * u)) * B u ∂placeMeasure

structure Converges (B : ℝ → ℂ) (σ : ℝ) : Prop where
  le : σ ≤ 2
  measurable : Measurable B
  integrable : Integrable (fun u => u * Real.exp (-σ * u) * ‖B u‖) placeMeasure

structure IsCompletion (B : ℝ → ℂ) (c : ℝ) (m : ℕ) : Prop where
  measurable : Measurable B
  bounded : ∃ C, ∀ u, ‖B u‖ ≤ C
  zeros : ∃ (ι : Type) (ρ : ι → ℂ), (∀ i, (ρ i).re = 1 / 2) ∧ HasSum (fun i => ‖(2 - ρ i)⁻¹‖ ^ 2) (c / 3 + m) ∧
    ∀ s, 1 < s.re → HasSum (fun i => (s - ρ i)⁻¹ - (2 - ρ i)⁻¹) (m * (s⁻¹ + (s - 1)⁻¹ - 3 / 2) + laplace B s)

structure HasPhase (B : ℝ → ℂ) (θ : ℝ → ℝ) : Prop where
  converges : Converges B 2
  continues : ∃ F : ℂ → ℂ, Meromorphic F ∧ F =ᶠ[comap re atTop] laplace B ∧ ∀ᵐ t : ℝ, (F (1 / 2 + t * I)).re = θ t

variable {B B' : ℝ → ℂ} {σ τ u C : ℝ} {s s' : ℂ}

theorem norm_cexp_le (hu : 0 ≤ u) (hs : σ ≤ s.re) : ‖exp (-s * u)‖ ≤ Real.exp (-σ * u) := by
  simpa [norm_exp] using mul_le_mul_of_nonneg_right hs hu

theorem hasDerivAt_cexp_neg_mul (u s : ℂ) : HasDerivAt (fun s => exp (-s * u)) (-u * exp (-s * u)) s :=
  ((hasDerivAt_neg' s).mul_const u).cexp.congr_deriv (by ring)

theorem norm_cexp_sub_le (hu : 0 ≤ u) (hs : σ ≤ s.re) (hs' : σ ≤ s'.re) :
    ‖exp (-s * u) - exp (-s' * u)‖ ≤ ‖s - s'‖ * (u * Real.exp (-σ * u)) :=
  ((convex_halfSpace_re_ge σ).norm_image_sub_le_of_norm_hasDerivWithin_le (fun z _ => (hasDerivAt_cexp_neg_mul u z).hasDerivWithinAt)
    (fun z hz => by grw [norm_mul, norm_neg, Complex.norm_of_nonneg hu, norm_cexp_le hu hz]) hs' hs).trans_eq (mul_comm ..)

@[simp] theorem laplace_two (B : ℝ → ℂ) : laplace B 2 = 0 := by simp [laplace]

theorem laplace_congr (h : B =ᵐ[placeMeasure] B') : laplace B = laplace B' :=
  funext fun _ => integral_congr_ae (h.mono fun _ h => by simp only [h])

namespace Converges

theorem of_le (le : σ ≤ 2) (hB : Measurable B) {g : ℝ → ℝ} (hg : Integrable g placeMeasure)
    (h : ∀ u > 0, u * Real.exp (-σ * u) * ‖B u‖ ≤ g u) : Converges B σ :=
  ⟨le, hB, hg.mono' (Measurable.aestronglyMeasurable (by fun_prop))
    (ae_pos.mono fun u hu => (Real.norm_of_nonneg (by positivity)).trans_le (h u hu))⟩

theorem of_bounded (hB : Measurable B) (hC : ∀ u, ‖B u‖ ≤ C) (hσ : 1 < σ) (le : σ ≤ 2) : Converges B σ :=
  of_le le hB ((integrable_place hσ).mul_const C) fun u hu => by grw [hC]

theorem mono (h : Converges B σ) (hτ : σ ≤ τ) (le : τ ≤ 2) : Converges B τ :=
  of_le le h.2 h.3 fun u hu => by gcongr

theorem sub (h : Converges B σ) (h' : Converges B' σ) : Converges (B - B') σ :=
  of_le h.1 (h.2.sub h'.2) (h.3.add h'.3) fun u hu => by grw [Pi.sub_apply, norm_sub_le, mul_add]; rfl

theorem integrable_sub (h : Converges B σ) (hs : σ ≤ s.re) (hs' : σ ≤ s'.re) :
    Integrable (fun u : ℝ => (exp (-s * u) - exp (-s' * u)) * B u) placeMeasure :=
  have := h.2
  (h.3.const_mul ‖s - s'‖).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    (ae_pos.mono fun u hu => by grw [norm_mul, norm_cexp_sub_le hu.le hs hs', mul_assoc])

theorem laplace_sub (h : Converges B σ) (h' : Converges B' σ) (hs : σ ≤ s.re) :
    laplace (B - B') s = laplace B s - laplace B' s := by
  simp only [laplace, Pi.sub_apply, mul_sub]
  exact integral_sub (h.integrable_sub (s := 2) h.1 hs) (h'.integrable_sub (s := 2) h.1 hs)

theorem differentiableOn (h : Converges B σ) : DifferentiableOn ℂ (laplace B) {s | σ < s.re} := fun s hs => by
  have := h.2
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s (u : ℝ) => (exp (-2 * u) - exp (-s * u)) * B u)
    (F' := fun s u => -(-u * exp (-s * u)) * B u) ((isOpen_lt continuous_const continuous_re).mem_nhds hs)
    (.of_forall fun _ => Measurable.aestronglyMeasurable (by fun_prop)) (h.integrable_sub (s := 2) h.1 (le_of_lt hs))
    (Measurable.aestronglyMeasurable (by fun_prop)) (ae_pos.mono fun u hu z hz => ?_) h.3
    (.of_forall fun u z _ => ((hasDerivAt_cexp_neg_mul u z).const_sub _).mul_const _)).2.differentiableAt.differentiableWithinAt
  grw [norm_mul, norm_neg, norm_mul, norm_neg, Complex.norm_of_nonneg hu.le, norm_cexp_le hu.le (le_of_lt hz)]

end Converges

theorem IsCompletion.converges {c : ℝ} {m : ℕ} (h : IsCompletion B c m) (hσ : 1 < σ) (le : σ ≤ 2) : Converges B σ :=
  .of_bounded h.1 h.2.choose_spec hσ le

end FontaineMazurTheory.Automorphy.Completion
