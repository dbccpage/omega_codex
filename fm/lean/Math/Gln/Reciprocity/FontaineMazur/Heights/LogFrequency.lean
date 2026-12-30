import Gln.Reciprocity.FontaineMazur.Heights.Divisor
import Gln.Reciprocity.FontaineMazur.WeilPairing.Defs

open Set Filter Topology MeasureTheory Real
noncomputable section
namespace FontaineMazurTheory.Heights

variable {D E : ℝ → ℝ} {μ : ℝ}

def ofLog (D : ℝ → ℝ) (μ : ℝ) : ℝ := if 0 < μ then D (log μ) else 0

@[simp] theorem ofLog_exp (D : ℝ → ℝ) (u : ℝ) : ofLog D (exp u) = D u := by simp [ofLog, exp_pos]

theorem ofLog_map₂ (f : ℝ → ℝ → ℝ) (zero : f 0 0 = 0) (D E : ℝ → ℝ) :
    ofLog (fun u => f (D u) (E u)) = fun μ => f (ofLog D μ) (ofLog E μ) := by
  funext μ; unfold ofLog; split_ifs <;> simp [zero]

@[simp] theorem ofLog_zero : ofLog 0 = 0 := funext fun _ => ite_self _

theorem ofLog_add (D E : ℝ → ℝ) : ofLog (D + E) = ofLog D + ofLog E := ofLog_map₂ _ (add_zero 0) D E

theorem ofLog_smul (c : ℝ) (D : ℝ → ℝ) : ofLog (c • D) = c • ofLog D :=
  ofLog_map₂ (fun x _ => c * x) (mul_zero c) D D

theorem ofLog_sup (D E : ℝ → ℝ) : ofLog (D ⊔ E) = ofLog D ⊔ ofLog E := ofLog_map₂ _ (max_self 0) D E

theorem ofLog_inf (D E : ℝ → ℝ) : ofLog (D ⊓ E) = ofLog D ⊓ ofLog E := ofLog_map₂ _ (min_self 0) D E

theorem ofLog_mono (h : D ≤ E) (μ : ℝ) : ofLog D μ ≤ ofLog E μ := by
  unfold ofLog; split_ifs; exacts [h _, le_rfl]

theorem ofLog_nonneg (h : 0 ≤ D) (μ : ℝ) : 0 ≤ ofLog D μ := by simpa using ofLog_mono h μ

theorem measurable_ofLog (h : Measurable D) : Measurable (ofLog D) :=
  .ite measurableSet_Ioi (h.comp measurable_log) measurable_const

theorem exists_of_ofLog_ne_zero (h : ofLog D μ ≠ 0) : ∃ u, μ = exp u ∧ D u ≠ 0 :=
  have ⟨pos, ne⟩ := ite_ne_right_iff.1 h
  ⟨_, (exp_log pos).symm, ne⟩

theorem integral_image_exp {s : Set ℝ} (hs : MeasurableSet s) (f : ℝ → ℝ) :
    ∫ μ in exp '' s, f μ = ∫ u in s, exp u * f (exp u) := by
  simpa using integral_image_eq_integral_abs_deriv_smul hs (fun u _ => (hasDerivAt_exp u).hasDerivWithinAt)
    exp_injective.injOn f

theorem integral_Ioi_eq_exp (f : ℝ → ℝ) : ∫ μ in Ioi 0, f μ = ∫ u, exp u * f (exp u) := by
  simpa using integral_image_exp .univ f

@[simp] theorem deg_ofLog (D : ℝ → ℝ) : deg (ofLog D) = Weil.deg D := by
  simp only [deg, Weil.deg, integral_Ioi_eq_exp, ofLog_exp, mul_div_cancel₀ _ (exp_ne_zero _)]

@[simp] theorem wt_ofLog (D : ℝ → ℝ) : wt (ofLog D) = Weil.wt D := by
  simp only [wt, Weil.wt, integral_Ioi_eq_exp, ofLog_exp]

theorem exists_isDivisor_of_le {a : ℝ → ℝ} {A B : ℝ} (meas : Measurable a) (nonneg : ∀ μ, 0 ≤ a μ)
    (le : ∀ μ > 0, a μ ≤ A * μ) (support : ∀ μ, a μ ≠ 0 → μ ∈ Ioc 0 B) : ∃ C, IsDivisor C a :=
  ⟨max A B, meas, nonneg, fun μ pos => (le μ pos).trans (by gcongr; exact le_max_left ..),
    fun μ ne => Ioc_subset_Ioc_right (le_max_right ..) (support μ ne)⟩

end FontaineMazurTheory.Heights
