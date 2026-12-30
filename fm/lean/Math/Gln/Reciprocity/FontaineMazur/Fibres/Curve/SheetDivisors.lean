import Gln.Reciprocity.FontaineMazur.Fibres.ConductorBound
import Gln.Reciprocity.FontaineMazur.Cover.Curve
import Gln.Reciprocity.FontaineMazur.Cover.SheetGroup
import Gln.Reciprocity.FontaineMazur.WeilPairing.SmoothFunctions.Plateau

noncomputable section

open MeasureTheory Real Set

namespace FontaineMazurTheory.Fibres

open Cover

variable {K : Type} {f g : ℝ → ℝ} {κ : K} {x : Pt K} {D D' : Pt K → ℝ}

theorem sheetIndicator₂_of_eq (h : x.sheet = κ) : sheetIndicator₂ κ f x = f x.u := if_pos h

theorem sheetIndicator₂_of_ne (h : x.sheet ≠ κ) : sheetIndicator₂ κ f x = 0 := if_neg h

@[simp] theorem sheetIndicator₂_zero (κ : K) : sheetIndicator₂ κ 0 = 0 := by ext; simp [sheetIndicator₂]

theorem sheetIndicator₂_smul (κ : K) (s : ℝ) (f : ℝ → ℝ) : sheetIndicator₂ κ (s • f) = s • sheetIndicator₂ κ f := by
  ext; simp [sheetIndicator₂]

theorem sheetIndicator₂_mono (h : f ≤ g) (κ : K) : sheetIndicator₂ κ f ≤ sheetIndicator₂ κ g := fun x => by
  unfold sheetIndicator₂; split_ifs; exacts [h _, le_rfl]

theorem sheetIndicator₂_le_base (h : 0 ≤ f) (κ : K) : sheetIndicator₂ κ f ≤ base f := fun x => by
  unfold sheetIndicator₂; split_ifs; exacts [le_rfl, h _]

theorem of_sheetIndicator₂_ne_zero (h : sheetIndicator₂ κ f x ≠ 0) : x.sheet = κ ∧ f x.u ≠ 0 := by
  simpa [sheetIndicator₂] using h

theorem sheetIndicator₂_eq_mul (κ : K) (f : ℝ → ℝ) :
    sheetIndicator₂ κ f = fun x => f x.u * ({κ} : Set K).indicator 1 x.sheet := by
  ext x; by_cases h : x.sheet = κ <;> simp [sheetIndicator₂, h]

variable [Group K] [SheetGroup K]

theorem divisor_add (h : IsDivisor D) (h' : IsDivisor D') : IsDivisor (D + D') :=
  ⟨add_nonneg h.1 h'.1, h.2.add h'.2⟩

theorem divisor_sup (h : IsDivisor D) (h' : IsDivisor D') : IsDivisor (D ⊔ D') :=
  ⟨h.1.trans le_sup_left, h.2.sup h'.2⟩

theorem divisor_left (h : IsDivisor D) (y : Pt K) : IsDivisor (left y D) :=
  ⟨fun x => h.1 (y⁻¹ * x), h.2.comp_mul_left y⁻¹⟩

theorem divisor_base (h0 : 0 ≤ f) (h : Integrable f) : IsDivisor (base f : Pt K → ℝ) :=
  ⟨fun _ => h0 _, Pt.integrable_iff.2 (h.comp_fst volume)⟩

theorem divisor_sheetIndicator₂ (h0 : 0 ≤ f) (h : Integrable f) (κ : K) : IsDivisor (sheetIndicator₂ κ f) := by
  refine ⟨sheetIndicator₂_zero κ ▸ sheetIndicator₂_mono h0 κ, Pt.integrable_iff.2 ?_⟩
  rw [sheetIndicator₂_eq_mul]
  exact h.mul_prod ((integrable_const (1 : ℝ)).indicator (measurableSet_singleton κ))

theorem degree_add (h : IsDivisor D) (h' : IsDivisor D') : deg (D + D') = deg D + deg D' :=
  integral_add h.2 h'.2

theorem degree_base (f : ℝ → ℝ) : deg (base f : Pt K → ℝ) = Weil.deg f := by
  simpa [deg, base, Weil.deg] using Pt.integral_mul (K := K) f 1

variable [Fintype K]

theorem degree_sheetIndicator₂ (κ : K) (f : ℝ → ℝ) : deg (sheetIndicator₂ κ f) = Weil.deg f / Fintype.card K := by
  rw [deg, sheetIndicator₂_eq_mul, Pt.integral_mul, integral_indicator_one (measurableSet_singleton κ),
    SheetGroup.volume_real_singleton]
  rfl

theorem test_base (h : Weil.IsTest f) : IsTest (base f : Pt K → ℝ) := isTest_iff_of_finite.2 fun _ => h

theorem test_sheetIndicator₂ (h : Weil.IsTest f) (κ : K) : IsTest (sheetIndicator₂ κ f) := isTest_iff_of_finite.2 fun k => by
  by_cases e : k = κ <;> simp only [sheetIndicator₂, e, if_true, if_false]
  exacts [h, .zero]

theorem test_add (h : IsTest D) (h' : IsTest D') : IsTest (D + D') :=
  isTest_iff_of_finite.2 fun k => (isTest_iff_of_finite.1 h k).add (isTest_iff_of_finite.1 h' k)

theorem test_left (h : IsTest D) (y : Pt K) : IsTest (left y D) := isTest_iff_of_finite.2 fun k => by
  convert (isTest_iff_of_finite.1 h (y.sheet⁻¹ * k)).comp_add (-y.u) using 2 with u
  exact congrArg D (Pt.ext (add_comm _ _) rfl)

def plateauFunction (θ u r : ℝ) : ℝ → ℝ := Weil.plateau (θ ^ 2) (u - r - θ ^ 2) (u + r)

variable {θ u r v : ℝ}

theorem isTest_plateauFunction (pos : 0 < θ) (u r : ℝ) : Weil.IsTest (plateauFunction θ u r) := Weil.isTest_plateau (by positivity) ..

theorem plateauFunction_nonneg (pos : 0 < θ) (hr : 0 ≤ r) (u : ℝ) : 0 ≤ plateauFunction θ u r :=
  Weil.plateau_nonneg (by positivity) (by nlinarith)

theorem plateauFunction_le_one (θ u r v : ℝ) : plateauFunction θ u r v ≤ 1 := Weil.plateau_le_one ..

theorem plateauFunction_eq_one (pos : 0 < θ) (h : |v - u| ≤ r) : plateauFunction θ u r v = 1 :=
  Weil.plateau_eq_one (by positivity) (by linarith [(abs_le.1 h).1]) (by linarith [(abs_le.1 h).2])

theorem of_plateauFunction_ne_zero (pos : 0 < θ) (hr : 0 ≤ r) (h : plateauFunction θ u r v ≠ 0) : |v - u| < r + θ ^ 2 := by
  rw [abs_lt]
  constructor <;> contrapose! h
  · exact Weil.plateau_of_le (by positivity) (by nlinarith) (by linarith)
  · exact Weil.plateau_of_ge (by positivity) (by nlinarith) (by linarith)

theorem deg_plateauFunction (pos : 0 < θ) (hr : 0 ≤ r) (u : ℝ) : Weil.deg (plateauFunction θ u r) = 2 * r + θ ^ 2 := by
  rw [plateauFunction, Weil.deg_plateau (by positivity) (by nlinarith)]; ring

theorem exists_abs_plateauFunction_sub_le :
    ∃ A ≥ (2 : ℝ), ∀ θ > 0, ∀ u r v w, |plateauFunction θ u r v - plateauFunction θ u r w| ≤ A / θ ^ 2 * |v - w| := by
  obtain ⟨A, pos, le⟩ := Weil.exists_abs_iteratedDeriv_plateau_le 1
  refine ⟨A + 2, by linarith, fun θ hθ u r v w => ?_⟩
  refine convex_univ.norm_image_sub_le_of_norm_deriv_le (fun y _ => (isTest_plateauFunction hθ u r).differentiable y)
    (fun y _ => ?_) (mem_univ w) (mem_univ v)
  have := le 1 le_rfl (θ ^ 2) (by positivity) (u - r - θ ^ 2) (u + r) y
  rw [iteratedDeriv_one, pow_one] at this
  exact this.trans (by gcongr; linarith)

end FontaineMazurTheory.Fibres
