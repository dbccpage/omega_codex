import Mathlib

noncomputable section
namespace GaussianFoundations.Moduli.Germ.Strip
open Set MeasureTheory

def area (t : ℝ) : ℝ := max t 0 ^ 2 / 2

theorem area_of_nonneg {t} (h : 0 ≤ t) : area t = t ^ 2 / 2 := by rw [area, max_eq_left h]
theorem area_of_nonpos {t} (h : t ≤ 0) : area t = 0 := by simp [area, h]
@[simp] theorem area_zero : area 0 = 0 := area_of_nonpos le_rfl
theorem area_nonneg (t) : 0 ≤ area t := by unfold area; positivity
@[gcongr] theorem area_mono {s t} (h : s ≤ t) : area s ≤ area t := by unfold area; gcongr
@[fun_prop] theorem continuous_area : Continuous area := by unfold area; fun_prop

def triangle (a b w : ℝ) : Set (ℝ × ℝ) := {p | a ≤ p.1 ∧ b ≤ p.2 ∧ p.1 + p.2 < w}

theorem measurableSet_triangle (a b w) : MeasurableSet (triangle a b w) :=
  (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_const measurable_snd).inter (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const))

theorem volume_triangle (a b w) : volume (triangle a b w) = .ofReal (area (w - a - b)) := by
  obtain l | l := le_total (w - b) a
  · rw [area_of_nonpos (by linarith), show triangle a b w = ∅ by ext; simp only [triangle]; grind]; simp
  have e x : volume (Prod.mk x ⁻¹' triangle a b w) = (Icc a (w - b)).indicator (fun x => ENNReal.ofReal (w - b - x)) x := by
    by_cases h : x ∈ Icc a (w - b)
    · rw [indicator_of_mem h, show Prod.mk x ⁻¹' triangle a b w = Ico b (w - x) by ext; simp only [triangle]; grind, Real.volume_Ico, sub_right_comm]
    · rw [indicator_of_notMem h, show Prod.mk x ⁻¹' triangle a b w = ∅ by ext; simp only [triangle]; grind, measure_empty]
  rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_triangle ..), funext e, lintegral_indicator measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Icc (by fun_prop))
      (ae_restrict_of_forall_mem measurableSet_Icc fun x h => sub_nonneg.2 h.2),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le l, intervalIntegral.integral_comp_sub_left fun x => x, integral_id,
    area_of_nonneg (by linarith)]
  congr 1; ring

theorem volume_trapezium {c} (h : 0 ≤ c) (t) : volume (triangle 0 0 t \ triangle c 0 t) = .ofReal (area t - area (t - c)) := by
  rw [measure_sdiff (show triangle c 0 t ⊆ triangle 0 0 t from fun p m => ⟨h.trans m.1, m.2⟩) (measurableSet_triangle ..).nullMeasurableSet
    (by simp [volume_triangle]), ENNReal.ofReal_sub _ (area_nonneg _)]
  simp [volume_triangle]

theorem preserving_cons {X : Type} [MeasureSpace X] {n} {F : (Fin n → ℝ) → X} (h : MeasurePreserving F) {g : X → ℝ} (m : Measurable g) :
    MeasurePreserving fun p : Fin (n + 1) → ℝ => (F (Fin.tail p), g (F (Fin.tail p)) + p 0) := by
  have := h.measurable
  exact ((h.skew_product (g := fun x y => g (F x) + y) (by fun_prop) (.of_forall fun _ => map_add_left_eq_self volume _)).comp
    Measure.measurePreserving_swap).comp (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0)

theorem preserving_shear (i j k l : Fin 4) (f : ℝ × ℝ → ℝ) (g : (ℝ × ℝ) × ℝ → ℝ) (b : Function.Bijective ![l, k, i, j] := by decide)
    (mf : Measurable f := by fun_prop) (mg : Measurable g := by fun_prop) :
    MeasurePreserving fun p : Fin 4 → ℝ => (((p i, p j), f (p i, p j) + p k), g ((p i, p j), f (p i, p j) + p k) + p l) :=
  (preserving_cons (preserving_cons (volume_preserving_finTwoArrow ℝ) mf) mg).comp
    ((volume_measurePreserving_piCongrLeft (fun _ => ℝ) (.ofBijective _ b)).symm _)

theorem volume_prism {F : (Fin 4 → ℝ) → ((ℝ × ℝ) × ℝ) × ℝ} (h : MeasurePreserving F) {D A B} (d : MeasurableSet D) (a : MeasurableSet A)
    (b : MeasurableSet B) : volume (F ⁻¹' (D ×ˢ A) ×ˢ B) = volume D * volume A * volume B := by
  rw [h.measure_preimage ((d.prod a).prod b).nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]

def Coords (f g : (Fin 4 → ℝ) → ℝ) : Prop := MeasurePreserving fun p : Fin 4 → ℝ => (((p 3, p 2), f p), g p)

theorem coords_cell : Coords (fun p => p 3 + p 0) fun p => p 2 + p 1 := preserving_shear 3 2 0 1 (·.1) (·.1.2)

theorem coords_strip : Coords (fun p => p 3 + p 0) fun p => p 0 + p 1 + p 2 + p 3 := by
  unfold Coords; convert preserving_shear 3 2 0 1 (·.1) (fun q => q.1.2 + q.2) using 3; ring

theorem coords_diagonal : Coords (· 1) fun p => p 0 + p 1 + p 2 + p 3 := by
  unfold Coords; convert preserving_shear 3 2 1 0 (fun _ => 0) (fun q => q.1.1 + q.1.2 + q.2) using 3
  · simp
  · ring

def prism (f g : (Fin 4 → ℝ) → ℝ) (c t a A b B : ℝ) : Set (Fin 4 → ℝ) :=
  {p | 0 ≤ p 3 ∧ 0 ≤ p 2 ∧ p 3 < c ∧ p 3 + p 2 < t ∧ a ≤ f p ∧ f p < a + A ∧ b ≤ g p ∧ g p < b + B}

theorem Coords.volume {f g} (h : Coords f g) {c A B} (hc : 0 ≤ c) (hA : 0 ≤ A) (hB : 0 ≤ B) (t a b) :
    volume (prism f g c t a A b B) = .ofReal ((area t - area (t - c)) * A * B) := by
  convert volume_prism h ((measurableSet_triangle 0 0 t).diff (measurableSet_triangle c 0 t)) (measurableSet_Ico (a := a) (b := a + A))
    (measurableSet_Ico (a := b) (b := b + B))
  · ext; simp only [prism, triangle]; grind
  · simp [volume_trapezium hc, ENNReal.ofReal_mul', hA, hB]

end GaussianFoundations.Moduli.Germ.Strip
