import Gln.Reciprocity.FontaineMazur.Zeros.GaloisPairingConductor
import Gln.Reciprocity.FontaineMazur.Zeros.Main
import Gln.Reciprocity.FontaineMazur.Marks.FrobeniusLaw
import Gln.Reciprocity.FontaineMazur.Fibres.ConductorBound
import Gln.Reciprocity.FontaineMazur.Zeros.PairingInvolution

noncomputable section

open MeasureTheory Real Set Module

namespace FontaineMazurTheory

open Cover Zeros

variable {Λ : DepthSpace} {P : PrimeDepths Λ} {G : Ground Λ}

section

variable {K : Type} [Group K] [SheetGroup K] {law : FrobeniusLaw K} {V : Cover.Places P law} {Q : Form K}

theorem Zeros.conv_outer (D E : ℝ → ℝ) (c c' : K → ℝ) :
    conv (outer D c) (outer E c') = outer (Weil.conv D E) fun κ => ∫ k, c k * c' (k⁻¹ * κ) := by
  ext y
  simp only [conv, outer, Weil.conv, ← Pt.integral_mul, Pt.mul_u, Pt.inv_u, Pt.mul_sheet, Pt.inv_sheet, neg_add_eq_sub]
  exact integral_congr_ae (.of_forall fun _ => mul_mul_mul_comm ..)

theorem Zeros.pairing_reflect_one (Q : Form K) (D : Pt K → ℝ) (hD : IsTest D) : Q (reflect D) 1 = Q D 1 := by
  simpa using (Reflect.pairing_eq_reflect Q hD 1).symm

theorem Ground.HasCurve.thetaNonneg [Fintype K] (h : G.HasCurve V Q) :
    Weil.ThetaNonneg fun D => Weil.deg D + Weil.wt D - Fintype.card K * atOne Q (unitSheetIndicator K) D := by
  classical
  let c := (Fintype.card K : ℝ) • unitSheetIndicator K
  have unit (f : K → ℝ) : ∫ k, c k * f k = f 1 := by simp [SheetGroup.integral_eq_sum, c, unitSheetIndicator_apply]
  have mul (D E : ℝ → ℝ) : conv (outer D c) (outer E c) = outer (Weil.conv D E) c := by simp [conv_outer, unit]
  have star (D : ℝ → ℝ) : reflect (outer D c) = outer (Weil.reflect D) c :=
    (reflect_outer D c).trans (congrArg _ (funext fun κ => by simp [c]))
  have trace {D} (hD : Weil.IsTest D) :
      Q.trace (outer D c) = Weil.deg D + Weil.wt D - Fintype.card K * atOne Q (unitSheetIndicator K) D := by
    rw [Form.trace, deg_outer, wt_outer, show ∫ k, c k = 1 by simpa using unit 1, mul_one, mul_one,
      ← atOne_smul Q (.of_finite _) _ hD, atOne]
  refine ⟨1 / 2, fun E hE q hq => ?_⟩
  have test : Weil.IsTest q := hq ▸ hE.isTest_conv hE.reflect.integrable.locallyIntegrable hE.reflect.hasCompactSupport
  have first := h.elementary_nonneg (isTest_outer hE (.of_finite c)) 1
  have second := h.elementary_nonneg (isTest_outer hE (.of_finite c)) 2
  simp only [Weil.elementary_one, Weil.elementary_two, Form.powerSum, Nat.reduceSub, Function.iterate_zero_apply,
    Function.iterate_one, star, mul, ← hq, trace test,
    trace (test.isTest_conv test.integrable.locallyIntegrable test.hasCompactSupport)] at first second
  constructor <;> linarith

theorem Cover.Form.ConductorLE.hasConductor [Finite K] {γ₀ γ : ℝ} (h : Q.ConductorLE γ₀) (le : γ₀ ≤ 3 * γ) :
    Fibres.HasConductor Q 3 γ := by
  intro f A hf range _ hA lipschitz
  have eq : Fibres.sheetIndicator₂ (1 : K) f = outer f (unitSheetIndicator K) := by
    ext x
    by_cases hx : x.sheet = 1 <;> simp [Fibres.sheetIndicator₂, outer, unitSheetIndicator, hx]
  have := h (D := outer f (unitSheetIndicator K)) (x := 1) (M := 1) (A := A)
    ⟨isTest_outer hf (.of_finite _), fun x => mul_nonneg (range _).1 (indicator_nonneg (by simp) _)⟩ (by linarith)
    (by simpa [outer, unitSheetIndicator] using (range 0).2) fun v => by simpa [outer, unitSheetIndicator] using le_of_abs_le (lipschitz 0 v)
  rw [Pt.frequency_one, ← eq] at this
  linarith [log_nonneg (by linarith : 1 ≤ A)]

end

variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F] {V : Cover.Places P (galoisLaw F)} {Q : Form Gal(F/ℚ)}

theorem Ground.HasCurve.atOne_unitSheetIndicator (h : G.HasCurve V Q) {D : ℝ → ℝ} (hD : Weil.IsTest D) :
    finrank ℚ F * atOne Q (unitSheetIndicator _) D = Weil.Zeta.fieldPairing F D := by
  classical
  have theta := h.thetaNonneg
  rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank] at theta
  refine Zeros.atOne_unitSheetIndicator h.choose_spec.seesPrimes (.refl _) (fun p _ good g => ?_) (pairing_reflect_one Q) theta hD
  rw [← integral_indicator_one (measurableSet_singleton g), galoisLaw_measure, integral_galoisMeasure, if_neg good]
  simp [Pi.single_apply]

theorem Ground.HasCurve.conductorLE (h : G.HasCurve V Q) : Q.ConductorLE (NumberField.logRootDiscr F + 4) :=
  conductorLE_of_atOne h.choose_spec.seesPrimes h.atOne_unitSheetIndicator

theorem Ground.HasCurve.hasConductor (h : G.HasCurve V Q) {γ : ℝ} (two : 2 ≤ γ) (le : NumberField.logRootDiscr F ≤ γ) :
    Fibres.HasConductor Q 3 γ :=
  Form.ConductorLE.hasConductor h.conductorLE (by linarith)

end FontaineMazurTheory
