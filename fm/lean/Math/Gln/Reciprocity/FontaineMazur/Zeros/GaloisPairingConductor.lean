import Gln.Reciprocity.FontaineMazur.Zeros.CoverPairingOnProducts
import Gln.Reciprocity.FontaineMazur.WeilPairing.Conductor.DedekindExplicitFormula
import Gln.Reciprocity.FontaineMazur.Primes.Frobenius
import Gln.Reciprocity.FontaineMazur.Cover.Curve

noncomputable section

open MeasureTheory Real Set Module

namespace FontaineMazurTheory.Zeros

open Cover

variable {K : Type} [Group K] [SheetGroup K] {Q : Form K} {law : FrobeniusLaw K} {F : Type} [Field F] [NumberField F]

theorem _root_.FontaineMazurTheory.Cover.IsCurve.seesPrimes {Λ : DepthSpace} {P : PrimeDepths Λ} {V : Cover.Places P law} {E : Bundle Λ} {d : ℝ}
    {S : (Pt K → ℝ) → E.Sub} (h : IsCurve V Q d S) : SeesPrimes Q law :=
  fun D hD zero s => by simpa only [Pt.frequency_one, one_mul, mul_one] using h.sum_le_pairing hD zero s

variable (K) in
def unitSheetIndicator : K → ℝ := ({1} : Set K).indicator 1

omit [SheetGroup K] in
theorem unitSheetIndicator_apply [DecidableEq K] (κ : K) : unitSheetIndicator K κ = if κ = 1 then 1 else 0 := by
  by_cases h : κ = 1 <;> simp [unitSheetIndicator, h]

omit [SheetGroup K] in
@[simp] theorem unitSheetIndicator_inv (κ : K) : unitSheetIndicator K κ⁻¹ = unitSheetIndicator K κ := by classical simp [unitSheetIndicator_apply]

theorem atOne_unitSheetIndicator [IsGalois ℚ F] (h : SeesPrimes Q law) (e : K ≃* Gal(F/ℚ))
    (frobenius : ∀ p, law.Good p → p ∉ Primes.ramified F → ∀ g, (law.measure p).real {g} = Primes.law F p (e g))
    (symm : ∀ D, IsTest D → Q (reflect D) 1 = Q D 1)
    (theta : Weil.ThetaNonneg fun D => Weil.deg D + Weil.wt D - finrank ℚ F * atOne Q (unitSheetIndicator K) D)
    {D : ℝ → ℝ} (hD : Weil.IsTest D) : finrank ℚ F * atOne Q (unitSheetIndicator K) D = Weil.Zeta.fieldPairing F D := by
  classical
  have := Fintype.ofEquiv _ e.symm.toEquiv
  have smooth := IsSmoothInEntries.of_finite (unitSheetIndicator K)
  have good {p : ℕ} (hp : p.Prime ∧ p ∉ law.bad ∪ Primes.ramified F) : law.Good p ∧ p ∉ Primes.ramified F := by
    simpa [FrobeniusLaw.Good, and_assoc] using hp
  have share {p : ℕ} (hp : law.Good p ∧ p ∉ Primes.ramified F) (j : ℕ) :
      NumberField.vonMangoldt F (p ^ (j + 1)) / finrank ℚ F = log p * ∫ g, unitSheetIndicator K (g ^ (j + 1)) ∂law.measure p := by
    rw [Primes.vonMangoldt_pow hp.1.1 hp.2 j.succ_pos, mul_div_cancel_left₀ _ (mod_cast finrank_pos.ne'),
      integral_fintype .of_finite, Finset.sum_filter, ← e.bijective.sum_comp]
    simp [frobenius p hp.1 hp.2, unitSheetIndicator_apply, ← map_pow]
  refine Weil.eq_fieldPairing F (bad := law.bad ∪ Primes.ramified F) (isTestLinear_atOne Q smooth) (fun D hD => ?_)
    (fun D hD h0 zero s hs N => ?_) (fun D hD h0 s hs N => ?_) theta hD
  · simpa only [atOne, reflect_outer, unitSheetIndicator_inv] using symm _ (isTest_outer hD smooth)
  · refine le_of_eq_of_le (Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun j _ => ?_)
      (h.sum_le hD h0 smooth (indicator_nonneg (by simp)) (by simp [zero]) (fun p hp => (hs p hp).1) N)
    simp only [share (good (hs p hp)), unitSheetIndicator_inv, Weil.Conductor.bothWays]
    ring
  · rw [← atOne_one Q hD, ← atOne_sub Q .one smooth hD]
    refine le_of_eq_of_le (Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun j _ => ?_)
      (h.sum_le (c := 1 - unitSheetIndicator K) hD h0 (.of_finite _) (sub_nonneg.2 (indicator_le_self' (by simp)))
        (by simp [unitSheetIndicator]) (fun p hp => (hs p hp).1) N)
    have := law.isProbabilityMeasure (good (hs p hp)).1
    simp only [share (good (hs p hp)), Pi.sub_apply, Pi.one_apply, unitSheetIndicator_inv, Weil.Conductor.bothWays]
    rw [integral_sub .of_finite .of_finite, ArithmeticFunction.vonMangoldt_apply_pow j.succ_ne_zero,
      ArithmeticFunction.vonMangoldt_apply_prime (hs p hp).1, integral_const, probReal_univ, one_smul]
    ring

def _root_.FontaineMazurTheory.Cover.Form.ConductorLE (Q : Form K) (γ : ℝ) : Prop :=
  ∀ {D : Pt K → ℝ} {x : Pt K} {M A : ℝ}, IsTestDivisor D → 1 ≤ A → D x ≤ M →
    (∀ v, D x - D ⟨v, x.sheet⟩ ≤ M * (A * |v - x.u|)) → -(x.freq * (M * (γ + log A))) ≤ Q D x

theorem conductorLE_of_atOne [Finite K] (h : SeesPrimes Q law)
    (eq : ∀ {D}, Weil.IsTest D → finrank ℚ F * atOne Q (unitSheetIndicator K) D = Weil.Zeta.fieldPairing F D) :
    Q.ConductorLE (NumberField.logRootDiscr F + 4) := by
  classical
  intro D x M A hD hA hM falls
  have slice (κ : K) : Weil.IsTest fun u => D ⟨x.u + u, κ⟩ := by
    simpa only [add_comm] using (isTest_iff_of_finite.1 hD.toIsTest κ).comp_add x.u
  let R (y : Pt K) := (1 - unitSheetIndicator K y.sheet) * D (x * y)
  have hR : IsTest R := isTest_iff_of_finite.2 fun κ => (slice (x.sheet * κ)).smul (1 - unitSheetIndicator K κ)
  have rest := h.nonneg hR (fun y => mul_nonneg (by rw [unitSheetIndicator_apply]; split_ifs <;> simp) (hD.nonneg _)) (by simp [R, unitSheetIndicator])
  have split : left x⁻¹ D = outer (fun u => D ⟨x.u + u, x.sheet⟩) (unitSheetIndicator K) + R := by
    ext y
    have : x * y = ⟨x.u + y.u, x.sheet * y.sheet⟩ := rfl
    by_cases hy : y.sheet = 1 <;> simp [left, outer, R, unitSheetIndicator, hy, this]
  have move := Q.map_left hD.toIsTest x⁻¹ x
  rw [inv_mul_cancel, split, Q.map_add (isTest_outer (slice _) (.of_finite _)) hR, Pt.frequency_inv,
    eq_inv_mul_iff_mul_eq₀ x.frequency_pos₂.ne'] at move
  have lower := Weil.le_fieldPairing F (M := M) (slice x.sheet) (fun _ => hD.nonneg _) hA (by simpa using hM)
    fun v => by simpa using falls (x.u + v)
  rw [← eq (slice _), mul_le_mul_iff_right₀ (mod_cast finrank_pos), atOne] at lower
  rw [← move, ← mul_neg]
  exact mul_le_mul_of_nonneg_left (by linarith) x.frequency_pos₂.le

end FontaineMazurTheory.Zeros
