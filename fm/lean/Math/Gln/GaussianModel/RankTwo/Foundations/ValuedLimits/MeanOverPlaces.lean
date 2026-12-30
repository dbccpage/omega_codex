import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.ReductionDistance
import Gln.GaussianModel.RankTwo.BaseField.Windows
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Defs

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Motives GaussianFoundations.Sheaf Maass.Remote Lin.Sub Filter Topology MeasureTheory
open Maass.Reduction.ValuationRanks.Valuations (ord)

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ] {V : L.Div} {m : Measure L.Place} {θ ε c : ℝ}

theorem ae_ord_eq_order (V : L.Div) : ∀ᵐ v, ord V v = order V v := (ae_ordAt V).mono fun v e => by simp [Maass.Reduction.ValuationRanks.Valuations.ord, e, order_nonneg]

def placesOf (V : L.Div) : Measure L.Place := volume.withDensity fun v => .ofReal (order V v / ddeg V)

structure PlaceLaw (V : L.Div) (m : Measure L.Place) : Prop extends PosDiv V where
  eq : m = placesOf V

theorem placeLaw (D : PrimeDivisors L RayPrime) (p) : PlaceLaw (D.div p) (placesOver D p) :=
  ⟨⟨D.div_nonneg p, by simp [D.divisorDegree_div]⟩, by simp [placesOf, placesOver, D.divisorDegree_div]⟩

theorem PlaceLaw.of (h : PosDiv V) : PlaceLaw V (placesOf V) := ⟨h, rfl⟩

namespace PlaceLaw
variable (h : PlaceLaw V m)
include h

protected theorem smul (p : 0 < c) : PlaceLaw (c • V) m :=
  ⟨h.toPosDiv.smul p, h.eq.trans (withDensity_congr_ae ((order_smul h.nonneg p.le).mono fun v e => by simp [e, mul_div_mul_left _ _ p.ne']))⟩

theorem isProbability : IsProbabilityMeasure m := ⟨by
  rw [h.eq, placesOf, withDensity_apply _ .univ, setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal ((integrable_order _).div_const _)
    (.of_forall fun _ => div_nonneg (order_nonneg ..) h.pos.le), integral_div, integral_order h.nonneg, div_self h.pos.ne', ENNReal.ofReal_one]⟩

theorem ae_iff {P : L.Place → Prop} : (∀ᵐ v ∂m, P v) ↔ ∀ᵐ v, 0 < ord V v → P v := by
  rw [h.eq, placesOf, ae_withDensity_iff ((measurable_order V).div_const _).ennreal_ofReal]
  exact eventually_congr ((ae_ord_eq_order V).mono fun v e => by simp [e, h.pos])

theorem ae_of {P : L.Place → Prop} (k : ∀ᵐ v, P v) : ∀ᵐ v ∂m, P v := h.ae_iff.2 (k.mono fun _ k _ => k)

theorem ae_ord_pos : ∀ᵐ v ∂m, 0 < ord V v := h.ae_iff.2 (.of_forall fun _ => id)

theorem integral_eq (g : L.Place → ℝ) : ∫ v, g v ∂m = (∫ v, order V v * g v) / ddeg V := by
  rw [h.eq, placesOf, integral_withDensity_eq_integral_toReal_smul ((measurable_order V).div_const _).ennreal_ofReal (by simp), ← integral_div]
  simp [ENNReal.toReal_ofReal (div_nonneg (order_nonneg ..) h.pos.le), div_mul_eq_mul_div]

theorem integrable {g : L.Place → ℝ} (i : Integrable fun v => order V v * g v) : Integrable g m := by
  rw [h.eq, placesOf, integrable_withDensity_iff_integrable_smul' ((measurable_order V).div_const _).ennreal_ofReal (by simp)]
  simpa [ENNReal.toReal_ofReal (div_nonneg (order_nonneg ..) h.pos.le), div_mul_eq_mul_div] using i.div_const (ddeg V)

variable (p : 0 < θ) (f : Mat ι κ) (X Y : L.Sub ι)
include p

theorem integral_testAt : ∫ v, testAt V v θ f X ∂m = lenAt (θ • V) f X / (θ * ddeg V) := by
  have := h.isProbability; have n := (h.smul p).nonneg
  induction X using Integers.isBundle_induction with
  | c =>
    refine isClosed_eq (continuous_of_dominated (bound := fun _ => Nat.card κ) (fun _ => (integrable_testAt ..).1) (by simp) (by simp)
      (.of_forall fun _ => by fun_prop)) (.div_const ?_ _)
    exact (LipschitzWith.of_dist_le' (K := ddeg (θ • V)) fun X X' => by rw [Real.dist_eq]; exact abs_lenAt_sub_le _ X X' n).continuous
  | h X x =>
    rw [h.integral_eq, lenAt_eq_lenMod f n x, lenMod, ← div_div, ← integral_div θ]; congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_ord_eq_order V, order_smul h.nonneg p.le] with v e k
    rw [k, ← e, mul_comm θ, ← mul_sheafTest (mul_nonneg (by simp) p.le), testAt_eq_sheafTest _ _ _ _ x]; field_simp

theorem integral_exc_testAt : ∫ v, (testAt V v).exc θ X Y ∂m = (distAt (θ • V) X Y + rk X - rk Y) / 2 := by
  have := h.isProbability
  simp [Tests.exc, integral_sub, h.integral_testAt p, distAt]; ring

theorem integral_dist : ∫ v, (testAt V v).dist θ X Y ∂m = distAt (θ • V) X Y := by
  have := h.isProbability
  simp only [testAt_dist_eq, add_sub_assoc]
  rw [integral_add ((integrable_testAt_excess ..).const_mul _) (integrable_const _), integral_const_mul, h.integral_exc_testAt p]; simp; ring

theorem measure_le_dist_le (e : 0 < ε) : m.real {v | ε ≤ (testAt V v).dist θ X Y} ≤ distAt (θ • V) X Y / ε := by
  have := h.isProbability
  rw [le_div_iff₀' e, ← h.integral_dist p]
  exact mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => testAt_dist_nonneg ..) (integrable_testAt_dist ..) ε

theorem measure_lt_dist_le (e : 0 < ε) : m.real {v | ε < (testAt V v).dist θ X Y} ≤ distAt (θ • V) X Y / ε :=
  have := h.isProbability; (h.measure_le_dist_le p X Y e).trans' (measureReal_mono fun _ l => le_of_lt (α := ℝ) l)

theorem distAt_le (e : 0 ≤ ε) : distAt (θ • V) X Y ≤ ε + m.real {v | ε < (testAt V v).dist θ X Y} * dist X Y := by
  have := h.isProbability
  have s : MeasurableSet {v | ε < (testAt V v).dist θ X Y} :=
    measurableSet_lt measurable_const (measurable_testAt_dist V X Y measurable_id measurable_const)
  have i := (integrable_const (μ := m) (dist X Y)).indicator s
  rw [← h.integral_dist p]
  refine (integral_mono (integrable_testAt_dist ..) ((integrable_const ε).add i) fun v => ?_).trans_eq (by
    simp [integral_add (integrable_const ε) i, integral_indicator s])
  by_cases l : ε < (testAt V v).dist θ X Y <;> simp [l] <;> linarith [testAt_dist_le V v θ X Y]

theorem integral_dist_le {θ'} (l : θ' ≤ θ) : ∫ v, (testAt V v).dist θ' X Y ∂m ≤ distAt (θ • V) X Y :=
  have := h.isProbability
  (integral_mono (integrable_testAt_dist ..) (integrable_testAt_dist ..) fun _ => testAt_dist_mono _ _ _ _ l).trans_eq (h.integral_dist p X Y)

end PlaceLaw
end RankTwoForms
