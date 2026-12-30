import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.Bogomolov.WeightedFiltration.RealClasses
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.IncrementAndSpread
noncomputable section
namespace SteinbergRankThree.Isogeny.Sheaf.MeanPreservingPlacing
open GaussianFoundations Lin.Sub MeasureTheory Set
open scoped UpperHalfPlane
variable {K : Lin} [Ranked K] [Scalars K] {ν ι : Type} [Fintype ν] [Fintype ι] {τ : Bool → ℍ} (V : ι → Twist τ ν)
  (A B : Subsheaf K ν ι) (Z Z' : Cls ν) (R u : ℝ)

def degSubSlopeMulRank : ℝ := (cls V B - cls V A).deg Z - u * (rk B - rk A)

def excess : ℝ := gain V A B Z u - (Iic 0).indicator (degSubSlopeMulRank V A B Z) u

def rise : ℝ := excess V A B (Z + Z') u - (Ioc (-R) R).indicator (excess V A B Z) u + (Iic 0).indicator (fun _ => (cls V B - cls V A).deg Z') u

structure IsPiece : Prop where
  bot : Algebraic V A
  top : Algebraic V B
  le : A ≤ B

variable {V A B Z Z' R u}

theorem gain_sub_rise : gain V A B (Z + Z') u - rise V A B Z Z' R u =
    (Iic 0).indicator (degSubSlopeMulRank V A B Z) u + (Ioc (-R) R).indicator (excess V A B Z) u := by
  rw [rise, excess]; by_cases h : u ≤ 0 <;> simp [h, degSubSlopeMulRank, deg_add]; ring

theorem intervalIntegrable_indicator {f : ℝ → ℝ} {s a b} (h : IntervalIntegrable f volume a b) (m : MeasurableSet s) :
    IntervalIntegrable (indicator s f) volume a b := ⟨h.1.indicator m, h.2.indicator m⟩

namespace IsPiece
variable [Complete K] (h : IsPiece V A B) (z : Z.Nonneg)
include h z

theorem excess_nonneg (u) : 0 ≤ excess V A B Z u :=
  sub_nonneg.2 (indicator_apply_le' (fun _ => le_gain z ⟨h.top, h.le, le_rfl⟩ u) fun _ => gain_nonneg h.bot h.le z u)

theorem integrable_excess (a b) : IntervalIntegrable (excess V A B Z) volume a b :=
  ((continuous_gain h.bot h.le z).intervalIntegrable a b).sub
    (intervalIntegrable_indicator (Continuous.intervalIntegrable (by unfold degSubSlopeMulRank; fun_prop) a b) measurableSet_Iic)

theorem gain_sub_rise_le : gain V A B (Z + Z') u - rise V A B Z Z' R u ≤ gain V A B Z u := by
  rw [gain_sub_rise, ← le_sub_iff_add_le']; exact indicator_le_self' (fun u _ => h.excess_nonneg z u) u

theorem integrable_rise (z' : (Z + Z').Nonneg) (a b) : IntervalIntegrable (rise V A B Z Z' R) volume a b :=
  ((h.integrable_excess z' a b).sub (intervalIntegrable_indicator (h.integrable_excess z a b) measurableSet_Ioc)).add
    (intervalIntegrable_indicator intervalIntegrable_const measurableSet_Iic)

theorem integral_rise (z' : (Z + Z').Nonneg) (i : Integrable (excess V A B (Z + Z'))) {a b : ℝ} (r : 0 ≤ R) (l : a ≤ -R) (m : R ≤ b) :
    ∫ u in a..b, rise V A B Z Z' R u ≤ (∫ u, excess V A B (Z + Z') u) - (∫ u in -R..R, excess V A B Z u) - a * (cls V B - cls V A).deg Z' := by
  have k := intervalIntegrable_indicator (s := Ioc (-R) R) (h.integrable_excess z a b) measurableSet_Ioc
  unfold rise
  rw [intervalIntegral.integral_add (i.intervalIntegrable.sub k) (intervalIntegrable_indicator intervalIntegrable_const measurableSet_Iic),
    intervalIntegral.integral_sub i.intervalIntegrable k, intervalIntegral.integral_of_le (neg_le_self r)]
  simp only [intervalIntegral.integral_of_le (show a ≤ b by linarith)]
  rw [setIntegral_indicator measurableSet_Ioc, setIntegral_indicator measurableSet_Iic, inter_eq_right.2 (Ioc_subset_Ioc l m), Ioc_inter_Iic,
    min_eq_right (r.trans m), setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
  linarith [setIntegral_le_integral (s := Ioc a b) i (.of_forall (h.excess_nonneg z'))]

theorem lintegral_excess : 2 * ∫⁻ u, .ofReal (excess V A B Z u) = spread V A B Z + .ofReal ((cls V B - cls V A).deg Z ^ 2 / (rk B - rk A)) := by
  simpa [energy, excess, degSubSlopeMulRank, indicator_apply] using energy_eq h.bot h.top h.le z 0

theorem integrable_iff : Integrable (excess V A B Z) ↔ spread V A B Z ≠ ⊤ := by
  have m : Measurable (excess V A B Z) :=
    (continuous_gain h.bot h.le z).measurable.sub (.indicator (by unfold degSubSlopeMulRank; fun_prop) measurableSet_Iic)
  rw [← lintegral_ofReal_ne_top_iff_integrable m.aestronglyMeasurable (.of_forall (h.excess_nonneg z))]
  simpa [ENNReal.mul_eq_top] using congrArg (· ≠ ⊤) (h.lintegral_excess z)

theorem integral_excess (s : spread V A B Z ≠ ⊤) :
    2 * ∫ u, excess V A B Z u = (spread V A B Z).toReal + (cls V B - cls V A).deg Z ^ 2 / (rk B - rk A) := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall (h.excess_nonneg z)) ((h.integrable_iff z).2 s).1]
  have := congrArg ENNReal.toReal (h.lintegral_excess z)
  rw [ENNReal.toReal_add s ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) (sub_nonneg.2 (rk_mono h.le)))] at this
  simpa using this
