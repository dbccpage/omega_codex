import Gln.GaussianModel.Foundations.Motives.Reductions.Defs
import Gln.GaussianModel.Foundations.Integers.LocalDistance

noncomputable section
namespace GaussianFoundations.Motives
open Places MeasureTheory Set Integers
variable {L : Lin} [World L] [Sheaves L] [Places L] (v : L.Place) (a : ℝ) (x y z : L.SubspaceFlag) {α : Type*} [MeasurableSpace α]

theorem measurable_locDist_step {v : α → L.Place} {a t : α → ℝ} (hv : Measurable v) (ha : Measurable a) (ht : Measurable t) :
    Measurable fun ω => locDist (v ω) (a ω) (y (t ω)) (z (t ω)) := by
  let φ t := rk (y t) + rk (z t)
  have m : Antitone φ := fun s t l => by simp only [φ]; gcongr
  have d (s t) : dist (y s) (y t) + dist (z s) (z t) ≤ dist (φ s) (φ t) := by
    wlog l : t ≤ s generalizing s t
    · simpa only [dist_comm] using this t s (by linarith)
    rw [dist_of_le (y.antitone l), dist_of_le (z.antitone l), Real.dist_eq]; simp only [φ]; grind
  have e (t) : dist (y (rangeSplitting φ (rangeFactorization φ t))) (y t) + dist (z (rangeSplitting φ (rangeFactorization φ t))) (z t) = 0 :=
    ((d _ _).trans (by simp [apply_rangeSplitting φ])).antisymm (by positivity)
  simp only [add_eq_zero_iff_of_nonneg dist_nonneg dist_nonneg, dist_eq_zero] at e
  have := (measurable_uncurry_of_continuous_of_measurable (u := fun r ω => locDist (v ω) (a ω) (y (rangeSplitting φ r)) (z (rangeSplitting φ r)))
    (fun ω => (LipschitzWith.of_le_add fun r r' => (locDist_le_add ..).trans (add_le_add_right ((d ..).trans_eq (by
      rw [apply_rangeSplitting φ, apply_rangeSplitting φ, Subtype.dist_eq])) _)).continuous) fun r => measurable_locDist _ _ hv ha).comp
    ((m.measurable.rangeFactorization.comp ht).prodMk measurable_id)
  simpa only [Function.comp_def, Function.uncurry, e, id] using this

theorem integrable_locDist_step : Integrable fun t => locDist v a (y t) (z t) :=
  (Flag.integrates_dist y z).1.mono' (measurable_locDist_step y z measurable_const measurable_const measurable_id).aestronglyMeasurable
    (.of_forall fun _ => (Real.norm_of_nonneg (locDist_nonneg ..)).trans_le (locDist_le ..))

@[fun_prop] theorem measurable_flagDist {v : α → L.Place} {a : α → ℝ} (hv : Measurable v) (ha : Measurable a) :
    Measurable fun ω => flagDist (v ω) (a ω) y z :=
  (measurable_locDist_step y z (hv.comp measurable_fst) (ha.comp measurable_fst) measurable_snd).stronglyMeasurable.integral_prod_right'.measurable

theorem flagDist_nonneg : 0 ≤ flagDist v a y z := integral_nonneg fun _ => locDist_nonneg ..
theorem flagDist_comm : flagDist v a y z = flagDist v a z y := integral_congr_ae (.of_forall fun _ => locDist_comm ..)

theorem flagDist_le_dist : flagDist v a y z ≤ dist y z :=
  (integral_mono (integrable_locDist_step ..) (Flag.integrates_dist y z).1 fun _ => locDist_le ..).trans_eq (Flag.integrates_dist y z).2

@[simp] theorem flagDist_self : flagDist v a y y = 0 := le_antisymm (by simpa using flagDist_le_dist v a y y) (flagDist_nonneg ..)

theorem monotone_flagDist : Monotone (flagDist v · y z) := fun _ _ l =>
  integral_mono (integrable_locDist_step ..) (integrable_locDist_step ..) fun _ => monotone_locDist _ _ _ l

theorem flagDist_triangle {a} (p : 0 < a) : flagDist v a x z ≤ flagDist v a x y + flagDist v a y z :=
  (integral_mono (integrable_locDist_step ..) ((integrable_locDist_step v a x y).add (integrable_locDist_step v a y z))
    fun _ => locDist_triangle _ _ _ _ p).trans_eq (integral_add (integrable_locDist_step ..) (integrable_locDist_step ..))

theorem flagDist_le_add {a} (p : 0 < a) (y' z' : L.SubspaceFlag) : flagDist v a y z ≤ flagDist v a y' z' + (dist y y' + dist z z') := by
  linarith [flagDist_triangle v y y' z p, flagDist_triangle v y' z' z p, flagDist_le_dist v a y y', flagDist_le_dist v a z' z, dist_comm z z']

theorem integrable_flagDist {μ : Measure α} [IsFiniteMeasure μ] {v : α → L.Place} {a : α → ℝ} (hv : Measurable v) (ha : Measurable a) :
    Integrable (fun ω => flagDist (v ω) (a ω) y z) μ :=
  .of_mem_Icc 0 (dist y z) (measurable_flagDist y z hv ha).aemeasurable (.of_forall fun _ => ⟨flagDist_nonneg .., flagDist_le_dist ..⟩)

end GaussianFoundations.Motives
