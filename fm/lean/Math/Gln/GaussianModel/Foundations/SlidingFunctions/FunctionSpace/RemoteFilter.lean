import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Basic

noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
variable {Z : Flow} {f : Z → ℝ} {a : ℝ}

def remote (Z : Flow) : Filter Z := comk (fun S => Tendsto (fun ξ => volume.restrict (unitBand Z ξ) S) atTop (𝓝 0)) (by simp)
  (fun _ h _ l => tendsto_nhds_bot_mono' h fun _ => measure_mono l)
  fun _ h _ k => tendsto_nhds_bot_mono' (by simpa using h.add k) fun _ => measure_union_le ..

theorem mem_remote {S : Set Z} : S ∈ remote Z ↔ Tendsto (fun ξ => volume (Sᶜ ∩ unitBand Z ξ)) atTop (𝓝 0) := by
  simp [remote, Measure.restrict_apply' (band_measurableSet ..)]

instance : (remote Z).NeBot := ⟨fun h => by simpa [mem_remote] using empty_mem_iff_bot.2 h⟩

theorem tendsto_pos_remote : Tendsto Z.pos (remote Z) atTop := tendsto_atTop.2 fun b => mem_remote.2 <| tendsto_nhds_of_eventually_eq <|
  (eventually_ge_atTop b).mono fun _ l => measure_mono_null (fun _ h => h.1 (l.trans h.2.1)) measure_empty

theorem tendsto_mul_remote (u : Z) : Tendsto (u * ·) (remote Z) (remote Z) := fun S h =>
  mem_remote.2 <| ((mem_remote.1 h).comp (tendsto_atTop_add_const_left _ (Z.pos u) tendsto_id)).congr fun ξ => by
    rw [Function.comp, ← measure_preimage_mul _ u]; congr 1; ext; simp [unitBand, add_assoc]

theorem tendsto_remote (h : BddReal f) (t : Tendsto (fun ξ => ∫ z in unitBand Z ξ, |f z - a|) atTop (𝓝 0)) : Tendsto f (remote Z) (𝓝 a) := by
  refine Metric.tendsto_nhds.2 fun ε p => (ENNReal.tendsto_toReal_zero_iff).1 (squeeze_zero (by simp) (fun ξ => ?_) (zero_div ε ▸ t.div_const ε))
  rw [le_div_iff₀' p]
  convert mul_meas_ge_le_integral_of_nonneg (μ := volume.restrict (unitBand Z ξ)) (f := (|f · - a|)) (.of_forall fun _ => abs_nonneg _)
    (BddReal.integrable (by fun_prop)) ε
  simp [Measure.real, compl_ofPred, dist_eq]

theorem Tower.total_remote {L : Lin} [World L] [Sheaves L] [Places L] [Averaging L] {D : PrimeDivisors L Nat.Primes} (T : Tower D Z) (h : Confined f) :
    Tendsto (T.total f) (remote Z) (𝓝 (∫ ζ, f ζ)) := tendsto_remote (T.bddReal_total h measurable_id) (T.tendsto_mean_total h)

end GaussianFoundations.SlidingFunctions
