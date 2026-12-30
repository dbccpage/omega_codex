import Gln.Reciprocity.FontaineMazur.Ground.Pairing.StepHeight
import Gln.Reciprocity.FontaineMazur.Ground.Subquotient.ConstantSubspaces
import Gln.Reciprocity.FontaineMazur.WeilPairing.Defs

noncomputable section

open Filter Topology Real MeasureTheory MetricLattice CatZeroCone EuclideanCone FontaineMazurTheory.Weil
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.FirstCurve

variable {Λ : DepthSpace} (G : Ground Λ)

theorem exists_exponential :
    ∃ g : RealFiltration G.Sub, HtLE g 0 ∧ ∀ t, val (g.step t) = min 1 (exp (-t)) := by
  have hv : ∀ t, val (G.uniform.below (exp (-t))) = min 1 (exp (-t)) := fun t => by
    rw [G.uniform.val_below, max_eq_right (by positivity)]
  have anti : Antitone fun t => G.uniform.below (exp (-t)) := fun a b h => G.uniform.mono (by gcongr)
  refine ⟨⟨_, anti, fun a => (anti.eq_iInf_of_tendsto ?_).ge, ?_⟩,
    htLE_zero_iff_step.2 fun _ => G.uniform.degGE_below _, hv⟩
  · have h : Tendsto (fun t => min 1 (exp (-t))) (𝓝[<] a) (𝓝 (min 1 (exp (-a)))) :=
      tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto (by fun_prop) a)
    rw [tendsto_iff_dist_tendsto_zero] at h ⊢
    refine h.congr fun t => ?_
    rw [← hv, ← hv]
    exact (dist_eq_dist_val ((le_total a t).imp (anti ·) (anti ·))).symm
  · refine ((GammaIntegral_convergent two_pos).integrable_indicator measurableSet_Ioi).congr
      (.of_forall fun a => ?_)
    simp only [layerCakeIntegrand, hv]
    rcases le_or_gt a 0 with h | h
    · simp [h]
    · norm_num [h, h.not_ge, h.le, mul_comm]

def exponential : RealFiltration G.Sub := (exists_exponential G).choose

def tail (R : ℝ) (w : RealFiltration G.Sub) : G.Sub :=
  (G.tensor.sum w (exponential G)).step (R + ‖w‖ ^ 2 / 2)

def tailShare {L : Type*} [CompleteMetricLattice L] (w : RealFiltration L) (N : L) : ℝ :=
  ∫ T, exp (T - ‖w‖ ^ 2 / 2) * val (w.step T ⊓ N)

end FontaineMazurTheory.FirstCurve
