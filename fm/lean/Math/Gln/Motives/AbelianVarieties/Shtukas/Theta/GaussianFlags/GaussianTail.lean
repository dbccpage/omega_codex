import Gln.Motives.AbelianVarieties.Shtukas.Theta.ProofSteps

noncomputable section
namespace ShtukaTheory.Theta.GaussianFlags
open MeasureTheory ProbabilityTheory Filter Topology Set

variable {σ : ℝ}

theorem antitone_tail (σ : ℝ) : Antitone (tail σ) := fun _ _ h => measureReal_mono (Ici_subset_Ici.2 h)

theorem noAtoms (h : 0 < σ) (θ : ℝ) : gaussianReal 0 σ.toNNReal {θ} = 0 :=
  gaussianReal_absolutelyContinuous 0 (Real.toNNReal_pos.2 h).ne' (measure_singleton θ)

theorem continuous_tail (h : 0 < σ) : Continuous (tail σ) := by
  have e : tail σ = fun θ => ∫ g, (Ici θ).indicator (1 : ℝ → ℝ) g ∂gaussianReal 0 σ.toNNReal :=
    funext fun θ => (integral_indicator_one measurableSet_Ici).symm
  rw [e, continuous_iff_continuousAt]
  refine fun θ => continuousAt_of_dominated (bound := fun _ => 1)
    (.of_forall fun _ => (measurable_const.indicator measurableSet_Ici).aestronglyMeasurable)
    (.of_forall fun t => .of_forall fun g => by by_cases k : t ≤ g <;> simp [k]) (integrable_const _) ?_
  filter_upwards [compl_mem_ae_iff.2 (noAtoms h θ)] with g (ne : g ≠ θ)
  rcases ne.lt_or_gt with k | k
  · exact (continuousAt_const (y := (0 : ℝ))).congr ((eventually_gt_nhds k).mono fun t k => by simp [k.not_ge])
  · exact (continuousAt_const (y := (1 : ℝ))).congr ((eventually_lt_nhds k).mono fun t k => by simp [k.le])

theorem tail_neg (h : 0 < σ) (θ : ℝ) : tail σ (-θ) = 1 - tail σ θ := by
  have e := gaussianReal_map_neg (μ := 0) (v := σ.toNNReal)
  rw [neg_zero] at e
  rw [tail, tail, ← probReal_compl_eq_one_sub measurableSet_Ici, compl_Ici,
    measureReal_congr (Iio_ae_eq_Iic' (noAtoms h θ))]
  nth_rw 1 [← e]
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ici]
  congr 1; ext; simp

theorem tail_mul {u : ℝ} (hu : 0 < u) (σ θ : ℝ) : tail (u * σ) (θ * √u) = tail σ θ := by
  have e := gaussianReal_map_const_mul (μ := 0) (v := σ.toNNReal) √u
  have k : gaussianReal 0 (u * σ).toNNReal = (gaussianReal 0 σ.toNNReal).map (√u * ·) := by
    rw [e, mul_zero, Real.toNNReal_mul hu.le]
    congr 2; ext; simp [hu.le]
  rw [tail, k, map_measureReal_apply (by fun_prop) measurableSet_Ici, tail]
  congr 1; ext g
  exact (mul_comm θ √u ▸ mul_le_mul_iff_right₀ (Real.sqrt_pos.2 hu) : θ * √u ≤ √u * g ↔ θ ≤ g)

theorem slope (θ : ℝ) (h : 0 < σ) : Tendsto (fun η => (r₀ σ θ - r₀ σ (θ + η)) / η) (𝓝[>] 0) (𝓝 (tail σ θ)) := by
  have i (θ : ℝ) : Integrable (fun g => max (g - θ) 0) (gaussianReal 0 σ.toNNReal) :=
    (((memLp_id_gaussianReal 1).integrable le_rfl).sub (integrable_const θ)).pos_part
  have j (θ η : ℝ) : Integrable ((Ici θ).indicator fun _ => η) (gaussianReal 0 σ.toNNReal) :=
    (integrable_const _).indicator measurableSet_Ici
  have e (θ η : ℝ) : tail σ θ * η = ∫ g, (Ici θ).indicator (fun _ => η) g ∂gaussianReal 0 σ.toNNReal :=
    (integral_indicator_const η measurableSet_Ici).symm
  have c : Tendsto (fun η => tail σ (θ + η)) (𝓝[>] 0) (𝓝 (tail σ θ)) :=
    (((continuous_tail h).comp (continuous_const_add θ)).tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' c tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [self_mem_nhdsWithin] with η (p : 0 < η)
  · rw [le_div_iff₀ p, e, r₀, r₀, ← integral_sub (i _) (i _)]
    refine integral_mono (j _ _) ((i _).sub (i _)) fun g => ?_
    simp only [indicator_apply, mem_Ici]; grind
  · rw [div_le_iff₀ p, e, r₀, r₀, ← integral_sub (i _) (i _)]
    refine integral_mono ((i _).sub (i _)) (j _ _) fun g => ?_
    simp only [indicator_apply, mem_Ici]; grind

end ShtukaTheory.Theta.GaussianFlags
