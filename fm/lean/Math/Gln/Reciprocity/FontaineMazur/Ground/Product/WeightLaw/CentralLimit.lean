import Gln.Reciprocity.FontaineMazur.Ground.Product.WeightLaw.Gaussian
import Gln.Reciprocity.FontaineMazur.Gaussian.Ground.Laws
import Gln.Reciprocity.FontaineMazur.Ground.Product.DisjointFactorFiltrations

noncomputable section

open Filter Topology Set MeasureTheory MetricLattice CatZeroCone EuclideanCone ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace

namespace FontaineMazurTheory.Ground

variable {Λ : DepthSpace} (G : Ground Λ) {x y : RealFiltration G.Sub} {M : ℕ}

abbrev probLaw (x : RealFiltration G.Sub) : ProbabilityMeasure ℝ := ⟨x.law, inferInstance⟩

theorem inner_normalSum (hx : x.mean = 0) (hy : y.mean = 0) (ne : M ≠ 0) :
    ⟪G.normalSum M x, G.normalSum M y⟫ = ⟪x, y⟫ := by
  rw [normalSum, normalSum, inner_smul_smul, G.inner_copySum fun _ _ => hx]
  simp [← mul_inv, ne]

theorem norm_normalSum (hx : x.mean = 0) (ne : M ≠ 0) : ‖G.normalSum M x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (EuclideanCone.norm_nonneg _) (EuclideanCone.norm_nonneg _), ← EuclideanCone.inner_self,
    G.inner_normalSum hx hx ne, EuclideanCone.inner_self]

theorem dist_normalSum (hx : x.mean = 0) (hy : y.mean = 0) (ne : M ≠ 0) :
    dist (G.normalSum M x) (G.normalSum M y) = dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, EuclideanCone.dist_sq_eq, EuclideanCone.dist_sq_eq,
    G.inner_normalSum hx hy ne, G.norm_normalSum hx ne, G.norm_normalSum hy ne]

theorem tendsto_law_normalSum (h : x.mean = 0) : Tendsto (fun M => G.probLaw (G.normalSum M x)) atTop
    (𝓝 ⟨gaussianReal 0 (‖x‖ ^ 2).toNNReal, inferInstance⟩) := by
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_
  refine (Gaussian.tendsto_charFun_pow x.memLp_law.integrable_sq (x.integral_law.trans h)
    (x.integral_sq_law.trans (Real.coe_toNNReal _ (sq_nonneg _)).symm) t).congr fun M => ?_
  simp [normalSum, RealFiltration.law_smul, charFun_map_mul, charFun_law_copySum]

theorem tendsto_integral_law_normalSum (h : x.mean = 0) (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun M => ∫ a, f a ∂(G.normalSum M x).law) atTop
      (𝓝 (∫ a, f a ∂gaussianReal 0 (‖x‖ ^ 2).toNNReal)) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 (G.tendsto_law_normalSum h) f

theorem tendsto_val_step_normalSum (h : x.mean = 0) (a : ℝ) :
    Tendsto (fun M => val ((G.normalSum M x).step a)) atTop
      (𝓝 ((gaussianReal 0 (‖x‖ ^ 2).toNNReal).real (Ici a))) := by
  simp only [← RealFiltration.law_real_Ici]
  obtain rfl | ne := eq_or_ne x 0
  · refine tendsto_const_nhds.congr' ((eventually_ne_atTop 0).mono fun M ne => ?_)
    dsimp only
    rw [EuclideanCone.norm_eq_zero.1 ((G.norm_normalSum h ne).trans EuclideanCone.norm_zero),
      RealFiltration.isGaussian_zero G.dim_eq]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp <|
    ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' (G.tendsto_law_normalSum h) <|
      gaussianReal_absolutelyContinuous 0 (by simpa) (by simp)

theorem exists_dist_truncate_le {ι : Type*} {l : Filter ι} {x : ι → RealFiltration G.Sub} {r : ℝ}
    (law : Tendsto (fun i => G.probLaw (x i)) l (𝓝 ⟨gaussianReal 0 (r ^ 2).toNNReal, inferInstance⟩))
    (norm : Tendsto (‖x ·‖) l (𝓝 r)) {ε : ℝ} (pos : 0 < ε) :
    ∃ R : ℝ≥0, ∀ᶠ i in l, dist (x i) ((x i).truncate R) ≤ ε := by
  obtain ⟨R, le⟩ := Gaussian.eventually_integral_beyond_le law (fun i => (x i).memLp_law.integrable_sq)
    (Gaussian.integrable_sq_gaussian _)
    (by simpa [RealFiltration.integral_sq_law, Gaussian.integral_sq_gaussian, sq_nonneg] using norm.pow 2)
    (pow_pos pos 2)
  exact ⟨R, le.mono fun i le => le_of_sq_le_sq (((x i).dist_truncate_sq_eq_integral_law R).trans_le le) pos.le⟩

theorem exists_dist_truncate_normalSum_le (h : x.mean = 0) {ε : ℝ} (pos : 0 < ε) :
    ∃ R : ℝ≥0, ∀ᶠ M in atTop, dist (G.normalSum M x) ((G.normalSum M x).truncate R) ≤ ε :=
  G.exists_dist_truncate_le (G.tendsto_law_normalSum h) (tendsto_const_nhds.congr'
    ((eventually_ne_atTop 0).mono fun _ ne => (G.norm_normalSum h ne).symm)) pos

theorem exists_dist_truncate_le_of_isGaussian {ι : Type*} {l : Filter ι} {x : ι → RealFiltration G.Sub} {r : ℝ}
    (gaussian : ∀ i, (x i).IsGaussian) (norm : Tendsto (‖x ·‖) l (𝓝 r)) {ε : ℝ} (pos : 0 < ε) :
    ∃ R : ℝ≥0, ∀ᶠ i in l, dist (x i) ((x i).truncate R) ≤ ε :=
  G.exists_dist_truncate_le (((Gaussian.continuous_gaussian.tendsto _).comp
    (tendsto_real_toNNReal (norm.pow 2))).congr fun i => Subtype.ext (gaussian i).symm) norm pos

end FontaineMazurTheory.Ground
