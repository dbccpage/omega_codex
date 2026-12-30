import Gln.Reciprocity.FontaineMazur.Gaussian.Ground.StepHeights
import Gln.Reciprocity.FontaineMazur.Ground.Limit.FiltrationLaw
import Gln.Reciprocity.FontaineMazur.Ground.Limit.CopiesInLimit

noncomputable section

open Filter Topology MeasureTheory MetricLattice CatZeroCone EuclideanCone ProbabilityTheory
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Gaussian

variable {Λ Λ' : DepthSpace}

structure NormalMap (E : Bundle Λ) (E' : Bundle Λ') (φ : DepthHom Λ Λ') where
  map : RealFiltration E.Sub → RealFiltration E'.Sub
  isGaussian : ∀ {x}, x.mean = 0 → (map x).IsGaussian
  inner_eq : ∀ {x y}, x.mean = 0 → y.mean = 0 → ⟪map x, map y⟫ = ⟪x, y⟫
  pairing_eq : ∀ {x y δ}, x.mean = 0 → y.mean = 0 → 0 ≤ δ → FontaineMazurTheory.pairing (φ δ) (map x) (map y) = FontaineMazurTheory.pairing δ x y
  stepHtLE : ∀ {x h}, x.mean = 0 → HtLE x h → StepHtLE (map x) h

namespace NormalMap

variable {E : Bundle Λ} {E' : Bundle Λ'} {φ : DepthHom Λ Λ'} (N : NormalMap E E' φ) {x y : RealFiltration E.Sub}

theorem norm_eq (hx : x.mean = 0) : ‖N.map x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (EuclideanCone.norm_nonneg _) (EuclideanCone.norm_nonneg _), ← EuclideanCone.inner_self,
    N.inner_eq hx hx, EuclideanCone.inner_self]

theorem dist_eq (hx : x.mean = 0) (hy : y.mean = 0) : dist (N.map x) (N.map y) = dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, EuclideanCone.dist_sq_eq, EuclideanCone.dist_sq_eq,
    N.inner_eq hx hy, N.norm_eq hx, N.norm_eq hy]

end NormalMap

variable (G : Ground Λ) {x y : RealFiltration G.Sub} {h : ℝ} {δ : Λ}

theorem htLE_normalSum (hx : HtLE x h) (M : ℕ) : HtLE (G.normalSum M x) (h * √M) := by
  refine ((G.htLE_copySum fun _ _ => hx).smul _).mono (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, NNReal.coe_inv, Real.coe_sqrt, NNReal.coe_natCast]
  rw [← mul_assoc, inv_mul_eq_div, Real.div_sqrt, mul_comm]

theorem pairing_normalSum (hy : y.mean = 0) (hδ : 0 ≤ δ) {M : ℕ} (ne : M ≠ 0) :
    FontaineMazurTheory.pairing (√M • δ) (G.normalSum M x) (G.normalSum M y) = FontaineMazurTheory.pairing δ x y * √M := by
  have nonneg := smul_nonneg (Real.sqrt_nonneg M) hδ
  simp only [Ground.normalSum, pairing_smul_left nonneg]
  simp only [pairing_smul_right nonneg, NNReal.coe_inv, Real.coe_sqrt, NNReal.coe_natCast]
  rw [inv_smul_smul₀ (by positivity), G.pairing_copySum hδ fun _ _ => hy, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← mul_assoc, inv_mul_eq_div, Real.div_sqrt, mul_comm]

theorem exists_normalMap : ∃ (Λ' : DepthSpace) (G' : Ground Λ') (φ : DepthHom Λ Λ'), G.IsIteratedLimit G' φ ∧
    Nonempty (NormalMap G.toBundle G'.toBundle φ) := by
  let c := Scales.ofSeq (fun n => √(n + 1 : ℕ)) fun _ => by positivity
  have succ : Tendsto (· + 1) c.filter atTop := (tendsto_add_atTop_nat 1).mono_left (Scales.ofSeq_le _ _)
  obtain ⟨Λ', D, G', ⟨L⟩⟩ := c.exists_limit fun _ => G
  have ex (x : RealFiltration G.Sub) (hx : x.mean = 0) : L.HasFiltLim fun n => G.normalSum (n + 1) x := by
    refine .of_approx_htLE
      (fun ε pos => (G.exists_dist_truncate_normalSum_le hx pos).imp fun _ h => succ.eventually h) fun ε pos => ?_
    obtain ⟨y, h, near, -, -, -, mean, le⟩ := exists_htLE_near x pos
    exact ⟨h, .of_forall fun n => ⟨_, by rwa [G.dist_normalSum hx (mean.trans hx) n.succ_ne_zero, dist_comm],
      htLE_normalSum G le (n + 1)⟩⟩
  choose! j lim using ex
  have norm {x} (hx : x.mean = 0) : ‖j x‖ = ‖x‖ :=
    (lim x hx).norm_eq (.of_forall fun n => G.norm_normalSum hx n.succ_ne_zero)
  have law {x} (hx : x.mean = 0) : (j x).law = gaussianReal 0 (‖x‖ ^ 2).toNNReal :=
    (lim x hx).law_eq_of_tendsto (.of_forall fun a => (G.tendsto_val_step_normalSum hx a).comp succ)
  refine ⟨Λ', G', D.hom, L.isIteratedLimit_of_one_le_factor fun n => by simp [c], ⟨j, fun hx => RealFiltration.isGaussian_of_law_eq (law hx),
    fun hx hy => (lim _ hx).inner_eq (lim _ hy) (.of_forall fun n => G.inner_normalSum hx hy n.succ_ne_zero),
    fun hx hy hδ => (lim _ hx).pairing_eq (lim _ hy) (D.lim_hom _)
      (.of_forall fun n => smul_nonneg (c.factor_pos n).le hδ)
      (.of_forall fun n => pairing_normalSum G hy hδ n.succ_ne_zero), fun {x h} hx le => ?_⟩⟩
  obtain rfl | ne := eq_or_ne x 0
  · rw [EuclideanCone.norm_eq_zero.1 ((norm hx).trans EuclideanCone.norm_zero)]
    exact (stepHtLE_zero_iff.2 htLE_zero).mono le.nonneg
  rw [stepHtLE_iff_of_isGaussian (RealFiltration.isGaussian_of_law_eq (law hx)) le.nonneg, norm hx]
  refine fun t => ((lim x hx).step (RealFiltration.continuousAt_step _ ?_)).degGE_of_approx fun ε pos => ?_
  · rw [law hx]; exact gaussianReal_absolutelyContinuous 0 (by simpa) (by simp)
  · filter_upwards [Scales.ofSeq_le _ _ (eventually_exists_step G hx ne le t pos)] with n hn
    simpa [c] using hn

end FontaineMazurTheory.Gaussian
