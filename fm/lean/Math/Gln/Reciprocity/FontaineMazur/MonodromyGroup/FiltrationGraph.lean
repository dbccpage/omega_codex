import Gln.Reciprocity.FontaineMazur.Ground.Product.WeightLaw.Fubini
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.StepHeight
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.Reduction
import Gln.Reciprocity.FontaineMazur.Ground.Subquotient.ConstantSubspaces

noncomputable section

open Filter Topology Set MeasureTheory MetricLattice RealFiltration
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Monodromy

variable {Λ : DepthSpace} {G : Ground Λ} {x y : RealFiltration G.Sub} {δ : Λ} {h s e : ℝ}

theorem val_top_ground : val (⊤ : G.Sub) = 1 := G.dim_eq

theorem relVal_le_one_ground (S T : G.Sub) : relVal S T ≤ 1 := by
  have := val_mono (le_top (a := S))
  rw [relVal]; linarith [val_top_ground (G := G), CompleteMetricLattice.val_nonneg (S ⊓ T)]

theorem continuous_uniform_below : Continuous G.uniform.below := by
  have : Continuous fun t => val (G.uniform.below t) := by simp only [Uniform.val_below]; fun_prop
  refine continuous_iff_continuousAt.2 fun t => tendsto_iff_dist_tendsto_zero.2 ?_
  refine (tendsto_iff_dist_tendsto_zero.1 (this.tendsto t)).congr fun s => (dist_eq_dist_val ?_).symm
  exact (le_total s t).imp (G.uniform.mono ·) (G.uniform.mono ·)

variable (G) in
def negUniform : RealFiltration G.Sub :=
  have anti : Antitone fun b : ℝ => G.uniform.below (-b) := fun _ _ h => G.uniform.mono (neg_le_neg h)
  { step b := G.uniform.below (-b)
    antitone_step := anti
    iInf_le_step a :=
      ge_of_tendsto (x := 𝓝[<] a) (((continuous_uniform_below.comp continuous_neg).tendsto a).mono_left nhdsWithin_le_nhds)
        (eventually_mem_nhdsWithin.mono fun b hb => iInf₂_le b hb)
    integrable_mul := by
      refine anti.integrable_mul_of_abs_le (integrable_zero ..) (eventually_sup.2 ⟨?_, ?_⟩)
      · filter_upwards [eventually_le_atBot (-1)] with a p
        rw [layerCakeIntegrand, if_pos (by linarith), val_top_ground, Uniform.val_below, min_eq_left (by linarith)]
        simp
      · filter_upwards [eventually_gt_atTop 0] with a p
        rw [layerCakeIntegrand, if_neg p.not_ge, CompleteMetricLattice.val_bot, Uniform.val_below,
          max_eq_left (min_le_of_right_le (by linarith))]
        simp }

theorem law_negUniform : (negUniform G).law = volume.restrict (Icc (-1) 0) := by
  refine law_eq _ fun a => ?_
  have : Ici a ∩ Icc (-1) 0 = Icc (max a (-1)) 0 := by ext; simp [and_assoc]
  rw [Measure.restrict_apply measurableSet_Ici, this, Real.volume_Icc]
  change _ = ENNReal.ofReal (val (G.uniform.below (-a)))
  rw [Uniform.val_below, ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_right (by simp : (0 : ENNReal) ≤ _)]
  congr 1; grind

theorem integral_negUniform (f : ℝ → ℝ) : ∫ b, f (-b) ∂(negUniform G).law = ∫ t in (0 : ℝ)..1, f t := by
  rw [law_negUniform, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_comp_neg]
  simp

theorem monotone_step_neg (x : RealFiltration G.Sub) : Monotone fun b : ℝ => x.step (-b) :=
  fun _ _ h => x.antitone_step (neg_le_neg h)

def graph (x : RealFiltration G.Sub) : G.Sub := G.tensor.along (negUniform G) fun b => x.step (-b)

theorem le_graph (x : RealFiltration G.Sub) (t : ℝ) :
    G.tensor.left (x.step t) ⊓ G.tensor.right (G.uniform.below t) ≤ graph x := by
  simpa [negUniform, graph] using G.tensor.le_along (negUniform G) (fun b => x.step (-b)) (-t)

theorem graph_le (x : RealFiltration G.Sub) (t : ℝ) :
    graph x ≤ G.tensor.left (x.step t) ⊔ G.tensor.right (G.uniform.below t) := by
  simpa [negUniform, graph] using G.tensor.along_le (negUniform G) (monotone_step_neg x) (-t)

theorem left_step_le_graph (x : RealFiltration G.Sub) : G.tensor.left (x.step 1) ≤ graph x := by
  have : G.uniform.below 1 = ⊤ := eq_of_le_of_val_le le_top (by rw [val_top_ground, Uniform.val_below]; simp)
  simpa [this] using le_graph x 1

theorem graph_le_left_step (x : RealFiltration G.Sub) : graph x ≤ G.tensor.left (x.step 0) := by
  have : G.uniform.below 0 = ⊥ := CompleteMetricLattice.eq_bot_of_val_nonpos (by simp [Uniform.val_below])
  simpa [this] using graph_le x 0

theorem graph_mono (le : x ≤ y) : graph x ≤ graph y := G.tensor.along_mono _ fun _ => RealFiltration.le_def.1 le _

theorem val_graph (x : RealFiltration G.Sub) : val (graph x) = ∫ t in (0 : ℝ)..1, val (x.step t) :=
  (G.tensor.val_along _ (monotone_step_neg x)).trans (integral_negUniform fun t => val (x.step t))

theorem relVal_graph (x y : RealFiltration G.Sub) :
    relVal (graph x) (graph y) = ∫ t in (0 : ℝ)..1, relVal (x.step t) (y.step t) :=
  (G.tensor.relVal_along _ (monotone_step_neg x) (monotone_step_neg y)).trans
    (integral_negUniform fun t => relVal (x.step t) (y.step t))

theorem dist_graph (x y : RealFiltration G.Sub) :
    dist (graph x) (graph y) = ∫ t in (0 : ℝ)..1, dist (x.step t) (y.step t) :=
  (G.tensor.dist_along _ (monotone_step_neg x) (monotone_step_neg y)).trans
    (integral_negUniform fun t => dist (x.step t) (y.step t))

theorem lengthMod_graph (hδ : 0 ≤ δ) (x y : RealFiltration G.Sub) :
    lengthMod δ (graph x) (graph y) = ∫ t in (0 : ℝ)..1, lengthMod δ (x.step t) (y.step t) :=
  (G.tensor.lengthMod_along _ hδ (monotone_step_neg x) (monotone_step_neg y)).trans
    (integral_negUniform fun t => lengthMod δ (x.step t) (y.step t))

theorem relVal_left_graph (S : G.Sub) (x : RealFiltration G.Sub) :
    relVal (G.tensor.left S) (graph x) = ∫ t in (0 : ℝ)..1, relVal S (x.step t) := by
  rw [← G.tensor.along_const (negUniform G) S, graph, G.tensor.relVal_along _ monotone_const (monotone_step_neg x)]
  exact integral_negUniform fun t => relVal S (x.step t)

theorem dist_graph_le_relVal (x y : RealFiltration G.Sub) : dist (graph x) (graph y) ≤ relVal x y + relVal y x := by
  rw [dist_graph, ← Pairing.integral_dist_step, intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_le_integral (Pairing.integrable_dist_step x y) (.of_forall fun _ => dist_nonneg)

theorem dist_graph_le (x y : RealFiltration G.Sub) : dist (graph x) (graph y) ≤ dist x y := by
  have := (dist_graph_le_relVal x y).trans (Pairing.relVal_add_relVal_le_dist x y)
  rwa [CompleteMetricLattice.mass, val_top_ground, Real.sqrt_one, one_mul] at this

theorem val_graph_le_mean (nonneg : 0 ≤ x) : val (graph x) ≤ x.mean := by
  have zero : val (graph (0 : RealFiltration G.Sub)) = 0 := by
    rw [val_graph, intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht => by
      rw [step_zero, if_neg ht.1.not_ge, CompleteMetricLattice.val_bot]
  have := dist_graph_le_relVal 0 x
  rwa [dist_of_le (graph_mono nonneg), zero, relVal_eq_zero_iff.2 nonneg, relVal_of_ge nonneg, val_eq_mean, val_eq_mean,
    mean_zero, sub_zero, sub_zero, zero_add] at this

theorem degGE_graph (hx : HtLE x h) : (graph x).DegGE (-h) := by
  refine (Bundle.Sub.height_le_iff hx.nonneg).1 <| (G.tensor.height_along_le (y := negUniform G)
    (htLE_zero_iff_step.2 fun _ => G.uniform.degGE_below _) (monotone_step_neg x)).trans (le_trans ?_ hx.le)
  rw [law_negUniform]
  exact (setLIntegral_le_lintegral _ _).trans (lintegral_neg_eq_self fun a => (x.step a).height).le

theorem lengthMod_graph_le (hδ : 0 ≤ δ) (hs : 0 ≤ s) (steps : ∀ t, lengthMod δ (x.step t) (y.step (t - s)) ≤ e) :
    lengthMod δ (graph x) (graph y) ≤ e + size δ * s := by
  have first : lengthMod δ (graph x) (graph (y.translate s)) ≤ e := by
    rw [lengthMod_graph hδ]
    refine (Real.le_norm_self _).trans ((intervalIntegral.norm_integral_le_of_norm_le_const (C := e) fun t _ => ?_).trans
      (by simp))
    rw [Real.norm_of_nonneg (lengthMod_nonneg ..)]; exact steps t
  have second : relVal (graph (y.translate s)) (graph y) ≤ s := by
    have := dist_graph_le y (y.translate s)
    rw [dist_translate, CompleteMetricLattice.mass, val_top_ground, Real.sqrt_one, abs_of_nonneg hs,
      dist_eq_relVal_add_relVal] at this
    linarith [relVal_nonneg (graph y) (graph (y.translate s))]
  exact (lengthMod_triangle ..).trans
    (add_le_add first ((lengthMod_le hδ ..).trans (mul_le_mul_of_nonneg_left second (size_nonneg hδ))))

end FontaineMazurTheory.Monodromy
