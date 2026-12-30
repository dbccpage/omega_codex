import Gln.Reciprocity.FontaineMazur.BaseCurve.Tail.LevelIntegralsChernoff

noncomputable section

open Filter Topology Real MeasureTheory MetricLattice CatZeroCone EuclideanCone FontaineMazurTheory.Weil
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.FirstCurve

variable {Λ : DepthSpace} {G : Ground Λ} {S S' : ℝ → G.Sub} {α : Type*}

theorem htLE_exponential : HtLE (exponential G) 0 := (exists_exponential G).choose_spec.1

theorem val_step_exponential (t : ℝ) : val ((exponential G).step t) = min 1 (exp (-t)) :=
  (exists_exponential G).choose_spec.2 t

theorem map_law_exponential (R : ℝ) : (exponential G).law.map (R - ·) =
    ENNReal.ofReal (exp (-R)) • (volume.restrict (Set.Iic R)).withDensity fun T => .ofReal (exp T) := by
  refine Measure.ext_of_Iic _ _ fun a => ?_
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic, Set.preimage_const_sub_Iic, RealFiltration.law_Ici,
    val_step_exponential, Measure.smul_apply, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, Set.Iic_inter_Iic, lintegral_exp_Iic, smul_eq_mul,
    ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← exp_zero, ← exp_monotone.map_min]
  congr 2
  grind

theorem integral_law_exponential (R : ℝ) (f : ℝ → ℝ) :
    ∫ b, f (R - b) ∂(exponential G).law = exp (-R) * ∫ T in Set.Iic R, exp T * f T := by
  rw [← (measurableEmbedding_subLeft R).integral_map, map_law_exponential, integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  simp [(exp_pos _).le]

variable (G) in
def stack (R : ℝ) (S : ℝ → G.Sub) : G.Sub := G.tensor.along (exponential G) fun b => S (R - b)

theorem monotone_comp_sub (hS : Antitone S) (R : ℝ) : Monotone fun b => S (R - b) := fun _ _ h =>
  hS (by linarith)

theorem antitone_finsetSup {L : Type*} [SemilatticeSup L] [OrderBot L] (s : Finset α) {S : α → ℝ → L}
    (h : ∀ i, Antitone (S i)) : Antitone fun T => s.sup (S · T) := fun _ _ le =>
  Finset.sup_mono_fun fun i _ => h i le

theorem val_stack (hS : Antitone S) (R : ℝ) :
    val (stack G R S) = exp (-R) * ∫ T in Set.Iic R, exp T * val (S T) :=
  (G.tensor.val_along _ (monotone_comp_sub hS R)).trans (integral_law_exponential R fun T => val (S T))

theorem relVal_stack (hS : Antitone S) (hS' : Antitone S') (R : ℝ) :
    relVal (stack G R S) (stack G R S') = exp (-R) * ∫ T in Set.Iic R, exp T * relVal (S T) (S' T) :=
  (G.tensor.relVal_along _ (monotone_comp_sub hS R) (monotone_comp_sub hS' R)).trans
    (integral_law_exponential R fun T => relVal (S T) (S' T))

theorem stack_const (R : ℝ) (N : G.Sub) : stack G R (fun _ => N) = G.tensor.left N := G.tensor.along_const _ N

theorem relVal_stack_left (hS : Antitone S) (R : ℝ) (N : G.Sub) :
    relVal (stack G R S) (G.tensor.left N) = exp (-R) * ∫ T in Set.Iic R, exp T * relVal (S T) N := by
  rw [← stack_const R, relVal_stack hS antitone_const]

theorem stack_inf_left (hS : Antitone S) (R : ℝ) (N : G.Sub) :
    stack G R S ⊓ G.tensor.left N = stack G R fun T => S T ⊓ N := by
  rw [← stack_const R]
  exact (G.tensor.along_inf _ (monotone_comp_sub hS R) monotone_const).symm

theorem stack_sub (R b : ℝ) (S : ℝ → G.Sub) : stack G (R - b) S = stack G R fun T => S (T - b) := by
  simp only [stack, sub_right_comm]

theorem tail_eq_stack (R : ℝ) (w : RealFiltration G.Sub) : tail G R w = stack G R (level w) := by
  simp only [tail, stack, level, Tensor.step_sum_eq_along, add_sub_right_comm]

theorem sup_tail_eq_stack (s : Finset α) (R : ℝ) (w : α → RealFiltration G.Sub) :
    (s.sup fun i => tail G R (w i)) = stack G R fun T => s.sup fun i => level (w i) T := by
  simp only [tail_eq_stack, stack, Finset.sup_eq_iSup, Tensor.along_iSup]

theorem val_stack_sub_le (hS : Antitone S) {b : ℝ} (hb : 0 ≤ b) (R : ℝ) :
    val (stack G (R - b) S) ≤ exp b * val (stack G R S) := by
  rw [val_stack hS, val_stack hS, ← mul_assoc, ← exp_add, neg_sub, ← sub_eq_add_neg]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_set (integrableOn_exp_mul_val hS R)
    (.of_forall fun _ => exp_mul_val_nonneg ..) (Set.Iic_subset_Iic.2 (by linarith)).eventuallyLE) (exp_pos _).le

end FontaineMazurTheory.FirstCurve
