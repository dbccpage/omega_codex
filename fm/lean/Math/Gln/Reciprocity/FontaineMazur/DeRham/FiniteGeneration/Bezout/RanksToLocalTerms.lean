import Gln.Reciprocity.FontaineMazur.DeRham.FiniteGeneration.RiemannRochWindows
import Gln.Reciprocity.FontaineMazur.Fibres.SlopesToLengths
import Gln.Reciprocity.FontaineMazur.DeRham.Sections.Height

open MeasureTheory Real Finset MetricLattice RealFiltration FontaineMazurTheory.Traces
open scoped NNReal

namespace FontaineMazurTheory.DeRham.Bezout

open Cover Generation

variable {Λ : DepthSpace} {W : Bundle Λ} {x x' : RealFiltration W.Sub} {a m A : ℝ} {N : ℕ}

theorem norm_sq_sub_le_sum (le : x' ≤ x) (nonpos : x ≤ const 0) (ha : 0 ≤ a) (hN : N * a = 1) :
    (‖x‖ ^ 2 - ‖x'‖ ^ 2) / 2 + (x.mean - x'.mean) ≤
      a * ∑ k ∈ range N, (meanAbove x (k * a - 1) - meanAbove x' (k * a - 1)) := by
  have integrable (y y' : RealFiltration W.Sub) : Integrable fun b => val (y.step b) - val (y'.step b) :=
    Pairing.integrable_sub_step y y' lipschitzWith_val
  have above (c : ℝ) : meanAbove x c - meanAbove x' c =
      ∫ b, (val ((x ⊔ const c).step b) - val ((x' ⊔ const c).step b)) := by
    rw [← mean_sub_mean_eq_integral, meanAbove, meanAbove, relVal_eq_val_sup_sub, relVal_eq_val_sup_sub]
    exact sub_sub_sub_cancel_right ..
  have norms : (‖x‖ ^ 2 - ‖x'‖ ^ 2) / 2 =
      ∫ b, (b * layerCakeIntegrand val x.step b - b * layerCakeIntegrand val x'.step b) := by
    rw [integral_sub x.integrable_mul x'.integrable_mul, EuclideanCone.norm_def, EuclideanCone.norm_def,
      dist_zero_sq_eq_integral, dist_zero_sq_eq_integral]
    ring
  have moments : Integrable fun b => b * layerCakeIntegrand val x.step b - b * layerCakeIntegrand val x'.step b :=
    x.integrable_mul.sub x'.integrable_mul
  simp only [above]
  rw [norms, mean_sub_mean_eq_integral, ← integral_add moments (integrable ..),
    ← integral_finset_sum _ fun _ _ => integrable .., ← integral_const_mul]
  refine integral_mono (moments.add (integrable ..)) ((integrable_finset_sum _ fun _ _ => integrable ..).const_mul a)
    fun b => ?_
  simp only [layerCakeIntegrand, step_sup, step_const]
  rcases lt_or_ge 0 b with pos | neg
  · simp [le_const_iff.1 nonpos b pos, le_const_iff.1 (le.trans nonpos) b pos]
  have nonneg : 0 ≤ val (x.step b) - val (x'.step b) := sub_nonneg.2 (val_mono (le b))
  have count (n : ℕ) : min (b + 1) (n * a) * (val (x.step b) - val (x'.step b)) ≤ a * ∑ k ∈ range n,
      (val (x.step b ⊔ if b ≤ k * a - 1 then ⊤ else ⊥) - val (x'.step b ⊔ if b ≤ k * a - 1 then ⊤ else ⊥)) := by
    induction n with
    | zero => simpa using mul_nonpos_of_nonpos_of_nonneg (min_le_right (b + 1) 0) nonneg
    | succ n ih =>
      rw [sum_range_succ, mul_add]
      push_cast
      split_ifs with h
      · rw [min_eq_left (by linarith)] at ih ⊢
        simpa using ih
      · rw [min_eq_right (by linarith)] at ih
        grw [min_le_right, sup_bot_eq, sup_bot_eq]
        linarith
  have := count N
  rw [min_eq_left (by linarith)] at this
  linarith

variable [IsSpace W]

theorem norm_le_of_mem (ha : 0 ≤ a) (mem : x ∈ Set.Icc (const (-a)) (const 0)) : ‖x‖ ≤ a := le_of_sq_le_sq (norm_sq_le_of_mem mem) ha

theorem abs_mean_sub_le_dist (x x' : RealFiltration W.Sub) : |x.mean - x'.mean| ≤ dist x x' := by
  have := Pairing.relVal_add_relVal_le_dist x x'
  simp only [show CompleteMetricLattice.mass W.Sub = 1 from IsSpace.dim_eq, sqrt_one, one_mul, mul_one] at this
  have sub : x.mean - x'.mean = _ := val_sub_val x x'
  exact abs_le.2 ⟨by linarith [relVal_nonneg x x'], by linarith [relVal_nonneg x' x]⟩

variable {K : Type} [Fintype K] {P : PrimeDepths Λ} {bad : Finset ℕ} {law : ℕ → K → ℝ} (V : PlaceDepths P bad law)
  {s s' : Finset ℕ} {y y' : K → RealFiltration W.Sub}

theorem sub_terms_le_sum (hA : 0 < A) (apart : Disjoint s s') (good : ∀ p ∈ s', p.Prime ∧ p ∉ bad) (ha : 0 ≤ a)
    (hN : N * a = 1) (nonpos : ∀ g, y g ≤ const 0) (mem : ∀ g, y' g ∈ Set.Icc (const (-a)) (const 0))
    (mean : ∀ g, (y' g).mean ≤ -m) :
    weight s' * m - (weight s' * a) ^ 2 / 2 - a * ∑ k ∈ range N,
      (meanAbove (centre V s A fun _ => y) (k * a - 1) - meanAbove (centre₂ V s s' A y y') (k * a - 1)) ≤
        terms V s' A (fun _ => y') (centre V s A fun _ => y) := by
  have zero : (const 0 : RealFiltration W.Sub) = 0 := by ext; simp [step_const, step_zero]
  have mono {s : Finset ℕ} {z z' : ℕ → K → RealFiltration W.Sub} (le : ∀ p g, z p g ≤ z' p g) :
      centre V s A z ≤ centre V s A z' := fun b => by
    simp only [centre, Fibres.step_inv_smul hA]
    exact barycentre_mono (apart_div V hA _) (fun v _ => le v.1 v.2) _
  have same : (centre V s A fun _ => y) = centre₂ V s s' A y fun _ => 0 := by
    rw [centre_congr V (z' := fun p => if p ∈ s then y else fun _ => 0) fun p hp => (if_pos hp).symm, centre₂, centre,
      centre, barycentre_subset (s := (s ∪ s') ×ˢ univ) (apart_div V hA _).1 _
        (product_subset_product_left subset_union_left) fun v _ out => by rw [if_neg (by simpa using out)]]
  have le : centre₂ V s s' A y y' ≤ centre V s A fun _ => y := by
    rw [same]
    exact mono fun p g => by split_ifs; exacts [le_rfl, (mem g).2.trans zero.le]
  have below : (centre V s A fun _ => y) ≤ const 0 := by
    refine (mono (z' := fun _ _ => 0) fun _ g => (nonpos g).trans zero.le).trans ?_
    simp [centre, barycentre_zero (apart_div V hA _), zero]
  have means : (centre₂ V s s' A y y').mean ≤ (centre V s A fun _ => y).mean + weight s' * -m := by
    rw [← sum_size_eq V hA good]
    simp only [centre, mean_smul, mean_barycentre (apart_div V hA _), coe_toNNReal _ (inv_pos.2 hA).le, ← mul_add,
      sum_product, sum_union apart]
    gcongr with p hp g _ p hp g
    · exact size_nonneg (depth_nonneg V hA p g)
    · rw [if_pos hp]
    · exact size_nonneg (depth_nonneg V hA p g)
    · rw [if_neg (disjoint_right.1 apart hp)]; exact mean g
  linarith [norm_sq_sub_le_sum le below ha hN,
    norm_centre₂_sq_le V hA apart y ha fun g => norm_le_of_mem ha (mem g)]

end FontaineMazurTheory.DeRham.Bezout
