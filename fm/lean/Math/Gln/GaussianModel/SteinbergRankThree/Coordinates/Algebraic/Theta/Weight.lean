import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.Theta.Defs
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.Theta.FibrePolynomial
import Gln.GaussianModel.SteinbergRankThree.Lamination.PoincareSeries.LineBundleAction
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.CanonicalBundle

noncomputable section

namespace SteinbergRankThree.Coordinates.Theta
open Filter Topology GaussianFoundations Maass RankTwoForms Half Lam MeasureTheory
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {w₀ w w' : ℝ}

theorem finite_shifts {C : Set AffineTransversal} (c : IsCompact C) (R) :
    {a : D | (∃ x ∈ C, Aff.ofShift a • x ∈ C) ∧ ∃ y ∈ region AffineLeaf R, Aff.ofShift a • y ∈ region AffineLeaf R}.Finite := by
  refine (finite_addr ((c.prod c).image (f := fun p : AffineTransversal × AffineTransversal => (p.1.2 - p.2.2) * (p.2.1.1⁻¹).1) (by fun_prop))
    (isCompact_univ_pi fun _ => isCompact_closedBall (0 : Row) (ℓ ^ R * ℓ ^ R))).subset fun a ⟨⟨x, p, q⟩, y, u, v⟩ =>
      ⟨⟨(_, x), ⟨q, p⟩, by simp [ofShift_smul_affineTransversal]⟩, fun j _ => mem_closedBall_zero_iff.2 (?_ : ‖matL a j‖₊ ≤ ℓ ^ R * ℓ ^ R)⟩
  simp only [ofShift_smul, mem_region_aff, pi_nnnorm_le_iff] at u v
  grw [y.1.le_height_mul_form, mem_region_iff_height.1 u.1]
  gcongr; simpa [Aff.site_vec] using nnnorm_sub_le_of_le (v.2 j) (u.2 j)

instance : IsFoliation AffineLeaf Aff AffineTransversal where
  transversal := inferInstance
  leafAction := inferInstance
  openPos := inferInstance
  free {a x} e := Aff.ext (IsFoliation.free (P := Hs) (congrArg Prod.fst e)) (addr.injective (by simpa [Aff.smul_affineTransversal, -map_eq_zero] using congrArg Prod.snd e))
  proper {C} R c := by
    refine Set.Finite.of_finite_fibers Aff.lin ((IsFoliation.proper (P := Hs) (Γ := Γ) R (c.image continuous_fst)).subset ?_) fun γ _ => ?_
    · rintro _ ⟨a, ⟨⟨x, p, q⟩, y, u, v⟩, rfl⟩
      exact ⟨⟨_, ⟨x, p, rfl⟩, _, q, rfl⟩, y.1, (mem_region_aff.1 u).1, (mem_region_aff.1 v).1⟩
    obtain ⟨R', h⟩ := exists_region_smul AffineLeaf (Aff.ofLin γ)⁻¹ R
    refine ((finite_shifts (c.union (c.smul (Aff.ofLin γ)⁻¹)) (R ⊔ R')).image (Aff.mk γ)).subset ?_
    rintro a ⟨⟨⟨x, p, q⟩, y, u, v⟩, rfl⟩
    refine ⟨a.shift, ?_, rfl⟩
    simp only [Set.mem_ofPred_eq, eq_inv_mul_of_mul_eq a.ofLin_mul_ofShift, mul_smul]
    exact ⟨⟨x, .inl p, .inr ⟨_, q, rfl⟩⟩, y, region_mono le_sup_left u, region_mono le_sup_right (h _ v)⟩

theorem hasBoundedDistortion_height (z : Hs) : HasBoundedDistortion z.vec (height z) := fun x => ⟨z.form_le_height x, z.le_height_mul_form x⟩

theorem growth_nonneg (y) : 0 ≤ growth y := Finset.sum_nonneg fun _ _ => potential_nonneg ..

@[simp] theorem growth_slide (a y) : growth (slide a y) = growth y := by
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  rw [← Metric.infDist_image (isometry_add_left (y.1.form (a j))) (x := y.2 j), ← Set.range_comp]
  exact congrArg _ ((add_left_surjective (a j)).range_comp y.1.form ▸ by simp [Function.comp_def])

@[simp] theorem growth_smul (a : Aff) (y) : growth (a • y) = growth y := by
  rw [← a.ofLin_mul_ofShift, mul_smul, ofShift_smul, ← growth_slide (matL a.shift) y, ofLin_smul, Γ.smul_Hs, Hs.sl_smul,
    show unitMat a.lin.1 = (Γ.toSL a.lin).toGL from Units.ext rfl]
  generalize slide _ y = y, Γ.toSL a.lin = γ
  have n := inv_ne_zero (y.1.factor_ne_zero γ.toGL)
  have e : (γ.toGL • y.1).vec = (y.1.factor γ.toGL)⁻¹ • site y.1.vec γ.1 := funext (Hs.vec_smul _ _)
  have r : Set.range (γ.toGL • y.1).form = (y.1.factor γ.toGL)⁻¹ • Set.range y.1.form := by
    rw [← (Matrix.vecMul_surjective_iff_isUnit.2 γ.toGL.isUnit).range_comp y.1.form, Set.smul_set_range]; exact congrArg _ (funext (Hs.form_smul _ _))
  simp only [growth, e, r, Pi.smul_apply, infDist_smul₀ n, potential_smul _ n, mul_div_cancel_left₀ _ (norm_ne_zero_iff.2 n)]
  simp [(hasBoundedDistortion_height y.1).potential_site]

theorem growth_le (y : AffineLeaf) : growth y ≤ 3 * (height y.1 * ‖y.2‖) ^ 3 := by
  have (j : Fin 3) : Metric.infDist (y.2 j) (Set.range y.1.form) ≤ ‖y.2‖ :=
    (Metric.infDist_le_dist_of_mem (Set.mem_range_self 0)).trans (by simpa using norm_le_pi_norm y.2 j)
  have d := hasBoundedDistortion_height y.1
  exact (Finset.sum_le_sum fun j _ => (d.potential_mono (this j)).trans (d.potential_le (norm_nonneg _))).trans (by simp)

theorem growth_le_of_mem {R y} (h : y ∈ region AffineLeaf R) : growth y ≤ 3 * (ℓ : ℝ) ^ (6 * R) := by
  have ⟨a, (b : ‖y.2‖ ≤ ℓ ^ R)⟩ := mem_region_aff.1 h
  have a : (height y.1 : ℝ) ≤ ℓ ^ R := mem_region_iff_height.1 a
  grw [growth_le, a, b]; exact le_of_eq (by ring)

@[simp] theorem weight_slide (i : σ) (x a y) : weight w₀ w i x (slide a y) = weight w₀ w i x y := by simp [weight]

theorem weight_pos (i : σ) (x y) : 0 < weight w₀ w i x y := mul_pos (pow_pos (canon_pos _) _) (by simp [Real.exp_pos])

theorem weight_eq (i : σ) (x y) : weight w₀ w i x y = canon y.1 ^ expo w₀ i * Lam.size (w * growth y / Real.log ℓ) i := by
  have := (Real.log_pos RowVol.one_lt).ne'
  rw [weight]; congr 1; ext; rw [size_eq_exp, Real.coe_toNNReal _ (Real.exp_nonneg _)]; congr 1; field_simp

theorem weight_mono (h : w ≤ w') : weight (σ := σ) w₀ w ≤ weight w₀ w' := fun i x y => by
  have := growth_nonneg y
  unfold weight; gcongr

theorem isMetric_weight (w₀ w) : IsMetric (weight (σ := σ) w₀ w) := by
  have k (R) : ∃ t, ∀ y ∈ region AffineLeaf R, |w * growth y / Real.log ℓ| ≤ t :=
    ⟨|w| * (3 * ℓ ^ (6 * R)) / |Real.log ℓ|, fun y m => by grw [abs_div, abs_mul, abs_of_nonneg (growth_nonneg y), growth_le_of_mem m]⟩
  rw [funext₃ weight_eq]
  exact ((isMetric_metric w₀).comp continuous_fst measurable_fst (isFn_fst (𝕜 := ⊥))).mul
    ⟨⟨fun _ => .const _, fun R _ => (k R).imp fun t h => .of_forall fun i y m => Lam.size_mono (abs_le.1 (h y m)).2⟩,
      fun R _ => (k R).elim fun t h => ⟨-t, .of_forall fun i y m => Lam.size_mono (abs_le.1 (h y m)).1⟩⟩

theorem bundle_apply (a : Aff) (i : σ) (y) : bundle w₀ a i y = canonical w₀ a.lin i y.1 := rfl

@[simp] theorem bundle_ofShift (a : D) (i : σ) (y) : bundle w₀ (.ofShift a) i y = 1 := (canonical w₀).one i _

theorem keeps_weight (w₀ w) : (bundle (σ := σ) w₀).Keeps (weight w₀ w) := fun a => (keeps_metric w₀ a.lin).mono fun i h x y => by
  rw [weight, growth_smul, ← mul_assoc]; exact congrArg (· * _) (h x.1 y.1)

variable {L : Lam.Label K AffineLeaf Aff AffineTransversal} {s : L.Fun}

theorem act_ofShift (a : D) : L.act (bundle w₀) (.ofShift a) = L.push (.ofShift a) := by
  rw [Lam.Label.act, show bundle (σ := σ) w₀ (.ofShift a) = fun _ => 1 from funext₂ (bundle_ofShift a), Jets.mul_one', one_mul]

theorem mem_thetas : s ∈ thetas L w₀ w ↔ s ∈ L.sections (bundle w₀) ∧ ∃ t, L.Le s fun i x y => Lam.size t i * weight w₀ w i x y :=
  Lam.Label.mem_T (isMetric_weight ..).1

theorem thetas_le : thetas L w₀ w ≤ L.sections (bundle w₀) := inf_le_left

theorem thetas_mono (h : w ≤ w') : thetas L w₀ w ≤ thetas L w₀ w' := inf_le_inf_left _ (Submodule.span_mono fun _ b => Cuts.Le.trans b (weight_mono h))

end SteinbergRankThree.Coordinates.Theta
