import Gln.GaussianModel.RankTwo.Leaf.Statements
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
namespace RankTwoForms.Leaf.Tube
open Filter Topology Finset MeasureTheory
open scoped BigOperators

variable {f g : Angle → ℝ} {k j : ℕ} {p : RayPrime} {r e : ℝ}

theorem integrable_circle (f : Angle → ℝ) (c : Continuous f := by fun_prop) : Integrable f := c.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem bdd_circle (c : Continuous f) : Bdd f := ⟨_, (ContinuousMap.mk f c).norm_coe_le_norm⟩

theorem integral_circle_mono (h : ∀ θ, f θ ≤ g θ) (c : Continuous f := by fun_prop) (c' : Continuous g := by fun_prop) : ∫ θ, f θ ≤ ∫ θ, g θ :=
  integral_mono (integrable_circle f) (integrable_circle g) h

@[simp] theorem volume_circle : (volume : Measure Angle).real .univ = 1 := by simp [Measure.real]

theorem fold_eq (p k f θ) : fold p k f θ = (∑ b ∈ range (p.1 ^ k), f (θ + (b * p.inv ^ k : Adele))) / p.1 ^ k := by simp [fold, expect_eq_sum_div_card]

@[fun_prop] theorem continuous_fold (c : Continuous f) : Continuous (fold p k f) := by rw [funext (fold_eq p k f)]; fun_prop

theorem fold_sub (θ) : fold p k (fun θ => f θ - g θ) θ = fold p k f θ - fold p k g θ := expect_sub_distrib ..

theorem abs_fold_le (h : ∀ θ, |f θ| ≤ e) (θ) : |fold p k f θ| ≤ e :=
  (abs_expect_le ..).trans (expect_le (by simp [p.2.ne_zero]) fun _ _ => h _)

theorem integral_fold (c : Continuous f) : ∫ θ, fold p k f θ = ∫ θ, f θ := by
  simp only [fold_eq]
  rw [integral_div, integral_finsetSum _ fun _ _ => integrable_circle _]
  simp [integral_add_right_eq_self, p.2.ne_zero]

theorem hasSum_weights (h : 0 < r + j) : HasSum (fun i : ℕ => ((r + i + j) * (r + i + j + 1))⁻¹) (r + j)⁻¹ := by
  simp only [add_right_comm r _ (j : ℝ)]
  generalize r + j = s at h
  have t := ((tendsto_atTop_add_const_left _ s tendsto_natCast_atTop_atTop).inv_tendsto_atTop).const_sub s⁻¹
  rw [sub_zero] at t
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun _ => by positivity) _).2 (t.congr fun n => ?_)
  induction n with
  | zero => simp
  | succ n i => rw [sum_range_succ, ← i]; simp only [Pi.inv_apply]; push_cast; field_simp; ring

theorem norm_term_le (h : 0 < r + j) (b : ∀ θ, |f θ| ≤ e) (i : ℕ) (θ) :
    ‖(f θ - fold p (i + j + 1) f θ) / ((r + i + j) * (r + i + j + 1))‖ ≤ 2 * e * ((r + i + j) * (r + i + j + 1))⁻¹ := by
  have : 0 < r + i + j := by linarith [i.cast_nonneg (α := ℝ)]
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (a := _ * _) (by positivity), div_eq_mul_inv]
  gcongr; grw [abs_sub, b, abs_fold_le b, two_mul]

theorem abs_laplace_le (h : 0 < r + j) (b : ∀ θ, |f θ| ≤ e) (θ) : |laplace p j r f θ| ≤ 2 * e / (r + j) :=
  tsum_of_norm_bounded ((hasSum_weights h).mul_left _) (norm_term_le h b · θ)

theorem continuous_laplace (h : 0 < r + j) (c : Continuous f) : Continuous (laplace p j r f) :=
  continuous_tsum (by fun_prop) ((hasSum_weights h).mul_left _).summable (norm_term_le h (bdd_circle c).choose_spec)

theorem hasSum_laplace (h : 0 < r + j) (c : Continuous f) (θ) :
    HasSum (fun i : ℕ => (f θ - fold p (i + j + 1) f θ) / ((r + i + j) * (r + i + j + 1))) (laplace p j r f θ) :=
  (Summable.of_norm_bounded ((hasSum_weights h).mul_left _).summable (norm_term_le h (bdd_circle c).choose_spec · θ)).hasSum

theorem laplace_sub (h : 0 < r + j) (c : Continuous f) (c' : Continuous g) (θ) :
    laplace p j r (fun θ => f θ - g θ) θ = laplace p j r f θ - laplace p j r g θ :=
  (((hasSum_laplace h c θ).sub (hasSum_laplace h c' θ)).congr_fun fun i => by rw [fold_sub]; ring).tsum_eq

theorem integral_laplace (h : 0 < r + j) (c : Continuous f) : ∫ θ, laplace p j r f θ = 0 := by
  obtain ⟨e, b⟩ := bdd_circle c
  refine (hasSum_integral_of_dominated_convergence _ (fun _ => Continuous.aestronglyMeasurable (by fun_prop))
    (fun i => .of_forall (norm_term_le h b i)) (.of_forall fun _ => ((hasSum_weights h).mul_left _).summable) (integrable_const _)
    (.of_forall (hasSum_laplace h c))).unique (hasSum_zero.congr_fun fun i => ?_)
  rw [integral_div, integral_sub (integrable_circle f) (integrable_circle _), integral_fold c]; simp

end RankTwoForms.Leaf.Tube
