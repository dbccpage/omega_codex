import Gln.GaussianModel.RationalPoints.Construction.Reading.Defs
import Gln.GaussianModel.RationalPoints.Elliptic.LineBundles.DeterminantalPolynomials
import Mathlib.Analysis.InnerProductSpace.Positive

noncomputable section
namespace GaussianFoundations.Points.Construction
open Complex ComplexConjugate Filter Topology MeasureTheory Galois Matrix
open scoped ComplexOrder
variable {σ : Type} [Fintype σ] {m : Matrix σ σ ℂ}

scoped instance countable_gaussian : Countable GaussianInt :=
  Function.Injective.countable (f := fun a : GaussianInt => (a.re, a.im)) fun _ _ => by simp [Zsqrtd.ext_iff]

theorem measurable_form (c : σ → σ → ℂ) : Measurable fun m : Matrix σ σ ℂ => ∑ j, ∑ l, c j l * m j l :=
  show Measurable fun m : σ → σ → ℂ => ∑ j, ∑ l, c j l * m j l by fun_prop

@[fun_prop] theorem measurable_rowHeight (a : σ → GaussianInt) : Measurable (rowHeight a) := measurable_re.comp (measurable_form _)

theorem posSemidef_of_rows (h : ∀ a : σ → GaussianInt, 0 ≤ ∑ j, ∑ l, conj (a j : ℂ) * (a l : ℂ) * m j l) : m.PosSemidef := by
  classical
  have key (v : σ → ℂ) : 0 ≤ ∑ j, ∑ l, conj (v j) * v l * m j l := by
    have r (x : ℝ) : Tendsto (fun n : ℕ => ⌊n * x⌋ / (n : ℝ)) atTop (𝓝 x) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_inv_atTop_nhds_zero_nat.const_sub x) tendsto_const_nhds ?_ ?_ <;>
        filter_upwards [eventually_gt_atTop 0] with n p <;> field_simp
      exacts [by linarith [Int.lt_floor_add_one (x * n)], Int.floor_le _]
    let a (n : ℕ) j : GaussianInt := ⟨⌊n * (v j).re⌋, ⌊n * (v j).im⌋⟩
    have t : Tendsto (fun n j => (a n j : ℂ) / n) atTop (𝓝 v) := tendsto_pi_nhds.2 fun j => by
      simpa [a, GaussianInt.toComplex_def', add_div, mul_div_right_comm] using (r (v j).re).ofReal.add ((r (v j).im).ofReal.mul_const I)
    have c : Continuous fun v : σ → ℂ => ∑ j, ∑ l, conj (v j) * v l * m j l := by fun_prop
    refine ge_of_tendsto' ((c.tendsto v).comp t) fun n => (mul_nonneg (h (a n)) (zero_le_real.2 (sq_nonneg (n : ℝ)⁻¹))).trans_eq ?_
    simp only [Finset.sum_mul, Function.comp]; congr! 2; simp; ring
  refine isPositive_toEuclideanLin_iff.1 ((LinearMap.isPositive_iff_complex _).2 fun v => ?_)
  have p : 0 ≤ inner ℂ v (m.toEuclideanLin v) := (key v).trans_eq <| by
    simp [PiLp.inner_apply, mulVec, dotProduct, Finset.sum_mul]; congr! 2; ring
  obtain ⟨x, p, e⟩ := RCLike.nonneg_iff_exists_ofReal.1 p
  rw [← inner_conj_symm, ← e]; simpa

variable [DecidableEq σ]

@[simp] theorem rowHeight_single (j) : rowHeight (Pi.single j 1) m = (m j j).re := by simp [rowHeight, Pi.single_apply, -re_sum]

theorem rowHeight_pair (h : m.IsHermitian) (j l) (c : GaussianInt) :
    rowHeight (Pi.single j 1 + Pi.single l c) m = (m j j).re + normSq c * (m l l).re + 2 * (c * m j l).re := by
  simp only [rowHeight, Pi.add_apply, Pi.single_apply, map_add, apply_ite GaussianInt.toComplex, apply_ite conj, map_zero, add_mul, mul_add, ite_mul, mul_ite, zero_mul,
    mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← h.apply l j]; simp [normSq_apply]; ring

def polar (ω : (σ → GaussianInt) → ℝ) : Matrix σ σ ℂ := .of fun j l => ∑ r : Fin 4, (-I) ^ (r : ℕ) / 4 * ω (Pi.single j 1 + Pi.single l (⟨0, 1⟩ ^ (r : ℕ)))

omit [Fintype σ] in
@[fun_prop] theorem measurable_polar : Measurable (polar (σ := σ)) := measurable_pi_iff.2 fun _ => measurable_pi_iff.2 fun _ => by dsimp [polar]; fun_prop

theorem polar_rowHeight (h : m.IsHermitian) : polar (rowHeight · m) = m := by
  ext j l; simp only [polar, of_apply, rowHeight_pair h, map_pow, GaussianInt.toComplex_def']
  apply Complex.ext <;> simp [Fin.sum_univ_four, pow_succ] <;> ring

theorem hom_polar (d : Herm σ →+ ℝ) (a : σ → GaussianInt) : ∑ j, ∑ l, conj (a j : ℂ) * (a l : ℂ) * polar (fun a => d (.square a)) j l = d (.square a) := by
  simpa [Herm.deriv_apply, polar] using (Herm.hom_eq (ofRealHom.toAddMonoidHom.comp d) (.square a)).symm

variable {T : Type} [MeasurableSpace T] {μ : Measure T}

omit [Fintype σ] in
theorem integral_polar {f : T → (σ → GaussianInt) → ℝ} (i : ∀ a, Integrable (f · a) μ) (j l) :
    Integrable (fun t => polar (f t) j l) μ ∧ ∫ t, polar (f t) j l ∂μ = polar (fun a => ∫ t, f t a ∂μ) j l := by
  have (c : ℂ) a : Integrable (fun t => c * f t a) μ := (i a).ofReal.const_mul c
  simp only [polar, of_apply]
  exact ⟨integrable_finsetSum _ fun _ _ => this .., (integral_finsetSum _ fun _ _ => this ..).trans (by simp [integral_const_mul, integral_complex_ofReal])⟩

theorem integral_form {τ : Type} [Fintype τ] {f : τ → τ → T → ℂ} (i : ∀ j l, Integrable (f j l) μ) (c : τ → τ → ℂ) :
    ∫ t, ∑ j, ∑ l, c j l * f j l t ∂μ = ∑ j, ∑ l, c j l * ∫ t, f j l t ∂μ := by
  simp (disch := (intros; fun_prop)) only [integral_finsetSum, integral_const_mul]

omit [DecidableEq σ] in
theorem ext_rows {K : Lin} [Ranked K] [Complete K] {g g' : Label K (Matrix σ σ ℂ)} (p : ∀ᵐ m ∂g.law, m.IsHermitian) (p' : ∀ᵐ m ∂g'.law, m.IsHermitian)
    (h : ∀ a, g.map (rowHeight a) = g'.map (rowHeight a)) : g = g' := by
  classical
  have key {g : Label K (Matrix σ σ ℂ)} (p : ∀ᵐ m ∂g.law, m.IsHermitian) : (g.map fun m a => rowHeight a m).map polar = g := by
    rw [Label.map_map]; exact (Label.map_eq_of_ae (k := measurable_id) (p.mono fun _ => polar_rowHeight)).trans g.map_id
  rw [← key p, ← key p']; congr 1; exact Label.ext_pi fun a => by simpa using h a

end GaussianFoundations.Points.Construction
