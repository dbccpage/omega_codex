import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.ThetaFunctions.Liouville
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.Complex.LocallyUniformLimit
noncomputable section
namespace SteinbergRankThree.Isogeny
open Complex Set Filter
open scoped UpperHalfPlane Real ComplexConjugate Topology
variable {q u : ℂ}

def qProd (q u : ℂ) : ℂ := ∏' n : ℕ, (1 + -(q ^ n * u))

theorem qProd_summable (h : ‖q‖ < 1) (u : ℂ) : Summable fun n : ℕ => ‖-(q ^ n * u)‖ := by
  simpa using (summable_geometric_of_lt_one (norm_nonneg q) h).mul_right ‖u‖

theorem qProd_eq (h : ‖q‖ < 1) (u : ℂ) : qProd q u = (1 - u) * qProd q (q * u) := by
  rw [qProd, tprod_eq_zero_mul']
  · simp [qProd, pow_succ, mul_assoc, sub_eq_add_neg]
  · simpa [pow_succ, mul_assoc] using _root_.multipliable_one_add_of_summable (qProd_summable h (q * u))

theorem qProd_eq_zero (h : ‖q‖ < 1) (z : qProd q u = 0) : ∃ n : ℕ, q ^ n * u = 1 := by
  by_contra! n
  exact tprod_one_add_ne_zero_of_summable (fun i e => n i (by linear_combination -e)) (qProd_summable h u) z

theorem differentiable_qProd (h : ‖q‖ < 1) : Differentiable ℂ (qProd q) := fun u => by
  have k := ((summable_geometric_of_lt_one (norm_nonneg q) h).mul_right (‖u‖ + 1)).hasProdLocallyUniformlyOn_nat_one_add
    (f := fun n x => -(q ^ n * x)) (Metric.isOpen_ball (x := 0) (ε := ‖u‖ + 1))
    (.of_forall fun n x m => by simp at m ⊢; gcongr) (by fun_prop)
  exact (TendstoLocallyUniformlyOn.differentiableOn k (.of_forall fun s => by fun_prop) Metric.isOpen_ball).differentiableAt
    (Metric.isOpen_ball.mem_nhds (by simp))

variable {τ : ℍ}

theorem Sec.of_jacobi {f : ℂ → ℂ} (h : Differentiable ℂ f) (a : ∀ y, f (y + 1) = f y)
    (b : ∀ y, f (y + τ) = -exp (-(2 * π * I * (y + τ))) * f y) : (fun y => exp (π / τ.im * y ^ 2 / 2 + π * I * y) * f y) ∈ Sec τ 1 0 := by
  refine ⟨by fun_prop, .of_generators (fun y => ?_) fun y => ?_⟩
  · simp only [a, multiplier_eq_exp, smul_eq_mul, ← mul_assoc, ← exp_add]; congr 2
    simp [period_apply]; ring
  · simp only [b, multiplier, period_apply]; norm_num
    simp only [← mul_assoc, ← exp_add]; congr 2
    linear_combination -(y + τ / 2) * scaled_conj τ

theorem exists_simple_sec (τ : ℍ) : ∃ s ∈ Sec τ 1 0, s 0 = 0 ∧ deriv s 0 ≠ 0 ∧ ∀ y, s y = 0 → y ∈ periods τ := by
  let e (y : ℂ) := exp (2 * π * I * y)
  have h : ‖e τ‖ < 1 := by simp [e, norm_exp]; exact mul_pos (by positivity) τ.im_pos
  have add (x y) : e (x + y) = e x * e y := by simp [e, mul_add, exp_add]
  let P (y : ℂ) := qProd (e τ) (e y)
  have dP : Differentiable ℂ P := (differentiable_qProd h).comp (by fun_prop)
  have one (y) : P (y + 1) = P y := by simp only [P, add]; simp [e]
  have step (y) : P y = (1 - e y) * P (y + τ) := by simp only [P, add]; rw [qProd_eq h, mul_comm (e τ)]
  have zero {y} (z : P y = 0) : ∃ (n : ℕ) (m : ℤ), n * (τ : ℂ) + y = m := by
    refine (qProd_eq_zero h z).imp fun n k => ?_
    simp only [e, ← exp_nat_mul, ← exp_add] at k
    exact (exp_eq_one_iff.1 k).imp fun m k => mul_left_cancel₀ two_pi_I_ne_zero (by linear_combination k)
  refine ⟨_, Sec.of_jacobi (f := fun y => P (-y) * P (y + τ)) (by fun_prop) (fun y => ?_) fun y => ?_, ?_, ?_, fun y z => ?_⟩
  · rw [add_right_comm, one, ← one]; simp
  · have k : e (-(y + τ)) * e (y + τ) = 1 := by rw [← add, neg_add_cancel]; simp [e]
    rw [step (-(y + τ)), step (y + τ), show -(y + τ) + τ = -y by ring, ← mul_neg]
    change _ = -e _ * _
    linear_combination -P (-y) * P (y + τ + τ) * k
  · simp [step 0, e]
  · have n : P τ ≠ 0 := fun z => by
      obtain ⟨n, m, k⟩ := zero z
      have k := congrArg im k
      simp at k; nlinarith [τ.im_pos, n.cast_nonneg (α := ℝ)]
    have k : HasDerivAt (fun y => 1 - e (-y)) _ 0 := (((hasDerivAt_neg (0 : ℂ)).const_mul (2 * π * I)).cexp).const_sub 1
    have l : DifferentiableAt ℂ (fun y : ℂ => exp (π / τ.im * y ^ 2 / 2 + π * I * y) * (P (-y + τ) * P (y + τ))) 0 := by fun_prop
    rw [((k.mul l.hasDerivAt).congr_of_eventuallyEq (.of_forall fun y => ?_)).deriv]
    · simp [e, n]
    · simp only [Pi.mul_apply, step (-y)]; ring
  · simp only [mul_eq_zero, exp_ne_zero, false_or] at z
    rcases z with z | z <;> obtain ⟨n, m, k⟩ := zero z
    · exact mem_periods.2 ⟨-m, n, by push_cast; linear_combination k⟩
    · exact mem_periods.2 ⟨m, -n - 1, by push_cast; linear_combination -k⟩

theorem Sec.deriv_ne_zero {d : ℤ} {c y : ℂ} {f : ℂ → ℂ} (h : f ∈ Sec τ d c) (z : f 0 = 0) (n : deriv f 0 ≠ 0) (hy : y ∈ periods τ) :
    deriv f y ≠ 0 := by
  obtain ⟨p, rfl⟩ := hy
  have e := congrArg (deriv · 0) (funext (h.2 p))
  simp only [deriv_comp_add_const, smul_eq_mul, zero_add] at e
  rw [e, deriv_fun_mul (Differentiable.differentiableAt (by fun_prop)) (h.1 0)]
  simpa [z]
