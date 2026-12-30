import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.TateCurve.AdditionFormulas
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.ThetaFunctions.Defs
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
noncomputable section
namespace SteinbergRankThree.Isogeny
open Complex
open scoped UpperHalfPlane Real ComplexConjugate
variable (τ : ℍ) (y z : ℂ)

namespace Jacobi

theorem θ_exp (a b : ℂ) : θ (exp a) (exp b) = jacobiTheta₂ (b / (2 * π * I)) (a / (π * I)) := tsum_congr fun k => by
  rw [term, ← exp_int_mul, ← exp_int_mul, ← exp_add, jacobiTheta₂_term]; congr 1; push_cast; field_simp; ring

theorem differentiable_θ {q α : ℂ} (h : ‖q‖ < 1) (n : q ≠ 0) (m : α ≠ 0) : Differentiable ℂ fun y => θ q (α * exp y ^ 2) := by
  rw [← exp_log n, ← exp_log m]; simp only [sq, ← exp_add, θ_exp]
  refine Differentiable.comp (g := (jacobiTheta₂ · _)) (fun z => differentiableAt_jacobiTheta₂_fst z ?_) (by fun_prop)
  simpa [← div_div, log_re] using div_neg_of_neg_of_pos (Real.log_neg (norm_pos_iff.2 n) h) Real.pi_pos

theorem differentiable_point {ρ : ℂ} (h : ‖ρ‖ < 1) (n : ρ ≠ 0) :
    (∀ a, Differentiable ℂ fun y => (point ρ (exp y)).x a) ∧ Differentiable ℂ fun y => (point ρ (exp y)).η := by
  have m := pow_ne_zero 4 n
  have d {α} := differentiable_θ (α := α) (norm_pow_lt h 4) m
  exact ⟨Fin.forall_fin_two.2 ⟨(d (by simp)).div_const _, ((differentiable_exp.mul (d (neg_ne_zero.2 m))).const_mul _).div_const _⟩,
    ((differentiable_exp.mul (d m)).mul (d one_ne_zero)).div_const _⟩

theorem flip (b c α β : ℂ) (e : exp (π * I * c) = α) (f : exp (π * c) = β) :
    θ (exp (-π)) (α * exp (π * I * b) ^ 2) = exp (-π * (b + c / 2) ^ 2) * θ (exp (-π)) (β * exp (π * b) ^ 2) := by
  simp only [← e, ← f, sq (exp _), ← exp_add, θ_exp, show (-π : ℂ) / (π * I) = I by simp [← div_div]]
  rw [jacobiTheta₂_functional_equation]
  congr 1
  · simp only [neg_mul I, I_mul_I, neg_neg, one_cpow, div_one, one_mul]; congr 1; field_simp; ring
  · congr 1
    · field_simp
    · simp

theorem flips (b : ℂ) : letI q := -exp (-π); letI c := exp (-π * b ^ 2); letI v := exp (π * I * b); letI w := exp (π * b)
    θ₁ q v = c * I * θ₁ q w ∧ θ₂ q v = c * exp (π / 4) * θ₃ q w ∧ θ₃ q v = c / exp (π / 4) * θ₂ q w ∧ θ₄ q v = c * θ₄ q w := by
  simp only [θ₁, θ₂, θ₃, θ₄, θ_neg, ← neg_mul, neg_neg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [flip b (I - 1) _ (-exp (-π)) (by simp [mul_sub, mul_assoc]) (by simp [mul_sub, exp_sub, exp_neg, neg_div])]
    conv_rhs => rw [← exp_pi_div_two_mul_I]
    simp only [← mul_assoc, ← exp_add]; congr 2; linear_combination -π / 4 * I_sq
  · rw [flip b I _ (-1) (by simp [mul_assoc]) (by simp)]
    simp only [← mul_assoc, ← exp_add]; congr 2; linear_combination -π / 4 * I_sq
  · rw [flip b (-1) _ (exp (-π)) (by simp [exp_neg]) (by simp)]
    simp only [← mul_assoc, ← exp_add, ← exp_sub]; congr 2; ring
  · rw [flip b 0 _ 1 (by simp) (by simp)]; simp

theorem point_flip {ρ : ℂ} (e : ρ ^ 4 = -exp (-π)) (b : ℂ) : point ρ (exp (π * I * b)) = ((point ρ (exp (π * b))).turn I).scale (exp (-π * b ^ 2)) := by
  simp only [point, Pt.turn, Pt.scale, e, flips]
  generalize θ₂ (-exp (-π)) 1 * θ₃ (-exp (-π)) 1 = c
  congr 1 <;> field_simp

theorem ofRoot_flip {ρ : ℂ} (n : ρ ≠ 0) (h : ‖ρ‖ < 1) (e : ρ ^ 4 = -exp (-π)) : ofRoot (root ρ) = 0 := by
  have f := (flips 0).2.1
  simp only [mul_zero, exp_zero, zero_pow two_ne_zero, one_mul, ← e] at f
  have r : root ρ ^ 4 = -1 := by
    rw [root_eq n, f, ← mul_assoc, mul_div_cancel_right₀ _ (constants_ne h n).2.1, mul_pow, e, ← exp_nat_mul, neg_mul, ← exp_add]
    simp [mul_div_cancel₀]
  have := root_ne h n
  rw [ofRoot]; field_simp; simp [r]

def quarter : ℂ := exp (-π * I / 2 / (1 + τ))
def angle : ℂ := exp (2 * π * I / (1 + τ) * y)
def gauge : ℂ := exp (π / τ.im * conj (1 + τ : ℂ) * (y ^ 2 / (1 + τ) + y / 2))

theorem one_add_ne : (1 + τ : ℂ) ≠ 0 := fun e => τ.im_ne_zero (by simpa using congrArg im e)
theorem quarter_ne : quarter τ ≠ 0 := exp_ne_zero _
theorem angle_ne : angle τ y ≠ 0 := exp_ne_zero _
theorem angle_add : angle τ (y + z) = angle τ y * angle τ z := by simp [angle, mul_add, exp_add]
theorem angle_sub : angle τ (y - z) = angle τ y / angle τ z := by simp [angle, mul_sub, exp_sub]

theorem norm_quarter : ‖quarter τ‖ < 1 := by
  have := normSq_pos.2 (one_add_ne τ)
  rw [quarter, norm_exp, Real.exp_lt_one_iff, div_re]; simp [neg_div]; positivity

end Jacobi
open Jacobi

def parameter : ℂ := ofRoot (root (quarter τ))
def jacobi : Pt ℂ := (point (quarter τ) (angle τ y)).scale (Jacobi.gauge τ y)

def drift : ℂ := exp (π / τ.im * conj (1 + τ : ℂ) * y)

theorem Jacobi.gauge_sq : gauge τ y ^ 2 * gauge τ z ^ 2 = drift τ z * gauge τ (y + z) * gauge τ (y - z) := by
  simp only [gauge, drift, sq, ← exp_add]; congr 1; ring

theorem jacobi_period (p) : jacobi τ (y + period τ p) = (jacobi τ y).scale (multiplier τ 2 ((1 + τ) / 2) p y) := by
  have n := one_add_ne τ
  obtain ⟨j, e⟩ : ∃ j : ℤ, period τ p = p.2 * (1 + τ) - j := ⟨p.2 - p.1, by simp [period]; ring⟩
  have a : angle τ (y + period τ p) = (quarter τ ^ 4) ^ j * angle τ y := by
    simp only [angle, quarter, ← exp_nat_mul, ← exp_int_mul, ← exp_add, e]
    exact exp_eq_exp_iff_exists_int.2 ⟨p.2, by push_cast; field_simp; ring⟩
  rw [jacobi, jacobi, a, ← point_period (quarter_ne τ) (angle_ne τ y) j]
  simp only [Pt.scale_scale]; congr 1
  simp only [multiplier, (even_two_mul _).neg_one_zpow, one_mul, Jacobi.gauge, term, angle, quarter, ← exp_nat_mul, ← exp_int_mul,
    ← exp_add_pi_mul_I, ← exp_add, e]
  refine exp_eq_exp_iff_exists_int.2 ⟨j * p.2, ?_⟩
  have c : conj (1 + τ : ℂ) = 1 + τ - 2 * τ.im * I := by apply Complex.ext <;> simp; ring
  have v : (τ.im : ℂ) ≠ 0 := mod_cast τ.im_ne_zero
  generalize (1 + τ : ℂ) = ω at *
  simp only [map_sub, map_mul, map_intCast, c]; push_cast; field_simp; ring

theorem jacobi_x_mem (a) : (fun y => (jacobi τ y).x a) ∈ Sec τ 2 ((1 + τ) / 2) := by
  refine ⟨?_, fun p y => by simp [jacobi_period]⟩
  simp only [jacobi, Pt.scale_x, Jacobi.gauge]
  exact .mul (by fun_prop) (((differentiable_point (norm_quarter τ) (quarter_ne τ)).1 a).comp (differentiable_id.const_mul _))

theorem jacobi_η_mem : (fun y => (jacobi τ y).η) ∈ Sec τ 4 (1 + τ) := by
  refine ⟨.mul (by unfold Jacobi.gauge; fun_prop) ((differentiable_point (norm_quarter τ) (quarter_ne τ)).2.comp (differentiable_id.const_mul _)),
    fun p y => ?_⟩
  simp only [jacobi_period, Pt.scale_η, multiplier, (even_two_mul _).neg_one_zpow, (Even.mul_right (by decide : Even (4 : ℤ)) _).neg_one_zpow,
    one_mul, sq, ← exp_add, smul_eq_mul]
  congr 2; push_cast; ring

theorem parameter_sq_ne : parameter τ ^ 2 ≠ 1 := ofRoot_sq_ne (norm_quarter τ) (quarter_ne τ)
theorem jacobi_lies : (jacobi τ y).Lies (parameter τ) := (point_lies (norm_quarter τ) (quarter_ne τ) (angle_ne _ _)).scale _
theorem jacobi_zero : jacobi τ 0 = ⟨1, 0, 1⟩ := by simp [jacobi, angle, Jacobi.gauge, point_one (norm_quarter τ) (quarter_ne τ)]

theorem jacobi_neg : jacobi τ (-y) = ((jacobi τ y).turn (-1)).scale (drift τ (-y)) := by
  rw [jacobi, jacobi, Pt.turn_scale, Pt.scale_scale, ← point_inv (quarter_ne τ) (angle_ne _ _), angle, angle, mul_neg, exp_neg]
  simp only [Jacobi.gauge, drift, ← exp_add]; congr 2; ring

theorem jacobi_segre (a b) : (jacobi τ y).segre (jacobi τ z) a b = drift τ z * ((jacobi τ (y + z)).x a * (jacobi τ (y - z)).x b) := by
  simp only [jacobi, Pt.segre_scale, Pt.scale_x, point_segre (norm_quarter τ) (quarter_ne τ) (angle_ne _ _) (angle_ne _ _), angle_add, angle_sub, gauge_sq]
  ring

theorem jacobi_add : (jacobi τ y).add (parameter τ) (jacobi τ z) = (jacobi τ (y + z)).scale (drift τ z * (jacobi τ (y - z)).x₀) := by
  simp only [jacobi, parameter, Pt.add_scale, Pt.scale_x₀, point_add (norm_quarter τ) (quarter_ne τ) (angle_ne _ _) (angle_ne _ _), angle_add, angle_sub,
    gauge_sq, Pt.scale_scale]
  congr 1; ring

theorem jacobi_ne_zero : ∃ a, (jacobi τ y).x a ≠ 0 := by
  by_contra! h
  have d := (jacobi_x_mem τ 0).1
  obtain e | e := AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (fun z _ => (d.comp (differentiable_id.const_add y)).analyticAt z)
    (fun z _ => (d.comp (differentiable_id.const_sub y)).analyticAt z)
    (fun z _ => by simpa [Pt.segre, drift, show _ ∧ _ by simpa using h] using (jacobi_segre τ y z 0 0).symm) isPreconnected_univ
  · simpa [jacobi_zero] using e (-y)
  · simpa [jacobi_zero] using e y

theorem Jacobi.inv_one_add : (1 + UpperHalfPlane.I : ℂ)⁻¹ = (1 - I) / 2 := inv_eq_of_mul_eq_one_left (by simp; linear_combination -I_sq / 2)

theorem Jacobi.quarter_I : quarter .I ^ 4 = -exp (-π) := by
  rw [quarter, ← exp_nat_mul, ← exp_sub_pi_mul_I, div_eq_mul_inv, inv_one_add]; congr 1; push_cast; linear_combination π * I_sq

theorem jacobi_I_mul : jacobi .I (I * y) = ((jacobi .I y).turn I).scale (exp (π * I * y)) := by
  have a (y) : angle .I y = exp (π * ((1 + I) * y)) := by rw [angle, div_eq_mul_inv, inv_one_add]; congr 1; linear_combination -π * y * I_sq
  rw [jacobi, jacobi, a, a, show π * ((1 + I) * (I * y)) = π * I * ((1 + I) * y) by ring, point_flip quarter_I]
  simp only [Pt.turn_scale, Pt.scale_scale, Jacobi.gauge, ← exp_add, div_eq_mul_inv, inv_one_add]
  congr 2; simp; grind [I_sq]

theorem parameter_I : parameter .I = 0 := ofRoot_flip (quarter_ne _) (norm_quarter _) quarter_I

end SteinbergRankThree.Isogeny
