import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.ThetaFunctions.JacobiProduct
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
noncomputable section
namespace SteinbergRankThree.Isogeny
open Complex
open scoped UpperHalfPlane Real ComplexConjugate
variable {τ : ℍ} {d : ℤ} {c a y : ℂ} {f : ℂ → ℂ} {α : Type*}

def sigma (τ : ℍ) (y : ℂ) : ℂ := exp (π / τ.im * y ^ 2 / 2 + π * I * y) * jacobiTheta₂ (y + (1 + τ) / 2) τ

@[fun_prop] theorem differentiable_sigma (τ : ℍ) : Differentiable ℂ (sigma τ) :=
  .mul (by fun_prop) (Differentiable.comp (g := (jacobiTheta₂ · τ)) (differentiableAt_jacobiTheta₂_fst · τ.im_pos) (by fun_prop))

@[fun_prop] theorem continuous_sigma (τ : ℍ) : Continuous (sigma τ) := (differentiable_sigma τ).continuous

@[fun_prop] theorem analyticAt_sigma (τ : ℍ) (y : ℂ) : AnalyticAt ℂ (sigma τ) y := (differentiable_sigma τ).analyticAt y

theorem sigma_mem (τ : ℍ) : sigma τ ∈ Sec τ 1 0 := by
  refine Sec.of_jacobi (f := fun y => jacobiTheta₂ (y + (1 + τ) / 2) τ)
    (Differentiable.comp (g := (jacobiTheta₂ · τ)) (differentiableAt_jacobiTheta₂_fst · τ.im_pos) (by fun_prop)) (fun y => ?_) fun y => ?_
  · rw [add_right_comm, jacobiTheta₂_add_left]
  · rw [add_right_comm, jacobiTheta₂_add_left', ← exp_sub_pi_mul_I]; congr 2; ring

theorem sigma_neg (y : ℂ) : sigma τ (-y) = -sigma τ y := by
  rw [sigma, sigma, ← jacobiTheta₂_neg_left, show y + (1 + τ) / 2 = -(-y + (1 + τ) / 2) + τ + 1 by ring, jacobiTheta₂_add_left,
    jacobiTheta₂_add_left', ← neg_mul, ← exp_sub_pi_mul_I, ← mul_assoc, ← exp_add]
  congr 2; ring

@[simp] theorem sigma_zero : sigma τ 0 = 0 := CharZero.eq_neg_self_iff.1 (by simpa using sigma_neg (τ := τ) 0)

theorem sigma_add_mem (τ : ℍ) (a : ℂ) : (fun y => sigma τ (y + a)) ∈ Sec τ 1 a := by simpa using Sec.shift (sigma_mem τ) a

theorem sigma_sub_mem (τ : ℍ) (a : ℂ) : (fun y => sigma τ (y - a)) ∈ Sec τ 1 (-a) := sigma_add_mem τ (-a)

theorem sigma_affine_mem (τ : ℍ) (r : ℤ) (b : ℂ) : (fun y => sigma τ (r * y + b)) ∈ Sec τ (r ^ 2) (r * b) := by
  simpa using Sec.scale (sigma_add_mem τ b) r

theorem prod_sigma_mem (τ : ℍ) (s : Finset α) (a : α → ℂ) : (fun y => ∏ i ∈ s, sigma τ (y - a i)) ∈ Sec τ s.card (-∑ i ∈ s, a i) := by
  simpa using Sec.prod s fun i _ => sigma_sub_mem τ (a i)

theorem sigma_nontrivial (τ : ℍ) : sigma τ ≠ 0 := fun h => by
  have z (y) : jacobiTheta₂ y τ = 0 := by simpa [sigma] using congrFun h (y - (1 + τ) / 2)
  have k := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := MeasureTheory.volume) (a := 0) (b := 1)
    (F := fun n (t : ℝ) => jacobiTheta₂_term n t τ) (fun n _ => ‖jacobiTheta₂_term n 0 τ‖)
    (fun n => Continuous.aestronglyMeasurable (by unfold jacobiTheta₂_term; fun_prop))
    (fun n => .of_forall fun t _ => by simp [norm_jacobiTheta₂_term])
    (.of_forall fun _ _ => (hasSum_jacobiTheta₂_term 0 τ.im_pos).summable.norm) intervalIntegrable_const
    (.of_forall fun t _ => hasSum_jacobiTheta₂_term t τ.im_pos)
  have e := k.unique (hasSum_single 0 fun n m => ?_)
  · simp [z, jacobiTheta₂_term] at e
  simp only [jacobiTheta₂_term, exp_add, intervalIntegral.integral_mul_const]
  rw [integral_exp_mul_complex (by simpa)]
  simp [mul_comm _ (n : ℂ)]

theorem exists_sigma_eq (τ : ℍ) : ∃ r ≠ (0 : ℂ), ∃ s : ℂ → ℂ, sigma τ = (fun y => r * s y) ∧ deriv s 0 ≠ 0 ∧ ∀ y, s y = 0 → y ∈ periods τ := by
  obtain ⟨s, m, z, n, k⟩ := exists_simple_sec τ
  obtain ⟨g, hg, e⟩ := entire_dvd (differentiable_sigma τ) m.1 fun a h =>
    ⟨Sec.deriv_ne_zero m z n (k a h), (sigma_mem τ).2.eq_zero_of_sub_mem sigma_zero (by simpa using k a h)⟩
  have l := Sec.eq_expUnit_of_nonpos (Sec.of_mul (sigma_mem τ) m (by rintro rfl; simp at n) hg e) le_rfl
  have e : sigma τ = fun y => g 0 * s y := funext fun y => by simp [e, l y, mul_comm]
  exact ⟨g 0, fun h => sigma_nontrivial τ (funext fun y => by simp [e, h]), s, e, n, k⟩

theorem sigma_eq_zero : sigma τ y = 0 ↔ y ∈ periods τ := by
  obtain ⟨r, n, s, e, -, k⟩ := exists_sigma_eq τ
  exact ⟨fun h => k y (by simpa [e, n] using h), fun h => (sigma_mem τ).2.eq_zero_of_sub_mem sigma_zero (by simpa)⟩

theorem sigma_ne_zero (h : y ∉ periods τ) : sigma τ y ≠ 0 := mt sigma_eq_zero.1 h

theorem deriv_sigma_ne_zero (h : y ∈ periods τ) : deriv (sigma τ) y ≠ 0 := by
  obtain ⟨r, n, s, e, k, -⟩ := exists_sigma_eq τ
  exact Sec.deriv_ne_zero (sigma_mem τ) sigma_zero (by simp [e, n, k]) h

theorem Sec.exists_factor (h : f ∈ Sec τ d c) (ha : f a = 0) : ∃ g ∈ Sec τ (d - 1) (c + a), ∀ y, f y = sigma τ (y - a) * g y := by
  obtain ⟨g, hg, e⟩ := entire_dvd h.1 (sigma_sub_mem τ a).1 fun y z =>
    ⟨by simpa [deriv_comp_sub_const] using deriv_sigma_ne_zero (sigma_eq_zero.1 z), h.2.eq_zero_of_sub_mem ha (sigma_eq_zero.1 z)⟩
  refine ⟨g, ?_, e⟩
  simpa using Sec.of_mul h (sigma_sub_mem τ a) (fun z => sigma_nontrivial τ (funext fun y => by simpa using congrFun z (y + a))) hg e

theorem Sec.exists_factors [Fintype α] {a : α → ℂ} (h : f ∈ Sec τ d c) (ap : Apart τ a) (ha : ∀ i, f (a i) = 0) :
    ∃ g ∈ Sec τ (d - Fintype.card α) (c + ∑ i, a i), ∀ y, f y = (∏ i, sigma τ (y - a i)) * g y := by
  classical
  suffices ∀ s : Finset α, ∃ g ∈ Sec τ (d - s.card) (c + ∑ i ∈ s, a i), ∀ y, f y = (∏ i ∈ s, sigma τ (y - a i)) * g y from this _
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨f, by simpa⟩
  | insert i s n ih =>
    obtain ⟨g, m, e⟩ := ih
    obtain ⟨u, m, k⟩ := Sec.exists_factor m ((mul_eq_zero.1 ((e _).symm.trans (ha i))).resolve_left
      (Finset.prod_ne_zero_iff.2 fun j l => sigma_ne_zero (ap (by grind))))
    exact ⟨u, Sec.cast m (by simp [n]; ring) (by simp [n]; ring), fun y => by rw [e, k, Finset.prod_insert n]; ring⟩
