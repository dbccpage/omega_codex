import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

namespace FormsAsCovers.Summit.Tempered

open Filter Topology Set Real

variable {f g : ℝ → ℂ} {c : ℂ} {a b w x y : ℝ}

section

variable (h : ∀ x, HasDerivAt f (c * f x + g x) x)
include h

theorem flow_sub_le {B B' : ℝ → ℝ} (d : ∀ t, HasDerivAt B (B' t) t) (le : x ≤ y) (small : ∀ t ∈ Icc x y, exp (-c.re * t) * ‖g t‖ ≤ B' t) :
    ‖(-c * y).exp * f y - (-c * x).exp * f x‖ ≤ B y - B x := by
  have der (t : ℝ) : HasDerivAt (fun t : ℝ => (-c * t).exp * f t - (-c * x).exp * f x) ((-c * t).exp * g t) t :=
    (((((hasDerivAt_id (t : ℂ)).const_mul (-c)).cexp.comp_ofReal).fun_mul (h t)).sub_const _).congr_deriv (by simp only [id]; ring)
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary (fun t _ => (der t).continuousAt.continuousWithinAt) (fun t _ => (der t).hasDerivWithinAt)
    (B := (B · - B x)) (by simp) (fun t => (d t).sub_const _) (fun t m => by simpa [Complex.norm_exp] using small t (Ico_subset_Icc_self m)) ⟨le, le_rfl⟩

theorem flow_exp_le (ne : c.re ≠ a) (le : x ≤ y) (small : ∀ t ∈ Icc x y, ‖g t‖ ≤ w * exp (a * t)) :
    |exp (-c.re * y) * ‖f y‖ - exp (-c.re * x) * ‖f x‖| ≤ w / (a - c.re) * exp ((a - c.re) * y) - w / (a - c.re) * exp ((a - c.re) * x) := by
  have := sub_ne_zero.2 ne.symm
  simpa [Complex.norm_exp] using (abs_norm_sub_norm_le _ _).trans (flow_sub_le h (fun t => (((hasDerivAt_id t).const_mul (a - c.re)).exp).const_mul (w / (a - c.re))) le
    fun t m => by grw [small t m, sub_mul, exp_sub, neg_mul, exp_neg, id]; apply le_of_eq; field_simp)

theorem flow_up (lt : c.re < a) (pos : 0 ≤ x) (small : ∀ t ∈ Icc 0 x, ‖g t‖ ≤ w * exp (a * t)) : ‖f x‖ ≤ (‖f 0‖ + w / (a - c.re)) * exp (a * x) := by
  have pw : 0 ≤ w / (a - c.re) := div_nonneg (by simpa using (norm_nonneg _).trans (small 0 ⟨le_rfl, pos⟩)) (by linarith)
  have k := (le_abs_self _).trans (flow_exp_le h lt.ne pos small)
  have one := mul_le_mul_of_nonneg_left (one_le_exp (mul_nonneg (sub_pos.2 lt).le pos)) (norm_nonneg (f 0))
  simp only [mul_zero, exp_zero] at k
  refine le_of_mul_le_mul_left ?_ (exp_pos (-c.re * x))
  rw [mul_left_comm, ← exp_add, ← add_mul, neg_add_eq_sub]; linarith

theorem flow_down (lt : a < c.re) (lt' : b < c.re) (bound : f =O[atTop] fun t => exp (b * t)) (small : ∀ t ≥ x, ‖g t‖ ≤ w * exp (a * t)) :
    ‖f x‖ ≤ w / (c.re - a) * exp (a * x) := by
  have lim {a} (l : a < c.re) : Tendsto (fun t => exp ((a - c.re) * t)) atTop (𝓝 0) := tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (sub_neg.2 l))
  have zero : Tendsto (fun t => exp (-c.re * t) * ‖f t‖) atTop (𝓝 0) :=
    ((Asymptotics.isBigO_refl _ _).mul bound.norm_left).trans_tendsto ((lim lt').congr fun t => by rw [← exp_add]; congr 1; ring)
  have k := le_of_tendsto_of_tendsto (zero.sub_const _).abs (((lim lt).const_mul _).sub_const _)
    ((eventually_ge_atTop x).mono fun y le => flow_exp_le h lt.ne' le fun t m => small t m.1)
  refine le_of_mul_le_mul_left ?_ (exp_pos (-c.re * x))
  rw [mul_left_comm, ← exp_add, ← add_mul, neg_add_eq_sub, ← neg_sub a, div_neg]; linarith [(abs_le.1 k).1]

theorem flow_period (pos : 0 ≤ x) (small : ∀ t ∈ Icc 0 x, ‖g t‖ ≤ w) : ‖f x - (c * x).exp * f 0‖ ≤ exp (c.re * x) * exp (|c.re| * x) * x * w := by
  have k := flow_sub_le h (fun t => (hasDerivAt_id t).const_mul (exp (|c.re| * x) * w)) pos fun t m => by
    have := m.1
    rw [mul_one]; gcongr; exacts [neg_le_abs _, m.2, small t m]
  convert mul_le_mul_of_nonneg_left k (norm_nonneg (c * x).exp) using 1
  · rw [← norm_mul]; simp [mul_sub, Complex.exp_neg]
  · simp [Complex.norm_exp]; ring

end

theorem zero_of_cancel {A : Type*} [CommRing A] [Algebra ℂ A] {I : Ideal A} {χ : A →ₐ[ℂ] ℂ} (zero : ∀ D ∈ I, χ D = 0) {a b : A}
    (int : IsIntegral ℂ (Ideal.Quotient.mk I a)) (cancel : ∀ D, (a - algebraMap ℂ A (χ a)) * D ∈ I → b * D ∈ I) : χ b = 0 := by
  obtain ⟨p, monic, root⟩ := int
  obtain ⟨q, e, no⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd monic.ne_zero (χ a)
  have mem : Polynomial.aeval a p ∈ I := Ideal.Quotient.eq_zero_iff_mem.1 ((Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ ℂ I) a p).symm.trans root)
  have key (j : ℕ) D (m : (a - algebraMap ℂ A (χ a)) ^ j * D ∈ I) : b ^ j * D ∈ I := by
    induction j generalizing D with
    | zero => simpa using m
    | succ j i => rw [pow_succ, mul_assoc]; exact i _ (mul_left_comm b _ D ▸ cancel _ (by rwa [← mul_assoc, ← pow_succ']))
  generalize p.rootMultiplicity (χ a) = j at e
  have := zero _ (key j (Polynomial.aeval a q) (by simpa [e] using mem))
  rw [map_mul, map_pow, ← Polynomial.aeval_algHom_apply] at this
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.1 this).resolve_right fun z => no (Polynomial.dvd_iff_isRoot.2 z))

end FormsAsCovers.Summit.Tempered
