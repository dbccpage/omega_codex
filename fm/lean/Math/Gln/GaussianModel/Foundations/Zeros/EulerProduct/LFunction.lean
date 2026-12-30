import Gln.GaussianModel.Foundations.Zeros.EulerProduct.OrderOne

noncomputable section
namespace GaussianFoundations.Zeros.LFun
open Complex Filter Topology Set Statement ComplexConjugate

theorem Formula.isLFunction {a : ℝ → ℂ} {d r N : ℕ} {n : ℝ → ℕ} {U : ℕ → Matrix (Fin d) (Fin d) ℂ} (h : Formula a d r fun t => n t)
    (euler : ∀ p : ℕ, p.Prime → N ≤ p → ∀ s : ℂ, 0 < s.re → factorAt a p s = (1 - (p : ℂ) ^ (-s) • U p).det⁻¹) :
    ∃ F, IsLFunction U N r F ∧ ∀ t : ℝ, analyticOrderAt F (1 / 2 + t * I) = n t := by
  obtain ⟨B, A, e⟩ := h.second
  have prod {u} := Sparse.product_eq_exp (n := fun t => n t) (u := u) h.sparse
  obtain ⟨entire, order⟩ := h.orderOne (-A) (-(B.im * I))
  let D (s : ℂ) := s ^ r * Real.exp B.re ^ s * factorAtInfinity a s * ∏ p ∈ N.primesBelow, factorAt a p s
  have eq : D = fun s => s ^ r * exp (B.re * s) * exp (arch k0 a s) * exp (∑ p ∈ N.primesBelow, loc (fun j => a (j * Real.log p)) p s) := by
    ext s; simp only [D, factorAtInfinity_eq, factorAt_eq, exp_sum]
    rw [cpow_def_of_ne_zero (by simp), ← ofReal_log (Real.exp_pos _).le, Real.log_exp]
  have ne {s : ℂ} (p : 0 < s.re) : D s ≠ 0 := by simp [eq, ne_zero_of_re_pos p]
  have diff : DifferentiableOn ℂ D {s | 0 < s.re} := eq ▸ (DifferentiableOn.fun_mul (by fun_prop) h.differentiableOn_arch.cexp).fun_mul
    (DifferentiableOn.fun_sum fun p m => differentiableOn_loc (Nat.prime_of_mem_primesBelow m) fun _ _ => h.bound _).cexp
  refine ⟨fun s => product (fun t => n t) (up s) * exp (-(B.im * I) * s + -A) / D s, ⟨fun s l => ?_, entire.differentiableOn.div diff fun _ => ne,
    fun s p z => by_contra fun off => by simp [prod (up_im off), ne p] at z, a, _, exp (-A + conj A - B.im * I), _, h.measurable, h.bound,
    Real.exp_pos B.re, by simp [norm_exp], fun s p => (mul_div_cancel₀ _ (ne p)).symm, entire, order, fun s => ?_⟩, fun t => ?_⟩
  · have p := one_pos.trans l
    refine (congrArg (HasProd _ ·) ?_).mp ((hasProd_factorAt h.bound l N).congr_fun fun q => (euler q q.2.1 q.2.2 s p).symm)
    have := slitPlane_ne_zero (slit l).1
    have := slitPlane_ne_zero (slit l).2
    rw [show -(B.im * I) * s = B.re * s - B * s by linear_combination -s * re_add_im B]
    simp only [eq, prod (up_im' l), Int.cast_natCast, e s l, exp_add, exp_sub, exp_neg, exp_nat_mul, exp_log ‹s ≠ 0›, exp_log this, factorAt_eq,
      ← exp_sum, mul_pow]
    field_simp
  · rw [map_mul, conj_product, ← exp_conj, show conj (up (1 - conj s)) = up s by simp [up, map_ofNat]; ring, mul_left_comm, ← exp_add]
    congr 2; simp; ring
  · have p : 0 < (1 / 2 + t * I : ℂ).re := by simp
    have u : AnalyticAt ℂ (fun s => exp (-(B.im * I) * s + -A) / D s) (1 / 2 + t * I) :=
      .fun_div (by fun_prop) (diff.analyticAt ((isOpen_re 0).mem_nhds p)) (ne p)
    simp only [mul_div_assoc]
    refine (analyticOrderAt_mul ((Sparse.analyticAt_product (n := fun t => n t) h.sparse (.inr fun _ => by positivity)).comp analyticAt_up) u).trans ?_
    rw [u.analyticOrderAt_eq_zero.2 (div_ne_zero (exp_ne_zero _) (ne p)), add_zero,
      analyticOrderAt_comp_of_deriv_ne_zero analyticAt_up (by simp [(hasDerivAt_up _).deriv]), ← h.sparse.order_product]
    congr 1; unfold up; linear_combination -t * I_sq

end GaussianFoundations.Zeros.LFun
