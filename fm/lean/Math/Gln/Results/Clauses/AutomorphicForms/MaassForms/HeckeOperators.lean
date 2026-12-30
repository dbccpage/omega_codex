import Gln.Results.Clauses.AutomorphicForms.MaassForms.Statement

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Complex Matrix
open UpperHalfPlane hiding I

namespace MainClauses.ArithmeticGeometry.MaassFormsAdelic
open GeneralLinearForms.MainStatements₂.Classical2
open GeneralLinearForms.ClassicalForms (Tm HermiteNormalForms realGLOfMatrix)
open GeneralLinearForms.MainStatements₂.Least2 (HeckeDeterminantOperator anti)
open Quarter (maassHecke)

theorem mem_hermiteNormalForms_two_iff {n : ℕ} (hn : n ≠ 0) {C : Fin 2 → Fin 2 → ℕ} : C ∈ HermiteNormalForms 2 n ↔ C 0 0 * C 1 1 = n ∧ C 1 0 = 0 ∧ C 0 1 < C 1 1 := by
  simp only [HermiteNormalForms, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.prod_univ_two, Fin.forall_fin_two]
  refine ⟨fun h => ⟨h.2.1, h.2.2.2.1.1 (by decide), h.2.2.1.2.2 (by decide)⟩, fun ⟨a, b, c⟩ => ?_⟩
  have x := Nat.le_of_dvd hn.bot_lt (Dvd.intro _ a)
  have y := Nat.le_of_dvd hn.bot_lt (Dvd.intro_left _ a)
  refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, a, ?_⟩
  simp [b, c]

theorem sum_hermiteNormalForms_two {n : ℕ} (hn : n ≠ 0) (F : ℕ → ℕ → ℕ → ℂ) :
    ∑ C ∈ HermiteNormalForms 2 n, F (C 0 0) (C 0 1) (C 1 1) = ∑ x ∈ n.divisorsAntidiagonal, ∑ b ∈ Finset.range x.2, F x.1 b x.2 := by
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun C => ⟨(C 0 0, C 1 1), C 0 1⟩) (fun x => ![![x.1.1, x.2], ![0, x.1.2]]) ?_ ?_ ?_ ?_ fun _ _ => rfl
  · intro C h
    have := (mem_hermiteNormalForms_two_iff hn).1 h
    simp [this.1, this.2.2, hn]
  · intro x h
    simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal, Finset.mem_range] at h
    exact (mem_hermiteNormalForms_two_iff hn).2 ⟨h.1.1, rfl, h.2⟩
  · intro C h
    have := ((mem_hermiteNormalForms_two_iff hn).1 h).2.1
    funext a b
    fin_cases a <;> fin_cases b <;> simp [this]
  · intro x _
    rfl

theorem coe_upperTriangular_smul {C : Fin 2 → Fin 2 → ℕ} (a : C 0 0 ≠ 0) (d : C 1 1 ≠ 0) (c : C 1 0 = 0) (z : ℍ) : ((realGLOfMatrix C • z : ℍ) : ℂ) = (C 0 0 * z + C 0 1) / C 1 1 := by
  have det : (of fun a b => (C a b : ℝ)).det = C 0 0 * C 1 1 := by simp [det_fin_two, c]
  have pos : 0 < (of fun a b => (C a b : ℝ)).det := by rw [det]; positivity
  have u : IsUnit (of fun a b => (C a b : ℝ)) := (isUnit_iff_isUnit_det _).2 pos.ne'.isUnit
  have val : (realGLOfMatrix C).val = of fun a b => (C a b : ℝ) := by rw [realGLOfMatrix, dite_eq_left u]; rfl
  rw [coe_smul_of_det_pos (by rw [GeneralLinearGroup.val_det_apply, val]; exact pos), num, denom, val]
  simp [c]

variable {N : ℕ} (χ : DirichletCharacter ℂ N) (f : ℍ → ℂ)

theorem heckeOperator_lift (n : ℕ) : Tm (n := 1) χ n (lift f) = lift (maassHecke χ n f) := funext fun (g : GL (Fin 2) ℝ) => by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Tm, lift, maassHecke]
  simp only [Tm, lift, maassHecke, pow_one]
  refine congrArg _ (.trans (Finset.sum_congr rfl fun (C : Fin 2 → Fin 2 → ℕ) h => ?_)
    ((sum_hermiteNormalForms_two hn fun a b d => χ a * f (ofComplex ((a * ((g • UpperHalfPlane.I : ℍ) : ℂ) + b) / d))).trans (Finset.sum_congr rfl fun x _ => (Finset.mul_sum ..).symm)))
  obtain ⟨a, c, -⟩ := (mem_hermiteNormalForms_two_iff hn).1 h
  rw [← coe_upperTriangular_smul (left_ne_zero_of_mul (a.trans_ne hn)) (right_ne_zero_of_mul (a.trans_ne hn)) c, ofComplex_apply, mul_smul]
  simp

theorem hecke_eq {p : ℕ} (hp : p.Prime) (t : ℝ) : hecke (.maass t) χ f p = maassHecke χ p f := funext fun z => by
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have sq : ((√(p : ℝ) : ℝ) : ℂ) * (√(p : ℝ) : ℝ) = p := by rw [← ofReal_mul, Real.mul_self_sqrt p.cast_nonneg, ofReal_natCast]
  have s0 := left_ne_zero_of_mul (sq.trans_ne p0)
  rw [maassHecke, Nat.sum_divisorsAntidiagonal fun a d => χ a * ∑ b ∈ Finset.range d, f (ofComplex ((a * (z : ℂ) + b) / d)), hp.sum_divisors, hecke,
    Nat.div_self hp.pos, Nat.div_one]
  simp only [Kind.k, zero_sub, _root_.zpow_neg, zpow_one, Finset.range_one, Finset.sum_singleton, Nat.cast_one, Nat.cast_zero, add_zero, div_one, map_one, one_mul]
  generalize f (ofComplex (p * z)) = A
  generalize ∑ j ∈ Finset.range p, f (ofComplex ((z + j) / p)) = B
  generalize χ p = c
  generalize ((√(p : ℝ) : ℝ) : ℂ) = s at *
  rw [← sq]
  field_simp

variable {χ f} in
theorem periodic {μ : ℂ} (h : IsMaassForm χ μ f) : Function.Periodic (f ∘ ofComplex) (1 : ℝ) := periodic_comp_ofComplex fun z => by
  rw [← modular_T_smul, h.modular _ (by simp [CongruenceSubgroup.Gamma0_mem, ModularGroup.T])]
  simp [ModularGroup.T]

theorem heckeAction_lift (n : ℕ) {μ : ℂ} (h : IsMaassForm χ μ f) : HeckeDeterminantOperator (m := 1) χ n (lift f) = lift (maassHecke χ n f) := funext fun (g : GL (Fin 2) ℝ) => by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [HeckeDeterminantOperator, lift, maassHecke]
  simp only [HeckeDeterminantOperator, lift, maassHecke, pow_one, mul_smul]
  generalize g • UpperHalfPlane.I = z
  refine congrArg _ (.trans (Finset.sum_congr rfl fun (C : Fin 2 → Fin 2 → ℕ) m => ?_) ((sum_hermiteNormalForms_two hn fun a b d => χ a * f (ofComplex ((a * (z : ℂ) - b) / d))).trans
    (Finset.sum_congr rfl fun x m => ?_)))
  · obtain ⟨e, c, -⟩ := (mem_hermiteNormalForms_two_iff hn).1 m
    have a := left_ne_zero_of_mul (e.trans_ne hn)
    have d := right_ne_zero_of_mul (e.trans_ne hn)
    have := coe_upperTriangular_smul (C := anti C) d a c ((realGLOfMatrix (anti C))⁻¹ • z)
    rw [smul_inv_smul] at this
    rw [← ofComplex_apply ((realGLOfMatrix (anti C))⁻¹ • z), this]
    congr 3
    show _ = ((C 0 0 : ℂ) * (((C 1 1 : ℂ) * _ + C 0 1) / C 0 0) - C 0 1) / C 1 1
    field_simp
    ring
  · have d : x.2 ≠ 0 := Nat.right_ne_zero_of_mem_divisorsAntidiagonal m
    let G (b : ℕ) := f (ofComplex ((x.1 * (z : ℂ) + b) / x.2))
    have step (b c : ℕ) (e : b + c = x.2) : f (ofComplex ((x.1 * (z : ℂ) - b) / x.2)) = G c := by
      refine (periodic h _).symm.trans (congrArg (f ∘ ofComplex) ?_)
      have e' : (c : ℂ) = x.2 - b := by rw [← e]; push_cast; ring
      rw [e', ofReal_one]
      field_simp
      ring
    rw [← Finset.mul_sum, Finset.sum_congr rfl fun b m => step b (x.2 - 1 - b + 1) (by have := Finset.mem_range.1 m; omega),
      Finset.sum_range_reflect fun b => G (b + 1)]
    refine congrArg _ (add_right_cancel (b := G 0) ?_)
    rw [← Finset.sum_range_succ', Finset.sum_range_succ, ← step 0 _ (zero_add _)]
    simp [G]

end MainClauses.ArithmeticGeometry.MaassFormsAdelic
