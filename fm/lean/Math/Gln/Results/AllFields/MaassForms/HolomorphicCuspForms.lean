import Gln.Results.AllFields.MaassForms.SlashAction

set_option autoImplicit false

open Filter Complex CongruenceSubgroup Function
open UpperHalfPlane hiding I
open scoped Classical MatrixGroups ModularForm Topology ContDiff

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence.Half

variable {N : ℕ} {k : ℤ} {χ : DirichletCharacter ℂ N} {f g : ℍ → ℂ}

def P (a : ℝ) (G : ℂ → ℂ) (z : ℂ) : ℂ := ((z.im ^ a : ℝ) : ℂ) * G z

section
variable {G : ℂ → ℂ} {z : ℂ} (h : DifferentiableOn ℂ G {z : ℂ | 0 < z.im}) (hz : 0 < z.im)
include hz

theorem P_step (a : ℝ) : P a G z = z.im * P (a - 1) G z := by
  rw [P, P, Real.rpow_sub_one hz.ne', ← mul_assoc, ← ofReal_mul, mul_div_cancel₀ _ hz.ne']

include h

theorem P_deriv (a : ℝ) : DifferentiableAt ℝ (P a G) z ∧ ∀ v, D v (P a G) z = a * v.im * P (a - 1) G z + v * P a (deriv G) z := by
  have h1 := ofRealCLM.hasFDerivAt.comp z (imCLM.hasFDerivAt.rpow_const (p := a) (x := z) (.inl hz.ne'))
  have h2 := (h.differentiableAt (isOpen_half.mem_nhds hz)).hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have h3 : HasFDerivAt (P a G) _ z := h1.mul h2
  refine ⟨h3.differentiableAt, fun v => ?_⟩
  rw [D, h3.fderiv]
  simp [P]
  ring

theorem P_twice (a : ℝ) (v : ℂ) : D v (D v (P a G)) z = a * v.im * D v (P (a - 1) G) z + v * D v (P a (deriv G)) z := by
  have e : D v (P a G) =ᶠ[𝓝 z] fun z => a * v.im * P (a - 1) G z + v * P a (deriv G) z :=
    eventually_of_mem (isOpen_half.mem_nhds hz) fun w hw => (P_deriv h hw a).2 v
  have := (((P_deriv h hz (a - 1)).1.hasFDerivAt.const_mul ((a : ℂ) * v.im)).add
    ((P_deriv (h.deriv isOpen_half) hz a).1.hasFDerivAt.const_mul v)).congr_of_eventuallyEq e
  rw [D, this.fderiv]
  simp [D]

theorem P_smooth (a : ℝ) : ContDiffAt ℝ ∞ (P a G) z :=
  (ofRealCLM.contDiff.contDiffAt.comp z (imCLM.contDiff.contDiffAt.rpow_const_of_ne hz.ne')).mul
    ((h.analyticAt (isOpen_half.mem_nhds hz)).contDiffAt.restrict_scalars ℝ)

theorem P_laplace (a : ℝ) : -(z.im : ℂ) ^ 2 * Laplacian.laplacian (P a G) z + I * (2 * a) * z.im * D 1 (P a G) z = a * (1 - a) * P a G z := by
  have h' := h.deriv isOpen_half
  rw [lap_eq (P_smooth h hz a), P_twice h hz, P_twice h hz]
  simp only [(P_deriv h hz _).2, (P_deriv h' hz _).2, one_im, Complex.I_im]
  rw [P_step hz a (G := G), P_step hz (a - 1) (G := G), P_step hz a (G := deriv G)]
  push_cast
  linear_combination (-(z.im : ℂ) ^ 2 * P a (deriv (deriv G)) z) * I_mul_I
end

theorem sqrt_zpow (z : ℍ) : ((√z.im : ℝ) : ℂ) ^ k = ((z.im ^ (k / 2 : ℝ) : ℝ) : ℂ) := by
  rw [← ofReal_zpow, Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul z.im_pos.le, one_div, inv_mul_eq_div]

theorem norm_U (z : ℍ) : ‖U k g z‖ = z.im ^ (k / 2 : ℝ) * ‖g z‖ := by
  rw [U, sqrt_zpow, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg z.im_pos.le _)]

theorem U_eq {z : ℂ} (hz : 0 < z.im) : U k g ∘ ofComplex =ᶠ[𝓝 z] P (k / 2) (g ∘ ofComplex) :=
  eventually_of_mem (isOpen_half.mem_nhds hz) fun w hw => by
    rw [comp_apply, U, sqrt_zpow, P, comp_apply, ofComplex_apply_of_im_pos hw]
    rfl

theorem U_inj (h : U k f = U k g) : f = g := funext fun z => mul_left_cancel₀ (zpow_ne_zero k (sqrt_ne z)) (congrFun h z)

theorem modular_U : Modular k χ (U k g) ↔ ∀ γ ∈ Gamma0 N, ∀ z : ℍ, g (γ • z) = χ (γ 1 1) * (γ 1 0 * z + γ 1 1) ^ k * g z :=
  forall₃_congr fun γ _ z => by
    rw [S_U, U, U, mul_left_comm, mul_right_inj' (zpow_ne_zero k (sqrt_ne z)), ModularForm.SL_slash_apply, ModularGroup.denom_apply, zpow_neg,
      mul_inv_eq_iff_eq_mul₀ (zpow_ne_zero k (den_ne γ z)), mul_right_comm]

theorem constant_term {T : ℝ} (pos : 0 < T) (per : ∀ z : ℍ, g (T +ᵥ z) = g z) (hol : DifferentiableOn ℂ (g ∘ ofComplex) {z : ℂ | 0 < z.im}) (zero : IsZeroAtImInfty g) (z : ℍ) :
    ∫ x in (0 : ℝ)..T, g (x +ᵥ z) = 0 := by
  have p := periodic_comp_ofComplex per
  have m := UpperHalfPlane.mdifferentiable_iff.2 hol
  have a := qExpansion_coeff_eq_intervalIntegral pos p m zero.isBoundedAtImInfty 0 z.im_pos
  rw [qExpansion_coeff_zero pos (analyticAt_cuspFunction_zero pos p m zero.isBoundedAtImInfty) p, zero.valueAtInfty_eq_zero] at a
  have b := (mul_eq_zero.1 a.symm).resolve_left (one_div_ne_zero (ofReal_ne_zero.2 pos.ne'))
  have q : Periodic (fun x : ℝ => g (x +ᵥ z)) T := fun x => by simp only [add_comm x, add_vadd, per]
  have c := q.intervalIntegral_add_eq 0 (0 + -z.re)
  rw [zero_add T, add_right_comm, zero_add T, ← intervalIntegral.integral_comp_add_right] at c
  rw [c, ← b]
  congr 1
  funext x
  rw [pow_zero, div_one, one_mul]
  congr 1
  apply UpperHalfPlane.ext
  apply Complex.ext <;> simp

theorem of_cusp [NeZero N] (g : CuspForm (Gamma1 N) k) (h : Modular k χ (U k g)) : IsMaassForm k χ (k / 2 * (1 - k / 2)) (U k g) := by
  have hol := UpperHalfPlane.mdifferentiable_iff.1 g.holo'
  refine ⟨fun z hz => ((P_smooth hol hz _).congr_of_eventuallyEq (U_eq hz)).contDiffWithinAt, fun z => ?_, modular_iff.2 h, fun γ => ⟨0, ?_⟩, fun γ z => ?_⟩
  · have e := U_eq (k := k) (g := g) z.im_pos
    have := P_laplace hol z.im_pos (k / 2)
    rw [(InnerProductSpace.laplacian_congr_nhds e).eq_of_nhds, e.fderiv_eq, ← comp_ofComplex (U k g), e.eq_of_nhds]
    push_cast at this
    rw [mul_div_cancel₀ _ two_ne_zero] at this
    exact this
  · obtain ⟨C, hC⟩ := CuspFormClass.exists_bound g
    refine .of_bound C (.of_forall fun z => ?_)
    rw [norm_U, pow_zero, norm_one, mul_one, mul_comm]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos (γ • z).im_pos _)).1 (hC _)
  · change ∫ x in (0 : ℝ)..N, S k (U k g) γ (x +ᵥ z) = 0
    have per := h.period γ
    simp only [S_U, U, vadd_im] at per ⊢
    rw [intervalIntegral.integral_const_mul, constant_term (Nat.cast_pos.2 (NeZero.pos N)) (fun z => mul_left_cancel₀ (zpow_ne_zero k (sqrt_ne z)) (per z))
      (UpperHalfPlane.mdifferentiable_iff.1 (g.holo'.slash k γ)) (CuspFormClass.zero_at_infty_slash g γ), mul_zero]

theorem to_cusp [NeZero N] (pos : 0 < k) (h : Modular k χ (U k g)) (hol : DifferentiableOn ℂ (g ∘ ofComplex) {z : ℂ | 0 < z.im}) (bd : ∃ C, ∀ z, ‖U k g z‖ ≤ C) :
    ∃ G : CuspForm (Gamma1 N) k, ⇑G = g := by
  obtain ⟨C, hC⟩ := bd
  refine ⟨⟨⟨g, ?_⟩, UpperHalfPlane.mdifferentiable_iff.2 hol, fun hc => ?_⟩, rfl⟩
  · rintro _ ⟨γ, m, rfl⟩
    have m := (Gamma1_mem N γ).1 m
    exact U_inj ((S_U γ).symm.trans (h.one m.2.2 m.2.1))
  · rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    refine (OnePoint.isZeroAt_iff_forall_SL2Z hc).2 fun γ _ => ?_
    have k0 : (0 : ℝ) < k / 2 := half_pos (Int.cast_pos.2 pos)
    have t := ((tendsto_rpow_neg_atTop k0).comp (tendsto_comap (f := UpperHalfPlane.im) (x := atTop))).const_mul C
    rw [mul_zero] at t
    refine squeeze_zero_norm (fun z => ?_) t
    have := hC (γ • z)
    rw [← norm_S (k := k), S_U, norm_U] at this
    rw [comp_apply, Real.rpow_neg z.im_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos z.im_pos _), mul_comm]
    exact this

open GeneralLinearForms.MainStatements₂
open GeneralLinearForms.MainStatements₂.Classical2 (Kind)

theorem hecke_zero {p : ℕ} (hp : 0 < p) (z : ℍ) :
    Classical2.hecke (.maass 0) χ f p z = (∑ j ∈ .range p, f (ofComplex ((z + j) / p)) + χ p * f (ofComplex (p * z))) / (√(p : ℝ) : ℝ) := by
  have s0 : ((√(p : ℝ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 hp)).ne'
  have sq : ((√(p : ℝ) : ℝ) : ℂ) * (√(p : ℝ) : ℝ) = p := by rw [← ofReal_mul, Real.mul_self_sqrt p.cast_nonneg, ofReal_natCast]
  simp only [Classical2.hecke, Kind.k, zero_sub, zpow_neg, zpow_one]
  generalize f (ofComplex (p * z)) = A
  generalize ∑ j ∈ Finset.range p, f (ofComplex ((z + j) / p)) = B
  generalize χ p = c
  generalize ((√(p : ℝ) : ℝ) : ℂ) = s at *
  rw [← sq]
  field_simp
  ring

theorem hecke_unitary (w : ℕ) {p : ℕ} (hp : 0 < p) (z : ℍ) :
    Classical2.hecke (.maass 0) χ (fun z : ℍ => ((√z.im : ℝ) : ℂ) ^ (w + 1) * g z) p z = ((√z.im : ℝ) : ℂ) ^ (w + 1) * Classical2.hecke (.hol w) χ g p z := by
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have a : (ofComplex (p * (z : ℂ))).im = p * z.im := by
    have e : ((p : ℂ) * z).im = p * z.im := by simp
    rw [ofComplex_apply_of_im_pos (e ▸ mul_pos p0 z.im_pos)]
    exact e
  have b (j : ℕ) : (ofComplex (((z : ℂ) + j) / p)).im = z.im / p := by
    have e : (((z : ℂ) + j) / p).im = z.im / p := by simp [div_natCast_im]
    rw [ofComplex_apply_of_im_pos (e ▸ div_pos z.im_pos p0)]
    exact e
  have s0 : ((√(p : ℝ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 p0).ne'
  have sq : ((√(p : ℝ) : ℝ) : ℂ) * (√(p : ℝ) : ℝ) = p := by rw [← ofReal_mul, Real.mul_self_sqrt p.cast_nonneg, ofReal_natCast]
  rw [hecke_zero hp]
  simp only [Classical2.hecke, a, b, Kind.k, add_sub_cancel_right, zpow_natCast, ← Finset.mul_sum, Real.sqrt_mul p0.le, Real.sqrt_div' _ p0.le, ofReal_mul, ofReal_div]
  generalize g (ofComplex (p * z)) = A
  generalize ∑ j ∈ Finset.range p, g (ofComplex ((z + j) / p)) = B
  generalize χ p = c
  generalize ((√(p : ℝ) : ℝ) : ℂ) = s at *
  rw [← sq]
  simp only [mul_pow, div_pow]
  field_simp
  ring

end MainClauses.ArithmeticGeometry.Congruence.Half
