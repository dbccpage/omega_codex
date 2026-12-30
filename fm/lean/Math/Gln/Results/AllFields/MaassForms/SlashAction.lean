import Gln.Results.AllFields.ClassicalForms.Steps
import Gln.Results.AllFields.MaassForms.Laplacian
import Gln.Results.AllFields.MaassForms.Instances

set_option autoImplicit false

open Filter Complex CongruenceSubgroup Function
open UpperHalfPlane hiding I
open scoped Classical MatrixGroups ModularForm Topology ContDiff

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence.Half

variable {N : ℕ} {k : ℤ} {χ : DirichletCharacter ℂ N} {μ : ℂ} {f g : ℍ → ℂ}

def S (k : ℤ) (f : ℍ → ℂ) (γ : SL(2, ℤ)) (z : ℍ) : ℂ := phase γ z ^ (-k) * f (γ • z)
def U (k : ℤ) (g : ℍ → ℂ) (z : ℍ) : ℂ := ((√z.im : ℝ) : ℂ) ^ k * g z
def Modular (k : ℤ) (χ : DirichletCharacter ℂ N) (f : ℍ → ℂ) : Prop := ∀ γ ∈ Gamma0 N, ∀ z : ℍ, S k f γ z = χ (γ 1 1) * f z

theorem den_ne (γ : SL(2, ℤ)) (z : ℍ) : (γ 1 0 * z + γ 1 1 : ℂ) ≠ 0 := ModularGroup.denom_apply γ z ▸ denom_ne_zero γ z

theorem norm_phase (γ : SL(2, ℤ)) (z : ℍ) : ‖phase γ z‖ = 1 := by
  rw [phase, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (den_ne γ z))]

theorem phase_ne (γ : SL(2, ℤ)) (z : ℍ) : phase γ z ≠ 0 := norm_ne_zero_iff.1 (norm_phase γ z ▸ one_ne_zero)

theorem norm_S (γ : SL(2, ℤ)) (z : ℍ) : ‖S k f γ z‖ = ‖f (γ • z)‖ := by
  rw [S, norm_mul, norm_zpow, norm_phase, one_zpow, one_mul]

theorem sqrt_ne (z : ℍ) : ((√z.im : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 z.im_pos).ne'

theorem S_U (γ : SL(2, ℤ)) : S k (U k g) γ = U k (g ∣[k] γ) := funext fun z => by
  have a := zpow_ne_zero k (den_ne γ z)
  have b := zpow_ne_zero k (ofReal_ne_zero.2 (norm_ne_zero_iff.2 (den_ne γ z)))
  rw [S, U, U, ModularForm.SL_slash_apply, phase, ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply, Real.sqrt_div' _ (normSq_nonneg _),
    ← Complex.norm_def, ofReal_div, div_zpow, div_zpow, zpow_neg, zpow_neg]
  field_simp

theorem U_surj (k : ℤ) (f : ℍ → ℂ) : ∃ g, f = U k g :=
  ⟨fun z => f z / ((√z.im : ℝ) : ℂ) ^ k, funext fun z => (mul_div_cancel₀ _ (zpow_ne_zero k (sqrt_ne z))).symm⟩

theorem S_mul (γ δ : SL(2, ℤ)) : S k f (γ * δ) = S k (S k f γ) δ := by
  obtain ⟨g, rfl⟩ := U_surj k f
  rw [S_U, S_U, S_U, SlashAction.slash_mul]

theorem S_one : S k f 1 = f := by
  obtain ⟨g, rfl⟩ := U_surj k f
  rw [S_U, SlashAction.slash_one]

theorem modular_iff : (∀ γ ∈ Gamma0 N, ∀ z : ℍ, f (γ • z) = χ (γ 1 1) * phase γ z ^ k * f z) ↔ Modular k χ f :=
  forall₃_congr fun γ _ z => by
    rw [S, zpow_neg, inv_mul_eq_iff_eq_mul₀ (zpow_ne_zero k (phase_ne γ z)), mul_left_comm, mul_assoc]

theorem S_T (n : ℤ) (z : ℍ) : S k f (ModularGroup.T ^ n) z = f ((n : ℝ) +ᵥ z) := by
  rw [S, modular_T_zpow_smul, phase]
  simp [ModularGroup.coe_T_zpow]

theorem Modular.one (h : Modular k χ f) {γ : SL(2, ℤ)} (c : (γ 1 0 : ZMod N) = 0) (d : (γ 1 1 : ZMod N) = 1) : S k f γ = f := funext fun z => by
  rw [h γ (Gamma0_mem.2 c), d, map_one, one_mul]

theorem Modular.shift (h : Modular k χ f) (n : ℤ) (z : ℍ) : f ((n : ℝ) +ᵥ z) = f z := by
  rw [← S_T (k := k) (f := f), h.one] <;> simp [ModularGroup.coe_T_zpow]

theorem Modular.period (h : Modular k χ f) (γ : SL(2, ℤ)) (z : ℍ) : S k f γ ((N : ℝ) +ᵥ z) = S k f γ z := by
  have m : γ * ModularGroup.T ^ (N : ℤ) * γ⁻¹ ∈ CongruenceSubgroup.Gamma N := (Gamma_normal N).conj_mem _ (ModularGroup_T_pow_mem_Gamma N N dvd_rfl) γ
  rw [Gamma_mem] at m
  have := S_T (k := k) (f := S k f γ) N z
  rw [← S_mul, ← inv_mul_cancel_right (γ * _) γ, S_mul, h.one m.2.2.1 m.2.2.2] at this
  simpa using this.symm

theorem Modular.periodic (h : Modular k χ f) (γ : SL(2, ℤ)) (z : ℍ) : Periodic (fun x : ℝ => S k f γ (x +ᵥ z)) N := fun x => by
  simp only [add_comm x, add_vadd, h.period]

theorem isOpen_half : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im

theorem cont (h : ContDiffOn ℝ ∞ (f ∘ ofComplex) {z : ℂ | 0 < z.im}) : Continuous f :=
  (h.continuousOn.comp_continuous continuous_coe fun z => z.im_pos).congr fun z => by simp

theorem cont_S (h : Continuous f) (γ : SL(2, ℤ)) (z : ℍ) : Continuous fun x : ℝ => S k f γ (x +ᵥ z) := by
  have d : Continuous fun z : ℍ => (γ 1 0 * z + γ 1 1 : ℂ) := by fun_prop
  have p : Continuous (phase γ) := (d.div (continuous_ofReal.comp d.norm) fun z => ofReal_ne_zero.2 (norm_ne_zero_iff.2 (den_ne γ z))).congr fun _ => rfl
  have s : Continuous (S k f γ) := ((p.zpow₀ (-k) fun z => .inl (phase_ne γ z)).mul (h.comp (continuous_const_smul (γ : GL (Fin 2) ℝ)))).congr fun _ => rfl
  exact s.comp (isEmbedding_coe.continuous_iff.2 ((continuous_ofReal.add (continuous_const (y := (z : ℂ)))).congr fun x => (coe_vadd x z).symm))

theorem one_le : ∀ᶠ z : ℍ in atImInfty, 1 ≤ z.im := (tendsto_comap (f := UpperHalfPlane.im) (x := atTop)).eventually_ge_atTop 1

theorem bound [NeZero N] (h : IsMaassForm k χ μ f) : ∃ (C : ℝ) (m : ℕ), ∀ z : ℍ, ‖f z‖ ≤ C * max z.im (1 / z.im) ^ m := by
  have inv (γ) (m : γ ∈ CongruenceSubgroup.Gamma N) (z : ℍ) : ‖f (γ • z)‖ = ‖f z‖ := by
    rw [Gamma_mem] at m
    rw [← norm_S (k := k), (modular_iff.1 h.modular).one m.2.2.1 m.2.2.2]
  choose m hm using h.growth
  have := Subgroup.finite_quotient_of_finiteIndex (H := CongruenceSubgroup.Gamma N)
  obtain ⟨M, hM⟩ := (Set.finite_range fun q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N => m q.out⁻¹).bddAbove
  obtain ⟨C, hC⟩ := ModularGroup.exists_bound_of_subgroup_invariant_of_isBigO (f := fun z => ‖f z‖) (cont h.smooth).norm (Nat.cast_nonneg M) (fun γ => by
    obtain ⟨δ, e⟩ := QuotientGroup.mk_out_eq_mul (CongruenceSubgroup.Gamma N) γ⁻¹
    have le := hM ⟨(γ⁻¹ : SL(2, ℤ)), rfl⟩
    have := (hm (QuotientGroup.mk γ⁻¹ : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N).out⁻¹).norm_left
    refine (this.congr_left fun z => ?_).trans (.of_bound' (one_le.mono fun z hz => ?_))
    · rw [e, mul_inv_rev, inv_inv, mul_smul, inv _ (inv_mem δ.2)]
    · rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg z.im_pos.le _), Real.norm_of_nonneg (pow_nonneg z.im_pos.le _)]
      exact pow_le_pow_right₀ hz le) inv
  exact ⟨C, M, fun z => by simpa using hC z⟩

def Mean (u : ℝ → ℂ) : Prop := ∃ M : ℕ, M ≠ 0 ∧ Periodic u M ∧ ∫ x in (0 : ℝ)..M, u x = 0

theorem mean_mul {u : ℝ → ℂ} (c : Continuous u) {T : ℝ} (p : Periodic u T) (n : ℤ) : ∫ x in (0 : ℝ)..n * T, u x = n * ∫ x in (0 : ℝ)..T, u x := by
  simpa using p.intervalIntegral_add_zsmul_eq n 0 c.intervalIntegrable

theorem Mean.period {u : ℝ → ℂ} (h : Mean u) (c : Continuous u) (p : Periodic u N) : ∫ x in (0 : ℝ)..N, u x = 0 := by
  obtain ⟨M, M0, q, z⟩ := h
  have a := mean_mul c p M
  have b := mean_mul c q N
  simp only [Int.cast_natCast] at a b
  rw [mul_comm, a, z, mul_zero] at b
  exact (mul_eq_zero.1 b).resolve_left (Nat.cast_ne_zero.2 M0)

theorem Mean.scale {u : ℝ → ℂ} (h : Mean u) (c : Continuous u) {r : ℚ} (r0 : r ≠ 0) : Mean fun x => u (x * r) := by
  obtain ⟨M, M0, q, z⟩ := h
  have e : ((r.den * M : ℕ) : ℝ) * r = r.num * M := by
    have : (r.den : ℝ) * r = r.num := by exact_mod_cast Rat.den_mul_eq_num r
    push_cast
    rw [← this]
    ring
  refine ⟨r.den * M, mul_ne_zero r.den_ne_zero M0, fun x => ?_, ?_⟩
  · simp only [add_mul, e]
    exact q.int_mul r.num _
  · rw [intervalIntegral.integral_comp_mul_right u (Rat.cast_ne_zero.2 r0), zero_mul, e, mean_mul c q, z, mul_zero, smul_zero]

end MainClauses.ArithmeticGeometry.Congruence.Half
