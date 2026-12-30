import Gln.Reciprocity.FontaineMazur.WeilPairing.ZeroTerm
import Gln.Reciprocity.FontaineMazur.WeilPairing.SmoothFunctions

open MeasureTheory Real Set Filter Topology
open scoped BoundedContinuousFunction FourierTransform ContDiff

namespace FontaineMazurTheory.Weil

variable {B : (ℝ → ℝ) → ℝ} {D E : ℝ → ℝ}

structure IsTestLinear (L : (ℝ → ℝ) → ℝ) : Prop where
  add : ∀ {D E}, IsTest D → IsTest E → L (D + E) = L D + L E
  smul : ∀ {D}, IsTest D → ∀ c : ℝ, L (c • D) = c * L D

theorem IsTestLinear.sub (hB : IsTestLinear B) (hD : IsTest D) (hE : IsTest E) : B (D - E) = B D - B E := by
  rw [eq_sub_iff_add_eq, ← hB.add (hD.sub hE) hE, sub_add_cancel]

theorem IsTestLinear.neg (hB : IsTestLinear B) (hD : IsTest D) : B (-D) = -B D := by simpa using hB.smul hD (-1)

theorem integrable_one_add_abs_rpow_neg_two : Integrable fun t : ℝ => (1 + |t|) ^ (-2 : ℝ) :=
  integrable_one_add_norm (E := ℝ) (by simp)

theorem IsSmooth.integral_cexp_mul_hat (hD : IsSmooth D) (v : ℝ) :
    ∫ t : ℝ, Complex.exp ((-(t * v) : ℝ) * Complex.I) * hat D t = (2 * π * (exp (v / 2) * D v) : ℝ) := by
  let f (v : ℝ) : ℂ := (exp (v / 2) * D v : ℝ)
  have continuous := hD.continuous
  have hf : Integrable f := by
    simp only [f, div_eq_inv_mul]
    exact (hD.regular.integrable_exp_const_mul (by norm_num)).ofReal
  have eq : 𝓕 f = fun x => hat D (-(2 * π) * x) := by
    ext x
    rw [fourier_real_eq_integral_exp_smul, hat, transform]
    congr with u
    push_cast [f]
    rw [smul_eq_mul, ← mul_assoc, ← Complex.exp_add, mul_comm]
    ring_nf
  have inverse := hf.fourierInv_fourier_eq (v := v)
    (eq ▸ (hD.integrable_hat_of integrable_one_add_abs_rpow_neg_two).comp_mul_left' (by simp)) (by fun_prop)
  have scale := Measure.integral_comp_mul_left (fun t : ℝ => Complex.exp ((-(t * v) : ℝ) * Complex.I) * hat D t) (-(2 * π))
  rw [abs_inv, abs_neg, abs_of_pos two_pi_pos, eq_inv_smul_iff₀ two_pi_pos.ne'] at scale
  rw [← scale, Complex.ofReal_mul (2 * π), Complex.real_smul]
  refine congrArg _ (Eq.trans ?_ inverse)
  rw [fourierInv_eq_fourier_neg, eq, fourier_real_eq_integral_exp_smul]
  simp

theorem IsSmooth.integral_hat_mul_cos (hD : IsSmooth D) (even : reflect D = D) (v : ℝ) :
    ∫ t, (hat D t).re * cos (t * v) = 2 * π * (exp (v / 2) * D v) := by
  have real (t : ℝ) : (hat D t).im = 0 := by rw [← Complex.conj_eq_iff_im, ← hat_reflect, even]
  have integrable : Integrable fun t : ℝ => Complex.exp ((-(t * v) : ℝ) * Complex.I) * hat D t :=
    (hD.integrable_hat_of integrable_one_add_abs_rpow_neg_two).bdd_mul (by fun_prop)
      (.of_forall fun t => (Complex.norm_exp_ofReal_mul_I _).le)
  refine Eq.trans ?_ ((integral_re integrable).trans (congrArg Complex.re (hD.integral_cexp_mul_hat v)))
  congr with t
  rw [RCLike.re_to_complex, Complex.mul_re, real, Complex.exp_ofReal_mul_I_re, cos_neg]
  ring

namespace Conductor

noncomputable def wide (v : ℝ) : ℝ := exp (-(v / 2)) * cosh (v / 4)

theorem wide_pos (v : ℝ) : 0 < wide v := mul_pos (exp_pos _) (cosh_pos _)

theorem exp_min_mul_wide_le (v : ℝ) : exp (min 0 v) * wide v ≤ exp (-4⁻¹ * |v|) := by
  have : cosh (v / 4) ≤ exp (|v| / 4) := by
    rw [cosh_eq]
    linarith [exp_le_exp.2 (show v / 4 ≤ |v| / 4 by linarith [le_abs_self v]),
      exp_le_exp.2 (show -(v / 4) ≤ |v| / 4 by linarith [neg_le_abs v])]
  grw [wide, this, ← exp_add, ← exp_add, exp_le_exp]
  obtain h | h := abs_choice v <;> linarith [min_le_left 0 v, min_le_right 0 v]

theorem exists_bound (hB : IsTestLinear B) {C C' : ℝ} (lower : ∀ D, IsTest D → 0 ≤ D → D ≤ wide → C ≤ B D)
    (upper : ∀ D, IsTest D → 0 ≤ D → D ≤ wide → (∀ v, |v| ≤ 1 → D v = 0) → B D ≤ C') :
    ∃ K, ∀ D, IsTest D → (∀ v, |D v| ≤ wide v) → B D ≤ K := by
  have test (n : ℕ) : IsTest (cutoff n wide) := (isTest_plateau one_pos _ _).mul_right (by unfold wide; fun_prop)
  have nonneg : 0 ≤ wide := fun v => (wide_pos v).le
  refine ⟨B (cutoff 1 wide) + C' - 2 * C, fun D hD le => ?_⟩
  obtain ⟨n, one, hn⟩ := ((eventually_ge_atTop 1).and (eventually_le_cutoff hD.hasCompactSupport.abs le)).exists
  replace hn (v) := abs_le.1 (hn v)
  have first := lower _ (((test n).sub hD).smul 2⁻¹) (fun v => by simpa using (hn v).2) fun v => by
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    linarith [hn v, cutoff_le nonneg n v]
  have second := upper _ ((test n).sub (test 1)) (sub_nonneg.2 (monotone_cutoff nonneg one))
    ((sub_le_self _ (cutoff_nonneg nonneg 1)).trans (cutoff_le nonneg n)) fun v hv => by
      rw [Pi.sub_apply, cutoff_of_abs_le (hv.trans (mod_cast one)), cutoff_of_abs_le (by simpa), sub_self]
  rw [hB.smul ((test n).sub hD), hB.sub (test n) hD] at first
  rw [hB.sub (test n) (test 1)] at second
  linarith

theorem exists_extension (hB : IsTestLinear B) {K : ℝ} (le : ∀ D, IsTest D → (∀ v, |D v| ≤ wide v) → B D ≤ K) :
    ∃ β : (ℝ →ᵇ ℝ) →L[ℝ] ℝ, ∀ f : ℝ →ᵇ ℝ, IsTest (wide * f) → β f = B (wide * f) := by
  have add (f g : ℝ →ᵇ ℝ) : wide * ⇑(f + g) = wide * f + wide * g := mul_add wide f g
  have smul (c : ℝ) (f : ℝ →ᵇ ℝ) : wide * ⇑(c • f) = c • (wide * f) := mul_smul_comm c wide f
  let S : Submodule ℝ (ℝ →ᵇ ℝ) :=
    { carrier := {f | IsTest (wide * f)}
      zero_mem' := by simpa using IsTest.zero
      add_mem' := fun {f g} hf hg => show IsTest _ from add f g ▸ IsTest.add hf hg
      smul_mem' := fun c f hf => show IsTest _ from smul c f ▸ IsTest.smul hf c }
  let l : S →ₗ[ℝ] ℝ :=
    { toFun := fun f => B (wide * f.1)
      map_add' := fun f g => (congrArg B (add f g)).trans (hB.add f.2 g.2)
      map_smul' := fun c f => (congrArg B (smul c f)).trans (hB.smul f.2 c) }
  have upper (f : S) (hf : ‖f‖ < 1) : l f ≤ K := le _ f.2 fun v => by
    rw [Pi.mul_apply, abs_mul, abs_of_pos (wide_pos v)]
    exact mul_le_of_le_one_right (wide_pos v).le ((f.1.norm_coe_le_norm v).trans hf.le)
  obtain ⟨β, eq, -⟩ := exists_extension_norm_eq S (l.mkContinuousOfExistsBound (l.bound_of_ball_bound one_pos K fun f hf => by
    rw [mem_ball_zero_iff] at hf
    exact abs_le'.2 ⟨upper f hf, map_neg l f ▸ upper (-f) (by rwa [norm_neg])⟩))
  exact ⟨β, fun f hf => eq ⟨f, hf⟩⟩

theorem exists_density (hB : IsTestLinear B) {K : ℝ} (le : ∀ D, IsTest D → (∀ v, |D v| ≤ wide v) → B D ≤ K) :
    ∃ φ : ℝ →ᵇ ℝ, (∀ t, φ (-t) = φ t) ∧ ∀ D, IsTest D → reflect D = D → B D = ∫ t, (hat D t).re * φ t := by
  obtain ⟨β, hβ⟩ := exists_extension hB le
  have small (t v : ℝ) : ‖cos (t * v) / cosh (v / 4)‖ ≤ 1 := by
    rw [norm_div, norm_of_nonneg (cosh_pos _).le, div_le_one (cosh_pos _)]
    exact (abs_cos_le_one _).trans (one_le_cosh _)
  obtain ⟨c, hc⟩ : ∃ c : ℝ → ℝ →ᵇ ℝ, ∀ t v, c t v = cos (t * v) / cosh (v / 4) :=
    ⟨fun t => .ofNormedAddCommGroup _ (.div₀ (by fun_prop) (by fun_prop) fun v => (cosh_pos _).ne') 1 (small t), fun _ _ => rfl⟩
  have bound (t) : ‖c t‖ ≤ 1 := (BoundedContinuousFunction.norm_le zero_le_one).2 fun v => hc t v ▸ small t v
  have continuous : Continuous c := by
    refine (LipschitzWith.of_dist_le' (K := 4) fun s t => (BoundedContinuousFunction.dist_le (by positivity)).2 fun v => ?_).continuous
    have : |v / 4| ≤ cosh (v / 4) := cosh_abs _ ▸ (self_le_sinh_iff.2 (abs_nonneg _)).trans (sinh_lt_cosh _).le
    grw [hc, hc, dist_eq, dist_eq, ← sub_div, abs_div, abs_of_pos (cosh_pos _), div_le_iff₀ (cosh_pos _), abs_cos_sub_cos_le,
      ← this, ← sub_mul, abs_mul, abs_div, Nat.abs_ofNat]
    linarith
  let γ := (2 * π)⁻¹ • β
  refine ⟨.ofNormedAddCommGroup (fun t => γ (c t)) (by fun_prop) ‖γ‖ fun t => γ.unit_le_opNorm _ (bound t),
    fun t => congrArg γ (by ext; simp [hc]), fun D hD even => ?_⟩
  have integrable : Integrable fun t => (hat D t).re • c t :=
    (hD.isSmooth.integrable_hat_of integrable_one_add_abs_rpow_neg_two).re.smul_bdd 1 continuous.aestronglyMeasurable
      (.of_forall bound)
  have eq : wide * ⇑(∫ t, (hat D t).re • c t) = (2 * π) • D := by
    ext v
    have := (BoundedContinuousFunction.evalCLM ℝ v).integral_comp_comm integrable
    simp only [map_smul, BoundedContinuousFunction.evalCLM_apply, hc, smul_eq_mul, ← mul_div_assoc] at this
    rw [Pi.mul_apply, ← this, integral_div, hD.isSmooth.integral_hat_mul_cos even, wide, exp_neg, Pi.smul_apply, smul_eq_mul]
    field
  have := γ.integral_comp_comm integrable
  simp only [map_smul, smul_eq_mul] at this
  refine Eq.trans ?_ this.symm
  change _ = (2 * π)⁻¹ * β _
  rw [hβ _ (eq ▸ hD.smul _), eq, hB.smul hD, inv_mul_cancel_left₀ two_pi_pos.ne']

end Conductor

end FontaineMazurTheory.Weil
