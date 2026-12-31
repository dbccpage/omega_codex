import Gln.GaussianModel.Foundations.Statement.Poisson
import Gln.GaussianModel.Foundations.Laurent.Poisson.Characters
import Gln.GaussianModel.Foundations.Laurent.Dirichlet.Main
import Gln.GaussianModel.Foundations.Laurent.Clifford.Main
import Gln.GaussianModel.Foundations.Laurent.GaussLemma.Main
import Gln.GaussianModel.Foundations.Laurent.Residue.Main

noncomputable section
namespace GaussianFoundations.Laurent.Poisson
open MeasureTheory GaussianFoundations.Lie Dirichlet Polynomial Function Set
open scoped Quaternion
local notation "dg" => haarLaw S3

def height (g : S3) : ℝ := g.1.re

@[local fun_prop] theorem continuous_height : Continuous height := S3.re_cont continuous_id

attribute [local fun_prop] Quaternion.continuous_re

theorem by_parts (f : ℝ[X]) : ∫ g, ((1 - X ^ 2) * derivative f - 3 * X * f).eval (height g) ∂dg = 0 := by
  have key (u : S3) (z : u.1.re = 0) : ∫ g, f.derivative.eval (height g) * height (u * g) ^ 2 - f.eval (height g) * height g ∂dg = 0 := by
    have s := S3.sum_sq u
    let a (θ : ℝ) : S3 := ⟨θ.cos • 1 + θ.sin • u.1, S3.mem.2 (by simp [z] at s ⊢; linear_combination θ.sin ^ 2 * s + θ.cos_sq_add_sin_sq)⟩
    have x θ g : height (a θ * g) = θ.cos * height g + θ.sin * height (u * g) := by simp [height, a, z]; ring
    have y θ g : height (u * (a θ * g)) = θ.cos * height (u * g) - θ.sin * height g := by
      simp [height, a, z] at s ⊢; linear_combination -θ.sin * g.1.re * s
    set D := fun g => f.derivative.eval (height g) * height (u * g) ^ 2 - f.eval (height g) * height g
    have c : Continuous D := by fun_prop
    obtain ⟨M, b⟩ := (isCompact_range c.norm).bddAbove
    have := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := dg) (x₀ := 0) (bound := fun _ => M)
      (F := fun θ g => f.eval (height (a θ * g)) * height (u * (a θ * g))) (F' := fun θ g => D (a θ * g)) Filter.univ_mem
      (.of_forall fun _ => by fun_prop) integrable (by fun_prop) (.of_forall fun _ _ _ => b ⟨_, rfl⟩) integrable (.of_forall fun g θ _ => by
        simp only [D, x, y]
        exact (((f.hasDerivAt _).comp θ ((θ.hasDerivAt_cos.mul_const _).add (θ.hasDerivAt_sin.mul_const _))).mul
          ((θ.hasDerivAt_cos.mul_const _).sub (θ.hasDerivAt_sin.mul_const _))).congr_deriv (by simp; ring))).2
    simp only [integral_mul_left_eq_self D, integral_mul_left_eq_self fun g => f.eval (height g) * height (u * g)] at this
    exact this.unique (hasDerivAt_const ..)
  have := congr($(key S3.I rfl) + $(key S3.J rfl) + $(key (S3.I * S3.J) (by simp)))
  rw [← integral_add integrable integrable, ← integral_add integrable integrable, add_zero, add_zero] at this
  refine .trans (congrArg _ (funext fun g => ?_)) this
  simp [height]; linear_combination -f.derivative.eval g.1.re * S3.sum_sq g

def χ (n : ℕ) (g : S3) : ℝ := (Chebyshev.U ℝ (n - 1)).eval (height g)

@[local fun_prop] theorem continuous_χ (n) : Continuous (χ n) := by unfold χ; fun_prop
@[simp] theorem χ_zero (g) : χ 0 g = 0 := by simp [χ]
@[simp] theorem χ_one (g) : χ 1 g = 1 := by simp [χ]

theorem χ_rec (n g) : χ (n + 2) g = 2 * height g * χ (n + 1) g - χ n g := by
  rw [χ, show ((n + 2 : ℕ) - 1 : ℤ) = n + 1 by omega, Chebyshev.U_add_one]; simp [χ]

theorem integral_rec {f : S3 → ℝ} (c : Continuous f) (n) :
    ∫ g, χ (n + 2) g * f g ∂dg = ∫ g, χ (n + 1) g * (2 * height g * f g) ∂dg - ∫ g, χ n g * f g ∂dg := by
  rw [← integral_sub integrable integrable]; congr 1; ext g; rw [χ_rec]; ring

theorem orthonormal (m n) : ∫ g, χ m g * χ n g ∂dg = if m = n ∧ n ≠ 0 then 1 else 0 := by
  induction m using Nat.twoStepInduction generalizing n with
  | zero => simp [eq_comm]
  | one =>
    obtain _ | _ | n := n; · simp
    · simp
    have := by_parts (derivative (Chebyshev.U ℝ (n + 1)))
    have e := Chebyshev.one_sub_X_sq_mul_derivative_derivative_U_eq_poly_in_U (R := ℝ) (n + 1)
    simp only [iterate_succ_apply, iterate_zero_apply] at e; rw [e] at this
    simpa [χ, integral_neg, integral_const_mul, Nat.cast_add_one_ne_zero, show (n + 1 + 2 : ℝ) ≠ 0 by positivity] using this
  | more m a b =>
    obtain _ | n := n; · simp
    rw [integral_rec (continuous_χ _)]
    simp only [← fun g => eq_sub_iff_add_eq.1 (χ_rec n g), mul_add]
    rw [integral_add integrable integrable, a, b, b]; grind

theorem trace_eq (ρ : Irrep S3) (g) : (ρ.hom g).trace = χ ρ.dim g := by
  have cl {a b} (h : height a = height b) : (ρ.hom a).trace = (ρ.hom b).trace := by
    obtain ⟨g, rfl⟩ := S3.conj_of_re h; rw [map_mul, map_mul, Matrix.trace_mul_cycle]; simp [← map_mul]
  have inv g : (ρ.hom g⁻¹).trace = (ρ.hom g).trace := cl (by simp [height, S3.inv_eq])
  obtain ⟨f, c, e⟩ : ∃ f : S3 → ℝ, Continuous f ∧ ∀ g, (ρ.hom g).trace = f g := ⟨_, Complex.continuous_re.comp ρ.continuous.matrix_trace,
    fun g => (Complex.conj_eq_iff_re.1 ((Matrix.trace_conjTranspose _).symm.trans ((congrArg _ (ρ.star_eq g)).trans (inv g)))).symm⟩
  have one : ∫ g, f g * f g ∂dg = 1 := by have := mean_sq ρ; simp only [inv] at this; simp only [e, ← Complex.ofReal_mul, integral_complex_ofReal] at this; exact mod_cast this
  have sq {P : S3 → ℝ} (d : Continuous P) : ∫ g, (f g - P g) ^ 2 ∂dg = 1 + ∫ g, P g * P g ∂dg - 2 * ∫ g, P g * f g ∂dg := by
    rw [← one, ← integral_const_mul, ← integral_add integrable integrable, ← integral_sub integrable integrable]; congr 1; ext; ring
  have int n (k : ℕ) : ∃ a : ℤ, ∫ g, χ n g * ((2 * height g) ^ k * f g) ∂dg = a := by
    induction n using Nat.twoStepInduction generalizing k with
    | zero => exact ⟨0, by simp⟩
    | one =>
      obtain ⟨m, _, _, σ, c, t⟩ : ∃ (m : Type) (_ : Fintype m) (_ : DecidableEq m) (σ : S3 →* Matrix m m ℂ),
          Continuous σ ∧ ∀ g, (σ g).trace = ((2 * height g) ^ k * f g : ℝ) := by
        induction k with
        | zero => exact ⟨_, _, _, ρ.hom, ρ.continuous, by simpa using e⟩
        | succ k h =>
          obtain ⟨m, _, _, σ, c, t⟩ := h
          refine ⟨_, _, _, tensor (SU2.subtype.comp toSU2) σ, continuous_tensor S3.equivSU2.continuous.subtype_val c, fun g => ?_⟩
          have : (pauli g).trace = 2 * height g := by simp [pauli, Complex.ext_iff, height, two_mul]
          simp [Matrix.trace_kronecker, t, toSU2_val, this]; ring
      obtain ⟨a, h⟩ := mean_trace c
      simp only [t, integral_complex_ofReal] at h
      exact ⟨a, by simp only [χ_one, one_mul]; exact mod_cast h⟩
    | more n a b =>
      obtain ⟨x, a⟩ := a k; obtain ⟨y, b⟩ := b (k + 1)
      exact ⟨y - x, by rw [integral_rec (by fun_prop), Int.cast_sub, ← a, ← b]; simp only [pow_succ', mul_assoc]⟩
  obtain ⟨n, z⟩ : ∃ n, ∫ g, χ n g * f g ∂dg ≠ 0 := by
    by_contra! z
    have zero (P : ℝ[X]) n : ∫ g, χ n g * (P.eval (height g) * f g) ∂dg = 0 := by
      induction P using Polynomial.induction_on generalizing n with
      | C a => simp [mul_left_comm _ a, integral_const_mul, z]
      | add P Q a b => simp only [eval_add, add_mul, mul_add]; rw [integral_add integrable integrable, a, b, add_zero]
      | monomial k a h =>
        obtain _ | n := n; · simp
        have := h (n + 2)
        rw [integral_rec (by fun_prop), h, sub_zero] at this
        rw [← mul_eq_zero_iff_left two_ne_zero, ← integral_const_mul, ← this]; congr 1; ext; simp; ring
    obtain ⟨F, d, q⟩ := have := rangeFactorization_surjective.compactSpace continuous_height.rangeFactorization
      descend continuous_height.rangeFactorization rangeFactorization_surjective c fun x y h => by simpa [e] using cl (congrArg Subtype.val h)
    have := rangeFactorization_surjective.compactSpace continuous_height.rangeFactorization
    obtain ⟨⟨_, P, _, rfl⟩, l⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints _ (polynomialFunctions_separatesPoints _) F d _ one_half_pos
    have := integral_mono (μ := dg) (f := fun g => (f g - P.eval (height g)) ^ 2) (g := fun _ => (1 / 2) ^ 2) integrable integrable fun g =>
      sq_le_sq.2 (by simpa [q, abs_sub_comm] using (l (rangeFactorization _ g)).le)
    rw [sq (by fun_prop), show ∫ g, P.eval (height g) * f g ∂dg = 0 by simpa using zero P 1] at this
    norm_num at this; linarith [show 0 ≤ ∫ g, P.eval (height g) * P.eval (height g) ∂dg from integral_nonneg fun _ => mul_self_nonneg _]
  obtain ⟨a, h⟩ := int n 0
  simp only [pow_zero, one_mul] at h
  have l : (1 : ℝ) ≤ a ^ 2 := mod_cast (sq_pos_iff (a := a)).2 (by simpa [h] using z)
  have := sq (P := fun g => a * χ n g) (by fun_prop)
  simp only [mul_mul_mul_comm _ (χ n _), mul_assoc, mul_left_comm (χ n _) (a : ℝ), integral_const_mul, orthonormal, h] at this
  rw [ite_eq_left ⟨trivial, by rintro rfl; simp at z⟩] at this
  have p : 0 ≤ ∫ g, (f g - a * χ n g) ^ 2 ∂dg := by positivity
  have v g : f g = a * χ n g := by
    have := (integral_eq_zero_iff_of_nonneg (μ := dg) (fun g => sq_nonneg (f g - a * χ n g)) integrable).1 (by linarith)
    simpa [sub_eq_zero] using congrFun ((Continuous.ae_eq_iff_eq dg (by fun_prop) continuous_zero).1 this) g
  have d : (ρ.dim : ℤ) = a * n := by have := e 1; simp [v, χ, height] at this; exact mod_cast this
  obtain rfl : a = 1 := by have := ρ.dim_pos; obtain rfl | rfl := sq_eq_one_iff.1 (show a ^ 2 = 1 by rify; linarith) <;> omega
  simp [e, v, show ρ.dim = n by omega]

variable {r : ℝ} (p : 0 ≤ r) (l : r < 1)
include p l

theorem coefficients {f : S3 → ℝ} (c : Continuous f) {b : ℕ → ℝ} (z : b 0 = 0) (bd : BddAbove (range (|b ·|)))
    (h : ∀ n, ∫ g, χ (n + 1) g * ((1 - 2 * r * height g + r ^ 2) * f g) ∂dg = (1 + r ^ 2) * b (n + 1) - r * (b (n + 2) + b n)) (n) :
    ∫ g, χ n g * f g ∂dg = b n := by
  let d n := ∫ g, χ n g * f g ∂dg - b n
  have B : BddAbove (range (|d ·|)) := by
    obtain ⟨M, k⟩ := bd
    refine ⟨1 + ∫ g, f g * f g ∂dg + M, forall_mem_range.2 fun n => (abs_sub ..).trans (add_le_add ?_ (k ⟨n, rfl⟩))⟩
    grw [abs_integral_le_integral_abs, integral_mono (g := fun g => χ n g * χ n g + f g * f g) (Integrable.abs integrable) integrable fun g =>
      abs_le.2 ⟨by nlinarith [sq_nonneg (χ n g + f g), sq_nonneg (χ n g - f g)], by nlinarith [sq_nonneg (χ n g + f g), sq_nonneg (χ n g - f g)]⟩]
    rw [integral_add integrable integrable, orthonormal]; split_ifs <;> simp
  have m := le_ciSup B
  have : (1 + r ^ 2) * ⨆ n, |d n| ≤ 2 * r * ⨆ n, |d n| := by
    rw [Real.mul_iSup_of_nonneg (by positivity)]
    refine ciSup_le fun n => ?_
    obtain _ | n := n; · rw [show d 0 = 0 by simp [d, z]]; simpa using mul_nonneg (by positivity : 0 ≤ 2 * r) ((abs_nonneg _).trans (m 0))
    have e : ∫ g, χ (n + 1) g * ((1 - 2 * r * height g + r ^ 2) * f g) ∂dg =
        (1 + r ^ 2) * ∫ g, χ (n + 1) g * f g ∂dg - r * ∫ g, χ (n + 1) g * (2 * height g * f g) ∂dg := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_sub integrable integrable]; congr 1; ext; ring
    replace e : (1 + r ^ 2) * d (n + 1) = r * (d (n + 2) + d n) := by linear_combination h n - e - r * integral_rec c n
    rw [← abs_of_nonneg (a := 1 + r ^ 2) (by positivity), ← abs_mul, e, abs_mul, abs_of_nonneg p]
    nlinarith [abs_add_le (d (n + 2)) (d n), m n, m (n + 2)]
  exact sub_eq_zero.1 (abs_nonpos_iff.1 ((m n).trans (nonpos_of_mul_nonpos_right (by linarith) (pow_pos (sub_pos.2 l) 2))))

theorem base_pos (g) : 0 < 1 - 2 * r * height g + r ^ 2 := by have : height g ≤ 1 := S3.re_le g; nlinarith

omit p l in
theorem poisson_eq : poisson r = (dg).withDensity fun g => .ofReal ((1 - r ^ 2) / (1 - 2 * r * height g + r ^ 2) ^ 2) := by
  unfold poisson; congr! 4 with g
  rw [pow_mul _ 2 2, sq ‖_‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']; congr 1
  simp [height]; linear_combination r ^ 2 * S3.sum_sq g

theorem integral_poisson (n) : ∫ g, χ n g ∂poisson r = n * r ^ (n - 1) := by
  have z g := (base_pos p l g).ne'
  have one := coefficients p l (f := fun g => (1 - 2 * r * height g + r ^ 2)⁻¹) (by fun_prop (disch := exact z)) (b := fun n => if n = 0 then 0 else r ^ (n - 1)) rfl
    ⟨1, forall_mem_range.2 fun n => by split_ifs <;> simp [abs_of_nonneg p, pow_le_one₀ p l.le]⟩ fun n => by
      simp only [mul_inv_cancel₀ (z _)]
      refine .trans (by simp) ((orthonormal (n + 1) 1).trans ?_)
      cases n <;> simp <;> ring
  rw [poisson_eq, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  simp only [ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.2 (pow_le_one₀ p l.le)) (sq_nonneg _)), smul_eq_mul, mul_comm _ (χ n _)]
  refine coefficients p l (continuous_const.div (by fun_prop) fun g => pow_ne_zero 2 (z g)) (b := fun n => n * r ^ (n - 1)) (by simp) ?_ (fun n => ?_) n
  · exact ((Filter.tendsto_add_atTop_iff_nat 1).1 (by
      simpa [add_mul] using (tendsto_self_mul_const_pow_of_lt_one p l).add (tendsto_pow_atTop_nhds_zero_of_lt_one p l)) :
      Filter.Tendsto (fun n : ℕ => n * r ^ (n - 1)) _ (nhds 0)).abs.bddAbove_range
  · trans ∫ g, (1 - r ^ 2) * (χ (n + 1) g * (1 - 2 * r * height g + r ^ 2)⁻¹) ∂dg
    · congr 1; ext g; have := z g; simp only [Pi.div_apply]; field_simp
    rw [integral_const_mul, one]; cases n <;> simp <;> ring

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G] {ν : Measure G}

theorem eq_poisson (π : S3 →* G) (c : Continuous π) (s : Surjective π) (h : Central ν) (e : ∀ ρ, Dirichlet.fourier ρ ν = r ^ (ρ.dim - 1)) :
    ν = (poisson r).map π := by
  have : IsProbabilityMeasure (poisson r) := isProbabilityMeasure_iff_real.2 (by simpa using integral_poisson p l 1)
  refine central_ext h ⟨inferInstance, s.forall.2 fun a => ?_⟩ fun ρ => ?_
  · refine Measure.ext_of_lintegral _ fun f m => ?_
    rw [Measure.map_map (by fun_prop) c.measurable, lintegral_map m (by fun_prop), lintegral_map m c.measurable, poisson_eq,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop), lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
    symm
    rw [← lintegral_mul_right_eq_self _ a⁻¹, ← lintegral_mul_left_eq_self _ a]
    simp only [Pi.mul_apply, height, S3.re_conj, comp_apply, map_mul, map_inv]
  · have t : ∀ g, (ρ.hom (π g)).trace = χ ρ.dim g :=
      trace_eq ⟨ρ.dim, ρ.hom.comp π, ρ.continuous.comp c, by simp [ρ.star_eq], ρ.dim_pos, fun A h => ρ.schur A (s.forall.2 h)⟩
    rw [e, Dirichlet.fourier, integral_map c.aemeasurable (ρ.continuous.matrix_trace.div_const _).aestronglyMeasurable]
    simp [t, integral_div, integral_complex_ofReal, integral_poisson p l, ρ.dim_pos.ne']

omit p l

theorem quaternionsAppear : QuaternionsAppear := fun _ _ _ _ _ _ _ _ _ t s z => ⟨(t.exists_towers s z).choose_spec.trivial_or_SO3 z, exists_named_disc_expand t s z⟩

theorem harmonicIsPoisson : HarmonicIsPoisson := by
  intro F F' G _ _ _ _ _ _ _ 𝒟 _ φ p q l y
  have one : 1 < y := (one_lt_div (mod_cast q.pos)).2 (mod_cast l)
  obtain ⟨j, t, e⟩ := 𝒟.exists_towers
  have spin {ν} (h : 𝒟.Harmonic p q ν) (ρ : Irrep G) : Dirichlet.fourier ρ ν = (y ^ (-((ρ.dim - 1) / 2) : ℝ) : ℝ) := by
    rw [e ρ h, t.spin 𝒟.centre, Real.div_rpow (by simp) (by simp)]
    simp [Complex.ofReal_cpow, Complex.cpow_neg]
  obtain ⟨ν, h⟩ := 𝒟.exists_harmonic l
  refine ⟨ν, fun μ => ⟨fun k => central_ext k.toCentral h.toCentral (by simp [spin k, spin h]), (· ▸ h)⟩,
    by simp [central_entry h.toCentral, spin h, apply_ite Complex.ofReal], fun i => ?_⟩
  refine eq_poisson (by positivity) (Real.rpow_lt_one_of_one_lt_of_neg one (by simp)) (i.toMonoidHom.comp rot) (i.continuous.comp continuous_rot)
    (i.surjective.comp rot_surjective) h.toCentral fun ρ => ?_
  rw [spin h, ← Complex.ofReal_pow, ← Real.rpow_mul_natCast (by positivity), Nat.cast_pred ρ.dim_pos]; congr 2; ring

end GaussianFoundations.Laurent.Poisson
