import Gln.GaussianModel.QuaternionForms.LocalFactors.UnitaryDecomposition
import Gln.GaussianModel.QuaternionForms.Cone.ExplicitFormula.GammaFactors

noncomputable section
namespace QuaternionForms.Factors
open Complex Spin Quaternion MeasureTheory Cone GaussianFoundations.Zeros LFun
open GaussianFoundations.Lie.S3 (J)
variable {r ξ : ℝ} {q : S3}

def weight (ξ : ℝ) (q : S3) : ℝ := (newton ⊥ 1 (Real.exp (-ξ / 2) • q.1)).toReal

theorem radius_lt (p : 0 < ξ) : |Real.exp (-ξ / 2)| < 1 := by simp; linarith

theorem continuous_weight (p : 0 < ξ) : Continuous (weight ξ) :=
  ENNReal.continuousOn_toReal.comp_continuous (by fun_prop) (newton_one_ne_top (radius_lt p))

theorem weight_eq : weight ξ q = (1 - 2 * Real.exp (-ξ / 2) * q.1.re + Real.exp (-ξ / 2) ^ 2)⁻¹ := by simp [weight, newton_bot, ← norm_one_sub_sq]

theorem poisson (p : 0 < ξ) (n : ℕ) :
    ∫ q, ((q.1.re + q.1.imI * I) ^ n).re * weight ξ q ∂haarOn circle = Real.exp (-ξ / 2) ^ n / (1 - Real.exp (-ξ / 2) ^ 2) := by
  have c := continuous_weight p
  have l := radius_lt p
  have e := (differentiable_pow (𝕜 := ℂ) n).diffContOnCl.circleAverage_poissonKernel_smul (c := 0) (R := 1) (w := Real.exp (-ξ / 2))
    (mem_ball_zero_iff.2 ((norm_real _).trans_lt l))
  have := integral_re (integrable_haarOn (H := circle) (f := fun q => ((1 - Real.exp (-ξ / 2) ^ 2) * weight ξ q) • (q.1.re + q.1.imI * I) ^ n))
  rw [eq_div_iff (sub_ne_zero.2 ((sq_lt_one_iff_abs_lt_one _).2 l).ne'), ← integral_mul_const]
  convert this using 1
  · congr 1; ext; rw [RCLike.smul_re, RCLike.re_to_complex]; ring
  rw [integral_haarOn_circle (by fun_prop), ← ofReal_re (_ ^ n), ofReal_pow, ← e, Real.circleAverage]
  refine congrArg (fun x : ℂ => ((2 * Real.pi)⁻¹ • x).re) (intervalIntegral.integral_congr fun t _ => ?_)
  simp only [weight_eq]
  generalize Real.exp (-ξ / 2) = r
  have : poissonKernel 0 r (circleMap 0 1 t) = (1 - r ^ 2) * (1 - 2 * r * Real.cos t + r ^ 2)⁻¹ := by
    simp only [poissonKernel_def, Complex.sq_norm, Complex.normSq_apply, div_eq_mul_inv]
    congr 2 <;> simp [circleMap] <;> nlinarith [Real.sin_sq_add_cos_sq t]
  rw [Pi.smul_apply', this]; simp [circleMap, exp_mul_I, cos_ofReal_re, sin_ofReal_re]

theorem mean_pin (p : 0 < ξ) {f : S3 → ℝ} (c : Continuous f) {n : ℕ} {a b : ℝ} (e : ∀ z, f (ofCircle z) = a * (z.1 ^ n).re) (k : ∀ z, f (J * ofCircle z) = b) :
    let r := Real.exp (-ξ / 2)
    ∫ q, f q * weight ξ q ∂haarOn pin = (a * r ^ n * (1 + r ^ 2) + b * (1 - r ^ 2)) / 2 * (1 - r ^ 4)⁻¹ := by
  intro r
  rw [integral_haarOn_pin (c.fun_mul (continuous_weight p)), integral_congr_ae (g := fun q : S3 => a * (((q.1.re + q.1.imI * I) ^ n).re * weight ξ q))
    ((ae_haarOn circle).mono (by rintro _ ⟨z, rfl⟩; simp [e, mul_assoc])), integral_const_mul, poisson p, integral_congr_ae (g := fun _ => b * (1 + r ^ 2)⁻¹)
    ((ae_haarOn circle).mono (by rintro _ ⟨z, rfl⟩; simp [k, weight_eq, r])), integral_const]
  have : 1 - r ^ 2 ≠ 0 := sub_ne_zero.2 ((sq_lt_one_iff_abs_lt_one _).2 (radius_lt p)).ne'
  change _ • (a * (r ^ n / (1 - r ^ 2)) + _) = _
  rw [show 1 - r ^ 4 = (1 - r ^ 2) * (1 + r ^ 2) by ring]; simp; field_simp

theorem decay_eq (p : 0 < ξ) (n : ℕ) (β : ℝ) {κ : ℂ} (e : κ = n / 2 - β * I) : decay κ ξ = exp (β * ξ * I) * (Real.exp (-ξ / 2) : ℂ) ^ n := by
  rw [decay, abs_of_pos p, e, ofReal_exp, ← exp_nat_mul, ← exp_add]; push_cast; ring_nf

theorem terms_real {χ L} (h : FactorOf WeilReal.Basic χ L) : ∃ (F : ℝ → S3 → ℂ) (a : ℝ → ℂ), (∀ ξ, Continuous (F ξ)) ∧ Arch a L ∧
    (∀ w ξ q, w.1.1 = Real.exp (ξ / 2) • q.1 → χ w = F ξ q) ∧
      ∀ ξ > 0, ∫ q, F ξ q * weight ξ q ∂haarOn pin = a ξ * ((1 - Real.exp (-ξ / 2) ^ 4)⁻¹ : ℝ) := by
  induction h with
  | zero => exact ⟨0, 0, fun _ => continuous_const, .one, by simp⟩
  | neg _ h => obtain ⟨F, a, c, A, e, i⟩ := h; exact ⟨-F, -a, fun ξ => (c ξ).neg, A.inv, fun w ξ q h => congr(-$(e w ξ q h)), by simpa [integral_neg] using i⟩
  | add _ _ h k =>
    obtain ⟨F, a, c, A, e, i⟩ := h; obtain ⟨G, b, d, B, f, j⟩ := k
    refine ⟨F + G, a + b, fun ξ => (c ξ).add (d ξ), A.mul B, fun w ξ q h => congr($(e w ξ q h) + $(f w ξ q h)), fun ξ p => ?_⟩
    have := continuous_weight p
    simp only [Pi.add_apply, add_mul]; rw [integral_add integrable_haarOn integrable_haarOn, i ξ p, j ξ p]
  | basic b =>
    have int (c : ℂ) (f : S3 → ℝ) (ξ) : ∫ q, c * f q * weight ξ q ∂haarOn pin = c * (∫ q, f q * weight ξ q ∂haarOn pin : ℝ) := by
      simp only [mul_assoc, integral_const_mul, ← ofReal_mul, integral_complex_ofReal]
    cases b with
    | one β =>
      refine ⟨fun ξ _ => exp (β * ξ * I) * (1 : ℝ), _, by fun_prop, .gammaℝ (κ := -(β * I)) (by simp), fun w ξ q e => by simp [pos_eq e], fun ξ p => ?_⟩
      rw [int _ fun _ => 1, mean_pin p continuous_const (n := 0) (a := 1) (by simp) fun _ => rfl, decay_eq p 0 β (by simp)]; push_cast; ring
    | sign β =>
      refine ⟨fun ξ q => exp (β * ξ * I) * (2 * (q.1.re ^ 2 + q.1.imI ^ 2) - 1 : ℝ), _, by fun_prop,
        by simpa only [add_sub] using Arch.gammaℝ (κ := 1 - β * I) (by simp), fun w ξ q e => ?_, fun ξ p => ?_⟩
      · have := mem_pin.1 ((mem_weil e).1 w.2)
        have s := GaussianFoundations.Lie.S3.sum_sq q
        simp only [pos_eq e, phase_eq e, show (q.1.re + q.1.imI * I : ℂ) = 0 ↔ q.1.re = 0 ∧ q.1.imI = 0 by simp [Complex.ext_iff]]
        congr 1; split_ifs <;> norm_cast <;> push_cast <;> grind
      rw [int _ fun q => 2 * (q.1.re ^ 2 + q.1.imI ^ 2) - 1, mean_pin p (by fun_prop) (n := 0) (a := 1) (b := -1)
        (fun z => by have := GaussianFoundations.Lie.S3.sum_sq (ofCircle z); simp at this ⊢; linarith) (by simp), decay_eq p 2 β (by simp)]; push_cast; ring
    | @induced β n l =>
      refine ⟨fun ξ q => exp (β * ξ * I) * (2 * ((q.1.re + q.1.imI * I) ^ n).re : ℝ), _, by fun_prop,
        by simpa only [add_sub] using Arch.gammaℂ (κ := n / 2 - β * I) (by simp; positivity), fun w ξ q e => by simp [pos_eq e, phase_eq e], fun ξ p => ?_⟩
      rw [int _ fun q => 2 * ((q.1.re + q.1.imI * I) ^ n).re, mean_pin p (by fun_prop) (n := n) (a := 2) (b := 0) (by simp) (by simp [l.ne']), Pi.add_apply,
        decay_eq p n β rfl, decay_eq p (n + 2) β (by push_cast; ring)]; push_cast; ring

open WeilGroup
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {j : K →* WeilGroup p × S3} (c : Continuous j) (onto : ∀ g, g ∈ j.range ↔ deg g.1 = 0)

omit [Group K] [IsTopologicalGroup K] [μ.IsMulLeftInvariant] in
theorem integrable {E : Type} [NormedAddCommGroup E] {f : K → E} (c : Continuous f) : Integrable f μ := c.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem isometry_factor {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {V : Submodule ℂ E} (T : V →ₗ[ℂ] V)
    (h : ∀ x, ‖(T x).1‖ = ‖x.1‖) :
    (∃ d, ∀ k : ℕ, ‖(T ^ k).trace ℂ V‖ ≤ d) ∧ ∀ s : ℂ, 0 < s.re → (1 - (p : ℂ) ^ (-s) • T).det⁻¹ = exp (loc (fun k => (T ^ k).trace ℂ V) p s) := by
  let B := stdOrthonormalBasis ℂ V
  have U : T.toMatrix B.toBasis B.toBasis ∈ Matrix.unitaryGroup _ ℂ := (LinearIsometry.toLinearIsometryEquiv ⟨T, h⟩ rfl).toMatrix_mem_unitaryGroup B B
  have tr (k : ℕ) : (T ^ k).trace ℂ V = (T.toMatrix B.toBasis B.toBasis ^ k).trace := by rw [LinearMap.toMatrix_pow, ← LinearMap.trace_eq_matrix_trace]
  refine ⟨⟨_, fun k => (congrArg _ (tr k)).trans_le (norm_sum_le_of_le _ fun i _ => entry_norm_bound_of_unitary (pow_mem U k) i i)⟩, fun s z => ?_⟩
  simpa [← LinearMap.det_toMatrix B.toBasis, factorAt_eq, hp.out.log_pos.ne', -Real.log_eq_zero] using
    (factorAt_unitary U (a := fun ξ => (T ^ ⌊ξ / Real.log p⌋₊).trace ℂ V) hp.out (by simp [hp.out.log_pos.ne', tr, -Real.log_eq_zero]) z).symm

include c onto

theorem mean_trace {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {π : Representation ℂ (WeilGroup p) V}
    (u : IsUnitaryRep π) {f : S3 → ℂ} (k : Continuous f) (w) :
    ∫ τ, (π (w * (j τ).1)).trace ℂ V * f (j τ).2 ∂μ = (π.toInvariants (WeilGroup.inertia p) w).trace ℂ _ * ∫ τ, f (j τ).2 ∂μ := by
  have i (x) : Integrable (fun τ => f (j τ).2 • π (j τ).1 x) μ := integrable μ ((k.comp c.snd).smul ((u.continuous x).comp c.fst))
  have out (w x) := ((π w).toContinuousLinearMap.integral_comp_comm (i x)).symm
  simp only [LinearMap.coe_toContinuousLinearMap'] at out
  let U := Representation.invariants (π.comp (WeilGroup.inertia p).subtype)
  let P : V →ₗ[ℂ] U := .codRestrict U ⟨⟨fun x => ∫ τ, f (j τ).2 • π (j τ).1 x ∂μ, fun x y => by simp [integral_add (i x) (i y)]⟩,
    fun a x => by simp [smul_comm _ a, integral_smul]⟩ fun x g => by
      obtain ⟨σ, e⟩ := (onto (g, 1)).2 g.2
      exact (out g x).trans (.trans (by simp [e]) (integral_mul_left_eq_self _ σ))
  trans ((U.subtype ∘ₗ π.toInvariants _ w) ∘ₗ P).trace ℂ V
  · have cont (x) : Continuous fun τ => π (w * (j τ).1) x := (u.continuous x).comp (c.fst.const_mul w)
    simp only [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℂ V), Finset.sum_mul]
    rw [integral_finsetSum _ fun _ _ => integrable μ ((continuous_const.inner (cont _)).fun_mul (k.comp' c.snd))]
    congr 1; ext a
    exact .trans (by simp [mul_comm]) (((innerSL ℂ (stdOrthonormalBasis ℂ V a)).comp (π w).toContinuousLinearMap).integral_comp_comm (i _))
  rw [LinearMap.trace_comp_comm', mul_comm, ← smul_eq_mul, ← map_smul]
  congr 1; ext x
  exact .trans (integral_congr_ae (.of_forall fun τ => congrArg _ ((π.toInvariants _ w x).2 ⟨_, (onto _).1 ⟨τ, rfl⟩⟩))) (integral_smul_const ..)

theorem terms_basic {χ L} (b : WeilGroup.Basic p χ L) : ∃ (b : ℕ → ℂ) (d : ℝ), (∀ k, ‖b k‖ ≤ d) ∧ (∀ s, 0 < s.re → L s = exp (loc b p s)) ∧
    ∀ (k : ℕ) (g), 0 < k → deg g.1 = k → ∫ τ, χ (g * j τ) * weight (k * Real.log p) (g * j τ).2 ∂μ = b k := by
  have pos {k : ℕ} (l : 0 < k) : 0 < k * Real.log p := mul_pos (mod_cast l) hp.out.log_pos
  obtain @⟨V, _, _, _, π, n, θ, u, d⟩ := b
  let ρ := π.toInvariants (WeilGroup.inertia p)
  have same (w) (k : ℕ) (e : deg w = k) : ρ w = ρ θ ^ k := by
    rw [← map_pow, ← mul_inv_cancel_left (θ ^ k) w, map_mul]
    ext x : 1
    exact congrArg (ρ _) (Subtype.ext (x.2 ⟨_, show deg ((θ ^ k)⁻¹ * w) = 0 by simp only [deg] at d e ⊢; simp [d, e]⟩))
  obtain ⟨⟨C, le⟩, det⟩ := isometry_factor (p := p) (ρ θ) fun x => u.norm θ x.1
  refine ⟨fun k => (ρ θ ^ k).trace ℂ _ * (Real.exp (-(k * Real.log p) / 2) ^ n : ℝ), C * 1, fun k => norm_mul_le_of_le (le k) ?_, fun s z => ?_, fun k g z t => ?_⟩
  · rw [Complex.norm_of_nonneg (by positivity)]
    exact pow_le_one₀ (by positivity) (by simp [neg_div]; positivity)
  · refine (det _ (by simp; positivity)).trans (congrArg exp (tsum_congr fun k => ?_))
    simp only [cpow_def_of_ne_zero (Nat.cast_ne_zero.2 hp.out.ne_zero)]
    rw [mul_div_right_comm, mul_assoc, ofReal_pow, ofReal_exp, ← exp_nat_mul, ← exp_add]; push_cast; ring_nf
  have := continuous_weight (pos z)
  have F : Continuous fun q => spinChar n (g.2 * q) * weight (k * Real.log p) (g.2 * q) := by fun_prop
  have map := map_eq_haarOn μ ((MonoidHom.snd _ _).comp j) c.snd
  rw [MonoidHom.range_eq_top.2 fun q => ((onto (1, q)).2 rfl).imp fun _ => congrArg Prod.snd] at map
  simp only [mul_assoc, ← ofReal_mul]
  refine (mean_trace μ c onto u (continuous_ofReal.comp F) g.1).trans (congr_arg₂ _ (congrArg _ (same _ k t)) (integral_complex_ofReal.trans (congrArg _ ?_)))
  refine (integral_map c.snd.aemeasurable F.aestronglyMeasurable).symm.trans ?_
  erw [map, integral_mul_left_eq_self fun q => spinChar n q * weight _ q]
  simpa [weight, Nat.cast_add_one_ne_zero] using integral_spinChar_newton (H := ⊥) (Real.exp_nonneg _) (le_of_abs_le (radius_lt (pos z)).le) n 1

theorem terms_prime {χ L} (h : FactorOf (WeilGroup.Basic p) χ L) : ∃ (b : ℕ → ℂ) (d : ℝ), (∀ k, ‖b k‖ ≤ d) ∧ (∀ s, 0 < s.re → L s = exp (loc b p s)) ∧
    ∀ (k : ℕ) (g), 0 < k → deg g.1 = k → ∫ τ, χ (g * j τ) * weight (k * Real.log p) (g * j τ).2 ∂μ = b k := by
  have pos {k : ℕ} (l : 0 < k) : 0 < k * Real.log p := mul_pos (mod_cast l) hp.out.log_pos
  induction h with
  | zero => exact ⟨0, 0, by simp [loc]⟩
  | neg _ h =>
    obtain ⟨b, d, l, e, i⟩ := h
    exact ⟨-b, d, by simpa, fun s p => by simp [e s p, loc, neg_div, tsum_neg, exp_neg], by simpa [integral_neg] using i⟩
  | add x y h k =>
    obtain ⟨a, d, l, e, i⟩ := h; obtain ⟨b, d', l', f, k⟩ := k
    refine ⟨a + b, d + d', fun k => norm_add_le_of_le (l k) (l' k), fun s z => ?_, fun n g z t => ?_⟩
    · have sum {a : ℕ → ℂ} {d} (l : ∀ k, ‖a k‖ ≤ d) : Summable fun j : ℕ+ => a j / (j : ℕ) * (p : ℂ) ^ (-((j : ℕ) : ℂ) * s) :=
        (((summable_geometric_of_lt_one (norm_nonneg ((p : ℂ) ^ (-s))) (by
          rw [norm_natCast_cpow_of_pos hp.out.pos]; exact Real.rpow_lt_one_of_one_lt_of_neg (mod_cast hp.out.one_lt) (by simpa))).mul_left d).comp_injective
          PNat.coe_injective).of_norm_bounded fun j => norm_mul_le_of_le (by simpa using (div_le_self (by simp) (mod_cast j.2)).trans (l j))
            (by rw [neg_mul_comm, cpow_nat_mul, norm_pow])
      simp only [Pi.mul_apply, e s z, f s z, loc, Pi.add_apply, add_div, add_mul, (sum l).tsum_add (sum l'), exp_add]
    have := continuous_weight (pos z); have := (class_prime x).1; have := (class_prime y).1
    simp only [Pi.add_apply, add_mul]; rw [integral_add (integrable μ (by fun_prop)) (integrable μ (by fun_prop)), i n g z t, k n g z t]
  | basic b => exact terms_basic μ c onto b

end QuaternionForms.Factors
