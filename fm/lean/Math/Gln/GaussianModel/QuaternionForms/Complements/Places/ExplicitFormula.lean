import Gln.GaussianModel.QuaternionForms.Cone.ExplicitFormula.Formula
import Gln.GaussianModel.Foundations.Zeros.EulerProduct.Main

noncomputable section
namespace QuaternionForms.Text.Places
open GaussianFoundations Zeros Set MeasureTheory Cone ComplexConjugate
open Complex (I)
open scoped ContDiff
variable {Z : Flow} {κ : Measure Z} {S : Spectrum Z} {χ : Z → ℂ} {φ : ℝ → ℝ}

variable (Z) in
structure Test where
  n : ℕ
  c : Fin n → ℂ
  φ : Fin n → ℝ → ℝ
  χ : Fin n → Z → ℂ
  smooth (i) : ContDiff ℝ ∞ (φ i)
  compact (i) : HasCompactSupport (φ i)
  irr (i) : χ i ∈ Irr Z

def Test.f (T : Test Z) (z : Z) : ℂ := ∑ i, T.φ i (Z.pos z) * (T.c i * T.χ i z)

def Test.poles (T : Test Z) : ℂ := ∑ i, (∫ ξ, T.φ i ξ * (1 + Real.exp ξ) : ℝ) * (T.c i * ∫ g, T.χ i g ∂haar Z)

theorem Test.continuous (T : Test Z) : Continuous T.f := continuous_finsetSum _ fun i _ =>
  have := (T.smooth i).continuous; have := Irr.continuous (T.irr i); by fun_prop

theorem Test.hasCompactSupport (T : Test Z) : HasCompactSupport T.f := by
  have k (i) : HasCompactSupport fun z => T.φ i (Z.pos z) := by simpa using flowTestFunctions.compact (flowTestFunctions.mem (T.smooth i) (T.compact i) (one_mem (polys Z)))
  exact .intro (isCompact_iUnion k) fun z n => Finset.sum_eq_zero fun i _ => by
    simp [show T.φ i (Z.pos z) = 0 from image_eq_zero_of_notMem_tsupport (f := fun z => T.φ i (Z.pos z)) fun m => n (mem_iUnion_of_mem i m)]

theorem summable_zeros (S : Spectrum Z) (χ) (d : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ) : Summable fun t => S.m χ (-t) * tilde φ t := by
  obtain ⟨C, h⟩ := tilde_decay d k 1
  refine .of_norm_bounded (((S.summable χ).comp_injective neg_injective).abs.mul_right C) fun t => ?_
  grw [← h t]; simp [abs_div, abs_of_pos (a := 1 + t ^ 2) (by positivity)]; exact le_of_eq (by field_simp)

theorem hasSum_traces (S : Spectrum Z) (irr : χ ∈ Irr Z) (d : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ) (c : ℂ) :
    HasSum (S.terms fun ψ t => (Zeros.trace ψ t fun z => φ (Z.pos z) * (c * χ z).re).re) (c * ∑' t, S.m χ (-t) * tilde φ t).re := by
  classical
  have H := (Complex.hasSum_re ((summable_zeros S χ d k).hasSum.mul_left c)).div_const 2
  have lift {f : ℝ → ℝ} {a} (χ : Z → ℂ) (h : HasSum f a) : HasSum (fun x : _ × ℝ => if x.1 = χ then f x.2 else 0) a :=
    ((Prod.mk_right_injective χ).hasSum_iff fun x n => ite_eq_right fun e => n ⟨x.2, e ▸ rfl⟩).1 (by simpa [Function.comp_def] using h)
  rw [← add_halves (Complex.re _)]
  refine ((lift (star χ) H).add (lift χ ((Equiv.neg ℝ).hasSum_iff.2 H))).congr_fun fun ⟨ψ, t⟩ => ?_
  have bar : tilde φ (-t) = conj (tilde φ t) := by simp [tilde, ← integral_conj, ← Complex.exp_conj, map_ofNat]
  trans S.m ψ t * (tilde φ t * ((c * (if ψ = star χ then 1 else 0) + conj c * if ψ = χ then 1 else 0) / 2)).re
  · refine (eq_or_ne (S.m ψ t) 0).elim (by simp [Spectrum.terms, ·]) fun z => congrArg (S.m ψ t * Complex.re ·) ?_
    have n := S.irr z
    have := Irr.continuous n
    have := Irr.continuous irr
    rw [← Irr.orthonormal n (Irr.star irr), ← Irr.orthonormal n irr, ← integral_const_mul c, ← integral_const_mul (conj c),
      ← integral_add (integrable_haar (by dsimp; fun_prop)) (integrable_haar (by fun_prop)), ← integral_div, tilde,
      ← integral_pos_mul _ (c := fun z => (c * (ψ z * conj (star χ z)) + conj c * (ψ z * conj (χ z))) / 2) (by simp [Irr.real_mul irr, Irr.real_mul n]), Zeros.trace]
    congr 1; ext z; rw [Complex.ofReal_mul, Complex.re_eq_add_conj]; simp; ring
  rw [add_div, mul_add, Complex.add_re, mul_add]
  congr 1 <;> dsimp only <;> split_ifs with e <;> simp [e, bar, ← S.conj χ (-t)] <;> ring

theorem explicit_re (h : IsCrossing κ S) (T : Test Z) (one : 1 ∉ tsupport T.f) :
    ∫ z, (T.f z).re ∂κ = (T.poles - ∑ i, T.c i * ∑' t, S.m (T.χ i) (-t) * tilde (T.φ i) t).re := by
  let C (i z) := T.φ i (Z.pos z) * (T.c i * T.χ i z).re
  have m (i) : C i ∈ flowTestFunctions Z := flowTestFunctions.mem (T.smooth i) (T.compact i) ((polys Z).smul_mem (let ⟨σ, _, e⟩ := T.irr i; e ▸ σ.char_mem) (T.c i))
  have e : (fun z => (T.f z).re) = ∑ i, C i := by ext; simp only [Test.f, Complex.re_sum, Complex.re_ofReal_mul, Finset.sum_apply, C]
  have t := sum_mem (t := .univ) fun i _ => m i
  have int {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (i) {g : Z → E} (c : Continuous g) : Integrable fun z => C i z • g z :=
    ((flowTestFunctions.continuous (m i)).smul c).integrable_of_hasCompactSupport (flowTestFunctions.compact (m i)).smul_right
  have H := (S.hasSum_τ t).unique ((hasSum_sum (s := .univ) fun i _ => hasSum_traces S (T.irr i) (T.smooth i) (T.compact i) (T.c i)).congr_fun fun ⟨ψ, t⟩ => by
    simp only [Spectrum.terms, ← Finset.mul_sum, ← Complex.re_sum]
    refine (eq_or_ne (S.m ψ t) 0).elim (by simp [·]) fun z => congrArg (S.m ψ t * Complex.re ·) ?_
    have := Irr.continuous (S.irr z)
    simp only [Zeros.trace, Finset.sum_apply, Complex.ofReal_sum, Finset.sum_mul, mul_assoc]
    exact integral_finsetSum _ fun i _ => int i (by fun_prop))
  rw [h.explicit t (e ▸ fun m => one (tsupport_comp_subset Complex.zero_re _ m))] at H
  rw [e, Complex.sub_re, Complex.re_sum, ← H, eq_sub_iff_add_eq, add_sub_cancel, Test.poles, Complex.re_sum]
  simp only [Zeros.mass, Zeros.comass, Finset.sum_apply, Finset.mul_sum, Flow.exp]
  rw [integral_finsetSum _ fun i _ => by simpa using int i (continuous_const (y := (1 : ℝ))),
    integral_finsetSum _ fun i _ => by simpa [mul_comm] using int i (Real.continuous_exp.comp (Flow.continuous_pos _)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := (T.smooth i).continuous
  have := Irr.continuous (T.irr i)
  simp only [C, ← mul_assoc (Real.exp _)]
  rw [integral_pos_mul (T.φ i) (by simp [Irr.real_mul (T.irr i)]), integral_pos_mul (fun ξ => Real.exp ξ * T.φ i ξ) (by simp [Irr.real_mul (T.irr i)]), ← add_mul,
    ← integral_add (Continuous.integrable_of_hasCompactSupport (by fun_prop) (T.compact i)) (Continuous.integrable_of_hasCompactSupport (by fun_prop) (by exact (T.compact i).mul_left)),
    Complex.re_ofReal_mul, ← integral_const_mul (T.c i)]
  congr 1
  · congr 1; ext; ring
  · exact integral_re (f := fun g : Z.ker => T.c i * T.χ i g) (integrable_haar (by fun_prop))

theorem explicit (h : IsCrossing κ S) (T : Test Z) (one : 1 ∉ tsupport T.f) :
    Integrable T.f κ ∧ ∫ z, T.f z ∂κ = T.poles - ∑ i, T.c i * ∑' t, S.m (T.χ i) (-t) * tilde (T.φ i) t := by
  have i := integrable_off h.energy.choose_spec.1 T.continuous T.hasCompactSupport one
  refine ⟨i, Complex.ext ((integral_re i).symm.trans (explicit_re h T one)) ((integral_im i).symm.trans ?_)⟩
  let U : Test Z := { T with c := (I * T.c ·) }
  have e : U.f = (I * T.f ·) := by ext; simp only [Test.f, U, Finset.mul_sum]; congr! 1; ring
  have p : U.poles = I * T.poles := by simp only [Test.poles, U, Finset.mul_sum]; congr! 1; ring
  have := explicit_re h U (e ▸ fun m => one (tsupport_mul_subset_right m))
  rw [e, p] at this
  simpa only [U, mul_assoc, ← Finset.mul_sum, ← mul_sub, Complex.I_mul_re, integral_neg, neg_inj] using! this

theorem exists_lFunction (h : IsCrossing κ S) {N θ} (f : Frobenius κ N θ) {n} (π : Z.ker →ₜ* Matrix (Fin n) (Fin n) ℂ) (e : χ = fun z => (π (toKer Z z)).trace)
    (irr : χ ∈ Irr Z) : ∃ r F, Statement.IsLFunction (fun p => π (toKer Z (θ p))) N r F ∧ ∀ t : ℝ, analyticOrderNatAt F (1 / 2 + t * I) = S.m χ (-t) :=
  let ⟨_, c, g⟩ := h.energy
  let ⟨F, l, o⟩ := order_eq_m c g h.integral f π (e ▸ irr)
  ⟨_, F, l, fun t => by simpa [e] using o (-t)⟩

end QuaternionForms.Text.Places
