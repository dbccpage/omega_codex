import Gln.GaussianModel.Foundations.Zeros.EulerProduct.Main
import Gln.GaussianModel.Foundations.SlidingFunctions.Consequences.MaximumPrinciple

noncomputable section
namespace Automorphic.Curve
open GaussianFoundations GaussianFoundations.Zeros Zeta Filter Topology Set MeasureTheory
open Complex (I)
open scoped ContDiff
variable {b : ℕ → ℝ → ℝ} {y : ℝ} {φ ν : ℝ → ℝ}

def peak (y ξ : ℝ) : ℝ := Real.exp (-y * |ξ| - ξ / 2)

@[fun_prop] theorem continuous_peak : Continuous (peak y) := by unfold peak; fun_prop

theorem integral_peak_mul_exp_eq_poissonKernel (p : 0 < y) (t : ℝ) : Integrable (fun x => peak y x * Complex.exp ((1 / 2 + t * I) * x)) ∧
    ∫ x, peak y x * Complex.exp ((1 / 2 + t * I) * x) = (2 * y / (y ^ 2 + t ^ 2) : ℝ) := by
  have l : EqOn (fun x : ℝ => Complex.exp ((y + t * I) * x)) (fun x => peak y x * Complex.exp ((1 / 2 + t * I) * x)) (Iic 0) := fun x m => by
    simp [peak, abs_of_nonpos m.out, ← Complex.exp_add]; ring_nf
  have r : EqOn (fun x : ℝ => Complex.exp ((-y + t * I) * x)) (fun x => peak y x * Complex.exp ((1 / 2 + t * I) * x)) (Ioi 0) := fun x m => by
    simp [peak, abs_of_pos m.out, ← Complex.exp_add]; ring_nf
  have i := (integrableOn_exp_mul_complex_Iic (by simpa) 0).congr_fun l measurableSet_Iic
  have j := (integrableOn_exp_mul_complex_Ioi (by simpa) 0).congr_fun r measurableSet_Ioi
  refine ⟨by simpa using i.union j, ?_⟩
  rw [← intervalIntegral.integral_Iic_add_Ioi i j, ← setIntegral_congr_fun measurableSet_Iic l, ← setIntegral_congr_fun measurableSet_Ioi r,
    integral_exp_mul_complex_Iic (by simpa), integral_exp_mul_complex_Ioi (by simpa)]
  apply Complex.ext <;> simp only [Complex.ofReal_re, Complex.ofReal_im] <;> simp [neg_div, Complex.normSq] <;> ring

theorem summable_tilde (d : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ) {n : ℝ → ℝ} (p : 0 ≤ n) (s : Summable fun t => n t / (1 + t ^ 2)) :
    Summable fun t => n t * tilde φ t := by
  obtain ⟨D, le⟩ := tilde_decay d k 1
  refine (s.mul_right D).of_norm_bounded fun t => ?_
  have : 0 ≤ n t := p t
  grw [← le t, norm_mul, Complex.norm_of_nonneg this]; exact le_of_eq (by field_simp)

theorem summable_poisson (s : Summable fun t => ν t / (1 + t ^ 2)) (l : 1 ≤ y) : Summable fun t => ν t * (2 * y / (y ^ 2 + t ^ 2)) :=
  (s.norm.mul_right (2 * y)).of_norm_bounded fun t => by
    rw [norm_mul, norm_div (ν t), Real.norm_of_nonneg (r := _ / _) (by positivity), Real.norm_of_nonneg (r := 1 + _) (by positivity), div_mul_eq_mul_div,
      mul_div_assoc _ (2 * y)]
    gcongr; nlinarith

theorem tendsto_poisson {F : ℕ → ℝ → ℝ} (s : Summable fun t => ν t / (1 + t ^ 2)) (B : Bumps b) (l : 3 ≤ y)
    (e : ∀ k x, HasSum (fun t => ν t * (tilde (fun ξ => b k (ξ - x)) t).re) (F k x)) :
    Tendsto (fun k => ∫ x, peak y x * F k x) atTop (𝓝 (∑' t, ν t * (2 * y / (y ^ 2 + t ^ 2)))) := by
  have W := integral_peak_mul_exp_eq_poissonKernel (y := y) (by linarith)
  have T := tendsto_tsum_of_dominated_convergence ((summable_poisson (y := y) s (by linarith)).norm.mul_right (Real.exp 1))
    (fun t : ℝ => ((Complex.continuous_re.tendsto _).comp (B.tendsto (w := fun ξ => Complex.exp ((1 / 2 + t * I) * ξ)) (by fun_prop))).const_mul
      (ν t * (2 * y / (y ^ 2 + t ^ 2))))
    (.of_forall fun k t => norm_mul_le_of_le le_rfl ((Complex.abs_re_le_norm _).trans <|
      (norm_integral_le_of_norm_le ((B.integrable k).mul_const (Real.exp 1)) (.of_forall fun ξ => by
        by_cases z : b k ξ = 0
        · simp [z]
        · exact norm_mul_le_of_le (Complex.norm_of_nonneg (B.nonneg k ξ)).le (by simp [Complex.norm_exp]; linarith [(B.mem z).2]))).trans_eq (by
      rw [integral_mul_const, B.one, one_mul])))
  refine (T.congr fun k => HasSum.tsum_eq ?_).trans (by simp)
  rw [← Complex.hasSum_ofReal, ← integral_complex_ofReal]
  refine .congr_fun (hasSum_integral (F := fun t x => (ν t * tilde (b k) t * (peak y x * Complex.exp ((1 / 2 + t * I) * x))).re)
    (summable_tilde (B.smooth k) (B.compact k) (n := (|ν ·|)) (fun _ => abs_nonneg _) (s.abs.congr fun t => by rw [abs_div, abs_of_pos (a := 1 + _) (by positivity)])).norm
    (W 0).1.norm (fun t => by fun_prop) (fun t x => ?_) fun x => Complex.hasSum_ofReal.2 ?_) fun t => ?_
  · rw [Complex.norm_real]; exact (Complex.abs_re_le_norm _).trans (by simp [Complex.norm_exp])
  · exact ((e k x).mul_left _).congr_fun fun t => by rw [tilde_sub, ← Complex.re_ofReal_mul, ← Complex.re_ofReal_mul]; congr 1; ring
  · rw [integral_complex_ofReal]; congr 1
    refine .trans ?_ (integral_re ((W t).1.const_mul _)).symm
    rw [integral_const_mul, (W t).2, RCLike.re_to_complex, Complex.re_mul_ofReal, Complex.re_ofReal_mul, tilde, Function.comp]; ring

def poisson (ν : ℝ → ℝ) (y : ℝ) : ℝ := ∑' t, ν t * (2 * y / (y ^ 2 + t ^ 2))

theorem poisson_le {r : ℝ} (p : 0 ≤ r) (s : Summable fun t => ν t / (1 + t ^ 2)) (l : 3 ≤ y) (e : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → 0 ≤ φ →
    ∃ x ≤ r * ∫ ξ, φ ξ * (1 + Real.exp ξ), HasSum (fun t => ν t * (tilde φ t).re) x) : poisson ν y ≤ 8 * r / (y - 1 / 2) := by
  obtain ⟨b, B⟩ := exists_bumps
  choose F le e using fun k x => e (fun ξ => b k (ξ - x)) ((B.smooth k).comp (by fun_prop)) ((B.compact k).comp_homeomorph (.subRight x)) fun _ => B.nonneg ..
  have q : 0 < y - 1 / 2 := by linarith
  refine le_of_tendsto' (tendsto_poisson s B l e) fun k => ?_
  by_cases j : Integrable fun x => peak y x * F k x; swap
  · rw [integral_undef j]; positivity
  obtain ⟨i, total⟩ := integral_peak_mul_exp_eq_poissonKernel q 0
  refine (integral_mono j (i.re.const_mul (4 * r)) fun x => ?_).trans_eq (by
    rw [integral_const_mul, integral_re i, total, RCLike.re_to_complex, Complex.ofReal_re]; generalize y - 1 / 2 = w at q; field_simp; ring)
  have : ∫ ξ, b k (ξ - x) * (1 + Real.exp ξ) ≤ 1 + 3 * Real.exp x := by
    refine (integral_mono_of_nonneg (.of_forall fun ξ => mul_nonneg (B.nonneg ..) (by positivity))
      (((B.integrable k).comp_sub_right x).mul_const (1 + 3 * Real.exp x)) (.of_forall fun ξ => ?_)).trans_eq (by
        rw [integral_mul_const, integral_sub_right_eq_self, B.one, one_mul])
    by_cases z : b k (ξ - x) = 0
    · simp [z]
    refine mul_le_mul_of_nonneg_left ?_ (B.nonneg ..)
    grw [← Real.exp_one_lt_three, ← Real.exp_add]; gcongr; linarith [(B.mem z).2]
  have a : peak y x ≤ Real.exp (-(y - 1 / 2) * |x|) := Real.exp_le_exp.2 (by linarith [neg_abs_le x])
  have c : peak y x * Real.exp x ≤ Real.exp (-(y - 1 / 2) * |x|) := by rw [peak, ← Real.exp_add, Real.exp_le_exp]; linarith [le_abs_self x]
  have n : 0 < peak y x := Real.exp_pos _
  trans 4 * r * Real.exp (-(y - 1 / 2) * |x|)
  · beta_reduce; grw [le k x, this]; nlinarith
  · simp [-Complex.ofReal_exp, peak, Complex.exp_re, ← Real.exp_add, div_eq_inv_mul]

variable {Z : Flow} {𝓔 : Energy Z} {S : Spectrum Z} {g : Z → ℂ}

def test (φ : ℝ → ℝ) : (Z → ℂ) →ₗ[ℝ] Z → ℝ :=
  ⟨⟨fun g z => φ (Z.pos z) * (g z).re, fun _ _ => funext fun _ => mul_add ..⟩, fun _ _ => by ext; simp [mul_left_comm]⟩

variable (S) in
def zeros : Submodule ℝ ((Z → ℂ) × (ℝ → ℝ)) where
  carrier := {x | (Summable fun t => x.2 t / (1 + t ^ 2)) ∧ ∀ ⦃φ⦄, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    test φ x.1 ∈ flowTestFunctions Z ∧ HasSum (fun t => x.2 t * (tilde φ t).re) (2 * S.τ (test φ x.1))}
  zero_mem' := by simp [summable_zero, hasSum_zero, show S.τ 0 = 0 by simpa using S.isTrace.smul 0 (zero_mem _)]
  add_mem' a b := ⟨by simpa [add_div] using a.1.add b.1, fun _ d k => by
    obtain ⟨m, s⟩ := a.2 d k
    obtain ⟨n, t⟩ := b.2 d k
    simpa [add_mem m n, S.isTrace.add m n, mul_add, add_mul] using s.add t⟩
  smul_mem' r _ a := ⟨by simpa [mul_div_assoc] using a.1.mul_left r, fun _ d k => by
    obtain ⟨m, s⟩ := a.2 d k
    simpa [(flowTestFunctions Z).smul_mem r m, S.isTrace.smul r m, mul_assoc, mul_left_comm r] using s.mul_left r⟩

theorem mem_zeros (m : g ∈ Irr Z) (τ : ℝ) : (fun z => g z * Complex.exp (τ * Z.pos z * I), fun t => S.m g (τ - t)) ∈ zeros S := by
  refine ⟨(((S.summable g).comp_injective (sub_right_injective (b := τ))).mul_right (2 * (1 + τ ^ 2))).of_nonneg_of_le
    (fun t => div_nonneg (S.zero_le_m ..) (by positivity)) fun t => ?_, fun φ d k => ?_⟩
  · rw [Function.comp, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (2 * τ - t), sq_nonneg (τ * (τ - t))]) (S.zero_le_m ..)
  let ψ (ξ : ℝ) : ℂ := φ ξ • Complex.exp (τ * ξ * I)
  have d' : ContDiff ℝ ∞ ψ := d.smul ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const).cexp
  rw [show test φ _ = fun z => (ψ (Z.pos z) * g z).re from funext fun z => (Complex.re_ofReal_mul ..).symm.trans (by congr 1; simp [ψ]; ring)]
  refine ⟨by obtain ⟨σ, -, rfl⟩ := m; exact flowTestFunctions.re_mem d' k.smul_right σ.char_mem,
    ((Equiv.subRight τ).hasSum_iff.2 (SlidingFunctions.Consequences.hasSum_character S m d' k.smul_right)).congr_fun fun t => ?_⟩
  simp only [Function.comp, Equiv.subRight_apply, neg_sub, tilde, SlidingFunctions.Consequences.transform]
  congr 3 with ξ
  simp [ψ, mul_assoc, ← Complex.exp_add]; left; ring_nf

theorem maximum (G : S.Gives 𝓔) (m : (g, ν) ∈ zeros S) {M : ℝ} (b : ∀ z, (g z).re ∈ Icc 0 M) (one : g 1 = 0) (l : 3 ≤ y) :
    poisson ν y ≤ 8 * M / (y - 1 / 2) := by
  refine poisson_le ((b 1).1.trans (b 1).2) m.1 l fun φ d k p => ?_
  obtain ⟨t, s⟩ := m.2 d k
  refine ⟨_, (SlidingFunctions.Consequences.maximum_principle G t (fun z => mul_nonneg (p _) (b z).1) (by simp [test, one])).trans ?_, s⟩
  have le {ψ : ℝ → ℝ} (i : Integrable ψ) (p : 0 ≤ ψ) : ∫ z, ψ (Z.pos z) * (g z).re ≤ M * ∫ ξ, ψ ξ := by
    rw [← integral_comp_pos (Z := Z), mul_comm, ← integral_mul_const]
    exact integral_mono_of_nonneg (.of_forall fun z => mul_nonneg (p _) (b z).1) ((integrable_comp_pos i).mul_const M)
      (.of_forall fun z => mul_le_mul_of_nonneg_left (b z).2 (p _))
  have i : Integrable φ := d.continuous.integrable_of_hasCompactSupport k
  have j : Integrable fun ξ => Real.exp ξ * φ ξ := (Real.continuous_exp.mul d.continuous).integrable_of_hasCompactSupport k.mul_left
  simp only [mul_comm (φ _), one_add_mul, integral_add i j, mul_add M]
  exact add_le_add (le i p) (by simpa only [mul_assoc] using! le j fun ξ => mul_nonneg (Real.exp_pos ξ).le (p ξ))

end Automorphic.Curve
