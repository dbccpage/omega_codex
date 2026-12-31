import Gln.GaussianModel.Foundations.Zeros.EulerProduct.ExplicitFormula

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Consequences
open Filter Topology Set MeasureTheory Zeros ComplexConjugate
open Complex (I)
open scoped ContDiff
variable {Z : Flow} {𝓔 : Energy Z} (S : Spectrum Z) {A B : Z → ℝ} {χ : Z → ℂ}

theorem terms_shift (π) (a : IsBdd A) (b : IsBdd B) : (Continuous fun z => S.terms (fun χ t => (trace χ t (shift z A)).re) π) ∧
    ∫ z, S.terms (fun χ t => (trace χ t (shift z A)).re) π * B z = S.terms (fun χ t => (trace χ t (conv A B)).re) π := by
  obtain ⟨χ, t⟩ := π
  by_cases e : S.m χ t = 0
  · simp [Spectrum.terms, e, continuous_const]
  obtain ⟨σ, -, rfl⟩ := S.irr e
  have c : Continuous fun z => trace σ.char t (shift z A) := by
    have := σ.continuous; simp only [σ.trace_eq t (a.shift _), σ.hat_shift _ a]; fun_prop
  refine ⟨(Complex.continuous_re.comp c).const_mul _, ?_⟩
  have : trace σ.char t (conv A B) = ∫ z, B z • trace σ.char t (shift z A) := by
    rw [σ.trace_eq t (a.conv b), σ.hat_conv _ a b]
    conv_lhs => arg 1; rhs; rw [URep.hat]
    rw [mul_matrixIntegral (σ.integrable_hat _ b), trace_matrixIntegral]
    · simp [σ.trace_eq t (a.shift _), σ.hat_shift _ a, mul_assoc]
    · exact fun i j => integrable_finsetSum _ fun k _ => (σ.integrable_hat _ b k j).const_mul _
  simp only [Spectrum.terms, mul_assoc, integral_const_mul, this, ← RCLike.re_to_complex, ← integral_re (b.integrable_smul c)]
  simp [mul_comm]

theorem hasSum_conv (a : A ∈ flowTestFunctions Z) (b : IsBdd B) : HasSum (S.terms fun χ t => (trace χ t (conv A B)).re) (∫ z, 2 * S.τ (shift z A) * B z) := by
  obtain ⟨c, s, h⟩ := S.exists_bound_shift a
  have k (π) := terms_shift S π (flowTestFunctions.isBdd a) b
  have := s.countable_support.to_subtype
  have zero (π) (e : c π = 0) (z) : S.terms (fun χ t => (trace χ t (shift z A)).re) π = 0 := by simpa [e] using h z π
  have := hasSum_integral_of_dominated_convergence (μ := volume) (F := fun (π : c.support) z => S.terms (fun χ t => (trace χ t (shift z A)).re) π * B z)
    (fun π z => c π * Real.exp (2⁻¹ * Z.pos z) * |B z|) (fun π => (b.continuous_mul (k π).1).integrable.1)
    (fun π => .of_forall fun z => norm_mul_le_of_le (h z π) le_rfl) (.of_forall fun z => ((s.subtype _).mul_right _).mul_right _)
    (by simp only [tsum_mul_right]; exact (b.abs.continuous_mul (by fun_prop)).integrable)
    (.of_forall fun z => ((hasSum_subtype_iff_of_support_subset fun π => mt (zero π · z)).2 (S.hasSum_τ (flowTestFunctions.shift a z))).mul_right (B z))
  simp only [(k _).2] at this
  exact (hasSum_subtype_iff_of_support_subset fun π => mt fun e => by simp [← (k π).2, zero π e]).1 this

def hidden (A : Z → ℝ) (z : Z) : ℝ := mass A * Z.exp z + comass A - 2 * S.τ (shift z (transpose A))

theorem continuous_hidden (a : A ∈ flowTestFunctions Z) : Continuous (hidden S A) := .sub (by fun_prop) ((S.isTrace.continuous (flowTestFunctions.transpose a)).const_mul 2)

theorem hidden_add (a : A ∈ flowTestFunctions Z) (b : B ∈ flowTestFunctions Z) (c : ℝ) (z) : hidden S (A + c • B) z = hidden S A z + c * hidden S B z := by
  have t {A} (a : A ∈ flowTestFunctions Z) := flowTestFunctions.shift (flowTestFunctions.transpose a) z
  have : shift z (transpose (A + c • B)) = shift z (transpose A) + c • shift z (transpose B) := by ext; simp [shift, transpose]; ring
  simp only [hidden, this, S.isTrace.add (t a) ((flowTestFunctions Z).smul_mem c (t b)), S.isTrace.smul c (t b), mass_add (flowTestFunctions.isBdd a) ((flowTestFunctions.isBdd b).smul c),
    comass_add (flowTestFunctions.isBdd a) ((flowTestFunctions.isBdd b).smul c), mass_smul, comass_smul]; ring

theorem hasSum_hidden (a : A ∈ flowTestFunctions Z) (b : IsBdd B) :
    HasSum (S.terms fun χ t => (trace χ t (conv (transpose A) B)).re) (mass A * comass B + comass A * mass B - ∫ z, hidden S A z * B z) := by
  convert hasSum_conv S (flowTestFunctions.transpose a) b using 1
  have i := b.integrable_exp.const_mul (mass A)
  have j := (b.integrable (μ := volume)).const_mul (comass A)
  conv_lhs => rw [comass.eq_def B, mass.eq_def B]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add i j, ← integral_sub (i.fun_add j) (b.continuous_mul (continuous_hidden S a)).integrable]
  congr 1; ext; rw [hidden]; ring

variable {S} (G : S.Gives 𝓔)

include G in
theorem integral_hidden (a : A ∈ flowTestFunctions Z) : -∫ z, hidden S A z * A⁻ z ≤ 2 * mass A⁻ * comass A⁻ := by
  obtain ⟨B, b, -, le⟩ := flowTestFunctions.dense ((flowTestFunctions.continuous a).neg.max (continuous_const (y := 0))) ((flowTestFunctions.isBdd a).neg.sup .zero).compact isOpen_univ (subset_univ _) one_pos
  have v : IsBdd A⁻ := (flowTestFunctions.isBdd a).neg.sup .zero
  have c := add_mem a b
  have f := (G.of_test c fun z => neg_le_iff_add_nonneg'.1 (le_of_max_le_left (le z).1)).1
  have g := (G.of_test b fun z => le_of_max_le_right (le z).1).1
  obtain ⟨f', g', sub⟩ := 𝓔.lattice f g
  have sup : (A + B) ⊔ B = A + B + A⁻ := by ext z; simp [negPart_def]; grind
  have inf : (A + B) ⊓ B = B + -A⁻ := by ext z; simp [negPart_def]; grind
  rw [sup] at f' sub; rw [inf] at g' sub
  have := hasSum_le (fun π => ?_) (((hasSum_hidden S c v).add (hasSum_hidden S b v.neg)).mul_left 2)
    (((G.hasSum f').sub (G.hasSum f)).add ((G.hasSum g').sub (G.hasSum g)))
  · have e (z) := hidden_add S a b 1 z
    simp only [one_smul, one_mul] at e
    simp only [e, add_mul, Pi.neg_apply, mul_neg, integral_neg,
      integral_add (v.continuous_mul (continuous_hidden S a)).integrable (v.continuous_mul (continuous_hidden S b)).integrable] at this
    rw [mass_add (flowTestFunctions.isBdd c) v, comass_add (flowTestFunctions.isBdd c) v, mass_add (flowTestFunctions.isBdd b) v.neg, comass_add (flowTestFunctions.isBdd b) v.neg] at sub
    rw [← neg_one_smul ℝ A⁻, mass_smul, comass_smul] at sub this
    linarith
  by_cases z : S.m π.1 π.2 = 0
  · simp [Spectrum.terms, z]
  simp only [Spectrum.terms, Irr.normSq_add (S.irr z) _ (flowTestFunctions.isBdd c) v, Irr.normSq_add (S.irr z) _ (flowTestFunctions.isBdd b) v.neg, normSq_neg]
  linarith [mul_nonneg (S.zero_le_m π.1 π.2) (Irr.normSq_nonneg (S.irr z) π.2 v)]

include G in
theorem maximum_principle (a : A ∈ flowTestFunctions Z) (n : 0 ≤ A) (one : A 1 = 0) : 2 * S.τ A ≤ mass A + comass A := by
  by_contra! l
  obtain ⟨c, lt, neg⟩ := exists_between (show hidden S A 1 < 0 by
    rw [hidden, show shift 1 (transpose A) = transpose A by ext; simp [shift], S.isTrace.transpose a]; simpa)
  obtain ⟨β, top, zero, k, mem⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := (1 : Z)))
    (isClosed_le (continuous_const (y := c)) (continuous_hidden S a)) (by simpa)
  obtain ⟨B, b, -, le⟩ := flowTestFunctions.dense β.continuous.neg k.neg isOpen_univ (subset_univ _) one_half_pos
  obtain ⟨M, bound⟩ := k.exists_bound_of_continuousOn (continuous_hidden S b).continuousOn
  obtain ⟨ε, pos, small⟩ := exists_pos_mul_lt (neg_pos.2 neg) (M + 2 * comass β)
  have t := add_mem a ((flowTestFunctions Z).smul_mem ε b)
  have key := integral_hidden G t
  have v : IsBdd (A + ε • B)⁻ := (flowTestFunctions.isBdd t).neg.sup .zero
  have cap : (A + ε • B)⁻ ≤ ε • ⇑β := fun z => max_le (by have := (le z).1; have := n z; simp at *; nlinarith) (mul_nonneg pos.le (mem z).1)
  have heavy : 0 < mass (A + ε • B)⁻ := ((flowTestFunctions.continuous t).neg.max continuous_const).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1)
    v.compact (negPart_nonneg (A + ε • B)) (lt_max_of_lt_left (by have := (le 1).2; simp [one, top rfl] at this ⊢; nlinarith)).ne'
  have := integral_mono (μ := volume) (v.continuous_mul (continuous_hidden S t)).integrable (v.integrable.const_mul (c + ε * M)) fun z => ?_
  · grw [this, integral_const_mul, ← mass, comass_mono v ((IsBdd.of_continuous β.continuous k).smul ε) cap, comass_smul] at key
    nlinarith
  by_cases e : β z = 0
  · simp only [show (A + ε • B)⁻ z = 0 from le_antisymm ((cap z).trans_eq (mul_eq_zero_of_right _ e)) (negPart_nonneg _), mul_zero, le_rfl]
  refine mul_le_mul_of_nonneg_right ?_ (negPart_nonneg _)
  grw [hidden_add S a b, ← bound z (subset_closure e), ← Real.le_norm_self, show hidden S A z ≤ c from (not_le.1 fun l => e (zero l)).le]

def transform (φ : ℝ → ℂ) (t : ℝ) : ℂ := ∫ ξ, φ ξ * Complex.exp ((1 / 2 + t * I) * ξ)

variable {φ : ℝ → ℂ}

theorem transform_decay (d : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ) : ∃ C, ∀ t : ℝ, (1 + t ^ 2) * ‖transform φ t‖ ≤ C := by
  obtain ⟨C, c⟩ := tilde_decay (Complex.reCLM.contDiff.comp d) (k.comp_left rfl) 1
  obtain ⟨D, e⟩ := tilde_decay (Complex.imCLM.contDiff.comp d) (k.comp_left rfl) 1
  refine ⟨C + D, fun t => ?_⟩
  have i (f : ℂ →L[ℝ] ℝ) : Integrable fun ξ => (f ∘ φ) ξ * Complex.exp ((1 / 2 + t * I) * ξ) :=
    Continuous.integrable_of_hasCompactSupport (by have := d.continuous; fun_prop) ((k.comp_left f.map_zero).comp_left Complex.ofReal_zero).mul_right
  have : transform φ t = tilde (Complex.reCLM ∘ φ) t + I * tilde (Complex.imCLM ∘ φ) t := by
    rw [tilde, tilde, ← integral_const_mul, ← integral_add (i _) ((i _).const_mul _)]; simp only [← mul_assoc, ← add_mul]
    simp [transform, mul_comm I]
  grw [← c t, ← e t, this, norm_add_le]; simp [mul_add]

variable (S) in
theorem hasSum_character (m : χ ∈ Irr Z) (d : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ) :
    HasSum (fun t => S.m χ (-t) * (transform φ t).re) (2 * S.τ fun z => (φ (Z.pos z) * χ z).re) := by
  classical
  obtain ⟨D, le⟩ := transform_decay d k
  obtain ⟨X, sum⟩ : Summable fun t => S.m χ (-t) * (transform φ t).re := (((S.summable χ).comp_injective neg_injective).mul_right D).of_norm_bounded fun t => by
    have := S.zero_le_m χ (-t)
    grw [Function.comp, ← le t, norm_mul, Real.norm_of_nonneg this, Real.norm_eq_abs, Complex.abs_re_le_norm]; exact le_of_eq (by field_simp)
  have t : (fun z => (φ (Z.pos z) * χ z).re) ∈ flowTestFunctions Z := by obtain ⟨σ, -, rfl⟩ := m; exact flowTestFunctions.re_mem d k σ.char_mem
  have single (ψ : Z → ℂ) {f : ℝ → ℝ} {x} (s : HasSum f x) : HasSum (fun π : (Z → ℂ) × ℝ => if π.1 = ψ then f π.2 else 0) x :=
    ((Prod.mk_right_injective ψ).hasSum_iff (by rintro ⟨a, b⟩; simp +contextual [eq_comm])).1 (by simpa [Function.comp_def])
  rwa [(S.hasSum_τ t).unique (((single (star χ) (sum.div_const 2)).add (single χ ((Equiv.neg ℝ).hasSum_iff.2 (sum.div_const 2)))).congr_fun ?_), add_halves]
  rintro ⟨ψ, t⟩
  have e : S.m ψ t * (trace ψ t fun z => (φ (Z.pos z) * χ z).re).re =
      S.m ψ t * ((transform φ t * (if ψ = star χ then 1 else 0) + transform (conj ∘ φ) t * if ψ = χ then 1 else 0) / 2).re := by
    refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun z => congrArg _ ?_)
    have n := S.irr z
    have part {φ : ℝ → ℂ} {χ} (c : Continuous φ) (k : HasCompactSupport φ) (m : χ ∈ Irr Z) := And.intro
      (show Integrable fun z => φ (Z.pos z) * Complex.exp ((1 / 2 + t * I) * Z.pos z) * (ψ z * conj (χ z)) from Continuous.integrable_of_hasCompactSupport
        (by have := Irr.continuous n; have := Irr.continuous m; fun_prop) (hasCompactSupport_comp_pos k).mul_right.mul_right)
      (integral_pos_mul (fun ξ => φ ξ * Complex.exp ((1 / 2 + t * I) * ξ)) (c := fun z => ψ z * conj (χ z)) (by simp [Irr.real_mul m, Irr.real_mul n]))
    obtain ⟨i, e⟩ := part d.continuous k (Irr.star m)
    obtain ⟨j, f⟩ := part (Complex.continuous_conj.comp d.continuous) (k.comp_left (map_zero _)) m
    rw [← Irr.orthonormal n (Irr.star m), ← Irr.orthonormal n m, transform, transform, ← e, ← f, ← integral_add i j, ← integral_div, trace]
    congr 1; ext z; rw [Complex.re_eq_add_conj]; simp; ring
  have neg : transform (conj ∘ φ) t = conj (transform φ (-t)) := by simp [transform, ← integral_conj, ← Complex.exp_conj, map_ofNat]
  rw [Spectrum.terms, e, add_div, Complex.add_re, mul_add]
  congr 1 <;> dsimp only <;> split_ifs with q
  · simp [q, ← S.conj χ (-t)]; ring
  · simp
  · simp [q, neg]; ring
  · simp

end GaussianFoundations.SlidingFunctions.Consequences
