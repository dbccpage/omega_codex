import Gln.Reciprocity.FontaineMazur.WeilPairing.ZetaZeros
import Gln.Reciprocity.FontaineMazur.WeilPairing.Zeta.Gamma
import Gln.ForMathlib.LFunction.Dedekind.Zeros
import Gln.GaussianModel.AbcAndZeta.Zeta.RiemannHypothesis.Main

open Complex Filter MeasureTheory NumberField Set Topology
open scoped ENNReal

namespace FontaineMazurTheory.Weil.Zeta

variable (F : Type) [Field F] [NumberField F]

theorem dedekindXi_ne_zero {s : ℂ} (hs : s.re ≠ 1 / 2) : dedekindXi F s ≠ 0 := fun h => hs (NumberField.riemannHypothesis F s h)

theorem norm_dedekindXi_le_real {z : ℂ} {b : ℝ} (hb : ‖z‖ + 1 < b) :
    ‖dedekindXi F z‖ ≤ ‖dedekindXi F b‖ := by
  obtain ⟨-, -, E, h, eq : ∀ s, dedekindXi F s = _, -, largest⟩ :=
    (exists_entire_completed_dedekindZeta F).choose_spec
  have nonneg := norm_nonneg z
  have re := abs_le.1 (abs_re_le_norm z)
  calc _ ≤ (b - 1) * b * (E b).re + h := by
        rw [eq]
        refine norm_add_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le (by linarith) ?_)
          (largest b (by linarith) z ⟨by linarith, by linarith⟩)) (by simp)
        linarith [norm_sub_le z 1, norm_one (α := ℂ)]
    _ = (dedekindXi F b).re := by simp [eq, mul_comm]
    _ ≤ _ := re_le_norm _

theorem exists_norm_dedekindXi_le : ∃ N : ℕ, ∀ k b : ℕ, b = 2 * k + 2 →
    ‖dedekindXi F b‖ ≤ ((b : ℝ) ^ b) ^ N := by
  obtain ⟨A, hA⟩ := pow_unbounded_of_one_lt (Real.exp (Real.log √|(discr F : ℝ)|)) one_lt_two
  obtain ⟨Z, hZ⟩ := pow_unbounded_of_one_lt ‖dedekindZeta F (2 : ℝ)‖ one_lt_two
  refine ⟨2 + A + InfinitePlace.nrRealPlaces F + 2 * InfinitePlace.nrComplexPlaces F + Z,
    fun k b hb => ?_⟩
  have two : (2 : ℝ) ≤ b := by exact_mod_cast (by omega : 2 ≤ b)
  set B := (b : ℝ) ^ b with hB
  have le : (b : ℝ) ≤ B := le_self_pow₀ (by linarith) (by omega)
  have gamma (j : ℕ) (hj : j ≤ b) : ‖Gamma (j + 1)‖ ≤ B := by
    rw [Gamma_nat_eq_factorial, norm_natCast, hB]
    exact_mod_cast (Nat.factorial_le hj).trans (Nat.factorial_le_pow b)
  have power {x : ℝ} (hx : 1 ≤ x) {z : ℂ} (hz : z.re ≤ 0) : ‖(x : ℂ) ^ z‖ ≤ 1 := by
    rw [norm_cpow_eq_rpow_re_of_pos (by linarith)]
    exact Real.rpow_le_one_of_one_le_of_nonpos hx hz
  have real : ‖Gammaℝ b‖ ≤ 1 * B := by
    refine norm_mul_le_of_le (power (by linarith [Real.two_le_pi]) (by simp; linarith)) ?_
    rw [show (b : ℂ) / 2 = k + 1 by simp [hb, field]]
    exact gamma k (by omega)
  have complex : ‖Gammaℂ b‖ ≤ B * 1 * B := by
    refine norm_mul_le_of_le (norm_mul_le_of_le (by simpa using two.trans le) ?_) ?_
    · simpa only [ofReal_mul, ofReal_ofNat] using
        power (x := 2 * Real.pi) (z := -b) (by linarith [Real.two_le_pi]) (by simp)
    · rw [show (b : ℂ) = (2 * k + 1 : ℕ) + 1 from mod_cast hb]
      exact gamma (2 * k + 1) (by omega)
  have conductor : ‖exp (b * Real.log √|(discr F : ℝ)|)‖ ≤ B ^ A := by
    rw [exp_nat_mul, norm_pow, norm_exp_ofReal, hB, pow_right_comm]
    gcongr
    exact hA.le.trans (by gcongr)
  have zeta : ‖dedekindZeta F b‖ ≤ B ^ Z :=
    (norm_dedekindZeta_le F one_lt_two (s := b) two).trans (hZ.le.trans (by gcongr; linarith))
  have pole : ‖(b : ℂ) - 1‖ ≤ B := by
    rw [← ofReal_natCast, ← ofReal_one, ← ofReal_sub, Complex.norm_of_nonneg] <;> linarith
  rw [dedekindXi_eq F (s := b) (one_lt_two.trans_le two), dedekindGammaFactor]
  simp only [norm_mul, norm_pow, Complex.norm_natCast]
  calc _ ≤ B * B * (B ^ A * ((1 * B) ^ InfinitePlace.nrRealPlaces F *
        (B * 1 * B) ^ InfinitePlace.nrComplexPlaces F) * B ^ Z) := by gcongr
    _ = _ := by ring

theorem isOrderOne_dedekindXi : IsOrderOne (dedekindXi F) := by
  refine ⟨differentiable_dedekindXi F, dedekindXi_ne_zero F (by simp), fun a ha => ?_⟩
  obtain ⟨N, hN⟩ := exists_norm_dedekindXi_le F
  refine ⟨N / (a - 1) * 6 ^ a, fun R hR z hz => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b, b = 2 * ⌈R⌉₊ + 2 := ⟨_, rfl⟩
  have cast : (b : ℝ) = 2 * ⌈R⌉₊ + 2 := mod_cast hb
  have low := Nat.le_ceil R
  have high := Nat.ceil_lt_add_one (zero_le_one.trans hR)
  have pos : (0 : ℝ) < b := by linarith
  have gap : 0 < a - 1 := by linarith
  refine (norm_dedekindXi_le_real F (b := b) (by linarith)).trans ((hN _ b hb).trans ?_)
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow, Real.log_pow]
  calc _ ≤ N * (b * ((b : ℝ) ^ (a - 1) / (a - 1))) := by grw [Real.log_le_rpow_div pos.le gap]
    _ = N / (a - 1) * (b : ℝ) ^ a := by
        rw [Real.rpow_sub_one pos.ne']
        field
    _ ≤ N / (a - 1) * (6 * R) ^ a := by gcongr; linarith
    _ = _ := by rw [Real.mul_rpow (by norm_num) (by linarith), mul_assoc]

theorem logDeriv_dedekindXi {s : ℂ} (hs : 1 < s.re) : logDeriv (dedekindXi F) s =
    s⁻¹ + (s - 1)⁻¹ + Real.log |(discr F : ℝ)| / 2 + Module.finrank ℚ F * gammaTerm s +
      InfinitePlace.nrComplexPlaces F *
        (∫ v : ℝ in Ioi 0, ((1 + Real.exp (-v))⁻¹ : ℝ) * exp (-s * v)) -
      LSeries (vonMangoldt F ·) s := by
  let P (f : ℂ → ℂ) (a : ℂ) := HasDerivAt f (f s * a) s
  have mul {f g a b} (hf : P f a) (hg : P g b) : P (fun z => f z * g z) (a + b) :=
    (HasDerivAt.mul hf hg).congr_deriv (by ring)
  have pow {f a} (hf : P f a) (n : ℕ) : P (fun z => f z ^ n) (n * a) :=
    (HasDerivAt.pow hf n).congr_deriv (by cases n <;> simp; ring)
  have zero : P (fun z => z) s⁻¹ :=
    (hasDerivAt_id s).congr_deriv (mul_inv_cancel₀ (ne_zero_of_one_lt_re hs)).symm
  have one : P (fun z => z - 1) (s - 1)⁻¹ := ((hasDerivAt_id s).sub_const 1).congr_deriv
    (mul_inv_cancel₀ (ne_zero_of_re_pos (by simpa))).symm
  have conductor (c : ℂ) : P (fun z => exp (z * c)) c := (hasDerivAt_mul_const c).cexp
  have odd : P (fun z => Gammaℝ (z + 1)) (gammaTerm (s + 1)) :=
    (hasDerivAt_Gammaℝ (by simp; linarith)).comp_add_const s 1
  have all := mul (mul zero one) (mul (mul (conductor (Real.log √|(discr F : ℝ)|))
    (mul (pow (hasDerivAt_Gammaℝ hs.le) (Fintype.card (InfinitePlace F)))
      (pow odd (InfinitePlace.nrComplexPlaces F))))
    (LSeries.hasDerivAt_ofLogDeriv (isBigO_vonMangoldt F) hs))
  have near {f a} (hf : P f a) (eq : dedekindXi F =ᶠ[𝓝 s] f) : logDeriv (dedekindXi F) s = a := by
    rw [logDeriv_apply, eq.deriv_eq, HasDerivAt.deriv hf, ← eq.eq_of_nhds,
      mul_div_cancel_left₀ _ (dedekindXi_ne_zero F (by linarith))]
  rw [near all, gammaTerm_add_one hs.le, Real.log_sqrt (abs_nonneg _),
    InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, ← InfinitePlace.card_add_two_mul_card_eq_rank]
  · simp only [Nat.cast_add, Nat.cast_mul, ofReal_div, ofReal_ofNat, Nat.cast_ofNat]
    ring
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs] with z hz
  rw [dedekindXi_eq F hz, dedekindGammaFactor_eq, dedekindZeta_eq_ofLogDeriv_vonMangoldt F hz]

noncomputable def fieldZeros : Measure ℝ := criticalZeros (dedekindXi F)

instance sFinite_fieldZeros : SFinite (fieldZeros F) := (isOrderOne_dedekindXi F).sFinite

theorem integrable_fieldZeros {a : ℝ} (ha : 1 < a) : Integrable (fun t : ℝ => (1 + |t|) ^ (-a)) (fieldZeros F) :=
  (isOrderOne_dedekindXi F).integrable ha

theorem integral_fieldZeros {s : ℂ} (hs : 1 / 2 < s.re) :
    ∫ t : ℝ, (s - (1 / 2 + t * I))⁻¹ + (s - (1 - (1 / 2 + t * I)))⁻¹ ∂fieldZeros F =
      2 * logDeriv (dedekindXi F) s := by
  have ne := dedekindXi_ne_zero F hs.ne'
  have odd : logDeriv (dedekindXi F) (1 - s) = -logDeriv (dedekindXi F) s := by
    have := deriv_comp_const_sub (f := dedekindXi F) (a := 1) (x := s)
    simp only [dedekindXi_one_sub] at this
    simp [logDeriv_apply, dedekindXi_one_sub, this, neg_div]
  have sum := (isOrderOne_dedekindXi F).hasSum_logDeriv_sub (w := 1 - s) ne
    (by rwa [dedekindXi_one_sub])
  rw [odd, sub_neg_eq_add, ← two_mul] at sum
  have := (isOrderOne_dedekindXi F).countable_ordinates.to_subtype
  rw [fieldZeros, criticalZeros_eq, integral_sum_dirac (by simp), ← sum.tsum_eq,
    ← (injective_line.comp (Subtype.val_injective (p := (· ∈ ordinates (dedekindXi F))))).tsum_eq]
  · refine tsum_congr fun t => ?_
    simp only [Function.comp, ENNReal.toReal_natCast, real_smul, ofReal_natCast]
    rw [show 1 - s - (1 / 2 + t.1 * I) = -(s - (1 - (1 / 2 + t.1 * I))) by ring, inv_neg,
      sub_neg_eq_add]
  · intro ρ hρ
    have zero : dedekindXi F ρ = 0 :=
      apply_eq_zero_of_analyticOrderNatAt_ne_zero fun h => hρ (by simp [h])
    have eq : 1 / 2 + ρ.im * I = ρ :=
      Complex.ext (by simp [not_imp_not.1 (dedekindXi_ne_zero F) zero]) (by simp)
    exact ⟨⟨ρ.im, (congrArg _ eq).trans zero⟩, eq⟩

end FontaineMazurTheory.Weil.Zeta
