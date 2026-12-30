import Gln.Reciprocity.FontaineMazur.WeilPairing.Zeta.Dedekind
import Gln.Reciprocity.FontaineMazur.WeilPairing.Zeta.MixtureOfExponentials
import Gln.Reciprocity.FontaineMazur.WeilPairing.MellinTransform

open Complex Filter MeasureTheory NumberField Set
open scoped ComplexConjugate

namespace FontaineMazurTheory.Weil.Zeta

variable (F : Type) [Field F] [NumberField F] {D : ℝ → ℝ}

noncomputable def signTerm (D : ℝ → ℝ) : ℝ :=
  ∫ v in Ioi 0, (1 + Real.exp (-v))⁻¹ * (D v + Real.exp (-v) * D (-v))

noncomputable def fieldPairing (D : ℝ → ℝ) : ℝ :=
  (∑' n : ℕ, vonMangoldt F n * (D (Real.log n) + D (-Real.log n) / n)) +
    Module.finrank ℚ F * archTerm D 0 - InfinitePlace.nrComplexPlaces F * signTerm D -
    Real.log |(discr F : ℝ)| * D 0

theorem isTest_symmetrised (hD : IsTest D) : IsTest fun v => D v + Real.exp (-v) * D (-v) :=
  have := hD.contDiff
  ⟨by fun_prop, hD.hasCompactSupport.add
    ((hD.hasCompactSupport.comp_homeomorph (.neg ℝ)).mul_left (f := fun v => Real.exp (-v)))⟩

theorem integrable_mul_cexp (hD : IsTest D) (s : ℂ) : Integrable fun u : ℝ => D u * exp (s * u) :=
  have := hD.contDiff.continuous
  Continuous.integrable_of_hasCompactSupport (by fun_prop)
    (hD.hasCompactSupport.comp_left ofReal_zero).mul_right

theorem integral_symmetrised (hD : IsTest D) (ρ : ℂ) :
    ∫ v : ℝ in Ioi 0, exp (ρ * v) * (D v + Real.exp (-v) * D (-v) : ℝ) =
      (∫ u : ℝ in Ioi 0, D u * exp (ρ * u)) + ∫ u : ℝ in Iic 0, D u * exp ((1 - ρ) * u) := by
  have := integral_comp_neg_Ioi 0 fun u : ℝ => D u * exp ((1 - ρ) * u)
  rw [neg_zero] at this
  rw [← this, ← integral_add (integrable_mul_cexp hD ρ).integrableOn
    (integrable_mul_cexp hD _).comp_neg.integrableOn]
  congr with v
  push_cast
  rw [show (1 - ρ) * -v = ρ * v + -v by ring, exp_add]
  ring

theorem norm_inv_add_inv_le {s : ℂ} (hs : s.re = 2) (t : ℝ) :
    ‖(s - (1 / 2 + t * I))⁻¹ + (s - (1 - (1 / 2 + t * I)))⁻¹‖ ≤
      ‖s‖ ^ 3 * (27 * (1 + |t|) ^ (-2 : ℝ)) := by
  have two : 2 ≤ ‖s‖ := hs ▸ re_le_norm s
  have far (ρ : ℂ) (re : ρ.re = 1 / 2) (im : |ρ.im| = |t|) : (1 + |t|) / (3 * ‖s‖) ≤ ‖s - ρ‖ := by
    have := re_le_norm (s - ρ)
    rw [sub_re] at this
    rw [div_le_iff₀ (by positivity)]
    nlinarith [abs_im_le_norm ρ, norm_le_insert s ρ]
  have h₁ := far (1 / 2 + t * I) (by simp) (by simp)
  have h₂ := far (1 - (1 / 2 + t * I)) (by norm_num) (by simp)
  have pos : 0 < (1 + |t|) / (3 * ‖s‖) := by positivity
  have top : ‖s - (1 / 2 + t * I) + (s - (1 - (1 / 2 + t * I)))‖ ≤ 3 * ‖s‖ := by
    rw [show s - (1 / 2 + t * I) + (s - (1 - (1 / 2 + t * I))) = s + s - 1 by ring]
    linarith [norm_sub_le (s + s) 1, norm_add_le s s, norm_one (α := ℂ)]
  rw [inv_add_inv (norm_pos_iff.1 (pos.trans_le h₁)) (norm_pos_iff.1 (pos.trans_le h₂)), norm_div,
    norm_mul, Real.rpow_neg (by positivity), Real.rpow_two]
  calc _ ≤ 3 * ‖s‖ / ((1 + |t|) / (3 * ‖s‖) * ((1 + |t|) / (3 * ‖s‖))) := by gcongr
    _ = _ := by field

theorem vonMangoldt_zero : vonMangoldt F 0 = 0 := by
  simpa using LSeries.eq_zero_of_isBigO_vonMangoldt (isBigO_vonMangoldt F) not_isPrimePow_zero

theorem explicitFormula_and_integrable (hD : IsTest D) :
    fieldPairing F D = deg D + wt D - ∫ t, (hat D t).re ∂fieldZeros F ∧
      Integrable (fun t => (hat D t).re) (fieldZeros F) := by
  let H (v : ℝ) := D v + Real.exp (-v) * D (-v)
  obtain ⟨M, hM⟩ := exists_mixture (H := H) (isTest_symmetrised hD)
  have one : M.Gives (fun _ => 1) (2 * D 0) := (hM 0).congr (by simp) (by simp [H, two_mul])
  have laplace (w : ℝ → ℂ) (hw : Measurable w) (le : ∀ v > 0, ‖w v‖ ≤ Real.exp v) :
      M.Gives (fun s => ∫ v : ℝ in Ioi 0, w v * exp (-s * v)) (∫ v in Ioi 0, w v * H v) := by
    refine (Mixture.Gives.integral (fun v => (hM v).const_mul (w v)) (by fun_prop)
      (exp_neg_integrableOn_Ioi 0 one_pos) 0 ?_).1
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv s hs
    grw [norm_mul, le v hv, norm_exp, ← Real.exp_add]
    simp [hs]
    linarith
  have pole (ρ : ℂ) (hρ : ρ.re ≤ 1) :
      M.Gives (fun s => (s - ρ)⁻¹) (∫ v : ℝ in Ioi 0, exp (ρ * v) * H v) := by
    refine (laplace (fun v => exp (ρ * v)) (by fun_prop)
      fun v hv => by simpa [norm_exp, hv] using hρ).congr (fun s hs => ?_) rfl
    simp only [← exp_add, ← add_mul]
    rw [integral_exp_mul_complex_Ioi (by simp; linarith), show ρ + -s = -(s - ρ) by ring,
      neg_div_neg_eq]
    simp
  have poles (ρ : ℂ) (h₀ : 0 ≤ ρ.re) (h₁ : ρ.re ≤ 1) :
      M.Gives (fun s => (s - ρ)⁻¹ + (s - (1 - ρ))⁻¹) (transform D ρ + transform D (1 - ρ)) := by
    refine ((pole ρ h₁).add (pole (1 - ρ) (by simpa))).congr (fun _ _ => rfl) ?_
    have split (z : ℂ) := intervalIntegral.integral_Iic_add_Ioi (b := 0)
      (integrable_mul_cexp hD z).integrableOn (integrable_mul_cexp hD z).integrableOn
    simp only [H, integral_symmetrised hD, transform, ← split, sub_sub_cancel]
    ring
  have ends : M.Gives (fun s => s⁻¹ + (s - 1)⁻¹) (deg D + wt D) :=
    (poles 0 (by simp) (by simp)).congr (by simp)
      (by simp [transform, deg, wt, ← integral_complex_ofReal, mul_comm])
  have pair (t : ℝ) : M.Gives (fun s => (s - (1 / 2 + t * I))⁻¹ + (s - (1 - (1 / 2 + t * I)))⁻¹)
      (2 * (hat D t).re : ℝ) := by
    refine (poles (1 / 2 + t * I) (by simp) (by norm_num)).congr (fun _ _ => rfl) ?_
    rw [← add_conj, hat, ← transform_conj]
    congr 2
    apply Complex.ext <;> norm_num [conj_ofNat]
  obtain ⟨zeros, integrable⟩ := Mixture.Gives.integral pair (by fun_prop)
    ((integrable_fieldZeros F one_lt_two).const_mul 27) 3
    (.of_forall fun t s hs => norm_inv_add_inv_le hs t)
  refine ⟨?_, by simpa using integrable.re.const_mul 2⁻¹⟩
  have kernel (v : ℝ) : M.Gives (gaussKernel · v)
      ((D v + Real.exp (-v) * (D (-v) - 2 * D 0)) / (1 - Real.exp (-2 * v)) : ℝ) := by
    refine (((hM v).sub (one.const_mul (Real.exp (-v)))).const_mul
      ((1 - Real.exp (-2 * v) : ℝ) : ℂ)⁻¹).congr (fun s _ => ?_) ?_
    · rw [gaussKernel, mul_one, inv_mul_eq_div]
    · push_cast [H]
      ring
  have gauss := (Mixture.Gives.integral kernel (by unfold gaussKernel; fun_prop)
    ((exp_neg_integrableOn_Ioi 0 (b := 2⁻¹) (by norm_num)).const_mul 4) 1 <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv s hs
      have : ‖s - 1‖ ≤ 2 * ‖s‖ := by linarith [norm_sub_le s 1, norm_one (α := ℂ), re_le_norm s]
      grw [norm_gaussKernel_le (by linarith) hv, this]
      linarith).1
  have gamma : M.Gives gammaTerm (-archTerm D 0) := by
    refine ((one.const_mul (-(Real.log (4 * Real.pi) + Real.eulerMascheroniConstant : ℝ) / 2)).sub
      gauss).congr (fun s _ => by rw [gammaTerm, mul_one]) ?_
    simp only [integral_complex_ofReal, archTerm, Real.exp_zero, zero_add, zero_sub]
    push_cast
    ring
  have sign := (laplace (fun v => ((1 + Real.exp (-v))⁻¹ : ℝ)) (by fun_prop) fun v hv => by
    rw [Complex.norm_of_nonneg (by positivity)]
    exact (inv_le_one_of_one_le₀ (by simpa using Real.exp_nonneg _)).trans (Real.one_le_exp hv.le)
    ).congr (z := signTerm D) (fun _ _ => rfl)
      (by simp only [← ofReal_mul, integral_complex_ofReal]; rfl)
  have term (n : ℕ) : M.Gives (LSeries.term (vonMangoldt F ·) · n)
      (vonMangoldt F n * (D (Real.log n) + D (-Real.log n) / n) : ℝ) := by
    obtain rfl | pos := n.eq_zero_or_pos
    · exact (one.const_mul 0).congr (by simp) (by simp [vonMangoldt_zero])
    refine ((hM (Real.log n)).const_mul (vonMangoldt F n)).congr (fun s _ => ?_) ?_
    · rw [LSeries.term_of_ne_zero pos.ne', cpow_def_of_ne_zero (by simpa using pos.ne'),
        div_eq_mul_inv, ← exp_neg]
      simp [mul_comm]
    · simp [H, Real.exp_neg, Real.exp_log (Nat.cast_pos.2 pos), inv_mul_eq_div]
  have primes := Mixture.Gives.tsum term
    (fun n => (continuous_iff_continuousAt.2 fun s =>
      (LSeries.hasDerivAt_term _ n s).continuousAt).measurable)
    (Summable.norm (LSeriesSummable_of_isBigO_vonMangoldt (s := 2) (isBigO_vonMangoldt F) (by simp)))
    fun n s hs => LSeries.norm_term_le_of_re_le_re _ (by simp [hs]) n
  have eq := zeros.unique (((((ends.add (one.const_mul (Real.log |(discr F : ℝ)| / 2))).add
    (gamma.const_mul (Module.finrank ℚ F))).add
    (sign.const_mul (InfinitePlace.nrComplexPlaces F))).sub primes).const_mul 2) fun s hs => by
      rw [integral_fieldZeros F (by linarith), logDeriv_dedekindXi F (by linarith), mul_one, LSeries]
  rw [integral_complex_ofReal, integral_const_mul, ← ofReal_tsum] at eq
  apply ofReal_injective
  simp only [fieldPairing, ofReal_sub, ofReal_add, ofReal_mul, ofReal_natCast, ofReal_ofNat] at eq ⊢
  linear_combination eq / 2

theorem fieldPairing_eq (hD : IsTest D) :
    fieldPairing F D = deg D + wt D - ∫ t, (hat D t).re ∂fieldZeros F :=
  (explicitFormula_and_integrable F hD).1

end FontaineMazurTheory.Weil.Zeta
