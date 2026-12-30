import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.ThetaDimensionBound

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open ShtukaTheory.Abelian Matrix Complex
open AppellHumbert₂ (E Period lat Theta fac)
open AppellHumbert₂.CountAux (comb bil mult)
open scoped Real

namespace TorusParameterExistence
variable {g d : ℕ}

theorem lat_add (Ω : Period g) (a b : HomologyBasisIndex g → ℤ) : lat Ω (a + b) = lat Ω a + lat Ω b := by
  rw [lat, lat, lat, ← map_add]
  congr 1
  funext i
  simp

theorem lat_zero (Ω : Period g) : lat Ω 0 = 0 := by
  have h := lat_add Ω 0 0
  simpa using h

theorem lat_col (Ω : Period g) (T : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ) (s : HomologyBasisIndex g) :
    lat Ω (T *ᵥ Pi.single s 1) = chg Ω T (Pi.single s 1) := by
  rw [lat, chg]
  congr 1
  funext i
  simp

theorem fac_swap (d : ℕ) (w w' v v₀ : E g) :
    fac ((d : ℂ) • 1) (w + w') v * (fac ((d : ℂ) • 1) w (v₀ + w') * fac ((d : ℂ) • 1) w' v₀) =
      fac ((d : ℂ) • 1) (w + w') v₀ * (fac ((d : ℂ) • 1) w (v + w') * fac ((d : ℂ) • 1) w' v) := by
  simp only [AppellHumbert₂.CountAux.fac_eq, ← Complex.exp_add, inner_add_left, inner_add_right]
  congr 1
  ring

theorem cocycle {Ω : Period g} {χ : (HomologyBasisIndex g → ℤ) → ℂ} {θ₀ : E g → ℂ} (h₀ : Theta Ω ((d : ℂ) • 1) χ θ₀) (hne : θ₀ ≠ 0) :
    χ 0 = 1 ∧ ∀ a b v, χ (a + b) * fac ((d : ℂ) • 1) (lat Ω (a + b)) v =
      χ a * fac ((d : ℂ) • 1) (lat Ω a) (v + lat Ω b) * (χ b * fac ((d : ℂ) • 1) (lat Ω b) v) := by
  obtain ⟨v₀, hv⟩ := Function.ne_iff.mp hne
  have hv : θ₀ v₀ ≠ 0 := hv
  refine ⟨?_, fun a b v => ?_⟩
  · have h := h₀.shift 0 v₀
    rw [lat_zero, add_zero, AppellHumbert₂.CountAux.fac_eq] at h
    simp only [inner_zero_left, mul_zero, add_zero, Complex.exp_zero, mul_one] at h
    apply mul_right_cancel₀ hv
    rw [← h, one_mul]
  · have h1 := h₀.shift (a + b) v₀
    have h2 := h₀.shift a (v₀ + lat Ω b)
    have h3 := h₀.shift b v₀
    rw [lat_add] at h1 ⊢
    rw [h3, add_assoc, add_comm (lat Ω b), h1, ← mul_assoc] at h2
    have h4 := mul_right_cancel₀ hv h2
    have h5 := fac_swap d (lat Ω a) (lat Ω b) v v₀
    have h6 : fac ((d : ℂ) • 1) (lat Ω a + lat Ω b) v₀ ≠ 0 := Complex.exp_ne_zero _
    apply mul_right_cancel₀ h6
    linear_combination fac ((d : ℂ) • 1) (lat Ω a + lat Ω b) v * h4 + χ a * χ b * h5

theorem shift_of_basis {Ω : Period g} {χ : (HomologyBasisIndex g → ℤ) → ℂ} {θ₀ θ : E g → ℂ} (h₀ : Theta Ω ((d : ℂ) • 1) χ θ₀)
    (hne : θ₀ ≠ 0) {T : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ} (hT : IsUnit T)
    (h : ∀ s v, θ (v + lat Ω (T *ᵥ Pi.single s 1)) =
      χ (T *ᵥ Pi.single s 1) * fac ((d : ℂ) • 1) (lat Ω (T *ᵥ Pi.single s 1)) v * θ v) (a : HomologyBasisIndex g → ℤ) (v : E g) :
    θ (v + lat Ω a) = χ a * fac ((d : ℂ) • 1) (lat Ω a) v * θ v := by
  obtain ⟨h1, h2⟩ := cocycle h₀ hne
  have h3 : ∀ v : E g, χ 0 * fac ((d : ℂ) • 1) (lat Ω 0) v = 1 := by
    intro v
    rw [h1, lat_zero, AppellHumbert₂.CountAux.fac_eq]
    simp
  let S : AddSubgroup (HomologyBasisIndex g → ℤ) :=
    { carrier := {a | ∀ v, θ (v + lat Ω a) = χ a * fac ((d : ℂ) • 1) (lat Ω a) v * θ v}
      add_mem' := by
        intro a b ha hb v
        rw [h2, lat_add, add_comm (lat Ω a), ← add_assoc, ha, hb]
        ring
      zero_mem' := by
        intro v
        rw [h3, lat_zero, add_zero, one_mul]
      neg_mem' := by
        intro a ha v
        have h4 := ha (v + lat Ω (-a))
        have h5 := h2 a (-a) v
        rw [add_assoc, ← lat_add, neg_add_cancel, lat_zero, add_zero] at h4
        rw [add_neg_cancel, h3] at h5
        rw [h4]
        linear_combination θ (v + lat Ω (-a)) * h5 }
  obtain ⟨U, hU⟩ := hT.exists_right_inv
  have h6 : a = ∑ s, (U *ᵥ a) s • T *ᵥ Pi.single s 1 := by
    have h7 : a = T *ᵥ (U *ᵥ a) := by rw [mulVec_mulVec, hU, one_mulVec]
    generalize U *ᵥ a = c at h7
    rw [h7]
    funext i
    simp [mulVec, dotProduct, mul_comm]
  have h8 : a ∈ S := by
    rw [h6]
    exact S.sum_mem fun s _ => S.zsmul_mem (h s) _
  exact h8 v

theorem pos_inr (τ : sym g) (k : Fin g) : pos τ (Pi.single (.inr k) 1) = Pi.single k 1 := by
  funext i
  by_cases h : i = k <;> simp [pos, h]

theorem pos_inl (τ : sym g) (k : Fin g) : pos τ (Pi.single (.inl k) 1) = τ.1 k := by
  funext i
  rw [pos, Finset.sum_eq_single k]
  · simp [τ.2 i k]
  · intro j _ hj
    simp [hj]
  · simp

theorem pos_im (τ : sym g) (a : HomologyBasisIndex g → ℝ) (i : Fin g) : (pos τ a i).im = ∑ j, (τ.1 i j).im * a (.inl j) := by
  simp [pos]

def col (L : (Fin g → ℂ) ≃L[ℂ] E g) (k : Fin g) : E g := L (Pi.single k 1)

theorem comb_col (L : (Fin g → ℂ) ≃L[ℂ] E g) (z : Fin g → ℂ) : comb (col L) z = L z := by
  rw [AppellHumbert₂.CountAux.comb_apply]
  simp only [col, ← map_smul, ← map_sum]
  congr 1
  funext i
  simp [Pi.single_apply]

def factor (L : (Fin g → ℂ) ≃L[ℂ] E g) (d : ℕ) (b : HomologyBasisIndex g → ℝ) : (Fin g → ℂ) → ℂ :=
  mult (col L) d fun i => 2 * π * I * d * b (.inl i)

theorem factor_diff (L : (Fin g → ℂ) ≃L[ℂ] E g) (d : ℕ) (b : HomologyBasisIndex g → ℝ) : Differentiable ℂ (factor L d b) :=
  AppellHumbert₂.CountAux.mult_diff _ _ _

theorem factor_ne (L : (Fin g → ℂ) ≃L[ℂ] E g) (d : ℕ) (b : HomologyBasisIndex g → ℝ) (z : Fin g → ℂ) : factor L d b z ≠ 0 :=
  Complex.exp_ne_zero _

section
variable {τ : sym g} {L : (Fin g → ℂ) ≃L[ℂ] E g} (hS : Std fun a => L (pos τ a))
include hS

theorem im_col (a : HomologyBasisIndex g → ℝ) (i : Fin g) : (inner ℂ (L (pos τ a)) (col L i)).im = -a (.inl i) := by
  have h := hS a (Pi.single (.inr i) 1)
  simp only [pos_inr] at h
  rw [col, h]
  simp [J, dotProduct, Matrix.one_apply]

theorem im_col_col (i j : Fin g) : (inner ℂ (col L i) (col L j)).im = 0 := by
  have h := im_col hS (Pi.single (.inr i) 1) j
  rw [pos_inr] at h
  simpa [col] using h

theorem inner_sub_bil (a : HomologyBasisIndex g → ℝ) (z : Fin g → ℂ) :
    inner ℂ (L (pos τ a)) (L z) - bil (col L) z (pos τ a) = -(2 * I * ∑ i, z i * a (.inl i)) := by
  rw [bil, comb_col, ← comb_col L z, AppellHumbert₂.CountAux.key]
  simp [im_col hS]

theorem fac_factor (b a : HomologyBasisIndex g → ℝ) (z : Fin g → ℂ) :
    fac ((d : ℂ) • 1) (L (pos τ a)) (L z) * factor L d b (z + pos τ a) =
      exp (-(π * I * d * ∑ i, pos τ a i * a (.inl i)) - 2 * π * I * d * ∑ i, b (.inl i) * pos τ a i -
        2 * π * I * d * ∑ i, z i * a (.inl i)) * factor L d b z := by
  have h := AppellHumbert₂.CountAux.fac_mult (im_col_col hS) d (fun i => 2 * π * I * d * b (.inl i)) z (pos τ a)
  rw [comb_col, comb_col, inner_sub_bil hS, inner_sub_bil hS, ← Complex.exp_add] at h
  rw [factor, h]
  congr 2
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

theorem fac_factor_inr (b : HomologyBasisIndex g → ℝ) (k : Fin g) (z : Fin g → ℂ) :
    exp (2 * π * I * d * b (.inl k)) * fac ((d : ℂ) • 1) (L (Pi.single k 1)) (L z) * factor L d b (z + Pi.single k 1) =
      factor L d b z := by
  have h := fac_factor (d := d) hS b (Pi.single (.inr k) 1) z
  rw [pos_inr] at h
  rw [mul_assoc, h, ← mul_assoc, ← Complex.exp_add]
  simp [Pi.single_apply]

theorem fac_factor_inl (b : HomologyBasisIndex g → ℝ) (k : Fin g) (z : Fin g → ℂ) :
    exp (-(2 * π * I * d * b (.inr k))) * fac ((d : ℂ) • 1) (L (τ.1 k)) (L z) * factor L d b (z + τ.1 k) =
      exp (-(π * I * d * τ.1 k k) - 2 * π * I * d * (z k + pos τ b k)) * factor L d b z := by
  have h := fac_factor (d := d) hS b (Pi.single (.inl k) 1) z
  have h1 : ∀ w : Fin g → ℂ, ∑ i, w i * ((Pi.single (.inl k) 1 : HomologyBasisIndex g → ℝ) (.inl i) : ℝ) = w k := by
    intro w
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  rw [pos_inl, h1, h1] at h
  rw [mul_assoc, h, ← mul_assoc, ← Complex.exp_add, pos]
  congr 2
  simp only [mul_comm (τ.1 k _)]
  ring

theorem norm_factor (b a : HomologyBasisIndex g → ℝ) : ‖factor L d b (pos τ a)‖ = Real.exp (-(π * d * ‖L (pos τ a)‖ ^ 2 / 2) +
    π * d * ∑ i, ∑ j, (a + b) (.inl i) * (τ.1 i j).im * (a + b) (.inl j) -
    π * d * ∑ i, ∑ j, b (.inl i) * (τ.1 i j).im * b (.inl j)) := by
  have h1 := congrArg Complex.re (inner_sub_bil hS a (pos τ a))
  have h2 : (inner ℂ (L (pos τ a)) (L (pos τ a))).re = ‖L (pos τ a)‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  have h3 : ∀ c : HomologyBasisIndex g → ℝ, (∑ i, pos τ a i * c (.inl i)).im = ∑ i, ∑ j, c (.inl i) * (τ.1 i j).im * a (.inl j) := by
    intro c
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.im_mul_ofReal, pos_im, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h4 : ∑ i, ∑ j, a (.inl i) * (τ.1 i j).im * b (.inl j) = ∑ i, ∑ j, b (.inl i) * (τ.1 i j).im * a (.inl j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [τ.2 j i]
    ring
  have h5 : ∑ i, (2 * π * I * d * b (.inl i)) * pos τ a i = 2 * π * I * d * ∑ i, pos τ a i * b (.inl i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h6 : ∀ B X : ℂ, (-(π * d / 2 * B + 2 * π * I * d * X)).re = -(π * d / 2 * B.re) + 2 * π * d * X.im := by
    intro B X
    simp
    ring
  have h7 : ∀ X : ℂ, (-(2 * I * X)).re = 2 * X.im := by
    intro X
    simp
  rw [Complex.sub_re, h2, h7, h3] at h1
  rw [factor, mult, Complex.norm_exp, h5, h6, h3]
  congr 1
  simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib, h4]
  linear_combination (π * d / 2) * h1

end

theorem theta_iff_cl_of {Ω : Period g} {T : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ} {τ : sym g} {L : (Fin g → ℂ) ≃L[ℂ] E g}
    (hT : IsUnit T) (hS : Std (chg Ω T)) (hL : ∀ a, chg Ω T a = L (pos τ a)) {χ : (HomologyBasisIndex g → ℤ) → ℂ} {θ₀ : E g → ℂ}
    (h₀ : Theta Ω ((d : ℂ) • 1) χ θ₀) (hne : θ₀ ≠ 0) {b : HomologyBasisIndex g → ℝ}
    (hr : ∀ k, χ (T *ᵥ Pi.single (.inr k) 1) = exp (2 * π * I * d * b (.inl k)))
    (hl : ∀ k, χ (T *ᵥ Pi.single (.inl k) 1) = exp (-(2 * π * I * d * b (.inr k)))) (θ : E g → ℂ) :
    Theta Ω ((d : ℂ) • 1) χ θ ↔ IsClassicalThetaFunction d τ (pos τ b) fun z => θ (L z) * factor L d b z := by
  rw [funext hL] at hS
  have er : ∀ k, lat Ω (T *ᵥ Pi.single (.inr k) 1) = L (Pi.single k 1) := fun k => by rw [lat_col, hL, pos_inr]
  have el : ∀ k, lat Ω (T *ᵥ Pi.single (.inl k) 1) = L (τ.1 k) := fun k => by rw [lat_col, hL, pos_inl]
  constructor
  · intro h
    refine ⟨(h.diff.comp L.differentiable).mul (factor_diff L d b), fun k z => ?_, fun k z => ?_⟩
    · have h1 := h.shift (T *ᵥ Pi.single (.inr k) 1) (L z)
      rw [er, hr] at h1
      rw [map_add, h1]
      linear_combination θ (L z) * fac_factor_inr (d := d) hS b k z
    · have h1 := h.shift (T *ᵥ Pi.single (.inl k) 1) (L z)
      rw [el, hl] at h1
      rw [map_add, h1]
      linear_combination θ (L z) * fac_factor_inl (d := d) hS b k z
  · intro h
    refine ⟨?_, shift_of_basis h₀ hne hT ?_⟩
    · have h1 : θ = (fun z => θ (L z) * factor L d b z * (factor L d b z)⁻¹) ∘ L.symm := by
        funext v
        simp [factor_ne]
      rw [h1]
      exact (h.diff.mul ((factor_diff L d b).inv (factor_ne L d b))).comp L.symm.differentiable
    · intro s v
      obtain ⟨z, rfl⟩ := L.surjective v
      rcases s with k | k
      · have h1 := h.tau k z
        rw [el, hl, ← map_add]
        apply mul_right_cancel₀ (factor_ne L d b (z + τ.1 k))
        linear_combination h1 - θ (L z) * fac_factor_inl (d := d) hS b k z
      · have h1 := h.one k z
        rw [er, hr, ← map_add]
        apply mul_right_cancel₀ (factor_ne L d b (z + Pi.single k 1))
        linear_combination h1 - θ (L z) * fac_factor_inr (d := d) hS b k z

theorem exists_angle (hd : 0 < d) {c : ℂ} (hc : ‖c‖ = 1) : ∃ t : ℝ, |t| ≤ 1 ∧ c = exp (2 * π * I * d * t) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < 2 * π * d := by positivity
  refine ⟨arg c / (2 * π * d), ?_, ?_⟩
  · rw [abs_div, abs_of_pos hp, div_le_one hp]
    nlinarith [Complex.abs_arg_le_pi c, Real.pi_pos]
  · have h := Complex.norm_mul_exp_arg_mul_I c
    have h1 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have h2 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [hc, Complex.ofReal_one, one_mul] at h
    refine h.symm.trans ?_
    congr 1
    push_cast
    field_simp

end TorusParameterExistence
open TorusParameterExistence

theorem theta_iff_cl {g d : ℕ} {Ω : Period g} {T : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ} {τ : sym g} {L : (Fin g → ℂ) ≃L[ℂ] E g}
    (hd : 0 < d) (hT : IsUnit T) (hS : Std (chg Ω T)) (hL : ∀ a, chg Ω T a = L (pos τ a)) {χ : (HomologyBasisIndex g → ℤ) → ℂ}
    (hχ : ∀ a, ‖χ a‖ = 1) {θ₀ : E g → ℂ} (h₀ : Theta Ω ((d : ℂ) • 1) χ θ₀) (hne : θ₀ ≠ 0) :
    ∃ (b : HomologyBasisIndex g → ℝ) (φ : (Fin g → ℂ) → ℂ), ‖b‖ ≤ 1 ∧ Differentiable ℂ φ ∧ (∀ z, φ z ≠ 0) ∧
      (∀ a, ‖φ (pos τ a)‖ = Real.exp (-(π * d * ‖chg Ω T a‖ ^ 2 / 2) +
        π * d * ∑ i, ∑ j, (a + b) (.inl i) * (τ.1 i j).im * (a + b) (.inl j))) ∧
      ∀ θ, Theta Ω ((d : ℂ) • 1) χ θ ↔ IsClassicalThetaFunction d τ (pos τ b) fun z => θ (L z) * φ z := by
  choose t ht hc using fun s : HomologyBasisIndex g => exists_angle hd (hχ (T *ᵥ Pi.single s 1))
  let b : HomologyBasisIndex g → ℝ := Sum.elim (fun k => t (.inr k)) fun k => -t (.inl k)
  let κ : ℝ := Real.exp (π * d * ∑ i, ∑ j, b (.inl i) * (τ.1 i j).im * b (.inl j))
  have hκ : 0 < κ := Real.exp_pos _
  have hκ' : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  refine ⟨b, fun z => factor L d b z * κ, ?_, (factor_diff L d b).mul_const _,
    fun z => mul_ne_zero (factor_ne L d b z) hκ', fun a => ?_, fun θ => ?_⟩
  · rw [pi_norm_le_iff_of_nonneg zero_le_one]
    rintro (k | k)
    · exact ht _
    · simpa [b] using ht _
  · rw [norm_mul, norm_factor (funext hL ▸ hS), Complex.norm_real, Real.norm_of_nonneg hκ.le, ← Real.exp_add, hL]
    congr 1
    ring
  · rw [theta_iff_cl_of (b := b) hT hS hL h₀ hne (fun k => hc _) (fun k => by rw [hc]; simp [b])]
    have hm : ∀ (c : ℂ) (f : (Fin g → ℂ) → ℂ), IsClassicalThetaFunction d τ (pos τ b) f → IsClassicalThetaFunction d τ (pos τ b) fun z => f z * c :=
      fun c f h => ⟨h.diff.mul_const _, fun j z => by rw [h.one], fun j z => by rw [h.tau, mul_assoc]⟩
    constructor
    · intro h
      simpa only [mul_assoc] using hm κ _ h
    · intro h
      simpa only [mul_assoc, mul_inv_cancel₀ hκ', mul_one] using hm (κ : ℂ)⁻¹ _ h

theorem realise : AppellHumbertInputs → StSeries → StBasis → StPeriod → StRealise := by
  intro _ _ hB hP g n d F T hd hT hS
  obtain ⟨per, hper⟩ := (hP g).1
  let A : (HomologyBasisIndex g → ℝ) →L[ℝ] E g := LinearMap.toContinuousLinearMap (F.Ω.toLinearMap ∘ₗ (intMat ℝ T).mulVecLin)
  have hA : ⇑A = chg F.Ω T := rfl
  obtain ⟨hτ, hH, -⟩ := hper A (hA ▸ hS)
  rw [hA] at hH
  generalize per A = τ at hτ hH
  obtain ⟨L, hL⟩ := hH.2
  obtain ⟨b, φ, hb, -, hφ, hn, hθ⟩ := theta_iff_cl hd hT hS hL F.norm (F.theta 0) (F.indep.ne_zero 0)
  choose γ hγ using fun i => (hB g d τ (pos τ b) hd hτ).2 _ ((hθ _).1 (F.theta i))
  have hPz : ∀ z, ProjectiveMapComplex ((τ, pos τ b, γ) : Par g n d) z = φ z • F.θ (L z) := by
    intro z
    funext i
    rw [Pi.smul_apply, smul_eq_mul, mul_comm]
    exact (hγ i z).symm
  have hPt : ∀ a, Pt ((τ, pos τ b, γ) : Par g n d) a = φ (pos τ a) • F.θ (chg F.Ω T a) := fun a => by
    rw [Pt, hPz, hL]
  refine ⟨(τ, pos τ b, γ), b, ⟨⟨hτ, ?_⟩, hT, hH, fun a => ?_⟩, hb, rfl, fun a => ?_⟩
  · have hli := F.indep
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro c hc
    refine hli c ?_
    funext v
    obtain ⟨z, rfl⟩ := L.surjective v
    have h1 : ∀ k, ∑ i, c i * γ i k = 0 := fun k => by simpa using congrFun hc k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    apply mul_right_cancel₀ (hφ z)
    simp only [Finset.sum_mul, mul_assoc, hγ, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← mul_assoc, ← Finset.sum_mul, h1, zero_mul, Finset.sum_const_zero]
  · rw [hPt]
    exact ⟨smul_ne_zero (hφ _) (F.ne _), _, rfl⟩
  · rw [hPt, norm_smul, hn, Frame.nrm, mul_comm (Real.exp _), mul_assoc ‖F.θ _‖, ← Real.exp_add,
      add_neg_cancel_right]

end AbelianMotives.ClassicalResults₂.SiegelFamily
