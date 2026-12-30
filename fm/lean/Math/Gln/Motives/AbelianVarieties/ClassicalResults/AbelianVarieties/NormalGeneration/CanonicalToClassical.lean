import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.NormalGeneration.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.ParameterExistence

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open ShtukaTheory.Abelian Matrix Complex
open AppellHumbert₂ (E Period lat Theta fac Principal)
open AppellHumbert₂.CountAux (bil mult)
open SiegelFamily SiegelFamily.TorusParameterExistence
open scoped Real

namespace CanonicalThetaToClassical
variable {g d : ℕ}

theorem exists_std (hS : AppellHumbert₂.StSymplectic) {Ω : Period g} (h : Principal Ω) : ∃ T, IsUnit T ∧ Std (chg Ω T) := by
  obtain ⟨ψ, hdet, hψ⟩ := h
  have hanti : ψᵀ = -ψ := by
    ext i j
    have h1 := hψ (Pi.single i 1) (Pi.single j 1)
    have h2 := hψ (Pi.single j 1) (Pi.single i 1)
    rw [← inner_conj_symm, conj_im, h1] at h2
    have h3 : -(ψ i j : ℝ) = ψ j i := by simpa using h2
    have h4 : -ψ i j = ψ j i := by exact_mod_cast h3
    simp [h4]
  obtain ⟨Q, hQ, hJ⟩ := hS g ψ hanti (by simp [hdet])
  refine ⟨Q, (Matrix.isUnit_iff_isUnit_det _).2 hQ, fun a b => ?_⟩
  have h1 : intMat ℝ (J (Fin g) ℤ) = J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [J, one_apply]
  have h2 : intMat ℝ (Qᵀ * ψ * Q) = (intMat ℝ Q)ᵀ * intMat ℝ ψ * intMat ℝ Q := by
    ext i j
    simp [mul_apply]
  rw [chg, chg, hψ, ← h1, ← hJ, h2, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]

theorem cocycle_even {Ω : Period g} (h : Principal Ω) (k : ℕ) (a b : HomologyBasisIndex g → ℤ) (v : E g) :
    fac (((2 * k : ℕ) : ℂ) • 1) (lat Ω (a + b)) v =
      fac (((2 * k : ℕ) : ℂ) • 1) (lat Ω a) (v + lat Ω b) * fac (((2 * k : ℕ) : ℂ) • 1) (lat Ω b) v := by
  obtain ⟨ψ, -, hψ⟩ := h
  have hlat : (inner ℂ (lat Ω a) (lat Ω b)).im = ((a ⬝ᵥ ψ *ᵥ b : ℤ) : ℝ) := by
    rw [lat, lat, hψ]
    simp only [dotProduct, mulVec, Matrix.map_apply]
    push_cast
    rfl
  generalize a ⬝ᵥ ψ *ᵥ b = m at hlat
  have h1 := Complex.sub_conj (inner ℂ (lat Ω a) (lat Ω b))
  rw [inner_conj_symm, hlat] at h1
  rw [lat_add]
  simp only [AppellHumbert₂.CountAux.fac_eq, ← Complex.exp_add, inner_add_left, inner_add_right]
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(k * m), ?_⟩
  push_cast at h1 ⊢
  linear_combination (-(π * k) : ℂ) * h1

theorem shift_of_cocycle {Ω : Period g} {e : (HomologyBasisIndex g → ℤ) → E g → ℂ} {θ : E g → ℂ} (h3 : ∀ v, e 0 v = 1)
    (h2 : ∀ a b v, e (a + b) v = e a (v + lat Ω b) * e b v) {T : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ} (hT : IsUnit T)
    (h : ∀ s v, θ (v + lat Ω (T *ᵥ Pi.single s 1)) = e (T *ᵥ Pi.single s 1) v * θ v) (a : HomologyBasisIndex g → ℤ) (v : E g) :
    θ (v + lat Ω a) = e a v * θ v := by
  let S : AddSubgroup (HomologyBasisIndex g → ℤ) :=
    { carrier := {a | ∀ v, θ (v + lat Ω a) = e a v * θ v}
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

def quad (L : (Fin g → ℂ) ≃L[ℂ] E g) (z : Fin g → ℂ) : ℂ := -(π / 2 * bil (col L) z z)

theorem quad_diff (L : (Fin g → ℂ) ≃L[ℂ] E g) : Differentiable ℂ (quad L) := by
  have h : quad L = fun z => -(π / 2 * ∑ i, ∑ j, z i * (z j * inner ℂ (col L i) (col L j))) := by
    funext z
    rw [quad, AppellHumbert₂.CountAux.bil_eq]
  rw [h]
  fun_prop

theorem quad_neg (L : (Fin g → ℂ) ≃L[ℂ] E g) (z : Fin g → ℂ) : quad L (-z) = quad L z := by
  simp [quad, AppellHumbert₂.CountAux.bil_eq]

theorem factor_zero (L : (Fin g → ℂ) ≃L[ℂ] E g) (d : ℕ) (z : Fin g → ℂ) : factor L d 0 z = exp (d * quad L z) := by
  rw [factor, mult, quad]
  congr 1
  simp
  ring

section
variable {τ : sym g} {L : (Fin g → ℂ) ≃L[ℂ] E g} (hS : Std fun a => L (pos τ a))
include hS

theorem fac_inr (d : ℕ) (k : Fin g) (z : Fin g → ℂ) :
    fac ((d : ℂ) • 1) (L (Pi.single k 1)) (L z) * exp (d * quad L (z + Pi.single k 1)) = exp (d * quad L z) := by
  simpa [factor_zero] using fac_factor_inr (d := d) hS 0 k z

theorem fac_inl (d : ℕ) (k : Fin g) (z : Fin g → ℂ) :
    fac ((d : ℂ) • 1) (L (τ.1 k)) (L z) * exp (d * quad L (z + τ.1 k)) =
      exp (-(π * I * d * τ.1 k k) - 2 * π * I * d * z k) * exp (d * quad L z) := by
  simpa [factor_zero, pos] using fac_factor_inl (d := d) hS 0 k z

end

section
variable {Ω : Period g} {T : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ} {τ : sym g} {L : (Fin g → ℂ) ≃L[ℂ] E g}

theorem even_iff (hΩ : Principal Ω) (hT : IsUnit T) (hS : Std (chg Ω T)) (hL : ∀ a, chg Ω T a = L (pos τ a))
    (hd : Even d) (θ : E g → ℂ) :
    Theta Ω ((d : ℂ) • 1) 1 θ ↔ IsClassicalThetaFunction d τ 0 fun z => exp (d * quad L z) * θ (L z) := by
  rw [funext hL] at hS
  have er : ∀ k, lat Ω (T *ᵥ Pi.single (.inr k) 1) = L (Pi.single k 1) := fun k => by rw [lat_col, hL, pos_inr]
  have el : ∀ k, lat Ω (T *ᵥ Pi.single (.inl k) 1) = L (τ.1 k) := fun k => by rw [lat_col, hL, pos_inl]
  have hq := quad_diff L
  constructor
  · intro h
    refine ⟨(hq.const_mul _).cexp.mul (h.diff.comp L.differentiable), fun k z => ?_, fun k z => ?_⟩
    · have h1 := h.shift (T *ᵥ Pi.single (.inr k) 1) (L z)
      rw [er, Pi.one_apply] at h1
      rw [map_add, h1]
      linear_combination θ (L z) * fac_inr hS d k z
    · have h1 := h.shift (T *ᵥ Pi.single (.inl k) 1) (L z)
      rw [el, Pi.one_apply] at h1
      rw [map_add, h1, Pi.zero_apply, add_zero]
      linear_combination θ (L z) * fac_inl hS d k z
  · intro h
    refine ⟨?_, fun a v => ?_⟩
    · have h1 : θ = (fun z => exp (-(d * quad L z)) * (exp (d * quad L z) * θ (L z))) ∘ L.symm := by
        funext v
        simp [← mul_assoc, ← Complex.exp_add]
      rw [h1]
      exact ((hq.const_mul _).neg.cexp.mul h.diff).comp L.symm.differentiable
    · rw [Pi.one_apply, one_mul]
      refine shift_of_cocycle (e := fun a v => fac ((d : ℂ) • 1) (lat Ω a) v) (fun v => ?_) ?_ hT ?_ a v
      · rw [lat_zero, AppellHumbert₂.CountAux.fac_eq]
        simp
      · obtain ⟨k, rfl⟩ := hd.two_dvd
        exact cocycle_even hΩ k
      · intro s v
        obtain ⟨z, rfl⟩ := L.surjective v
        rcases s with k | k
        · have h1 := h.tau k z
          rw [Pi.zero_apply, add_zero] at h1
          rw [el, ← map_add]
          apply mul_left_cancel₀ (Complex.exp_ne_zero (d * quad L (z + τ.1 k)))
          linear_combination h1 - θ (L z) * fac_inl hS d k z
        · have h1 := h.one k z
          rw [er, ← map_add]
          apply mul_left_cancel₀ (Complex.exp_ne_zero (d * quad L (z + Pi.single k 1)))
          linear_combination h1 - θ (L z) * fac_inr hS d k z

theorem exists_cl (hS : Std (chg Ω T)) (hL : ∀ a, chg Ω T a = L (pos τ a)) (hd : 0 < d) {χ : (HomologyBasisIndex g → ℤ) → ℂ}
    (hχ : ∀ a, χ a ≠ 0) : ∃ (l : (Fin g → ℂ) →L[ℂ] ℂ) (u : Fin g → ℂ),
      ∀ θ, Theta Ω ((d : ℂ) • 1) χ θ → IsClassicalThetaFunction d τ u fun z => exp (d * quad L z + l z) * θ (L z) := by
  rw [funext hL] at hS
  have er : ∀ k, lat Ω (T *ᵥ Pi.single (.inr k) 1) = L (Pi.single k 1) := fun k => by rw [lat_col, hL, pos_inr]
  have el : ∀ k, lat Ω (T *ᵥ Pi.single (.inl k) 1) = L (τ.1 k) := fun k => by rw [lat_col, hL, pos_inl]
  have hq := quad_diff L
  obtain ⟨l, hl⟩ : ∃ l : (Fin g → ℂ) →L[ℂ] ℂ, ∀ k, χ (T *ᵥ Pi.single (.inr k) 1) * exp (l (Pi.single k 1)) = 1 := by
    refine ⟨LinearMap.toContinuousLinearMap
      (Fintype.linearCombination ℂ fun k => -log (χ (T *ᵥ Pi.single (.inr k) 1))), fun k => ?_⟩
    rw [LinearMap.coe_toContinuousLinearMap', Fintype.linearCombination_apply_single, one_smul, Complex.exp_neg,
      Complex.exp_log (hχ _), mul_inv_cancel₀ (hχ _)]
  obtain ⟨u, hu⟩ : ∃ u : Fin g → ℂ, ∀ k,
      χ (T *ᵥ Pi.single (.inl k) 1) * exp (l (τ.1 k)) = exp (-(2 * π * I * d * u k)) := by
    refine ⟨fun k => -(log (χ (T *ᵥ Pi.single (.inl k) 1)) + l (τ.1 k)) / (2 * π * I * d), fun k => ?_⟩
    have h2 : (2 * π * I * d : ℂ) ≠ 0 := mul_ne_zero Complex.two_pi_I_ne_zero (by exact_mod_cast hd.ne')
    rw [mul_div_cancel₀ _ h2, neg_neg, Complex.exp_add, Complex.exp_log (hχ _)]
  refine ⟨l, u, fun θ h => ⟨((hq.const_mul _).add l.differentiable).cexp.mul (h.diff.comp L.differentiable),
    fun k z => ?_, fun k z => ?_⟩⟩
  · have h1 := h.shift (T *ᵥ Pi.single (.inr k) 1) (L z)
    rw [er] at h1
    rw [map_add, map_add, h1, Complex.exp_add, Complex.exp_add, Complex.exp_add]
    have h2 := fac_inr hS d k z
    rw [← h2]
    linear_combination (θ (L z) * exp (l z) * fac ((d : ℂ) • 1) (L (Pi.single k 1)) (L z) *
      exp (d * quad L (z + Pi.single k 1))) * hl k
  · have h1 := h.shift (T *ᵥ Pi.single (.inl k) 1) (L z)
    rw [el] at h1
    have h3 : exp (-(π * I * d * τ.1 k k) - 2 * π * I * d * (z k + u k)) =
        exp (-(π * I * d * τ.1 k k) - 2 * π * I * d * z k) * exp (-(2 * π * I * d * u k)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [map_add, map_add, h1, h3, Complex.exp_add, Complex.exp_add, Complex.exp_add, ← hu]
    linear_combination (θ (L z) * exp (l z) * exp (l (τ.1 k)) * χ (T *ᵥ Pi.single (.inl k) 1)) * fac_inl hS d k z

end
end CanonicalThetaToClassical
open CanonicalThetaToClassical

theorem canonicalToClassicalTheta_of_citedThetaStatements (hC : CitedThetaStatements) : CanonicalToClassicalTheta := by
  obtain ⟨hA, hI, -, -, hP⟩ := hC
  intro g Ω hΩ
  obtain ⟨T, hT, hS⟩ := exists_std hA.2.2.2.2.1 hΩ
  obtain ⟨per, hper⟩ := (hP g).1
  let A : (HomologyBasisIndex g → ℝ) →L[ℝ] E g := LinearMap.toContinuousLinearMap (Ω.toLinearMap ∘ₗ (intMat ℝ T).mulVecLin)
  have hA : ⇑A = chg Ω T := rfl
  obtain ⟨hτ, hH, -⟩ := hper A (hA ▸ hS)
  rw [hA] at hH
  generalize per A = τ at hτ hH
  obtain ⟨L, hL⟩ := hH.2
  refine ⟨τ, L, quad L, hτ, quad_diff L, quad_neg L, fun k φ => ?_, fun d χ hd hχ => exists_cl hS hL hd hχ⟩
  have h1 := hI g Ω 1 k φ one_pos
  have h2 := even_iff (d := 6 * k) hΩ hT hS hL ⟨3 * k, by ring⟩ φ
  simp only [one_pow, mul_one, one_smul] at h1
  rw [h1, h2]
  push_cast
  rfl

end AbelianMotives.ClassicalResults₂.Cv
