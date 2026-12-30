import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.PeriodTheorem.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.RiemannFormExistence
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.WeilPairing.AdicSymplecticBasis

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.FaltingsTheorems
open Matrix
open ShtukaTheory.Abelian (HomologyBasisIndex intMat)
open AppellHumbert₂ (E Period Principal)
open PeriodTheorem (Mx IsHom SPolar)

namespace DfPolar

theorem exists_root {g : ℕ} {T : E g →L[ℂ] E g} (hH : AppellHumbert₂.Herm T) (hp : ∀ v, v ≠ 0 → 0 < (inner ℂ v (T v)).re) :
    ∃ R : E g →L[ℂ] E g, Function.Injective R ∧ ∀ x y, inner ℂ (R x) (R y) = inner ℂ x (T y) := by
  have hT : 0 ≤ T := ContinuousLinearMap.nonneg_iff_isPositive.mpr ⟨hH, fun x => by
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, hH]
    by_cases hx : x = 0
    · simp [hx]
    · exact (hp x hx).le⟩
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hT
  have hin : ∀ x y, inner ℂ (R x) (R y) = inner ℂ x (T y) := fun x y => by
    rw [hR, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  refine ⟨R, (injective_iff_map_eq_zero R).2 fun y hy => ?_, hin⟩
  by_contra h
  have := hp y h
  rw [← hin, hy] at this
  simp at this

theorem principal_of {g : ℕ} {Ω : Period g} (h : ∀ a b, (inner ℂ (Ω a) (Ω b)).im = a ⬝ᵥ intMat ℝ (J (Fin g) ℤ) *ᵥ b) :
    Principal Ω := by
  refine ⟨J (Fin g) ℤ, ?_, h⟩
  have h0 : 0 ≤ (intMat ℝ (J (Fin g) ℤ)).det := AppellHumbert₂.PrincipalAux.det_nonneg _ fun v => by
    rw [← h, ← Complex.conj_eq_iff_im, inner_conj_symm]
  have h1 : (intMat ℝ (J (Fin g) ℤ)).det = ((J (Fin g) ℤ).det : ℝ) := ((Int.castRingHom ℝ).map_det _).symm
  rw [h1] at h0
  have h2 : 0 ≤ (J (Fin g) ℤ).det := by exact_mod_cast h0
  have h3 := Int.isUnit_iff.1 (isUnit_det_J (Fin g) ℤ)
  omega

theorem exists_symplectic {g : ℕ} (ψ : Mx g ℤ) (h1 : ψᵀ = -ψ) (h2 : ψ.det ≠ 0) : ∃ (F : Mx g ℝ) (f : Mx g ℤ) (N : ℝ), N ≠ 0 ∧
    Fᵀ * intMat ℝ ψ * F = intMat ℝ (J (Fin g) ℤ) ∧ F * intMat ℝ f = N • 1 := by
  have k1 : (intMat ℚ ψ)ᵀ = -intMat ℚ ψ := by
    ext a b
    have : ψ b a = -ψ a b := congrFun (congrFun h1 a) b
    simp [this]
  have k2 : (intMat ℚ ψ).det = (ψ.det : ℚ) := ((Int.castRingHom ℚ).map_det ψ).symm
  obtain ⟨F, hF, e⟩ := VersalFamily.AlternatingFormSymplecticBasis.exists_basis g (intMat ℚ ψ) k1 (by
    rw [k2]
    exact isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 h2))
  obtain ⟨N, hN⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun p : HomologyBasisIndex g × HomologyBasisIndex g => F⁻¹ p.1 p.2
  choose f hf using hN
  have k3 : intMat ℚ (of fun i j => f (i, j)) = ((N : ℤ) : ℚ) • F⁻¹ := by
    ext i j
    simpa using hf (i, j)
  have k4 : F * intMat ℚ (of fun i j => f (i, j)) = ((N : ℤ) : ℚ) • 1 := by rw [k3, Matrix.mul_smul, mul_nonsing_inv _ hF]
  have c (x : Mx g ℤ) : (intMat ℚ x).map (Rat.castHom ℝ) = intMat ℝ x := Matrix.ext fun a b => Rat.cast_intCast _
  refine ⟨F.map (Rat.castHom ℝ), of fun i j => f (i, j), ((N : ℤ) : ℝ), Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero N), ?_, ?_⟩
  · rw [← c, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, e]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [J, one_apply, apply_ite ((↑) : ℚ → ℝ)]
  · rw [← c, ← Matrix.map_mul, k4]
    ext i j
    simp [one_apply, apply_ite ((↑) : ℚ → ℝ)]

theorem exists_isogeny {g : ℕ} (P : Period g) {T : E g →L[ℂ] E g} {ψ : Mx g ℤ} (hH : AppellHumbert₂.Herm T)
    (hp : ∀ v, v ≠ 0 → 0 < (inner ℂ v (T v)).re) (hψ : ∀ a b, (inner ℂ (P a) (T (P b))).im = a ⬝ᵥ intMat ℝ ψ *ᵥ b) :
    ∃ (Ω : Period g) (f : Mx g ℤ) (L : E g →L[ℂ] E g), Principal Ω ∧ f.det ≠ 0 ∧ IsHom P Ω f L := by
  obtain ⟨R, hR, hin⟩ := exists_root hH hp
  have h1 : ψᵀ = -ψ := by
    have : (intMat ℝ ψ)ᵀ = -intMat ℝ ψ := HalfTwist₂.HtForm.ext_form fun a b => by
      rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm, neg_mulVec, dotProduct_neg, ← hψ, ← hψ, ← inner_conj_symm,
        Complex.conj_im, hH]
    ext a b
    have k : (ψ b a : ℝ) = -(ψ a b : ℝ) := congrFun (congrFun this a) b
    exact_mod_cast k
  have h2 : ψ.det ≠ 0 := fun h0 => by
    have : (intMat ℝ ψ).det = 0 := ((Int.castRingHom ℝ).map_det ψ).symm.trans (by rw [h0, map_zero])
    obtain ⟨v, hv, e⟩ := exists_vecMul_eq_zero_iff.2 this
    have k := hψ v (P.symm (Complex.I • P v))
    rw [dotProduct_mulVec, e, zero_dotProduct, P.apply_symm_apply, _root_.map_smul, inner_smul_right, Complex.I_mul_im] at k
    exact (hp _ fun h => hv (P.injective (h.trans (map_zero P).symm))).ne' k
  obtain ⟨F, f, N, hN, e₁, e₂⟩ := exists_symplectic ψ h1 h2
  have hd : F.det * (intMat ℝ f).det ≠ 0 := by
    rw [← det_mul, e₂, det_smul, det_one, mul_one]
    exact pow_ne_zero _ hN
  have hF : Function.Injective (mulVecLin F) := (injective_iff_map_eq_zero _).2 fun a ha =>
    eq_zero_of_mulVec_eq_zero (left_ne_zero_of_mul hd) ha
  let S : E g ≃ₗ[ℂ] E g := LinearEquiv.ofInjectiveEndo (R : E g →ₗ[ℂ] E g) hR
  let Ω : Period g := ((LinearEquiv.ofInjectiveEndo _ hF).trans P).trans (S.restrictScalars ℝ)
  have hΩ (a) : Ω a = R (P (F *ᵥ a)) := rfl
  refine ⟨Ω, f, (N : ℂ) • R, principal_of fun a b => ?_, fun h0 => right_ne_zero_of_mul hd ?_, fun a => ?_⟩
  · rw [hΩ, hΩ, hin, hψ, ← e₁, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]
  · exact ((Int.castRingHom ℝ).map_det f).symm.trans (by rw [h0, map_zero])
  · rw [hΩ, mulVec_mulVec, e₂, smul_mulVec, one_mulVec, _root_.map_smul, ← Complex.coe_smul, _root_.map_smul]
    rfl

end DfPolar

theorem polar : SPolar := by
  intro g B h
  obtain ⟨u₀⟩ := AppellHumbert₂.unif.nonempty (AppellHumbert₂.abelianVarietyOf B h)
  obtain ⟨T, ψ, hH, hp, hψ⟩ := HalfTwist₂.HtForm.exists_form h (AppellHumbert₂.Bridge.toPeriodUniformisation u₀)
  exact ⟨_, DfPolar.exists_isogeny _ hH hp hψ⟩

end AbelianMotives.ClassicalResults₂.FaltingsTheorems
