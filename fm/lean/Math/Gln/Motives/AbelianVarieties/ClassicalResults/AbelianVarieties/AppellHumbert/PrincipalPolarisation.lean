import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.AnalyticStatements

noncomputable section
namespace AbelianMotives.ClassicalResults₂.AppellHumbert₂
open ShtukaTheory.Abelian Matrix

namespace PrincipalAux

variable {n : Type} [Fintype n] [DecidableEq n]

theorem det_nonneg (A : Matrix n n ℝ) (h : ∀ v, v ⬝ᵥ A *ᵥ v = 0) : 0 ≤ A.det := by
  by_contra hneg
  rw [not_le] at hneg
  have hc : Continuous fun t : ℝ => ((1 - t) • A + t • (1 : Matrix n n ℝ)).det :=
    Continuous.matrix_det (by fun_prop)
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (zero_le_one' ℝ) hc.continuousOn
    (show (0 : ℝ) ∈ _ by simpa using hneg.le)
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at ht
    exact hneg.ne ht
  obtain ⟨v, hv, hv0⟩ := exists_mulVec_eq_zero_iff.mpr ht
  have h1 : v ⬝ᵥ ((1 - t) • A + t • (1 : Matrix n n ℝ)) *ᵥ v = 0 := by rw [hv0]; simp
  rw [add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, h, smul_zero, zero_add, smul_eq_mul, mul_eq_zero] at h1
  exact hv (dotProduct_self_eq_zero.mp (h1.resolve_left ht0))

theorem natAbs_det (ψ : Matrix n n ℤ)
    (h : ∀ (p : ℕ) (b : n → ℤ), 0 < p → (∀ i, (p : ℤ) ∣ (ψ *ᵥ b) i) → ∃ b', b = p • b') :
    ψ.det.natAbs = 1 := by
  by_contra hne
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hne
  have := Fact.mk hp
  have h0 : ((Int.castRingHom (ZMod p)).mapMatrix ψ).det = 0 := by
    rw [← RingHom.map_det]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hd)
  obtain ⟨v, hv, hv0⟩ := exists_mulVec_eq_zero_iff.mpr h0
  choose b hb using fun i => ZMod.intCast_surjective (v i)
  obtain ⟨b', hb'⟩ := h p b hp.pos fun i => by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have := congrFun hv0 i
    simpa [mulVec, dotProduct, hb] using this
  apply hv
  funext i
  rw [← hb i, hb']
  simp

theorem exists_matrix {g : ℕ} (Ω : Period g) (T : E g →L[ℂ] E g) (h : Integral Ω T) :
    ∃ ψ : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ, ∀ a b, (inner ℂ (Ω a) (T (Ω b))).im = a ⬝ᵥ intMat ℝ ψ *ᵥ b := by
  choose m hm using h
  refine ⟨Matrix.of fun i j => m (Pi.single i 1) (Pi.single j 1), ?_⟩
  let B : (HomologyBasisIndex g → ℝ) →ₗ[ℝ] (HomologyBasisIndex g → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun a b => (inner ℂ (Ω a) (T (Ω b))).im)
      (fun a a' b => by simp)
      (fun c a b => by
        rw [map_smul, ← Complex.coe_smul, inner_smul_left]
        simp)
      (fun a b b' => by simp)
      (fun c a b => by
        rw [map_smul, ← Complex.coe_smul, map_smul, inner_smul_right]
        simp)
  have hl : ∀ i : HomologyBasisIndex g, lat Ω (Pi.single i 1) = Ω (Pi.single i 1) := fun i => by
    rw [lat]
    congr 1
    funext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  have hB : B = Matrix.toBilin' (intMat ℝ (Matrix.of fun i j => m (Pi.single i 1) (Pi.single j 1))) := by
    refine LinearMap.ext_basis (Pi.basisFun ℝ _) (Pi.basisFun ℝ _) fun i j => ?_
    have := hm (Pi.single i 1) (Pi.single j 1)
    rw [hl, hl] at this
    rw [Pi.basisFun_apply, Pi.basisFun_apply, Matrix.toBilin'_single]
    exact this
  intro a b
  rw [← Matrix.toBilin'_apply', ← hB]
  rfl

end PrincipalAux

open PrincipalAux in
theorem principal : StPrincipal := by
  intro g Ω T hH hpos hI hU
  obtain ⟨ψ, hψ⟩ := exists_matrix Ω T hI
  have habs : ψ.det.natAbs = 1 := natAbs_det ψ fun p b hp hb => hU p b hp fun a => by
    obtain ⟨m, hm⟩ : (p : ℤ) ∣ a ⬝ᵥ ψ *ᵥ b := Finset.dvd_sum fun i _ => (hb i).mul_left _
    refine ⟨m, ?_⟩
    have h1 := congrArg (Int.cast : ℤ → ℝ) hm
    rw [lat, lat, hψ]
    simpa [mulVec, dotProduct] using h1
  have hcast : (intMat ℝ ψ).det = (ψ.det : ℝ) := ((Int.castRingHom ℝ).map_det ψ).symm
  have hnn : 0 ≤ (intMat ℝ ψ).det := det_nonneg _ fun v => by
    rw [← hψ, ← Complex.conj_eq_iff_im, inner_conj_symm, hH]
  have hdet : ψ.det = 1 := by
    rw [hcast] at hnn
    have : 0 ≤ ψ.det := by exact_mod_cast hnn
    omega
  have hT : 0 ≤ T := ContinuousLinearMap.nonneg_iff_isPositive.mpr ⟨hH, fun x => by
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, hH]
    exact hpos x⟩
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hT
  have hin : ∀ x y, inner ℂ (R x) (R y) = inner ℂ x (T y) := fun x y => by
    rw [hR, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  have hinj : Function.Injective (R : E g →ₗ[ℂ] E g) := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨b, rfl⟩ := Ω.surjective y
    have hy' : R (Ω b) = 0 := hy
    have h0 : intMat ℝ ψ *ᵥ b = 0 := dotProduct_self_eq_zero.mp (by
      rw [← hψ, ← hin, hy']; simp)
    have hb : b = 0 := eq_zero_of_mulVec_eq_zero (by rw [hcast, hdet]; simp) h0
    rw [hb, map_zero]
  let S : E g ≃ₗ[ℂ] E g := LinearEquiv.ofInjectiveEndo _ hinj
  refine ⟨S.toContinuousLinearEquiv, Ω.trans (S.restrictScalars ℝ), hin, fun a => rfl, ψ, hdet, fun a b => ?_⟩
  rw [← hψ, ← hin]
  rfl

end AbelianMotives.ClassicalResults₂.AppellHumbert₂
