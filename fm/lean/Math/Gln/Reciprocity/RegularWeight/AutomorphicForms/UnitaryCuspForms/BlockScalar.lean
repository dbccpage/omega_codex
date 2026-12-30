import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.Statements
section

open ChangeOfWeight Filter
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

noncomputable section
namespace Classicality
namespace KillingUnitAssembly
open T UnitTorsionStatements BlockScalarStatements
theorem f_X {l : ℕ} [Fact l.Prime] {E : Cf l} (f : PowerSeries (OE E) →ₐ[ℤ_[l]] PS E 2)
    (h : IsFirstVariableInclusion (f : PowerSeries (OE E) →+* PS E 2)) : f PowerSeries.X = MvPowerSeries.X 0 := by
  ext d
  have h1 := h PowerSeries.X d
  simp only [RingHom.coe_coe] at h1
  rw [h1, MvPowerSeries.coeff_X, PowerSeries.coeff_X]
  by_cases hd : d = Finsupp.single 0 1
  · subst hd; simp
  · rw [if_neg hd]
    split_ifs with h2 h3
    · exact absurd (h2.trans (by rw [h3])) hd
    · rfl
    · rfl
set_option maxHeartbeats 1000000 in
theorem polyOf (hNz : InterpolatedFactorNonvanishing) (hPt : PointNonzeroOnConstants) (hCore : BlockScalarFormula) : KillingUnitOfCentralScalar := by
  intro hCEA hConcreteClassicalityData hSieg hBase hTw hPts hCen _ l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢 M s hD o Φ hΦ j
  obtain ⟨r, r', e, k, g, b, Ψ, ζ, ε, x, z, hg, hΨ, hz, hI, hkill, hcong⟩ :=
    hCore hCEA hConcreteClassicalityData hSieg hBase hTw hPts hCen l E L q U F Z hF hZ hB 𝒢 h𝒢 M s hD o Φ hΦ j
  set β : PowerSeries (OE E) := PowerSeries.C F.ϖ * ∏ a, ∏ c ∈ weightBox F.Lc.Emb k, fac Ψ (ζ : OE E) (ε a c) with hβ
  have hϖ : (F.ϖ : OE E) ≠ 0 := hF.coefficientConditions.irr.ne_zero
  have hβ0 : β ≠ 0 := by
    refine mul_ne_zero (fun h => hϖ ?_) ?_
    · have h2 := congrArg PowerSeries.constantCoeff h
      simpa using h2
    refine Finset.prod_ne_zero_iff.2 fun a _ => Finset.prod_ne_zero_iff.2 fun c _ => ?_
    exact hNz l (OE E) E F.ϖ hF.coefficientConditions Ψ ζ (x a c) (z a) (ε a c) hΨ (hz a) (hI a c)
  set γ := β ^ e with hγ
  have hγ0 : γ ≠ 0 := pow_ne_zero _ hβ0
  refine ⟨r, γ.order.toNat, b ^ e, g, Φ.f (PowerSeries.divXPowOrder γ), hg, ?_, hkill, ?_⟩
  · exact hPt l E L q U F Z hF hZ hB 𝒢 h𝒢 o Φ hΦ _
      (fun h => hγ0 (PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.1 h))
  intro i
  obtain ⟨y, hy, hyw⟩ := hcong i
  obtain ⟨S, hS⟩ := sub_dvd_pow_sub_pow b (weightSpaceMap Φ (Φ.f β)) e
  refine ⟨y * S, Ideal.mul_mem_right _ _ hy, fun w => ?_⟩
  have h1 : weightSpaceMap Φ (MvPowerSeries.X 0 ^ γ.order.toNat * Φ.f (PowerSeries.divXPowOrder γ)) = weightSpaceMap Φ (Φ.f β) ^ e := by
    rw [← map_pow, ← map_pow, ← f_X Φ.f hΦ.x0, ← map_pow, ← map_mul, PowerSeries.X_pow_order_mul_divXPowOrder]
  have h2 : b ^ e - weightSpaceMap Φ (Φ.f β) ^ e - y * S = (b - weightSpaceMap Φ (Φ.f β) - y) * S := by
    rw [hS]; ring
  rw [h1, h2, mul_smul]
  exact hyw (S • w)
end KillingUnitAssembly
end Classicality
end
end
section

open ChangeOfWeight Filter
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

noncomputable section
namespace Classicality
namespace PointOnConstantsProof
open T UnitTorsionStatements BlockScalarStatements
set_option maxHeartbeats 1000000 in
theorem pt_holds : PointNonzeroOnConstants := by
  intro _ l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢 o Φ hΦ t ht
  have hs1 := hΦ.ext.1.s₁
  have hs0 := hΦ.ex₂.1.s₀
  have h0 : Φ.aug (Φ.f t) = PowerSeries.constantCoeff t := by
    rw [hΦ.aug]
    have := hΦ.x0 t 0
    simp only [RingHom.coe_coe] at this
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, this, if_pos (by simp)]
    simp
  have key : Φ.pointOnThirdRing (Φ.𝒳t.al (IxU Rank.r) (Φ.f t)) = Z.ζ (Z.Pk₂.𝒟.al _ (PowerSeries.constantCoeff t)) := by
    show Z.ζ _ = _
    congr 1
    funext n
    simp only [PowerSeriesCellFamily.ρ₀, piMvPolynomialMap, PrimeToPFunctor.al, piPolynomialAugmentation, RingHom.comp_apply, RingHom.pi_apply, Pi.evalRingHom_apply,
      monomialSubstitution₂, hs1, hs0]
    erw [MvPolynomial.map_C, MvPolynomial.eval₂Hom_C, MvPolynomial.map_C]
    congr 1
    have e1 : (Algebra.TensorProduct.map (Z.ρW n) (AlgHom.id (OE E) (PS E 2))).toRingHom
        (TensorExtensionRing.inr (OE E) (PS E 2) (F.𝒬t.WeylInvariantLevelRing F.I n) (Φ.f t)) = TensorExtensionRing.inr (OE E) (PS E 2) (F.𝒬₂.WeylInvariantLevelRing F.I n) (Φ.f t) := by
      show Algebra.TensorProduct.map (Z.ρW n) (AlgHom.id (OE E) (PS E 2)) ((1 : F.𝒬t.WeylInvariantLevelRing F.I n) ⊗ₜ[OE E] Φ.f t) =
        (1 : F.𝒬₂.WeylInvariantLevelRing F.I n) ⊗ₜ[OE E] Φ.f t
      rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
    erw [e1]
    show (Algebra.TensorProduct.lift (AlgHom.id (OE E) (F.𝒬₂.WeylInvariantLevelRing F.I n)) ((Algebra.ofId (OE E) (F.𝒬₂.WeylInvariantLevelRing F.I n)).comp Φ.aug)
      fun _ _ => Commute.all _ _) ((1 : F.𝒬₂.WeylInvariantLevelRing F.I n) ⊗ₜ[OE E] Φ.f t) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, AlgHom.comp_apply, h0]
    rfl
  rw [key, hZ.con]
  exact_mod_cast ht
end PointOnConstantsProof
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField
open AutomorphyLiftingStatement (Ql)
open IwahoriModel (Rank)

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CuspidalPointAssembly
open InteriorCohomologyKernel
set_option maxHeartbeats 3000000 in
theorem uCusp_of (hc : Cls) (hs : SpreadNz) (hv : Lev) (h1 : T.TowerLongExactSequence) (h2 : T.TwLaw) (h3 : T.TwOf) (h4 : T.Coef) (h5 : T.IntPt)
    (h6 : T.ConeInt) (h7 : T.OperatorQuotientFinite) : T.UCuspOf := by
  unfold T.UCuspOf
  intro hClS hMA hMF hIC hKL hIA hIS hIU hVU hFa hG hSd
  unfold T.UCusp T.ForallBoundedGaloisData T.AllF
  intro _ l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢 o Φ M s hΦ hD
  beta_reduce
  have c3 := hc h1 h2 h3 h4 hClS hMA hMF hIC l E L q U F Z hF hZ hB 𝒢 h𝒢 o Φ M s hΦ hD
  beta_reduce at c3
  obtain ⟨k₁, hk₁⟩ := c3
  have c4 := hv hs h2 h5 h6 h7 hKL hIA hIS hIU hVU hFa hG hSd l E L q U F Z hF hZ hB 𝒢 h𝒢 o Φ M s hΦ hD
  beta_reduce at c4
  obtain ⟨N, k₂, hk₂⟩ := c4
  refine ⟨N, max k₁ k₂, ?_⟩
  intro k hk y hy hN hfin hz
  have c : IsClassicalModuleAt Φ k y := hk₁ k (le_of_max_le_left hk) y hy (by with_reducible_and_instances exact hfin) (by with_reducible_and_instances exact hz)
  have g := hk₂ k (le_of_max_le_right hk) y hy hN c
  exact g
end CuspidalPointAssembly
end Classicality
end
end
