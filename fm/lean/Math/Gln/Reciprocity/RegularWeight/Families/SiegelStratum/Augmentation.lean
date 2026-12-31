import Gln.Reciprocity.RegularWeight.Families.PatchedFunctor.Defs
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.AdditiveEquivalences
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.CoefficientMaps
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.AdditiveMaps
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.SmallSlope
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.KonigLemma
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.PowerSeriesRegularity
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.MultiplicationCone
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.Dichotomy
import Gln.Reciprocity.RegularWeight.PadicGroups.Iwahori.LocalDatum
import Gln.Reciprocity.RegularWeight.Families.Classicality.FreeModelExactness
import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.TripleSequenceIsogenies
section

open ChangeOfWeight Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace TensorAugmentationScalars

variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A]

theorem aug_inl (R : Type) [CommRing R] [Algebra O R] (ε : A →ₐ[O] O) (r : R) :
    TensorExtensionRing.aug R ε (TensorExtensionRing.inl O A R r) = r := by
  show (Algebra.TensorProduct.lift (AlgHom.id O R) ((Algebra.ofId O R).comp ε) fun _ _ => Commute.all _ _)
    (r ⊗ₜ[O] (1 : A)) = r
  rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]; rfl

theorem aug_inr (R : Type) [CommRing R] [Algebra O R] (ε : A →ₐ[O] O) (x : A) :
    TensorExtensionRing.aug R ε (TensorExtensionRing.inr O A R x) = algebraMap O R (ε x) := by
  show (Algebra.TensorProduct.lift (AlgHom.id O R) ((Algebra.ofId O R).comp ε) fun _ _ => Commute.all _ _)
    ((1 : R) ⊗ₜ[O] x) = _
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl

variable {Γ : Type} [Group Γ] {U : Ultrafilter ℕ} (R₀ : ℕ → Type) [∀ n, CommRing (R₀ n)] [∀ n, Algebra O (R₀ n)] (σ : Type)

theorem polyAugmentation_scalar_of_isExt (𝒳₀ : PrimeToPFunctor O Γ U R₀) (𝒳 : PrimeToPFunctor A Γ U fun n => TensorExtensionRing O A (R₀ n)) e (h : IsExt 𝒳₀ 𝒳 e) (ε : A →ₐ[O] O) (x : A) :
    piPolynomialAugmentation R₀ σ ε (𝒳.al σ x) = 𝒳₀.al σ (ε x) := by
  funext n
  show MvPolynomial.map (TensorExtensionRing.aug (R₀ n) ε) (MvPolynomial.C (𝒳.s n x)) = MvPolynomial.C (𝒳₀.s n (ε x))
  rw [MvPolynomial.map_C, h.s₁, h.s₀, aug_inr]

theorem polyAugmentation_const_inl (ε : A →ₐ[O] O) (g : ∀ n, R₀ n) :
    piPolynomialAugmentation R₀ σ ε (cR σ fun n => TensorExtensionRing.inl O A (R₀ n) (g n)) = cR σ g := by
  funext n
  show MvPolynomial.map (TensorExtensionRing.aug (R₀ n) ε) (MvPolynomial.C (TensorExtensionRing.inl O A (R₀ n) (g n))) = MvPolynomial.C (g n)
  rw [MvPolynomial.map_C, aug_inl]

theorem polyInl_const (g : ∀ n, R₀ n) (n : ℕ) :
    piPolynomialInclusion R₀ σ A (cR σ g) n = cR σ (fun n => TensorExtensionRing.inl O A (R₀ n) (g n)) n := by
  show MvPolynomial.map (TensorExtensionRing.inl O A (R₀ n)) (MvPolynomial.C (g n)) = MvPolynomial.C (TensorExtensionRing.inl O A (R₀ n) (g n))
  rw [MvPolynomial.map_C]

theorem polyInl_X (a : σ) (n : ℕ) :
    piPolynomialInclusion (O := O) R₀ σ A (fun _ => MvPolynomial.X a) n = MvPolynomial.X a := by
  show MvPolynomial.map (TensorExtensionRing.inl O A (R₀ n)) (MvPolynomial.X a) = MvPolynomial.X a
  rw [MvPolynomial.map_X]

end TensorAugmentationScalars
end Classicality
end
end
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace QuotientFinitenessRegularUnit

theorem quot_finite {A T : Type} [CommRing A] [CommRing T] (α : A →+* T) (I 𝔮 : Ideal T) (h : I ≤ 𝔮)
    (hf : ((Ideal.Quotient.mk I).comp α).Finite) : ((Ideal.Quotient.mk 𝔮).comp α).Finite := by
  have e : (Ideal.Quotient.mk 𝔮).comp α = (Ideal.Quotient.factor h).comp ((Ideal.Quotient.mk I).comp α) :=
    RingHom.ext fun x => rfl
  rw [e]
  refine RingHom.Finite.comp (RingHom.Finite.of_surjective _ fun y => ?_) hf
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨Ideal.Quotient.mk I x, rfl⟩

theorem le_of_kill {T M : Type} [CommRing T] [AddCommGroup M] [Module T M] (N : Submodule T M) (𝔮 : Ideal T) [𝔮.IsPrime]
    (p c : ℕ) (hp : (p : T) ∉ 𝔮) (I : Ideal T) (hI : ∀ t ∈ I, ∀ x : M, ((p : T) ^ c * t) • x = 0) (hN : ¬ ZeroAt 𝔮 N) :
    I ≤ 𝔮 := by
  intro t ht
  by_contra htq
  apply hN
  intro x
  refine ⟨(p : T) ^ c * t, fun hm => ?_, Subtype.ext ((Submodule.coe_smul _ _).trans ((hI t ht x.1).trans Submodule.coe_zero.symm))⟩
  rcases Ideal.IsPrime.mem_or_mem inferInstance hm with h | h
  · exact hp (Ideal.IsPrime.mem_of_pow_mem inferInstance _ h)
  · exact htq h

theorem profinite_regular_of_isUnit {A Δ : Type} [CommRing A] [Monoid Δ] (M : ProfiniteCoefficientModule A Δ) (x : A) (hx : IsUnit x) : IsContinuouslyRegular M x := fun i =>
  ⟨i, fun v hv => by
    obtain ⟨y, rfl⟩ := hx
    have := (M.F i).smul_mem (↑y⁻¹ : A) hv
    rwa [smul_smul, Units.inv_mul, one_smul] at this⟩

end QuotientFinitenessRegularUnit
end Classicality
end
end
section

open ChangeOfWeight Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

set_option maxHeartbeats 1000000
noncomputable section
namespace Classicality
namespace UnitarySideAssembly

theorem uSide (hI : T.InteriorPrimeAndFibrePoints) (hDi : T.DichotomyUniform) (hFi : T.FibreSupportUniform) (hBC : T.TowerBaseRingChange) (hPO : T.PowOfE) (hBr : T.BrF)
    (hU : TwoVariableRingFacts.UFacts) : T.UnitaryGroupPart := by
  intro l _ E ϖ Γ 𝒢 σ Mo _ _ U R₀ _ _ _ 𝒳₀ P deg C 𝔞 𝒳 e f M a ζ ε hE hϖ h𝒳₀I hExt hbij h𝒳I hX0 hMono hdiag hdeg hζ hε
    Y₀ _ 𝒮 D D₀ u g S Pc Pw _ _ _ _ _ ρ₀ z₂ _ κ θ z s int hu hFA hFS hK1 hK2 hg hz₂ hSg hPc hPw hPq
  obtain ⟨hNo, hAd, hDom, hDVR, hAdO, ⟨ee, w, hl, he⟩, halg, hϖm, hsm, hYm, hskm, hYu, hsu, hGood, hw1, hw2, hw3, hw4, hw5,
    hr1, hr2, hr3, hf⟩ := hU l E ϖ hE hϖ
  obtain ⟨hfϖ, φ, f₀, hφf, hφX, hφX0⟩ := hf f hX0
  obtain ⟨h, v, huv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hu hϖ
  have hM0 := monoF_holds (PowerSeries (OE E)) (PS E 2) Γ 𝒢 σ Mo P (PowerSeries.C ϖ) deg C 𝔞 f a M []
    [MvPowerSeries.X 0, MvPowerSeries.X 1] (h + 1) (by rw [hfϖ]; exact hGood) hMono hdiag hdeg
    (by intro x hx; simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact hsm
        · exact hYm) (by rw [hfϖ]; exact hw1) (by rw [hfϖ]; exact hr1)
  have hM1 := monoF_holds (PowerSeries (OE E)) (PS E 2) Γ 𝒢 σ Mo P (PowerSeries.C ϖ) deg C 𝔞 f a M
    [MvPowerSeries.X 0, MvPowerSeries.X 1] [] (h + 1) (by rw [hfϖ]; exact hGood) hMono hdiag hdeg
    (by intro x hx; simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact hsm
        · exact hYm) (by rw [hfϖ]; exact hw2) (by rw [hfϖ]; exact hr2)
  have hM2 : ∀ k, 0 < k → _ := fun k hk => monoF_holds (PowerSeries (OE E)) (PS E 2) Γ 𝒢 σ Mo P (PowerSeries.C ϖ) deg C 𝔞 f a M
    [MvPowerSeries.X 0 - (l : PS E 2) ^ k] [MvPowerSeries.X 1] (h + 1) (by rw [hfϖ]; exact hGood) hMono hdiag hdeg
    (by intro x hx; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact hskm k hk
        · exact hYm) (by rw [hfϖ]; exact hw3 k hk) (by rw [hfϖ]; exact hr3 k hk)
  have hNilI : IsTopologicallyNilpotentOn 𝒳.I M := h𝒳I ▸ hM0.2.1
  have hBC1 := hBC twLaw_holds (OE E) Γ 𝒢 σ Y₀ U R₀ 𝒳₀ P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (PS E 2) 𝒳 e M hExt hbij hNilI
  have hBC2 := hBC twLaw_holds (OE E) Γ 𝒢 σ Y₀ U R₀ 𝒳₀ P IntegralDuality.InvariantDownwardFamily.all 𝒮 (PS E 2) 𝒳 e M hExt hbij hNilI
  have hBr1 := hBr (PS E 2) Γ 𝒢 σ Y₀ U (fun n => TensorExtensionRing (OE E) (PS E 2) (R₀ n)) 𝒳 P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp
  have hBr2 := hBr (PS E 2) Γ 𝒢 σ Y₀ U (fun n => TensorExtensionRing (OE E) (PS E 2) (R₀ n)) 𝒳 P IntegralDuality.InvariantDownwardFamily.all 𝒮
  have hBnd1 := hBr1.1 D (hBC1.1 D hFA)
  have hBnd2 := hBr2.1 D (hBC2.1 D hFS)
  let g' : ∀ n, MvPolynomial σ (TensorExtensionRing (OE E) (PS E 2) (R₀ n)) := cR σ fun n => TensorExtensionRing.inl (OE E) (PS E 2) (R₀ n) (g n)
  have hV1 : ∀ j < D₀, 𝒳.Van P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp j g' := fun j hj => hBr1.2 j _ (hBC1.2.1 j g (hK1 j hj))
  have hV2 : ∀ j > D₀, 𝒳.Van P IntegralDuality.InvariantDownwardFamily.all 𝒮 j g' := fun j hj => hBr2.2 j _ (hBC2.2.1 j g (hK2 j hj))
  have hg' : g' ∉ RingHom.ker (ζ.comp (piPolynomialAugmentation R₀ σ ε)) := fun hm => hg (by
    rw [RingHom.mem_ker, RingHom.comp_apply, TensorAugmentationScalars.polyAugmentation_const_inl] at hm; exact hm)
  have hl' : (l : ∀ n, MvPolynomial σ (TensorExtensionRing (OE E) (PS E 2) (R₀ n))) ∉ RingHom.ker (ζ.comp (piPolynomialAugmentation R₀ σ ε)) := fun hm => by
    rw [RingHom.mem_ker, map_natCast] at hm; exact Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero hm
  have hs' : 𝒳.al σ (MvPowerSeries.X 0 : PS E 2) ∈ RingHom.ker (ζ.comp (piPolynomialAugmentation R₀ σ ε)) := by
    rw [RingHom.mem_ker, RingHom.comp_apply, TensorAugmentationScalars.polyAugmentation_scalar_of_isExt R₀ σ 𝒳₀ 𝒳 e hExt, hζ, hε, MvPowerSeries.constantCoeff_X]; rfl
  have hPw1 := hPO (OE E) Γ 𝒢 σ Y₀ U R₀ 𝒳₀ P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (PowerSeries (OE E)) (PS E 1) (PS E 2) Mo φ 𝒳 e
    (PowerSeries.C ϖ) deg C 𝔞 f₀ M [MvPowerSeries.X 0] hExt hbij h𝒳I
    (by rw [show φ (PowerSeries.C (f₀ (PowerSeries.C ϖ))) = f (PowerSeries.C ϖ) from RingHom.congr_fun hφf _, hfϖ]; exact hGood)
    (by rw [hφf]; exact hMono)
  simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, hφX0, hφX] at hPw1
  obtain ⟨Sp, hS1, hS2, -, hPow⟩ := hPw1
  have hR₀ : ∀ n, MvPolynomial.X a ∈ Sp n ∧ g' n ∈ Sp n ∧ ∀ o, 𝒳.al σ (algebraMap (OE E) (PS E 2) o) n ∈ Sp n := fun n =>
    ⟨TensorAugmentationScalars.polyInl_X (O := OE E) (A := PS E 2) R₀ σ a n ▸ hS1 _ n, by
      have := hS1 (cR σ g) n; rw [TensorAugmentationScalars.polyInl_const (O := OE E) (A := PS E 2)] at this; exact this, fun o => by
      rw [← φ.commutes, PowerSeries.algebraMap_apply]; exact hS2 _ n⟩
  have hCu : (MvPowerSeries.C u : PS E 2) = algebraMap (OE E) (PS E 2) (ϖ ^ h * ↑v) := by rw [halg, huv, mul_comm]
  have hθ : 𝒳.th a (algebraMap (OE E) (PS E 2) (ϖ ^ h * ↑v) * (1 + MvPowerSeries.X 1)) = θ := by rw [← hCu]
  have hmem : ∀ x ∈ algebraMap (OE E) (PS E 2) ϖ :: MvPowerSeries.X 0 :: MvPowerSeries.X 1 ::
      [MvPowerSeries.X 0, MvPowerSeries.X 1], x ∈ maximalIdeal (PS E 2) := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · rw [halg]; exact hϖm
    · exact hsm
    · exact hYm
    · exact hsm
    · exact hYm
  have hRs : IsContinuouslyRegular M (MvPowerSeries.X 0 : PS E 2) := hM0.2.2 _ hsm hw5
  have hRsj : ∀ j : ℕ, IsContinuouslyRegular M (MvPowerSeries.X 0 - (l : PS E 2) ^ j) := fun j => by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [pow_zero]; exact QuotientFinitenessRegularUnit.profinite_regular_of_isUnit M _ hsu
    · exact hM0.2.2 _ (hskm j hj) (hw4 j)
  have hFil1 : CompactnessFiltrationData P a (algebraMap (OE E) (PS E 2) ϖ) (h + 1) [MvPowerSeries.X 0, MvPowerSeries.X 1] M := by
    have := hM0.1; rw [hfϖ, ← halg] at this; exact this
  have hFil2 : CompactnessFiltrationData P a (algebraMap (OE E) (PS E 2) ϖ) (h + 1) []
      (filteredQuotientSMul (filteredQuotientSMul M (MvPowerSeries.X 0)) (MvPowerSeries.X 1)) := by
    have := hM1.1; rw [hfϖ, ← halg] at this; exact this
  have : (RingHom.ker (ζ.comp (piPolynomialAugmentation R₀ σ ε))).IsPrime := RingHom.ker_isPrime _
  have hInt := hI (twOf_holds towerLongExactSequence_holds twLaw_holds) towerLongExactSequence_holds twLaw_holds twDep_holds
    (twFin_holds towerLongExactSequence_holds twLaw_holds twDep_holds) towerNakayama_holds finM_holds regM_holds regTw_holds jordan_statement_holds hDi hFi
    UniformNakayamaProof.nakayamaUniform_holds (PS E 2) Γ 𝒢 σ Y₀ (OE E) U (fun n => TensorExtensionRing (OE E) (PS E 2) (R₀ n)) 𝒳 P 𝒮 D D₀ (h + 1) h ee l M a ϖ v w
    (MvPowerSeries.X 0) (MvPowerSeries.X 1) [MvPowerSeries.X 0, MvPowerSeries.X 1] g' Sp (RingHom.ker (ζ.comp (piPolynomialAugmentation R₀ σ ε)))
    S Pc Pw ρ₀ z₂ κ
  rw [hθ] at hInt
  obtain ⟨hFinU, 𝔮, h𝔮p, h𝔮z, hs𝔮, hnz𝔮, hev⟩ := hInt hBnd1 hBnd2 hϖ (Nat.lt_succ_self h) hl he hmem (le_of_eq h𝒳I)
    hM0.2.1 hRs hRsj hFil1 hFil2 hPow hR₀ hV1 hV2 hg' hl' hs' hz₂ hSg hPc hPw hPq
  refine ⟨fun k hk => ?_, 𝔮, h𝔮p, h𝔮z, hs𝔮, ?_, hev⟩
  · let vA : (PS E 2)ˣ := Units.map (MvPowerSeries.C : OE E →+* PS E 2).toMonoidHom v * hYu.unit
    let wA : (PS E 2)ˣ := Units.map (MvPowerSeries.C : OE E →+* PS E 2).toMonoidHom w
    have hlA : ((l : ℕ) : PS E 2) = (MvPowerSeries.C ϖ : PS E 2) ^ ee * (wA : PS E 2) := by
      rw [← map_natCast (MvPowerSeries.C : OE E →+* PS E 2) l, hl, map_mul, map_pow]; rfl
    have hθ2 : 𝒳.th a ((MvPowerSeries.C ϖ : PS E 2) ^ h * (vA : PS E 2)) = θ := by
      show 𝒳.th a _ = 𝒳.th a (MvPowerSeries.C u * (1 + MvPowerSeries.X 1))
      congr 1
      show (MvPowerSeries.C ϖ : PS E 2) ^ h * (MvPowerSeries.C (v : OE E) * (1 + MvPowerSeries.X 1)) = _
      rw [huv, map_mul, map_pow]; ring
    have hFM := finM_holds (twOf_holds towerLongExactSequence_holds twLaw_holds) towerLongExactSequence_holds twLaw_holds
      (twFin_holds towerLongExactSequence_holds twLaw_holds twDep_holds) towerNakayama_holds twDep_holds (PS E 2) Γ 𝒢 σ Y₀ U
      (fun n => TensorExtensionRing (OE E) (PS E 2) (R₀ n)) 𝒳 P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp D hBnd1 (filteredQuotientSMul M (MvPowerSeries.X 0 - (l : PS E 2) ^ k)) a
      (MvPowerSeries.C ϖ) vA wA (h + 1) h ee l [MvPowerSeries.X 1] (Nat.lt_succ_self h) hlA he hϖm
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rw [hx]; exact hYm) (le_of_eq h𝒳I) (hM2 k hk).2.1
      (by have := (hM2 k hk).1; rw [hfϖ] at this; exact this)
    rw [hθ2] at hFM
    exact hFM.1 (D₀ + 1)
  · obtain ⟨I, c, hIf, hIk, -⟩ := finiteQuotient_holds (PS E 2) (∀ n, MvPolynomial σ (TensorExtensionRing (OE E) (PS E 2) (R₀ n))) _ (𝒳.al σ) l hFinU
    exact QuotientFinitenessRegularUnit.quot_finite (𝒳.al σ) I 𝔮 (QuotientFinitenessRegularUnit.le_of_kill _ 𝔮 l c (fun hq => hl' (h𝔮z hq)) I hIk hnz𝔮) hIf

end UnitarySideAssembly
end Classicality
end
end
section

noncomputable section
namespace Classicality

theorem pSide_holds : T.SiegelStratumAtPrime := SiegelStratumExactSequence.pSide

theorem uSide_holds (hI : T.InteriorPrimeAndFibrePoints) (hDi : T.DichotomyUniform) (hFi : T.FibreSupportUniform) (hBC : T.TowerBaseRingChange) (hPO : T.PowOfE) (hBr : T.BrF)
    (hU : TwoVariableRingFacts.UFacts) : T.UnitaryGroupPart :=
  UnitarySideAssembly.uSide hI hDi hFi hBC hPO hBr hU

end Classicality

end
end
