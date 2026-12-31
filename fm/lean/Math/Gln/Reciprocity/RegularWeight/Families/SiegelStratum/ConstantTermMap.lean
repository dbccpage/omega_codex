import Gln.Reciprocity.RegularWeight.Families.PatchedFunctor.Defs
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.TorsionAndRegularity
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.CoefficientMaps
import Gln.Reciprocity.RegularWeight.Families.PatchedFunctor.PassageToFibre
import Gln.Reciprocity.RegularWeight.Families.PatchedFunctor.RegularSequences
import Gln.Reciprocity.RegularWeight.Families.CoefficientRings.SemilinearMaps
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.AdditiveEquivalences
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.AdditiveMaps
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.TorsionPoints
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.LongExactSequences
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace ConstantTermLimitSupport

theorem finiteUpTo_of_surjective {S A M N : Type} [CommRing S] [CommRing A] [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
    (α : A →+* S) (p : ℕ) (f : M →ₗ[S] N) (hf : Function.Surjective f) (h : IsFiniteUpToPower α p M) : IsFiniteUpToPower α p N := by
  obtain ⟨c, r, y, hy⟩ := h
  refine ⟨c, r, fun k => f (y k), fun x => ?_⟩
  obtain ⟨x, rfl⟩ := hf x
  obtain ⟨a, ha⟩ := hy x
  refine ⟨a, ?_⟩
  rw [← map_smul, ha, map_sum]
  simp only [map_smul]

theorem powerSeriesSupport_of_limit (hLim : PowerSeriesTowerLimit.Lim) : Classicality.T.PowerSeriesTowerSupport := by
  intro hLaw _hDep hNak R _ U A _ _ α R₀ T T₀ Y w p q _hTB _hT0B hSpl
  obtain ⟨E, hlin, _hsh, hinj, hE0, hs⟩ := hLim R U R₀ T T₀ Y w q
  have hsurj : Function.Surjective (w.e0.lm U q) := hs
  refine ⟨hsurj, fun z hz hpz hYz hFin => ⟨fun h0 y => ?_, fun h0 => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := hsurj y
    obtain ⟨b, hb, hbx⟩ := h0 x
    exact ⟨b, hb, by rw [← map_smul, hbx, map_zero]⟩
  · have hY0 : ∀ y : T₀.L U q, Y • y = 0 := fun y => (hLaw R U).2.2.2.1 T₀ q Y (VariableChangeKernelCokernel.kil_of_pow w q) y
    have hN := hNak A _ α p z hpz (T₀.L U q) (finiteUpTo_of_surjective α p _ hsurj hFin)
    obtain ⟨b, hb, hbk⟩ := hN.1 h0
    obtain ⟨b₀, hb₀, hk0⟩ := VariableChangeKernelCokernel.killPart z Y {c | ∀ n, c n ∈ R₀ n} E hlin hinj hY0 hYz hSpl b hb hbk
    exact fun x => ⟨b₀, hb₀, hk0 x⟩

end ConstantTermLimitSupport

end Classicality
end
end
section

namespace Classicality
theorem powerSeriesSupport_holds : Classicality.T.PowerSeriesTowerSupport := ConstantTermLimitSupport.powerSeriesSupport_of_limit PowerSeriesLimitStructure.lim
theorem fibNz_holds : Classicality.T.FibNz := FibreNonvanishingInduction.fibNz
theorem patchedFunctorToTowerLimit_holds : Classicality.T.PatchedFunctorToTowerLimit := LocalVanishingOccurrence.patchedFunctorToTowerLimit_of ConeLimitIsoProof.klIso
end Classicality

end
section

open ChangeOfWeight Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace PowerSeriesSpecialization
open AugmentationExtension

theorem algHom_pow_mul_C_mul_one_add_X {l : ℕ} [Fact l.Prime] {E : Cf l} (g : PS E 3 →ₐ[OE E] PS E 2) (gX : g (MvPowerSeries.X 1) = MvPowerSeries.X 1)
    (ϖ v c₀ : OE E) (h : ℕ) : g ((MvPowerSeries.C ϖ : PS E 3) ^ h * MvPowerSeries.C v * MvPowerSeries.C c₀ * (1 + MvPowerSeries.X 1)) =
      MvPowerSeries.C (ϖ ^ h * v * c₀) * (1 + MvPowerSeries.X 1) := by
  have hgC : ∀ o : OE E, g (MvPowerSeries.C o) = MvPowerSeries.C o := fun o => by
    have := g.commutes o
    simpa [MvPowerSeries.algebraMap_apply] using this
  simp only [map_mul, map_pow, map_add, map_one, gX, hgC]

theorem last (hBC : T.TowerBaseRingChange) {l : ℕ} [Fact l.Prime] {E : Cf l} {Γ 𝒢 σ Y₀ : Type} [Group Γ] [Group 𝒢] [MulAction Γ Y₀]
    {U : Ultrafilter ℕ} {R₀ : ℕ → Type} [∀ n, CommRing (R₀ n)] [∀ n, Algebra (OE E) (R₀ n)] {𝒳₀ : PrimeToPFunctor (OE E) Γ U R₀}
    {P : HeckeMonoidDatum Γ 𝒢 σ} {𝒳A : PrimeToPFunctor (PS E 3) Γ U fun n => TensorExtensionRing (OE E) (PS E 3) (R₀ n)} {eA} (hextA : IsExt 𝒳₀ 𝒳A eA)
    (hbijA : ∀ n X, Function.Bijective (eA n X)) {𝒳 : PrimeToPFunctor (PS E 2) Γ U fun n => TensorExtensionRing (OE E) (PS E 2) (R₀ n)} {e}
    (hext : IsExt 𝒳₀ 𝒳 e) (hbij : ∀ n X, Function.Bijective (e n X)) (g : PS E 3 →ₐ[OE E] PS E 2) (sg : Function.Surjective g)
    (gX : g (MvPowerSeries.X 1) = MvPowerSeries.X 1) (ε : PS E 2 →ₐ[OE E] OE E) (ε₃ : PS E 3 →ₐ[OE E] OE E) (hεg : ε.comp g = ε₃)
    (N : ProfiniteCoefficientModule (PS E 3) P.Δ) (M : ProfiniteCoefficientModule (PS E 2) P.Δ) (nN : IsTopologicallyNilpotentOn 𝒳A.I N) (nM : IsTopologicallyNilpotentOn 𝒳.I M) (sY : IsSemilinearlyEquiv (g : PS E 3 →+* PS E 2) N M)
    (ζ : (∀ n, MvPolynomial σ (R₀ n)) →+* Ql l) (a : σ) (ϖ : OE E) (h q : ℕ) (v c₀ η : OE E) (Z : ∀ n, MvPolynomial σ (R₀ n))
    (hW : ¬ ZeroAt (RingHom.ker (ζ.comp (piPolynomialAugmentation R₀ σ ε₃))) (((𝒳A.cy (Y := Y₀) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp N).cone
      (𝒳A.al σ (MvPowerSeries.C η) * ((fun _ => MvPolynomial.X a) * piPolynomialInclusion (O := OE E) R₀ σ (PS E 3) Z -
        𝒳A.al σ ((MvPowerSeries.C ϖ : PS E 3) ^ h * MvPowerSeries.C v * MvPowerSeries.C c₀ * (1 + MvPowerSeries.X 1))))).L U q)) :
    ¬ ZeroAt (RingHom.ker (ζ.comp (piPolynomialAugmentation R₀ σ ε))) (((𝒳.cy (Y := Y₀) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M).cone
      (𝒳.al σ (MvPowerSeries.C η) * ((fun _ => MvPolynomial.X a) * piPolynomialInclusion R₀ σ (PS E 2) Z -
        𝒳.al σ (MvPowerSeries.C (ϖ ^ h * v * c₀) * (1 + MvPowerSeries.X 1))))).L U q) := by
  have hgC : g (MvPowerSeries.C η) = MvPowerSeries.C η := by
    have := g.commutes η
    simpa [MvPowerSeries.algebraMap_apply] using this
  obtain ⟨θA, hθA⟩ : ∃ t, t = 𝒳A.al σ (MvPowerSeries.C η) * ((fun _ => MvPolynomial.X a) * piPolynomialInclusion (O := OE E) R₀ σ (PS E 3) Z -
      𝒳A.al σ ((MvPowerSeries.C ϖ : PS E 3) ^ h * MvPowerSeries.C v * MvPowerSeries.C c₀ * (1 + MvPowerSeries.X 1))) := ⟨_, rfl⟩
  rw [← hθA] at hW
  obtain ⟨EY, hEY⟩ := (hBC twLaw_holds (OE E) Γ 𝒢 σ Y₀ U R₀ 𝒳₀ P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (PS E 3) 𝒳A eA N hextA hbijA nN).2.2.1
    (PS E 2) g 𝒳 e M hext hbij nM sY θA q
  have hθ2 : chB R₀ σ g θA = 𝒳.al σ (MvPowerSeries.C η) * ((fun _ => MvPolynomial.X a) * piPolynomialInclusion R₀ σ (PS E 2) Z -
        𝒳.al σ (MvPowerSeries.C (ϖ ^ h * v * c₀) * (1 + MvPowerSeries.X 1))) := by
    rw [hθA, map_mul, map_sub, map_mul, polyCoeffChange_X, polyCoeffChange_polyInl, polyCoeffChange_scalar hextA hext, polyCoeffChange_scalar hextA hext, algHom_pow_mul_C_mul_one_add_X g gX, hgC]
  have hzc : (RingHom.ker (ζ.comp (piPolynomialAugmentation R₀ σ ε))).comap (chB R₀ σ g) = RingHom.ker (ζ.comp (piPolynomialAugmentation R₀ σ ε₃)) := by
    rw [RingHom.comap_ker]
    congr 1
    exact RingHom.ext fun b => by simp only [RingHom.comp_apply, polyAugmentation_polyCoeffChange, hεg]
  intro hz'
  have := zeroAt_pull (chB R₀ σ g) EY hEY _ (polyCoeffChange_surjective g sg) (by rw [hθ2]; exact hz')
  rw [hzc] at this
  exact hW this

end PowerSeriesSpecialization
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory Filter
open scoped Classical

noncomputable section
namespace Classicality
namespace DegreeShiftVanishing
open VanishingShiftDefs KillingAlongLongExactSequence VanishingShiftInduction

theorem vShiftM_of (hCy : InducedCochainExact) (hCt : OneRelationShortExact) (hB : NoRelationShortExact) : ChangeOfWeight.T.VShiftM := by
  intro A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒞 ℰ P 𝒜 ℬ ι _ M δ Pl V g q hE hSV hC j hj i
  have hEF : ∀ n, ℰ.F n = QuotientByRelations (𝒞.F n) (δ n) (Pl n) ↑(Finset.univ : Finset ι) := fun n => by
    rw [hE.F n, Finset.coe_univ]; unfold QuotientByRelations relationIdealOn NormFunctor.diamondEliminationIdeal; rw [Set.image_univ]
  have tr : ∀ n i j (r : MvPolynomial σ (R n)),
      KillsCohomology (FiniteModuleComplex P 𝒜 ℬ (V.q i) (QuotientByRelations (𝒞.F n) (δ n) (Pl n) ↑(Finset.univ : Finset ι))) j r →
      ∀ x : ComplexCohomology ((((ℰ.tw P V).cy 𝒜 ℬ)).X n i) j, r • x = 0 := by
    intro n i j r h
    show ∀ x : ComplexCohomology (cyC 𝒜 ℬ (indRep P (ℰ.F n) (V.q i))) j, r • x = 0
    rw [hEF n]; exact h
  have hall : ∀ᶠ n in (U : Filter ℕ), ∀ k ∈ Finset.range q,
      ∀ x : ComplexCohomology ((((𝒞.tw P V).cy 𝒜 ℬ)).X n i) k, g n • x = 0 :=
    (eventually_all_finset _).2 fun k hk => hC k (Finset.mem_range.1 hk) i
  filter_upwards [hall] with n hn
  have := upCore (P := P) (𝒜 := 𝒜) (ℬ := ℬ) (Mi := V.q i) hCy hCt hB (hE.ct n) (q := q)
    (r := g n) (fun k hk x => hn k (Finset.mem_range.2 hk) x) Finset.univ j hj
  rw [Finset.card_univ] at this
  rw [Pi.pow_apply]
  exact tr n i j _ (kilC_pow_of_le this (Nat.pow_le_pow_left (Nat.le_succ q) _))

end DegreeShiftVanishing
end Classicality
end
end
section

noncomputable section
namespace Classicality

theorem vShiftM_holds (hCy : VanishingShiftDefs.InducedCochainExact) : ChangeOfWeight.T.VShiftM :=
  DegreeShiftVanishing.vShiftM_of hCy OneRelationExactSequence.oneRelationShortExact_holds NoRelationExactSequence.noRelationShortExact_holds

end Classicality

end
end
