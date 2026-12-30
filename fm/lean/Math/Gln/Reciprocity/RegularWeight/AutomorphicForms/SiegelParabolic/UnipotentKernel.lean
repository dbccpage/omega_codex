import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.OrbitDecomposition
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.EquivariantCochains.ProductShapiro
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriBruhat.OrbitDecomposition
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.LatticeRestriction
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.SplitPolynomialNorms
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.KernelMaps
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.EquivariantCochainMaps
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.LatticeAndUnipotentPowers
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryLevels.ValuationKernelBounds
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryLevels.RestrictionOfLevel
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryLevels.ProjectionAndSection
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.AdelicIwasawa
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CohomologyBounds.FiveLemma
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SiegelParabolic.OccurrenceIdealTransfer
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryLevels.CharacterTwist
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriBruhat.LeviWeylGroup
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryLevels.LeviSectionComponents
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriBruhat.UnipotentLeftInvariance
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.LeviDoubleCosets
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.InducedModules.LevelChangedAtSplitPlaces
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriBruhat.MonomialMatrices
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriBruhat.RepresentativeTransport
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.OperatorProducts
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShiftingUnramified.Main
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriBruhat.ParabolicRepresentatives
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.GeneralLemmas
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryLevels.LevelMapAlgebra
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriBruhat.DiagonalElements
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriBruhat.AdelicSatakeComponents
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriBruhat.RightTranslationCongruences
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.LeviProjection
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.PatchedCohomology.DiagonalUnitDecomposition
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Annihilators.LevelAnnihilation
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.CosetSums.IwahoriBernsteinCommutation
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.DoubleCosetOperators
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.ResiduesOfRoots
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.SiegelStratum.Towers
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.SiegelStratum.UnitaryStratum
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.InducedModules.UnitaryInduction
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CohomologyVanishing.TopDegree
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.PatchedCohomology.LevelRingSplitting
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.PatchedCohomology.VariableExtension
section

open CategoryTheory

namespace Classicality
namespace LatticeRestrictionKernel
theorem latRes_app (hL : Classicality.LatticeRestrictionStatements.LatRes) {Γ Λ : Type} [Group Γ] [CommRing Λ] (l : ℕ) (Λ₀ Λ₁ : Subgroup Γ) (hle : Λ₀ ≤ Λ₁)
    (a : Rep.{0} Λ Λ₁) (h : FunctionDecompositionStatements.LatticeRestrictionHypotheses Λ l Λ₀ Λ₁ a) (b : ℕ) :
    Function.Bijective (groupCohomology.map (Subgroup.inclusion hle) (𝟙 (Rep.res (Subgroup.inclusion hle) a)) b).hom := by
  obtain ⟨k, R, y, hp, hk, hy, ht, hlat, hco, hfin, hN⟩ := h
  exact hL Γ Λ l k R Λ₀ Λ₁ hle y a hp hk hy ht hlat hco hfin hN b

set_option maxHeartbeats 1000000 in
theorem unipotentKernel_of_shapiro_decomposition (hP : FunctionDecompositionStatements.ProductShapiro) (hF : FunctionDecompositionStatements.FunDec) (hL : Classicality.LatticeRestrictionStatements.LatRes) : IntegralDuality.KilledModuleQuasiIsoStatements.BijectiveOnAnnihilatedModules := by
  intro _ L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 h0 hU hLoc hD hUU hGL hLC hix
    O' A Z₁ σ _ _ _ _ _ b J h η c Pk₁ Pk₀ τC τ P hZ hη hl hK hAt hI n a f ha hf j
  obtain ⟨Λc, X, _, Λ₀, Λ₁, hle, ax, E₁, E₀, hC, hLat⟩ :=
    hF L l q U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E Lc pv κ 𝒢 h0 hU hLoc hD hUU hGL hLC hix
      O' A Z₁ σ b J h η c Pk₁ Pk₀ τC τ P hZ hη hl hK hAt hI n a f ha hf
  exact hP _ Λc _ X _ _ _ Λ₀ Λ₁ hle ax E₁ E₀ hC (fun x b' => latRes_app hL l (Λ₀ x) (Λ₁ x) (hle x) (ax x) (hLat x) b') j
end LatticeRestrictionKernel

theorem unipotentKernel_holds (hI : OrbitFunctionStatements.IndFnC) (hL : Classicality.LatticeRestrictionStatements.LatRes) : IntegralDuality.KilledModuleQuasiIsoStatements.BijectiveOnAnnihilatedModules :=
  LatticeRestrictionKernel.unipotentKernel_of_shapiro_decomposition IntegralDuality.piShap (FunctionDecompositionAssembly.funDec_of IntegralDuality.orbDec_of IntegralDuality.orbHypC_of hI) hL
end Classicality
end
section

open NumberField
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ siegel)

noncomputable section
namespace Classicality
namespace SiegelZigzagAssembly
theorem zigzag_of_pieces {A Γ Γ' 𝒢 σ Y' : Type} [CommRing A] [Group Γ] [Group Γ'] [Group 𝒢] [MulAction Γ' Y'] {U : Ultrafilter ℕ}
    {R R' : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)] (φ : Γ' →* Γ) (𝒳 : PrimeToPFunctor A Γ U R) (𝒴 : PrimeToPFunctor A Γ' U R')
    (ρ : ∀ n, R n →+* R' n) (P : HeckeMonoidDatum Γ 𝒢 σ) (ℬ' : IntegralDuality.InvariantDownwardFamily Γ' Y') (𝒳' 𝒳₀ 𝒳₁ : PrimeToPFunctor A Γ' U R) (h𝒳 : 𝒳' = 𝒳.inf φ)
    (τ : ∀ n X, ((𝒳'.F n).obj X).V →+ ((𝒳₀.F n).obj X).V) (τ' : ∀ n X, ((𝒳₀.F n).obj X).V →+ ((𝒳'.F n).obj X).V)
    (ι : ∀ n X, ((𝒳₁.F n).obj X).V →+ ((𝒳₀.F n).obj X).V) (r : ∀ n X, ((𝒳₁.F n).obj X).V →+ ((𝒴.F n).obj X).V)
    (h₀ : 𝒳₀.s = 𝒳.s ∧ 𝒳₀.I = 𝒳.I ∧ 𝒳₀.κ = 𝒳.κ) (h₁ : 𝒳₁.s = 𝒳.s ∧ 𝒳₁.I = 𝒳.I ∧ 𝒳₁.κ = 𝒳.κ)
    (hy : 𝒴.I = 𝒳.I ∧ 𝒴.κ = 𝒳.κ ∧ ∀ n a, 𝒴.s n a = ρ n (𝒳.s n a))
    (hτ : SemilinearNatMap 𝒳' 𝒳₀ (fun _ => Eq) τ) (hτ' : SemilinearNatMap 𝒳₀ 𝒳' (fun _ => Eq) τ') (hid : ∀ n X v, τ n X (τ' n X v) = v)
    (hι : SemilinearNatMap 𝒳₁ 𝒳₀ (fun _ => Eq) ι) (hq : IsQuasiIsoOnFiniteModules ι (P.comapGlobalGroup φ) IntegralDuality.InvariantDownwardFamily.all ℬ')
    (hq' : IsQuasiIsoOnFiniteModules (Y := Y') ι (P.comapGlobalGroup φ) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp)
    (hr : SemilinearNatMap 𝒳₁ 𝒴 (fun n x y => y = ρ n x) r) (hb : IsBijectiveOnFiniteModules r) : SiegelZigzag₂ φ 𝒳 𝒴 ρ P ℬ' := by
  subst h𝒳
  exact ⟨𝒳₀, 𝒳₁, τ, τ', ι, r, h₀, h₁, hy, hτ, hτ', hid, hι, hq, hq', hr, hb⟩
end SiegelZigzagAssembly

open IntertwiningNaturality SiegelActionKernel SiegelZigzagAssembly in
theorem siegelZigzagOfParts_holds : T.SiegelZigzagOfParts := by
  intro hKM hPR hQgl hZ1 hRM hFive hDesc hQU
  intro _ L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    O' A σ _ _ _ J h h₂' η η₂ c c₂ Pkt Pk₂ ρ ρW P hPk hEqv hη hη₂ hl hRho hRhoW hRhoP hAtU
  have hm : 0 < 2 * Rank.r := Nat.mul_pos two_pos h₁
  have hg := good_of 𝒬t J hm hPk.1
  obtain ⟨S₀, -, hShp⟩ := h₇.shp
  have hQ := hQgl.2 L l q U Λ Jt S S₀ hShp fun n => ⟨h₅.inj n, h₅.off n⟩
  have hT0 := (hQ.2.1 𝒬t twistedPlaceIndex h₅).2
  haveI := hQ.2.2.2
  obtain ⟨Pk0⟩ := hPk.2 (2 * Rank.r) (hU l S Jt) (siegel L) (OpenSiegelOrbit (hU l S Jt)) 𝒬t c hm hT0 hEqv
  obtain ⟨Z₁, i₁, i₂, b, hZ, hSC, hT1⟩ := hZ1 L l q U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E Lc pv κ 𝒢 h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  obtain ⟨Pk1⟩ := hPk.2 (2 * Rank.r) (hU l S Jt) (siegel L) Z₁ 𝒬t c hm hT1 hEqv
  letI := siegelLeftAction (hU l S Jt)
  obtain ⟨Pkt', hDt, -⟩ := hPR O' A (UUq L) L (hU l S Jt) (AdelicUnitaryBiSet (hU l S Jt)) l q _ h U Λ 𝒬t J η c Pkt (siegel L)
    (siegel L).subtype fun _ _ => rfl
  have hS : ∀ (γ : siegel L) (z : AdelicUnitaryBiSet (hU l S Jt)), ofUnitarySynonym _ (γ • z) = rationalToAdelicUnitary₂ L γ.1 * ofUnitarySynonym _ z := fun _ _ => rfl
  obtain ⟨τC, τ, hK⟩ := hKM hDesc O' A (siegel L) L _ _ l q _ h U Λ 𝒬t J η c Pkt' (hU l S Jt) (OpenSiegelOrbit _) 𝒬t Pk0 (kRes _) hm
    (isEquivariantKernel_kRes _ 𝒬t hS)
  obtain ⟨τC', τ', hK'⟩ := hKM hDesc O' A (siegel L) L _ _ l q _ h U Λ 𝒬t J η c Pk0 (hU l S Jt) (AdelicUnitaryBiSet _) 𝒬t Pkt' (kExt _) hm
    (isEquivariantKernel_extension _ 𝒬t hS)
  obtain ⟨ιC, ι, hKι⟩ := hKM hDesc O' A (siegel L) L _ _ l q _ h U Λ 𝒬t J η c Pk1 (hU l S Jt) (OpenSiegelOrbit _) 𝒬t Pk0
    (fun z => {b z}) hm (isEquivariantKernel_siegel_singleton hZ 𝒬t)
  obtain ⟨hq, hq'⟩ := hQU L l q U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E Lc pv κ 𝒢 h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ O' A Z₁ σ b J h η c Pk1 Pk0
    ιC ι P hZ hη hl hKι hAtU
  obtain ⟨r, hr, hb⟩ := hRM hFive hDesc L l q U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E Lc pv κ 𝒢 h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ O' A Z₁ b J h h₂'
    η η₂ c c₂ Pk1 Pk₂ ρ ρW hZ hη hη₂ hl hPk.1 hRho hRhoW hRhoP
  refine zigzag_of_pieces _ _ _ _ _ _ Pkt'.𝒟 Pk0.𝒟 Pk1.𝒟 hDt τ τ' ι r
    ⟨cochainPackage_s_eq_s Pk0 Pkt, (cochainPackage_ideal_eq_J Pk0).trans (cochainPackage_ideal_eq_J Pkt).symm, (cochainPackage_kappa_eq Pk0).trans (cochainPackage_kappa_eq Pkt).symm⟩
    ⟨cochainPackage_s_eq_s Pk1 Pkt, (cochainPackage_ideal_eq_J Pk1).trans (cochainPackage_ideal_eq_J Pkt).symm, (cochainPackage_kappa_eq Pk1).trans (cochainPackage_kappa_eq Pkt).symm⟩ ⟨?_, ?_, ?_⟩
    (snat_eq_of_isIntertwined_self hK.nat (intertwines_self_of_isKernelInducedMap hK (op_res _ 𝒬t))) (snat_eq_of_isIntertwined_self hK'.nat (intertwines_self_of_isKernelInducedMap hK' (op_ext _ 𝒬t)))
    (comp_id hg hK hK' fun V _ f z => res_ext _ f z) (snat_eq_of_isIntertwined_self hKι.nat (intertwines_self_of_isKernelInducedMap hKι (KernelOperatorLinearity.kerOp hZ 𝒬t))) hq hq' hr hb
  · exact (cochainPackage_ideal_eq_J Pk₂).trans (cochainPackage_ideal_eq_J Pkt).symm
  · exact (cochainPackage_kappa_eq Pk₂).trans (h₄.κ.trans (cochainPackage_kappa_eq Pkt).symm)
  · intro n a
    refine Subtype.ext ?_
    show InvariantRing.val _ _ (Pk₂.𝒟.s n a) = InvariantRing.val _ _ (ρW n (Pkt.𝒟.s n a))
    rw [hRhoW, val_s, val_s, hRho.o]
end Classicality
end
end
section

namespace Classicality
namespace SiegelCochainTowers
theorem upB_of (hC : SectionRestrictionMapDefs.RmC) (hT : IntegralDuality.SiegelRestrictionAgreement) (hI : OrbitFunctionStatements.IndFnC) : T.UpB :=
  T.upBOf_holds IntegralDuality.generalLinearCohomologyBounds_holds IntegralDuality.valuationKernelBounds_holds nuEx_holds IntegralDuality.unitaryCohomologyBounds_holds
    (siegelZigzagOfParts_holds kerMap_holds packageRestriction_holds UnitaryCusps.qglEx IntegralDuality.existsUnipotentQuotient_holds (rMap_holds hC IntegralDuality.rmN (IntegralDuality.rmB_of_siegelIwasawaDecomposition hT IntegralDuality.siegelIwasawaDecomposition_holds)) five_holds desc_holds
      (unipotentAwayQuasiIso_holds (IntegralDuality.unipotentQuasiIsoKilled_of (unipotentKernel_holds hI latRes_holds)))) UnitaryCusps.globEx locIw_holds
end SiegelCochainTowers
end Classicality
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl IsLev)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
open Classicality Classicality.SectionRestrictionMapDefs Classicality.T
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace QuotientClassSums

section cls
variable {A R Γ : Type} [CommRing A] [CommRing R] [Group Γ]
theorem cls_add {E C' : ModuleCat.{0} A ⥤ Rep.{0} R Γ} {I : Ideal R} (hEF : E = C' ⋙ Classicality.idealQuotientRepFunctor I) (X : ModuleCat.{0} A)
    (hT : ((C'.obj X).V ⧸ (I • ⊤ : Submodule R (C'.obj X).V)) = (E.obj X).V) (x y : (C'.obj X).V) :
    cast hT (Submodule.Quotient.mk (x + y)) = cast hT (Submodule.Quotient.mk x) + cast hT (Submodule.Quotient.mk y) := by
  subst hEF; rfl
theorem cls_zero {E C' : ModuleCat.{0} A ⥤ Rep.{0} R Γ} {I : Ideal R} (hEF : E = C' ⋙ Classicality.idealQuotientRepFunctor I) (X : ModuleCat.{0} A)
    (hT : ((C'.obj X).V ⧸ (I • ⊤ : Submodule R (C'.obj X).V)) = (E.obj X).V) :
    cast hT (Submodule.Quotient.mk (0 : (C'.obj X).V)) = 0 := by
  subst hEF; rfl
end cls

section pk
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ} {ℋ : Type} [Group ℋ]
  {𝒬 : GlobalLevelData Λ m ℋ} {A : Type} [CommRing A] {J : Ideal A} {Γ : Type} [Group Γ]

theorem eliminationClass_sum {𝒞 ℰ : PrimeToPFunctor A Γ U (𝒬.R J)} {M : ℕ → ℕ} {P : ∀ n, PlaceRankIndex q m → 𝒬.R J n} (hE : IsElim 𝒞 ℰ M (𝒬.δ J) P) (n : ℕ)
    (X : ModuleCat.{0} A) {ι : Type} (s : Finset ι) (f : ι → ((𝒞.F n).obj X).V) :
    eliminationClass hE n X (∑ i ∈ s, f i) = ∑ i ∈ s, eliminationClass hE n X (f i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; unfold eliminationClass; exact cls_zero (hE.F n) X _
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    unfold eliminationClass; exact cls_add (hE.F n) X _ _ _

theorem good (𝒬 : GlobalLevelData Λ m ℋ) (J : Ideal A) (hm : 0 < m) (hκ : ∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) :
    Classicality.HeckeValueSums.Good 𝒬 J := ⟨hm, fun n => by
  have h1 : ((l ^ n : ℕ) : A ⧸ J ^ Λ.κ n) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (J ^ Λ.κ n)), Ideal.Quotient.eq_zero_iff_mem]
    push_cast
    rcases hκ n with h0 | h
    · rw [h0, pow_zero, Ideal.one_eq_top]; trivial
    · exact h
  show ((l ^ n : ℕ) : MvPolynomial (𝒬.I n) (A ⧸ J ^ Λ.κ n)) = 0
  rw [← map_natCast (MvPolynomial.C : (A ⧸ J ^ Λ.κ n) →+* _), h1, map_zero]⟩
end pk


end QuotientClassSums
end IntegralDuality
end
end
section

open ChangeOfWeight NumberField CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa siegel)
open NormFunctor (GQ MaximalCompactAtQ IwahoriPowerSubgroupPi permElementPi LvJ)
open Classicality Classicality.T Classicality.SectionRestrictionMapDefs
open IntegralDuality.PlaceTransportTheta (leviEmbedding leviWeylEmbedding)
open IntegralDuality.LeviWeylRepresentatives (IsMinimalLeviCosetReps)
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace IntegralDuality
namespace DoubleCosetSumValues

section
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l q : ℕ} [Fact l.Prime] {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
  {S : Finset (Pl L)} {Jt : AutomorphicCohomology.LocalLevelFamily L} {𝒬t : GlobalLevelData Λ (2 * Rank.r) (hU l S Jt)} {O' A Z₁ : Type} [CommRing O'] [CommRing A]
  [Algebra O' A] [MulAction (hU l S Jt) Z₁] [MulAction (siegel L) Z₁] {J : Ideal A} {h : ℕ} {η : Fin h → A}
  {c : ℕ → PlaceRankIndex q (2 * Rank.r) → Fin h → LaurentRingAtQ O' q (2 * Rank.r)}

theorem dcZ (n : ℕ) (c₀ : NormFunctor.WQ q (2 * Rank.r)) (Z : Finset (GQ (Λ.w n) (2 * Rank.r)))
    (hZ : (∀ z ∈ Z, ∃ c₁ ∈ IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n), ∃ c₂ ∈ IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n),
        z = c₁ * permElementPi c₀ * c₂) ∧
      ∀ k ∈ IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n), ∃! z, z ∈ Z ∧ z⁻¹ * (k * permElementPi c₀) ∈ IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n)) :
    (𝒬t.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n)) (permElementPi c₀) ((Z.val.map (𝒬t.D n).j)) :=
  ⟨Z, rfl, hZ.1, hZ.2⟩

theorem sum_smul_eliminationClass (Pk₁ : CochainPackage 𝒬t J (siegel L) Z₁ η c) (hg₁ : Classicality.HeckeValueSums.Good 𝒬t J) (n : ℕ) (X : ModuleCat.{0} A)
    (x₀ : ((Pk₁.𝒞.F n).obj X).V) (C' : Finset (NormFunctor.WQ q (2 * Rank.r)))
    (Z : NormFunctor.WQ q (2 * Rank.r) → Finset (GQ (Λ.w n) (2 * Rank.r)))
    (hZ : ∀ c₀ ∈ C', (𝒬t.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n)) (permElementPi c₀) ((Z c₀).val.map (𝒬t.D n).j)) :
    ∑ c₀ ∈ C', Pk₁.s n c₀ X (eliminationClass Pk₁.hE n X x₀) =
      eliminationClass Pk₁.hE n X (∑ c₀ ∈ C', Classicality.WeylValueOnFunctions.weylOperator₃ Pk₁.hC n X hg₁ c₀ x₀) := by
  rw [QuotientClassSums.eliminationClass_sum]
  exact Finset.sum_congr rfl fun c₀ hc => Pk₁.weylOperator₃ n c₀ X x₀ _ _ (hZ c₀ hc)
    (Classicality.WeylValueOnFunctions.wey_apply_eq_sum_translates Pk₁.hC n X hg₁ c₀ _ (hZ c₀ hc) x₀)

set_option maxHeartbeats 1000000 in
theorem eval_sum_weylValue (Pk₁ : CochainPackage 𝒬t J (siegel L) Z₁ η c) (hg₁ : Classicality.HeckeValueSums.Good 𝒬t J) (n : ℕ) (X : ModuleCat.{0} A)
    (x₀ : ((Pk₁.𝒞.F n).obj X).V) (C' : Finset (NormFunctor.WQ q (2 * Rank.r)))
    (Z : NormFunctor.WQ q (2 * Rank.r) → Finset (GQ (Λ.w n) (2 * Rank.r)))
    (hZ : ∀ c₀ ∈ C', (𝒬t.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n)) (permElementPi c₀) ((Z c₀).val.map (𝒬t.D n).j)) (z : Z₁) :
    Pk₁.e n X (∑ c₀ ∈ C', Classicality.WeylValueOnFunctions.weylOperator₃ Pk₁.hC n X hg₁ c₀ x₀) z =
      ∑ c₀ ∈ C', ∑ k ∈ Z c₀, Pk₁.e n X x₀ (((𝒬t.D n).j k)⁻¹ • z) := by
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun c₀ hc => ?_
  rw [Classicality.WeylValueOnFunctions.wey_apply_eq_sum_translates Pk₁.hC n X hg₁ c₀ _ (hZ c₀ hc) x₀, Multiset.map_map, Finset.sum_eq_multiset_sum]
  rfl

theorem bC (sA : GLa L Rank.r →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)) (prA : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) →* GLa L Rank.r) (b : OpenSiegelOrbit (hU l S Jt) → Z₁)
    (hZ : IsUnipotentQuotient _ prA Z₁ b) (g y : GLa L Rank.r) (k : hU l S Jt) (hk : (sA y).1 = k.1) :
    b (siegelSectionPoint sA (hU l S Jt) (g * y)) = k⁻¹ • b (siegelSectionPoint sA (hU l S Jt) g) := by
  rw [← hZ.right]
  congr 1
  apply Subtype.ext
  rw [ClassSurjectivity.sectionPoint_mul_fst, hk]
  show (sA g).1 * k.1 = (sA g).1 * (k⁻¹ : hU l S Jt).1⁻¹
  simp
end
end DoubleCosetSumValues
end IntegralDuality
end
end
section

open ChangeOfWeight NumberField CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa siegel)
open NormFunctor (GQ MaximalCompactAtQ IwahoriPowerSubgroupPi permElementPi LvJ)
open Classicality Classicality.T Classicality.SectionRestrictionMapDefs
open IntegralDuality.PlaceTransportTheta (leviEmbedding leviWeylEmbedding)
open IntegralDuality.LeviWeylRepresentatives (IsMinimalLeviCosetReps)
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace IntegralDuality

set_option maxHeartbeats 4000000 in
theorem t1L : T1L := by
  intro _ L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O' A Z₁ _ _ _ _ _ J h h₂ η η₂ c c₂ Pk₁ Pk₂ π sA prA b ρ rC τE τD
    hZ1 hPrS hsA hd hUd hGd hr hκ hRC hRE hτD n X hfin hη hη₂ v x₀ hv C Y₂ Z hC hY₂a hY₂b hZ g
  have hg₁ : Classicality.HeckeValueSums.Good 𝒬t J := QuotientClassSums.good 𝒬t J (by omega) hκ
  have hg₂ : Classicality.HeckeValueSums.Good 𝒬₂ J := QuotientClassSums.good 𝒬₂ J hr (by rw [hd.κ]; exact hκ)
  have hDc : ∀ c₀ ∈ LeviPermutationFactorization.PermutationSetPower C q,
      (𝒬t.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n)) (permElementPi c₀) ((Z c₀).val.map (𝒬t.D n).j) :=
    fun c₀ hc => DoubleCosetSumValues.dcZ n c₀ (Z c₀) (hZ c₀ hc)
  have hcomm : ∀ σ y, τE n X (Pk₁.s n (leviWeylEmbedding q Rank.r σ) X y) = Pk₂.s n σ X (τE n X y) := fun σ y => by
    obtain ⟨Y₂', hY₂'⟩ := NormFunctor.SphericalDoubleCosets₂.exists_doubleCoset_reps_of_finite (𝒬₂.D n) _ _ (Classicality.WeylValueOnFunctions.finite_iwahoriPower_quotient_cap n hg₂ (permElementPi σ))
    obtain ⟨Y₁, hY₁, hY⟩ := Classicality.LeviDoubleCosetTheorem.leviDoubleCosets_holds L l q U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ prA sA hPrS hsA hd hUd hGd n σ Y₂' hY₂'
    exact ClassSurjectivity.comm Pk₁ Pk₂ π sA prA b ρ rC τE hZ1 hRC hRE hd.κ hg₁ hg₂ n σ _ Y₂' Y₁ hY₂' hY₁ hY X y
  have hsplit : ∑ σ, Pk₁.s n σ X (eliminationClass Pk₁.hE n X x₀) =
      ∑ σ₂, Pk₁.s n (leviWeylEmbedding q Rank.r σ₂) X (∑ c₀ ∈ LeviPermutationFactorization.PermutationSetPower C q, Pk₁.s n c₀ X (eliminationClass Pk₁.hE n X x₀)) :=
    LeviPermutationFactorization.norm_split (fun w => Pk₁.s n w X) (fun w w' x => Pk₁.hD.s_mul n w w' X x) hC _
  have h2 : Pk₂.i n X (τD n X v) = ∑ σ₂, Pk₂.s n σ₂ X (eliminationClass Pk₂.hE n X
      (rC n X (∑ c₀ ∈ LeviPermutationFactorization.PermutationSetPower C q, Classicality.WeylValueOnFunctions.weylOperator₃ Pk₁.hC n X hg₁ c₀ x₀))) := by
    rw [hτD, hv, hsplit, DoubleCosetSumValues.sum_smul_eliminationClass Pk₁ hg₁ n X x₀ _ Z hDc, map_sum]
    exact Finset.sum_congr rfl fun σ _ => (hcomm σ _).trans (congrArg _ (hRE.cls n X _))
  rw [Pk₂.g_val n X hfin hη₂ (τD n X v) _ Y₂ hY₂a hY₂b h2 g]
  refine ClassSurjectivity.heq_sum (congrFun hd.κ n) Y₂.val _ _ fun y => ?_
  have hs : ((𝒬₂.D n).j y)⁻¹ • (show AdelicGLBiSet L Rank.r from g) = (show AdelicGLBiSet L Rank.r from g * (𝒬₂.D n).j y) := by
    show (g : GLa L Rank.r) * (MonoidHom.id _ ((𝒬₂.D n).j y)⁻¹)⁻¹ = g * (𝒬₂.D n).j y; simp
  rw [hs]
  refine (hRC.val n X _ (g * (𝒬₂.D n).j y)).trans (heq_of_eq ?_)
  rw [DoubleCosetSumValues.eval_sum_weylValue Pk₁ hg₁ n X x₀ _ Z hDc, DoubleCosetSumValues.bC sA prA b hZ1 g _ _
    (IntegralDuality.saJ L l q U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ prA sA hPrS hsA hd hUd hGd n y)]
  refine Finset.sum_congr rfl fun c₀ _ => Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul, map_mul, mul_inv_rev]
end IntegralDuality

end
end
section

open NumberField
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open NormFunctor (IwahoriPowerSubgroup permutationElement₂)
open TameTaylorWilesSystems (Kx Gv)
open TameTaylorWilesSystems.ParahoricHeckeTheory (ParahoricUnitGroup)
open NormFunctor.MonomialFactorization (IwahoriPowerDiagonalSubgroup)
open Classicality (AuxiliaryLocalData IsDbl)
open IntegralDuality.UnitaryBlockComponents (blk Nup)
open IntegralDuality.PlaceTransportTheta (trP thH cPc)
open IntegralDuality.LeviWeylRepresentatives (IsMinimalLeviCosetReps IsLeftTransversalIn DcS)
open scoped Classical

noncomputable section
namespace IntegralDuality
namespace DoubleCosetProductRepresentatives
section gen
variable {ι : Type} {G : ι → Type} [∀ i, Group (G i)]

theorem repS_pi (K K1 : ∀ i, Subgroup (G i)) (Y : ∀ i, Finset (G i)) (T : Finset (∀ i, G i))
    (hT : ∀ y, y ∈ T ↔ ∀ i, y i ∈ Y i) (h : ∀ i, IsLeftTransversalIn (K i) (K1 i) (Y i)) :
    IsLeftTransversalIn (Subgroup.pi Set.univ K) (Subgroup.pi Set.univ K1) T := by
  refine ⟨fun k hk => ?_, fun y hy => ?_⟩
  · have hk' : ∀ i, k i ∈ K i := fun i => hk i (Set.mem_univ i)
    choose y hy hu using fun i => (h i).1 (k i) (hk' i)
    refine ⟨y, ⟨(hT y).2 fun i => (hy i).1, fun i _ => (hy i).2⟩, ?_⟩
    rintro y' ⟨hy', hy'k⟩
    funext i
    exact hu i (y' i) ⟨(hT y').1 hy' i, hy'k i (Set.mem_univ i)⟩
  · exact fun i _ => (h i).2 (y i) ((hT y).1 hy i)

theorem dcS_pi (K1 : ∀ i, Subgroup (G i)) (g : ∀ i, G i) (Y : ∀ i, Finset (G i)) (T : Finset (∀ i, G i))
    (hT : ∀ y, y ∈ T ↔ ∀ i, y i ∈ Y i) (h : ∀ i, DcS (K1 i) (g i) (Y i)) :
    DcS (Subgroup.pi Set.univ K1) g T := by
  refine ⟨fun z hz => ?_, fun k hk => ?_⟩
  · choose a ha b hb e using fun i => (h i).1 (z i) ((hT z).1 hz i)
    exact ⟨a, fun i _ => ha i, b, fun i _ => hb i, funext e⟩
  · have hk' : ∀ i, k i ∈ K1 i := fun i => hk i (Set.mem_univ i)
    choose y hy hu using fun i => (h i).2 (k i) (hk' i)
    refine ⟨y, ⟨(hT y).2 fun i => (hy i).1, fun i _ => (hy i).2⟩, ?_⟩
    rintro y' ⟨hy', hy'k⟩
    funext i
    exact hu i (y' i) ⟨(hT y').1 hy' i, hy'k i (Set.mem_univ i)⟩

theorem mem_productRepresentatives_finRange_iff {q : ℕ} {H : Fin q → Type} [∀ i, Group (H i)] (T : ∀ i, Finset (H i)) (y : ∀ i, H i) :
    y ∈ FiniteProductRepresentatives.CoordinateProductFamily T (List.finRange q) ↔ ∀ i, y i ∈ T i :=
  ⟨fun h i => FiniteProductRepresentatives.apply_mem_of_mem_piFinsetList h i (List.mem_finRange i),
    fun h => FiniteProductRepresentatives.mem_piFinsetList_of_forall (List.nodup_finRange q) (fun i _ => h i) (fun i hi => absurd (List.mem_finRange i) hi)⟩

def finAddCombine {q : ℕ} (H : Fin (q + q) → Type) (p : ∀ i : Fin q, H (Fin.castAdd q i) × H (Fin.natAdd q i)) : ∀ k, H k :=
  Fin.addCases (motive := H) (fun i => (p i).1) (fun i => (p i).2)

theorem finAddCombine_castAdd {q : ℕ} {H : Fin (q + q) → Type} (p : ∀ i : Fin q, H (Fin.castAdd q i) × H (Fin.natAdd q i)) (i : Fin q) :
    finAddCombine H p (Fin.castAdd q i) = (p i).1 := by simp [finAddCombine]

theorem finAddCombine_natAdd {q : ℕ} {H : Fin (q + q) → Type} (p : ∀ i : Fin q, H (Fin.castAdd q i) × H (Fin.natAdd q i)) (i : Fin q) :
    finAddCombine H p (Fin.natAdd q i) = (p i).2 := by simp [finAddCombine]

theorem finAddCombine_injective {q : ℕ} (H : Fin (q + q) → Type) : Function.Injective (finAddCombine (q := q) H) := by
  intro p p' e
  funext i
  exact Prod.ext (by rw [← finAddCombine_castAdd p, ← finAddCombine_castAdd p', e]) (by rw [← finAddCombine_natAdd p, ← finAddCombine_natAdd p', e])

theorem mem_spl {q : ℕ} {H : Fin (q + q) → Type} [∀ k, Group (H k)] (Y : ∀ k, Finset (H k)) (y : ∀ k, H k) :
    y ∈ (FiniteProductRepresentatives.CoordinateProductFamily (fun i : Fin q => Y (Fin.castAdd q i) ×ˢ Y (Fin.natAdd q i)) (List.finRange q)).image (finAddCombine H) ↔
      ∀ k, y k ∈ Y k := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩ k
    rw [mem_productRepresentatives_finRange_iff] at hp
    refine Fin.addCases (motive := fun k => finAddCombine H p k ∈ Y k) (fun i => ?_) (fun i => ?_) k
    · rw [finAddCombine_castAdd]; exact (Finset.mem_product.1 (hp i)).1
    · rw [finAddCombine_natAdd]; exact (Finset.mem_product.1 (hp i)).2
  · intro h
    refine ⟨fun i => (y (Fin.castAdd q i), y (Fin.natAdd q i)), (mem_productRepresentatives_finRange_iff _ _).2 fun i =>
      Finset.mem_product.2 ⟨h _, h _⟩, ?_⟩
    funext k
    refine Fin.addCases (motive := fun k => finAddCombine H _ k = y k) (fun i => ?_) (fun i => ?_) k
    · rw [finAddCombine_castAdd]
    · rw [finAddCombine_natAdd]
theorem sum_spl {q : ℕ} {H : Fin (q + q) → Type} [∀ k, Group (H k)] (Y : ∀ k, Finset (H k)) {V : Type}
    [AddCommMonoid V] (f : (∀ k, H k) → V) :
    ∑ y ∈ (FiniteProductRepresentatives.CoordinateProductFamily (fun i : Fin q => Y (Fin.castAdd q i) ×ˢ Y (Fin.natAdd q i)) (List.finRange q)).image (finAddCombine H), f y =
      ∑ p ∈ FiniteProductRepresentatives.CoordinateProductFamily (fun i : Fin q => Y (Fin.castAdd q i) ×ˢ Y (Fin.natAdd q i)) (List.finRange q), f (finAddCombine H p) :=
  Finset.sum_image fun _ _ _ _ e => finAddCombine_injective H e
end gen

theorem repK {F : Type} [Field F] [NumberField F] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (m M : ℕ) :
    ∃ Y, IsLeftTransversalIn (Kx v m) (IwahoriPowerSubgroup v m M) Y :=
  LocalCosetIdentity.exists_isLeftTransversalIn _ _ (NormFunctor.FixedSubmoduleDiagonalResidue.loc_fin le_rfl le_rfl 1)

theorem dcK {F : Type} [Field F] [NumberField F] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (m M : ℕ)
    (σ : Equiv.Perm (Fin m)) : ∃ Y, DcS (IwahoriPowerSubgroup v m M) (permutationElement₂ v σ) Y :=
  LocalCosetIdentity.exists_doubleCoset_representatives₂ _ _ (NormFunctor.FixedSubmoduleDiagonalResidue.loc_fin (NormFunctor.FixedSubmoduleDiagonalResidue.iwahoriPowerSubgroup_le_iwahori.trans NormFunctor.FixedSubmoduleDiagonalResidue.iwahori_le_maximalCompact₂) le_rfl _)

theorem repS_valued_of_iwahoriPowerSubgroup {F : Type} [Field F] [NumberField F] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)} {m M : ℕ}
    {Y : Finset (Gv v m)} (h : IsLeftTransversalIn (Kx v m) (IwahoriPowerSubgroup v m M) Y) : IsLeftTransversalIn (ParahoricUnitGroup Valued.v fun _ => 0) (IwahoriPowerDiagonalSubgroup Valued.v m M) Y := by
  rw [← NormFunctor.PermutationDoubleCosets.maximalCompact_eq_parahoric_const_zero, ← NormFunctor.PermutationDoubleCosets.iwahoriPowerSubgroup_eq_Dq]; exact h

variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
  {Λ₂ : AuxiliaryLocalData L l (q + q) U}

def leviBlockMap (hd : IsDbl Λ Λ₂) (n : ℕ) (i : Fin q) :
    Gv (Λ₂.w n (Fin.castAdd q i)) Rank.r × Gv (Λ₂.w n (Fin.natAdd q i)) Rank.r →* Gv (Λ.w n i) (2 * Rank.r) :=
  blk.comp ((trP (hd.fst n i).fst.symm Rank.r).prodMap (thH (UnitaryLift.cL (cPc hd n i)) Rank.r))

theorem cPc' (hd : IsDbl Λ Λ₂) (n : ℕ) (i : Fin q) : UnitaryLift.cP (Λ.w n i) = Λ₂.w n (Fin.natAdd q i) := by
  rw [← cPc hd n i, UnitaryLift.conjPlace_conjPlace₆]

def conjCompletionEquiv₂ (hd : IsDbl Λ Λ₂) (n : ℕ) (i : Fin q) : TameTaylorWilesSystems.Fv (Λ₂.w n (Fin.natAdd q i)) ≃+* TameTaylorWilesSystems.Fv (Λ.w n i) where
  toFun := UnitaryLift.cL (cPc hd n i)
  invFun := UnitaryLift.cL (cPc' hd n i)
  left_inv x := UnitaryLift.cL_cL' _ _ x
  right_inv x := UnitaryLift.cL_cL' _ _ x
  map_mul' := map_mul _
  map_add' := map_add _

theorem coe_conjCompletionEquiv (hd : IsDbl Λ Λ₂) (n : ℕ) (i : Fin q) :
    ((conjCompletionEquiv₂ hd n i : TameTaylorWilesSystems.Fv (Λ₂.w n (Fin.natAdd q i)) →+* TameTaylorWilesSystems.Fv (Λ.w n i))) = UnitaryLift.cL (cPc hd n i) :=
  RingHom.ext fun _ => rfl

theorem locAt (hB : BruhatParabolicProperty) (hd : IsDbl Λ Λ₂) (n : ℕ) (i : Fin q) (C : Finset (Equiv.Perm (Fin (2 * Rank.r))))
    (hC : IsMinimalLeviCosetReps Rank.r C) (YK : Finset (Gv (Λ.w n i) (2 * Rank.r)))
    (hYK : IsLeftTransversalIn (Kx (Λ.w n i) (2 * Rank.r)) (IwahoriPowerSubgroup (Λ.w n i) (2 * Rank.r) (l ^ n)) YK)
    (Y₁ : Finset (Gv (Λ₂.w n (Fin.castAdd q i)) Rank.r))
    (hY₁ : IsLeftTransversalIn (Kx _ Rank.r) (IwahoriPowerSubgroup (Λ₂.w n (Fin.castAdd q i)) Rank.r (l ^ n)) Y₁)
    (Y₂ : Finset (Gv (Λ₂.w n (Fin.natAdd q i)) Rank.r))
    (hY₂ : IsLeftTransversalIn (Kx _ Rank.r) (IwahoriPowerSubgroup (Λ₂.w n (Fin.natAdd q i)) Rank.r (l ^ n)) Y₂)
    (Yc : Equiv.Perm (Fin (2 * Rank.r)) → Finset (Gv (Λ.w n i) (2 * Rank.r)))
    (hYc : ∀ σ, DcS (IwahoriPowerSubgroup (Λ.w n i) (2 * Rank.r) (l ^ n)) (permutationElement₂ _ σ) (Yc σ)) (V : Type) [AddCommGroup V]
    (hV : ∀ x : V, Ideal.absNorm (Λ.w n i).asIdeal • x = x) (φ : Gv (Λ.w n i) (2 * Rank.r) → V)
    (hK : ∀ u, ∀ k ∈ IwahoriPowerDiagonalSubgroup Valued.v (2 * Rank.r) (l ^ n), φ (u * k) = φ u)
    (hN : ∀ u, ∀ x ∈ Nup (Valued.v : Valuation (TameTaylorWilesSystems.Fv (Λ.w n i)) _) Rank.r, φ (x * u) = φ u) :
    ∑ t ∈ YK, φ t = ∑ p ∈ Y₁ ×ˢ Y₂, ∑ c ∈ C, ∑ h ∈ Yc c, φ (leviBlockMap hd n i p * h) := by
  obtain ⟨R, hR1, hR2, hRc⟩ := ResidueTrivialAction.exists_residue_representatives_card_eq_absNorm (Λ.w n i)
  obtain ⟨t1, i1⟩ := RepresentativeTransport.cosetRepresentatives_image_placeTransport (hd.fst n i).fst.symm (repS_valued_of_iwahoriPowerSubgroup hY₁)
  obtain ⟨t2, i2⟩ := RepresentativeTransport.cosetRepresentatives_image_theta (conjCompletionEquiv₂ hd n i) (fun x => MiddleDegreeVanishing.VH.LocalNormTransport.v_cL (cPc hd n i) x) (repS_valued_of_iwahoriPowerSubgroup hY₂)
  rw [coe_conjCompletionEquiv] at t2 i2
  exact LocalCosetIdentity.locId hB Valued.v Rank.r (l ^ n) R hR1 hR2 C hC YK (repS_valued_of_iwahoriPowerSubgroup hYK) Yc
    (fun c _ => by have := hYc c; rw [NormFunctor.PermutationDoubleCosets.iwahoriPowerSubgroup_eq_Dq] at this; exact this) _ _ Y₁ Y₂ i1 i2 t1 t2 V
    (fun x => by rw [hRc]; exact hV x) φ hK hN
end DoubleCosetProductRepresentatives
end IntegralDuality
end
end
section

open NumberField
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open NormFunctor (GQ MaximalCompactAtQ IwahoriPowerSubgroupPi permElementPi IwahoriPowerSubgroup)
open TameTaylorWilesSystems (Kx Gv)
open NormFunctor.MonomialFactorization (IwahoriPowerDiagonalSubgroup)
open Classicality (AuxiliaryLocalData IsDbl)
open IntegralDuality.UnitaryBlockComponents (Nup)
open IntegralDuality.PlaceTransportTheta (leviEmbedding)
open IntegralDuality.LeviWeylRepresentatives (IsMinimalLeviCosetReps IsLeftTransversalIn DcS)
open IntegralDuality.FiniteProductRepresentatives (CoordinateProductFamily)
open scoped Classical

noncomputable section
namespace IntegralDuality
namespace LeviLevelSplitPlace
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
  {Λ₂ : AuxiliaryLocalData L l (q + q) U}

theorem leviMap_finAddCombine (hd : IsDbl Λ Λ₂) (n : ℕ)
    (p : ∀ i : Fin q, Gv (Λ₂.w n (Fin.castAdd q i)) Rank.r × Gv (Λ₂.w n (Fin.natAdd q i)) Rank.r) :
    leviEmbedding hd n (DoubleCosetProductRepresentatives.finAddCombine (fun k => Gv (Λ₂.w n k) Rank.r) p) = fun i => DoubleCosetProductRepresentatives.leviBlockMap hd n i (p i) := by
  funext i
  simp [leviEmbedding, DoubleCosetProductRepresentatives.leviBlockMap, DoubleCosetProductRepresentatives.finAddCombine_castAdd, DoubleCosetProductRepresentatives.finAddCombine_natAdd]; rfl
end LeviLevelSplitPlace

theorem globC_of_bruhatParabolicProperty (hB : BruhatParabolicProperty) : GlobC := by
  intro _ L _ _ l q _ U Λ Λ₂ hd n C hC V _ hV Φ hK hN
  choose YK hYK using fun i => DoubleCosetProductRepresentatives.repK (Λ.w n i) (2 * Rank.r) (l ^ n)
  choose Y2 hY2 using fun k => DoubleCosetProductRepresentatives.repK (Λ₂.w n k) Rank.r (l ^ n)
  choose Yc hYc using fun i σ => DoubleCosetProductRepresentatives.dcK (Λ.w n i) (2 * Rank.r) (l ^ n) σ
  have hR1 := DoubleCosetProductRepresentatives.repS_pi _ _ YK _ (DoubleCosetProductRepresentatives.mem_productRepresentatives_finRange_iff YK) hYK
  have hR2 := DoubleCosetProductRepresentatives.repS_pi _ _ Y2 _ (DoubleCosetProductRepresentatives.mem_spl Y2) hY2
  refine ⟨CoordinateProductFamily YK (List.finRange q), _, fun c => CoordinateProductFamily (fun i => Yc i (c i)) (List.finRange q), hR1.1, hR1.2, hR2.1, hR2.2,
    fun c _ => DoubleCosetProductRepresentatives.dcS_pi _ (permElementPi c) _ _ (DoubleCosetProductRepresentatives.mem_productRepresentatives_finRange_iff _) fun i => hYc i (c i), ?_⟩
  have hK' : ∀ u i, ∀ k ∈ IwahoriPowerDiagonalSubgroup Valued.v (2 * Rank.r) (l ^ n), Φ (u * Pi.mulSingle i k) = Φ u := fun u i k hk =>
    hK u _ (NormFunctor.PermutationDoubleCosets.mem_iwahoriPowerSubgroupPi.2 fun j => by
      by_cases e : j = i
      · subst e; simpa using hk
      · rw [Pi.mulSingle_eq_of_ne e]; exact one_mem _)
  have h := FiniteProductRepresentatives.global_sum_identity_of_local (ι := Fin q) (G := fun i => Gv (Λ.w n i) (2 * Rank.r))
    (P := fun i => Gv (Λ₂.w n (Fin.castAdd q i)) Rank.r × Gv (Λ₂.w n (Fin.natAdd q i)) Rank.r)
    (W := fun _ => Equiv.Perm (Fin (2 * Rank.r))) (fun i => DoubleCosetProductRepresentatives.leviBlockMap hd n i)
    (fun _ => IwahoriPowerDiagonalSubgroup Valued.v (2 * Rank.r) (l ^ n)) (fun i => Nup (Valued.v : Valuation (TameTaylorWilesSystems.Fv (Λ.w n i)) _) Rank.r) YK
    (fun i => Y2 (Fin.castAdd q i) ×ˢ Y2 (Fin.natAdd q i)) (fun _ => C) Yc
    (fun i φ hφK hφN => DoubleCosetProductRepresentatives.locAt hB hd n i C hC (YK i) (hYK i) _ (hY2 _) _ (hY2 _) (Yc i) (hYc i) V (hV i) φ hφK hφN)
    Φ hK' hN (List.finRange q) (List.nodup_finRange q) 1 (fun _ _ => rfl)
  simp only [one_mul] at h
  rw [h, DoubleCosetProductRepresentatives.sum_spl]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [LeviLevelSplitPlace.leviMap_finAddCombine]
  rfl

theorem globC : GlobC := globC_of_bruhatParabolicProperty bruhatParabolicProperty_holds
end IntegralDuality

end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa siegel)
open NormFunctor (IwahoriPowerSubgroupPi permElementPi LvJ)
open Classicality Classicality.T Classicality.SectionRestrictionMapDefs
open IntegralDuality.QuotientClassSums (eliminationClass_sum good)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace SectionRestrictionCore

section
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l q : ℕ} [Fact l.Prime] {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
  {Λ₂ : AuxiliaryLocalData L l (q + q) U} {S : Finset (Pl L)} {Jl : LvJ L Rank.r} {Jt : AutomorphicCohomology.LocalLevelFamily L}
  {𝒬t : GlobalLevelData Λ (2 * Rank.r) (hU l S Jt)} {𝒬₂ : GlobalLevelData Λ₂ Rank.r (GLa L Rank.r)} {twistedPlaceIndex : ∀ n, 𝒬t.I n → Pl L × ℕ}
  {ix₂ : ∀ n, 𝒬₂.I n → Pl L × ℕ × Bool} {O' A Z₁ : Type} [CommRing O'] [CommRing A] [Algebra O' A]
  [MulAction (hU l S Jt) Z₁] [MulAction (siegel L) Z₁] {J : Ideal A} {h h₂ : ℕ} {η : Fin h → A} {η₂ : Fin h₂ → A}
  {c : ℕ → PlaceRankIndex q (2 * Rank.r) → Fin h → LaurentRingAtQ O' q (2 * Rank.r)} {c₂ : ℕ → PlaceRankIndex (q + q) Rank.r → Fin h₂ → LaurentRingAtQ O' (q + q) Rank.r}

set_option maxHeartbeats 8000000 in
theorem core (hG : GlobC) (hL : T1L) (Pk₁ : CochainPackage 𝒬t J (siegel L) Z₁ η c) (Pk₂ : CochainPackage 𝒬₂ J (GLq L Rank.r) (AdelicGLBiSet L Rank.r) η₂ c₂)
    (π : siegel L →* GLq L Rank.r) (sA : GLa L Rank.r →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)) (prA : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) →* GLa L Rank.r)
    (b : OpenSiegelOrbit (hU l S Jt) → Z₁) (ρ : ∀ n, 𝒬t.R J n →+* 𝒬₂.R J n)
    (rC : ∀ n X, ((Pk₁.𝒞.F n).obj X).V →+ (((Pk₂.𝒞.inf π).F n).obj X).V)
    (τE : ∀ n X, ((Pk₁.ℰ.F n).obj X).V →+ (((Pk₂.ℰ.inf π).F n).obj X).V)
    (τD : ∀ n X, ((Pk₁.𝒟.F n).obj X).V →+ (((Pk₂.𝒟.inf π).F n).obj X).V)
    (hZ : IsUnipotentQuotient _ prA Z₁ b) (isSiegelProjectionA : WeightedShifting.IsSiegelProjection prA) (hsA : ∀ g, prA (sA g) = g ∧ (UnitaryLift.mat (sA g).1).toBlocks₁₂ = 0)
    (hd : IsDbl Λ Λ₂) (hUU : UnitaryGlobalData 𝒬t twistedPlaceIndex) (hGL : GeneralLinearGlobalData 𝒬₂ Jl ix₂) (hr : 0 < Rank.r)
    (hκ : ∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) (hRC : IsSectionRestrictionMap Pk₁ Pk₂ π sA b ρ rC) (hRE : IsRestrictionDescent Pk₁ Pk₂ π ρ rC τE)
    (hi : ∀ n X v, Pk₂.i n X (τD n X v) = τE n X (Pk₁.i n X v)) (n : ℕ) (X : ModuleCat.{0} A) (hX : Finite X)
    (hηX : ∀ a (v : X), η a • v = 0) (hη₂X : ∀ a (v : X), η₂ a • v = 0) (v : ((Pk₁.𝒟.F n).obj X).V) (g : GLa L Rank.r) :
    HEq (Pk₂.g n X (τD n X v) g) (Pk₁.g n X v (b (siegelSectionPoint sA _ g))) := by
  have hg₁ : Classicality.HeckeValueSums.Good 𝒬t J := good 𝒬t J (by omega) hκ
  have hκ₂ : ∀ n, Λ₂.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ₂.κ n := by rw [hd.κ]; exact hκ
  have hg₂ : Classicality.HeckeValueSums.Good 𝒬₂ J := good 𝒬₂ J hr hκ₂
  obtain ⟨C, hC⟩ := IntegralDuality.MinimalWeylRepresentative.exists_isMinimalLeviCosetReps Rank.r
  obtain ⟨x₀, hy0, hg1⟩ := IntegralDuality.CosetRepresentativeAction.g_rep Pk₁ n X hX hηX v
  obtain ⟨z₀, hz₀⟩ : ∃ z, z = b (siegelSectionPoint sA (hU l S Jt) g) := ⟨_, rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : NormFunctor.GQ (Λ.w n) (2 * Rank.r) → CoefficientReduction Λ J n X, ∀ y, Φ y = Pk₁.e n X x₀ (((𝒬t.D n).j y)⁻¹ • z₀) :=
    ⟨_, fun _ => rfl⟩
  have hΦK : ∀ u : NormFunctor.GQ (Λ.w n) (2 * Rank.r), ∀ k ∈ NormFunctor.IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n), Φ (u * k) = Φ u := fun u k hk => by
    rw [hΦ, hΦ, map_mul, mul_inv_rev, mul_smul]
    refine (Pk₁.hC.rng n X _).1 ⟨x₀, rfl⟩ _ ⟨?_, ?_⟩ _
    · exact 𝒬t.K.inv_mem ((𝒬t.D n).jK k (Classicality.WeylValueOnFunctions.k1_le n hk))
    · show (𝒬t.D n).p ((𝒬t.D n).j k)⁻¹ ∈ NormFunctor.IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n)
      rw [map_inv, (𝒬t.D n).pj]; exact inv_mem hk
  have hΦN : ∀ (u : NormFunctor.GQ (Λ.w n) (2 * Rank.r)) i, ∀ x ∈ IntegralDuality.UnitaryBlockComponents.Nup (Valued.v : Valuation (TameTaylorWilesSystems.Fv (Λ.w n i)) _) Rank.r,
      Φ (Pi.mulSingle i x * u) = Φ u := fun u i x hx => by
    rw [hΦ, hΦ]
    have e1 : ((𝒬t.D n).j (Pi.mulSingle i x : NormFunctor.GQ (Λ.w n) (2 * Rank.r)))⁻¹ • z₀ = z₀ := by
      obtain ⟨x', hx'1, hx'2⟩ := IntegralDuality.unipotentInSiegelParabolic_holds L l q U Λ S Jt 𝒬t twistedPlaceIndex prA isSiegelProjectionA hUU n i x hx
      rw [hz₀, ← hZ.right]
      symm
      refine (hZ.rel _ _).2 ⟨sA g * x' * (sA g)⁻¹, by simp [hx'1, (hsA g).1], Subtype.ext ?_⟩
      show (sA g).1 * (((𝒬t.D n).j (Pi.mulSingle i x : NormFunctor.GQ (Λ.w n) (2 * Rank.r)))⁻¹⁻¹ : hU l S Jt).1 =
        (sA g * x' * (sA g)⁻¹).1 * (sA g).1
      simp [hx'2]
    have e2 : ((𝒬t.D n).j (Pi.mulSingle i x * u))⁻¹ • z₀ =
        ((𝒬t.D n).j u)⁻¹ • ((𝒬t.D n).j (Pi.mulSingle i x : NormFunctor.GQ (Λ.w n) (2 * Rank.r)))⁻¹ • z₀ := by
      rw [← mul_smul, ← mul_inv_rev, ← map_mul]
    rw [e2, e1]
  have hV : ∀ i (x : CoefficientReduction Λ J n X), Ideal.absNorm (Λ.w n i).asIdeal • x = x := fun i x =>
    IntegralDuality.ResidueTrivialAction.nsmul_triv J (Λ.κ n) X l n _ (hκ n) (Λ.tw n i).dvd (NormFunctor.IrreducibleSpanTraces.one_lt_norm _).le x
  obtain ⟨Y₁, Y₂, Z, hY₁, hY₁K, hY₂, hY₂K, hZc, hsum⟩ := hG L l q U Λ Λ₂ hd n C hC _ hV Φ hΦK hΦN
  have hR : Pk₁.g n X v z₀ = ∑ y₂ ∈ Y₂, ∑ c ∈ LeviPermutationFactorization.PermutationSetPower C q, ∑ h ∈ Z c,
      Pk₁.e n X x₀ (((𝒬t.D n).j (IntegralDuality.PlaceTransportTheta.leviEmbedding hd n y₂ * h))⁻¹ • z₀) := by
    rw [hg1 Y₁ hY₁ hY₁K z₀, Finset.sum_congr rfl fun y _ => (hΦ y).symm, hsum]
    simp only [hΦ]
  rw [← hz₀, hR, hz₀]
  exact hL L l q U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O' A Z₁ J h h₂ η η₂ c c₂ Pk₁ Pk₂ π sA prA b ρ rC τE τD hZ isSiegelProjectionA hsA hd hUU hGL hr
    hκ hRC hRE hi n X hX hηX hη₂X v x₀ hy0 C Y₂ Z hC hY₂ hY₂K hZc g
end
end SectionRestrictionCore
end IntegralDuality
end
end
section

open Classicality Classicality.SectionRestrictionMapDefs

noncomputable section
namespace IntegralDuality

theorem siegelRestrictionAgreement_of_t1L (hL : T1L) : SiegelRestrictionAgreement := by
  intro _ L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 hr hUnr hLoc hd hUU hGL hLev hix
  intro O' A Z₁ _ _ _ _ _ b J h h₂ η η₂ c c₂ Pk₁ Pk₂ ρ ρW hZ hη hη₂ hl hκ hRho hRhoW hRhoP rC τE τD hRC hRE hτD hi
    n X hX hJX hηX hη₂X v g
  exact SectionRestrictionCore.core IntegralDuality.globC hL Pk₁ Pk₂ 𝒢.π 𝒢.sA 𝒢.prA b ρ rC τE τD hZ 𝒢.isSiegelProjectionA 𝒢.hsA hd hUU hGL hr hκ hRC hRE hi n X hX hηX
    hη₂X v g

end IntegralDuality

end
end
section
noncomputable section
namespace IntegralDuality
theorem siegelRestrictionAgreement_holds : SiegelRestrictionAgreement := siegelRestrictionAgreement_of_t1L t1L
theorem rmB : Classicality.SectionRestrictionMapDefs.RmB := rmB_of_siegelIwasawaDecomposition siegelRestrictionAgreement_holds siegelIwasawaDecomposition_holds
end IntegralDuality
end
end
section

open Matrix NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open NormFunctor (GQ diamondElementPi)
open Classicality (AuxiliaryLocalData IsDbl posB)
open IntegralDuality.UnitaryBlockComponents (blk thM)
open IntegralDuality.PlaceTransportTheta (trP thH leviEmbedding cPc)
open scoped Classical

noncomputable section
namespace IntegralDuality
namespace LeviDiagonalComponents

section loc
variable {K : Type} [Field K] [NumberField K] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} {m : ℕ}

theorem val_diagonalUnitAt (x : (TameTaylorWilesSystems.Fv v)ˣ) (a i j : Fin m) :
    (NormFunctor.diagonalUnitAt x a).val i j = if i = j then (if i = a then (x : TameTaylorWilesSystems.Fv v) else 1) else 0 := by
  simp [NormFunctor.diagonalUnitAt, TameTaylorWilesSystems.diagonalPowerOnSet, TameTaylorWilesSystems.uniformiserDiagonal₂, Matrix.diagonal_apply]
  split_ifs <;> simp

theorem val_diagonalUnitAt_inv (x : (TameTaylorWilesSystems.Fv v)ˣ) (a i j : Fin m) :
    ((NormFunctor.diagonalUnitAt x a)⁻¹).val i j = if i = j then (if i = a then ((x : TameTaylorWilesSystems.Fv v))⁻¹ else 1) else 0 := by
  simp [NormFunctor.diagonalUnitAt, TameTaylorWilesSystems.diagonalPowerOnSet, TameTaylorWilesSystems.uniformiserDiagonal₂, Matrix.diagonal_apply]
  split_ifs <;> simp

theorem posB_eq (s t : Bool) (b c : Fin m) : posB m s b = posB m t c ↔ s = t ∧ b = c := by
  cases s <;> cases t <;> simp [posB, Fin.ext_iff] <;> omega

theorem block_diagonalUnitAt_left (x : (TameTaylorWilesSystems.Fv v)ˣ) (a : Fin m) : blk (NormFunctor.diagonalUnitAt x a, 1) = NormFunctor.diagonalUnitAt x (posB m false a) := by
  apply LeviSectionComponents.gl_ext
  intro s t b c
  cases s <;> cases t <;>
    simp only [LeviSectionComponents.blk_upper_left, LeviSectionComponents.blk_upper_right, LeviSectionComponents.blk_lower_left, LeviSectionComponents.blk_tt, val_diagonalUnitAt, posB_eq, Units.val_one,
      Matrix.one_apply] <;> split_ifs <;> simp_all

theorem block_diagonalUnitAt_right (x : (TameTaylorWilesSystems.Fv v)ˣ) (a : Fin m) : blk (1, NormFunctor.diagonalUnitAt x a) = NormFunctor.diagonalUnitAt x (posB m true a) := by
  apply LeviSectionComponents.gl_ext
  intro s t b c
  cases s <;> cases t <;>
    simp only [LeviSectionComponents.blk_upper_left, LeviSectionComponents.blk_upper_right, LeviSectionComponents.blk_lower_left, LeviSectionComponents.blk_tt, val_diagonalUnitAt, posB_eq, Units.val_one,
      Matrix.one_apply] <;> split_ifs <;> simp_all
end loc

section glob
variable {L : Fld} [NumberField L] {m : ℕ}

theorem transport_diagonalUnitAt {u w : Pl L} (h : u = w) (h' : w = u) (x : (TameTaylorWilesSystems.Fv u)ˣ) (x' : (TameTaylorWilesSystems.Fv w)ˣ) (hx : x' = h ▸ x) (a : Fin m) :
    trP h' m (NormFunctor.diagonalUnitAt x' a) = NormFunctor.diagonalUnitAt x a := by
  subst h; subst hx; rfl

theorem thH_diagonalUnitAt_rev {u w : Pl L} (c : TameTaylorWilesSystems.Fv u →+* TameTaylorWilesSystems.Fv w) (y : (TameTaylorWilesSystems.Fv u)ˣ) (x : (TameTaylorWilesSystems.Fv w)ˣ) (hx : c y = x) (a : Fin m) :
    thH c m (NormFunctor.diagonalUnitAt y a.rev) = (NormFunctor.diagonalUnitAt x a)⁻¹ := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  show thM c _ i j = _
  simp only [thM, Matrix.of_apply, val_diagonalUnitAt_inv, Fin.rev_inj]
  split_ifs with h1 h2 h3 h3 <;> subst_vars <;> simp_all [map_inv₀]
end glob

section lev
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
  {Λ₂ : AuxiliaryLocalData L l (q + q) U}

theorem leviMap_apply (hd : IsDbl Λ Λ₂) (n : ℕ) (y : GQ (Λ₂.w n) Rank.r) (i : Fin q) :
    leviEmbedding hd n y i = blk (trP (hd.fst n i).fst.symm Rank.r (y (Fin.castAdd q i)),
      thH (UnitaryLift.cL (cPc hd n i)) Rank.r (y (Fin.natAdd q i))) := rfl

theorem leviMap_diamondElementPi_castAdd (hd : IsDbl Λ Λ₂) (n : ℕ) (i : Fin q) (a : Fin Rank.r) :
    leviEmbedding hd n (diamondElementPi (Λ₂.u n) (Fin.castAdd q i, a)) = diamondElementPi (Λ.u n) (i, posB _ false a) := by
  funext i'
  rw [leviMap_apply]
  by_cases h : i' = i
  · subst h
    obtain ⟨h, -, hu⟩ := hd.fst n i'
    have hne : Fin.natAdd q i' ≠ Fin.castAdd q i' := fun e => by
      have := congrArg Fin.val e; simp at this; omega
    simp only [diamondElementPi, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hne, map_one]
    rw [transport_diagonalUnitAt h _ _ _ hu, block_diagonalUnitAt_left]
  · have h1 : Fin.castAdd q i' ≠ Fin.castAdd q i := fun e => h (Fin.castAdd_inj.1 e)
    have h2 : Fin.natAdd q i' ≠ Fin.castAdd q i := fun e => by
      have := congrArg Fin.val e; simp at this; omega
    simp only [diamondElementPi, Pi.mulSingle_eq_of_ne h1, Pi.mulSingle_eq_of_ne h2, Pi.mulSingle_eq_of_ne h, map_one]
    exact map_one blk

theorem leviMap_diamondElementPi_natAdd (hd : IsDbl Λ Λ₂) (n : ℕ) (i : Fin q) (a : Fin Rank.r) :
    leviEmbedding hd n (diamondElementPi (Λ₂.u n) (Fin.natAdd q i, a.rev)) = (diamondElementPi (Λ.u n) (i, posB _ true a))⁻¹ := by
  funext i'
  rw [leviMap_apply, Pi.inv_apply]
  by_cases h : i' = i
  · subst h
    obtain ⟨h, -, hu⟩ := hd.snd n i'
    have hne : Fin.castAdd q i' ≠ Fin.natAdd q i' := fun e => by
      have := congrArg Fin.val e; simp at this; omega
    simp only [diamondElementPi, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hne, map_one]
    have hx : UnitaryLift.cL (cPc hd n i') ((Λ₂.u n (Fin.natAdd q i')) : TameTaylorWilesSystems.Fv _) = (Λ.u n i' : TameTaylorWilesSystems.Fv _) := by
      rw [hu, UnitaryLift.cL_cL']
    rw [thH_diagonalUnitAt_rev _ _ _ hx, show ((1 : GL (Fin Rank.r) (TameTaylorWilesSystems.Fv (Λ.w n i'))), (NormFunctor.diagonalUnitAt (Λ.u n i') a)⁻¹) =
      (1, NormFunctor.diagonalUnitAt (Λ.u n i') a)⁻¹ by simp, map_inv, block_diagonalUnitAt_right]
  · have h1 : Fin.castAdd q i' ≠ Fin.natAdd q i := fun e => by
      have := congrArg Fin.val e; simp at this; omega
    have h2 : Fin.natAdd q i' ≠ Fin.natAdd q i := fun e => h ((Fin.natAdd_inj q).1 e)
    simp only [diamondElementPi, Pi.mulSingle_eq_of_ne h1, Pi.mulSingle_eq_of_ne h2, Pi.mulSingle_eq_of_ne h, map_one, inv_one]
    exact map_one blk
end lev
end LeviDiagonalComponents
end IntegralDuality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl IsLev)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
open NormFunctor (IwahoriPowerSubgroupPi piQ diamondElementPi)
open Classicality Classicality.SectionRestrictionMapDefs Classicality.T
open scoped Classical

noncomputable section
namespace IntegralDuality

theorem rcDia : LeviSectionDiamond := by
  intro _ L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 _ _ _ hd hUd hGd _ _ n i a
  have key := fun y => saJ L l q U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ 𝒢.prA 𝒢.sA 𝒢.isSiegelProjectionA 𝒢.hsA hd hUd hGd n y
  refine ⟨?_, ?_⟩
  · rw [key, LeviDiagonalComponents.leviMap_diamondElementPi_castAdd hd n i a]
  · rw [key, LeviDiagonalComponents.leviMap_diamondElementPi_natAdd hd n i a, map_inv]

end IntegralDuality

end
end
section

noncomputable section
namespace IntegralDuality
theorem rcU : RcU := by
  unfold RcU Classicality.T.ForallSiegelData
  intro _ L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 _ _ _ hd hUU hGL _ _
  exact BasePointAction.core saJ unipotentInSiegelParabolic_holds ruRho ruDisc thetaDiagonalFormula_holds 𝒢.prA 𝒢.sA 𝒢.isSiegelProjectionA 𝒢.hsA hd hUU hGL
end IntegralDuality

end
end
section

open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa localComponentGL localToAdelicGL prodGL dbl transl Level)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
theorem rcSat_of (hS : UnitaryBlockComponents.SaCmp) (hC : UnitaryBlockComponents.UnitaryComponentConjPlace) : RcSat := by
  intro _ L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 hr hUnr hLoc hDbl hUU hGL hLev hex n i
    X₁ X₂ V _ f hX₁ hX₂ hfU hfK g
  obtain ⟨hwS, hQ, hk, j, hj, hAx⟩ := hUU.ops n i
  have hwc := AdelicComponentLevel.split_of hC hr hj
  obtain ⟨S₀, hS₀, hshp⟩ := hLev.shp
  have hcS : cP (twistedPlaceIndex n i).1 ∉ S := fun h => hwS (by have := (hshp.split _ h).2; rwa [show cP (cP (twistedPlaceIndex n i).1) = (twistedPlaceIndex n i).1 from AutomorphyLiftingStatement.cPl_cPl _] at this)
  obtain ⟨pB, hpB⟩ := WeightedShifting.SphericalDoubleCosetCongruence.exists_isSiegelLeviProjection (Fv L (twistedPlaceIndex n i).1)
  obtain ⟨τ, hτK, hτd, hjK, hjP⟩ := WeightedShifting.LocalSiegelParabolicEmbedding.locEmb L (twistedPlaceIndex n i).1 j 𝒢.prA pB hUnr hwc hj 𝒢.isSiegelProjectionA hpB
  obtain ⟨o, h1, h2⟩ := WeightedShifting.SphericalDoubleCosetCongruence.locSat2 L (twistedPlaceIndex n i).1 ℤ (twistedPlaceIndex n i).2 pB hpB hk
  have hP : ∀ g : AutomorphicCohomology.parJ (Fv L (twistedPlaceIndex n i).1) (2 * Rank.r) Rank.r, j g.1 ∈ siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) := fun g => (hjP g).fst
  have hjL := LevelLocalDecomposition.j_lev hUU n (NormFunctor.IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n)) hj hjK hwS hcS hshp.off hQ
  rw [ParabolicFunctionExtension.lhs_eq n (𝒬t.X n i) (NormFunctor.IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n)) (twistedPlaceIndex n i).2 hAx hjL hP o h1 𝒢.prA 𝒢.sA
    (fun g => (𝒢.hsA g).1) f hfU hfK g, ← WeightedShifting.ResidueCardinalityCongruence.mapDomain_comp_monoidHom_eq]
  obtain ⟨⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩⟩ := hex n i 1 hr Nat.one_pos
  have o1 := hGL.ops n j₁
  rw [hj₁] at o1
  have o2 := hGL.ops n j₂
  rw [hj₂] at o2
  have hlw := LevelLocalDecomposition.locGL_mem_level_bot hGL n o1.2.1 o1.1 o1.2.2.1
  have hlc := LevelLocalDecomposition.locGL_mem_level_bot hGL n o2.2.1 o2.1 o2.2.2.1
  have hdec := LevelLocalDecomposition.level_bot_eq_locGL_mul hGL n o2.2.1 o2.1 o2.2.2.1
  have hF := LevelLocalDecomposition.f_inv hS hC 𝒢.prA 𝒢.sA 𝒢.isSiegelProjectionA 𝒢.hsA hLev hDbl hUU hGL n _ f hfK
  have e1 : NormFunctor.opS ℤ ({1} : Multiset (GLa L Rank.r)) = 1 := by
    simp [NormFunctor.opS, MonoidAlgebra.one_def]
  refine RightTranslationEvaluation.rhs_eq hwc _ pB τ hτK (hτd ℤ) (𝒢.prA.comp (ParabolicFunctionExtension.jPar j hP)) (fun g => (hjP g).snd) o h2
    ((𝒬₂.D n).lev ⊥) hlw hlc hdec X₁ X₂ ?_ ?_ _ hF g
  · intro a ha
    rcases hX₁ a ha with ⟨rfl, hx⟩ | ⟨j', hj', hx⟩
    · have := TranslationPushforwardHecke.dbl_one (localToAdelicGL (twistedPlaceIndex n i).1) (SymplecticTransfer.IntegralGLSubgroup (twistedPlaceIndex n i).1 (Fin Rank.r)) ((𝒬₂.D n).lev ⊥) hlw
      rw [hx, WeightedShifting.ResidueCardinalityCongruence.heckeDiagonal_zero, e1, ← neg_sub]
      exact neg_mem this
    · rw [hx]
      have := (hGL.ops n j').2.2.2.2
      rw [hj'] at this
      simpa using this
  · intro b hb
    rcases hX₂ b hb with ⟨rfl, hx⟩ | ⟨j', hj', hx⟩
    · have := TranslationPushforwardHecke.dbl_one (localToAdelicGL (cP (twistedPlaceIndex n i).1)) (SymplecticTransfer.IntegralGLSubgroup (cP (twistedPlaceIndex n i).1) (Fin Rank.r)) ((𝒬₂.D n).lev ⊥) hlc
      rw [hx, WeightedShifting.ResidueCardinalityCongruence.heckeDiagonal_zero, inv_one, e1, ← neg_sub]
      exact neg_mem this
    · rw [hx]
      have := (hGL.ops n j').2.2.2.2
      rw [hj'] at this
      simpa using this

theorem rcSat : RcSat := rcSat_of saCmp unitaryComponentConjPlace_holds
end IntegralDuality

end
end
section

namespace IntegralDuality
theorem rmC : Classicality.SectionRestrictionMapDefs.RmC := by
  intro _ L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 h1 h2 h3 h4 h5 h6 h7 h8
    O' A Z₁ _ _ _ _ _ b J h h₂ η η₂ c c₂ Pk₁ Pk₂ ρ ρW k1 k2 k3 k4 k5 k6 k7 k8
  exact HeckeSemilinearityAssembly.rmC_iwahoriPowerLevel Pk₁ Pk₂ 𝒢.sA b h4.κ k1.right (rcLev L l q U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E Lc pv κ 𝒢 h1 h2 h3 h4 h5 h6 h7 h8)
    𝒢.π 𝒢.prA (fun x hx z => ((k1.rel z (x • z)).2 ⟨x, hx, rfl⟩).symm) h1 k5 k1 (fun g => (𝒢.hsA g).1)
    (leviProjectionRational₂ L 𝒢.prA 𝒢.π 𝒢.isSiegelProjectionA 𝒢.hπ) ρ k6 (rcDia L l q U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E Lc pv κ 𝒢 h1 h2 h3 h4 h5 h6 h7 h8)
    (rcTr L l q U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E Lc pv κ 𝒢 h1 h2 h3 h4 h5 h6 h7 h8 A J ρ k6)
    (rcU L l q U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E Lc pv κ 𝒢 h1 h2 h3 h4 h5 h6 h7 h8)
    (rcSat L l q U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E Lc pv κ 𝒢 h1 h2 h3 h4 h5 h6 h7 h8)
end IntegralDuality

end
section

open ChangeOfWeight CategoryTheory Classicality NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂ siegel)
open Classicality.OrbitFunctionStatements (FnL FnU UnitaryLevelSubgroup UlC)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.StabilizerAndLatticeClauses
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l q : ℕ} [Fact l.Prime] {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
  {S : Finset (Pl L)} {Jt : AutomorphicCohomology.LocalLevelFamily L} {𝒬t : GlobalLevelData Λ (2 * Rank.r) (hU l S Jt)}
  {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[l] E] {Lc : LocalDataAtPrime l O E} {pv : Lc.V → Pl L}
  {κ : ∀ v, Lc.K v ≃+* Fv L (pv v)} (𝒢 : Glob Lc pv κ) {σ : Type}

theorem cl8 (u : 𝒢.prA.ker) (hu : u ∈ UlC 𝒢) (k : UnitaryLevelSubgroup l S Jt) (z : Classicality.OpenSiegelOrbit (Classicality.hU l S Jt))
    (h : u • z = (k : Classicality.hU l S Jt) • z) : 𝒢.jU k.1.1 = 1 := by
  have h1 : (u : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)).1 * z.1 = z.1 * (k : Classicality.hU l S Jt).1⁻¹ := congrArg Subtype.val h
  have hu1 : 𝒢.jU (u : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)).1 = 1 := hu
  have h2 := congrArg 𝒢.jU h1
  rw [map_mul, map_mul, hu1, one_mul, map_inv] at h2
  have h3 : (𝒢.jU (k : Classicality.hU l S Jt).1)⁻¹ = 1 := by
    simpa using (mul_left_cancel (a := 𝒢.jU z.1) (h2.symm.trans (mul_one _).symm))
  exact inv_eq_one.1 h3

theorem cl9 (W : Rep.{0} (ZMod l) (UnitaryLevelSubgroup l S Jt)) [Finite W.V]
    (hLat : ∀ (z : Classicality.OpenSiegelOrbit (Classicality.hU l S Jt)) (Λ₀ Λ₁ : Subgroup 𝒢.π.ker), Λ₀ ≤ Λ₁ →
      (∀ c, c ∈ Λ₀ ↔ ∃ k : UnitaryLevelSubgroup l S Jt, (c : siegel L) • z = (k : Classicality.hU l S Jt) • z) →
      (∀ c, c ∈ Λ₁ ↔ ∃ u ∈ UlC 𝒢, ∃ k : UnitaryLevelSubgroup l S Jt, (c : siegel L) • z = u • (k : Classicality.hU l S Jt) • z) →
      ∃ (R : ℕ) (y : 𝒢.π.ker → Fin R → ZMod l), (∀ a ∈ Λ₁, ∀ c ∈ Λ₁, a * c = c * a ∧ y (a * c) = y a + y c) ∧
        (∀ a ∈ Λ₁, ∀ e : ℕ, 0 < e → a ^ e = 1 → a = 1) ∧ ArithmeticGroupCohomology.IsLatticeSubgroup (ZMod l) Λ₀ y ∧
        (∀ a ∈ Λ₁, ∃ e : ℕ, e.Coprime l ∧ a ^ e ∈ Λ₀) ∧ ∀ p : ℕ, p.Prime → p ≠ l → ∀ c ∈ Λ₁, ∃ d ∈ Λ₁, d ^ p = c) :
    ∀ (z : Classicality.OpenSiegelOrbit (Classicality.hU l S Jt)) (Λ₀ Λ₁ : Subgroup 𝒢.π.ker) (hle : Λ₀ ≤ Λ₁) (ρ : Representation (ZMod l) Λ₁ W.V),
      (∀ c, c ∈ Λ₀ ↔ ∃ k : UnitaryLevelSubgroup l S Jt, (c : siegel L) • z = (k : Classicality.hU l S Jt) • z) →
      (∀ c, c ∈ Λ₁ ↔ ∃ u ∈ UlC 𝒢, ∃ k : UnitaryLevelSubgroup l S Jt, (c : siegel L) • z = u • (k : Classicality.hU l S Jt) • z) →
      (∀ (c : Λ₁) (u : 𝒢.prA.ker) (k : UnitaryLevelSubgroup l S Jt), u ∈ UlC 𝒢 → ((c : 𝒢.π.ker) : siegel L) • z = u • (k : Classicality.hU l S Jt) • z →
        ρ c = W.ρ k⁻¹) →
      FunctionDecompositionStatements.LatticeRestrictionHypotheses (ZMod l) l Λ₀ Λ₁ (Rep.of ρ) := by
  intro z Λ₀ Λ₁ hle ρ h0 h1 hρ
  obtain ⟨R, y, hc, ht, hL, hcp, hdiv⟩ := hLat z Λ₀ Λ₁ hle h0 h1
  obtain ⟨N, hN, e, he⟩ := IntegralDuality.PrimePowerQuotientFinite.quot_lpow' Λ₁ ρ hdiv
  exact ⟨1, R, y, Fact.out, by rw [pow_one, ZMod.natCast_self], hc, ht, hL, hcp, (inferInstance : Finite W.V), N, hN, e, he⟩
end IntegralDuality.StabilizerAndLatticeClauses

end
end
section

open ChangeOfWeight CategoryTheory Classicality NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂ siegel)
open Classicality.OrbitFunctionStatements (FnL FnU UnitaryLevelSubgroup UlC)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.InducedFunctionCore
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l q : ℕ} [Fact l.Prime] {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
  {S : Finset (Pl L)} {Jt : AutomorphicCohomology.LocalLevelFamily L} {𝒬t : GlobalLevelData Λ (2 * Rank.r) (hU l S Jt)}
  {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[l] E] {Lc : LocalDataAtPrime l O E} {pv : Lc.V → Pl L}
  {κ : ∀ v, Lc.K v ≃+* Fv L (pv v)} (𝒢 : Glob Lc pv κ) {σ : Type}

def jKOf (P : HeckeMonoidDatum (UUq L) (Lc.G (2 * Rank.r)) σ) (hA : UnitaryDataAtPrime l 𝒢.jU Jt P) :
    UnitaryLevelSubgroup l S Jt →* (P.comapGlobalGroup (siegel L).subtype).bare.Δ where
  toFun k := ⟨𝒢.jU k.1.1, ((hA.lev k.1.1).1 (Subgroup.mem_subgroupOf.1 k.2)).2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ _ _)

theorem mem_KC_iff (P : HeckeMonoidDatum (UUq L) (Lc.G (2 * Rank.r)) σ) (hA : UnitaryDataAtPrime l 𝒢.jU Jt P) (k : hU l S Jt) :
    k ∈ UnitaryLevelSubgroup l S Jt ↔ k ∈ (levelFullAtPrime l Jt).subgroupOf (hU l S Jt) ∧ IntegralDuality.QuotientSectionFunctors.jURestrictHU 𝒢 k ∈ (P.comapGlobalGroup (siegel L).subtype).bare.K := by
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
  exact hA.lev k.1
set_option maxHeartbeats 1000000 in
theorem core (hUnr : UnitaryLift.Unr L) (hsh : ∃ S₀ : Finset (Pl L), (S₀ : Set (Pl L)) = UnitaryTraceFormula.ovP L l ∧ AutomorphicCohomology.LevelShape l S₀ S Jt)
    (hK : 𝒬t.K = (levelFullAtPrime l Jt).subgroupOf (hU l S Jt))
    (hLat : ∀ (z : Classicality.OpenSiegelOrbit (Classicality.hU l S Jt)) (Λ₀ Λ₁ : Subgroup 𝒢.π.ker), Λ₀ ≤ Λ₁ →
      (∀ c, c ∈ Λ₀ ↔ ∃ k : UnitaryLevelSubgroup l S Jt, (c : siegel L) • z = (k : Classicality.hU l S Jt) • z) →
      (∀ c, c ∈ Λ₁ ↔ ∃ u ∈ UlC 𝒢, ∃ k : UnitaryLevelSubgroup l S Jt, (c : siegel L) • z = u • (k : Classicality.hU l S Jt) • z) →
      ∃ (R : ℕ) (y : 𝒢.π.ker → Fin R → ZMod l), (∀ a ∈ Λ₁, ∀ c ∈ Λ₁, a * c = c * a ∧ y (a * c) = y a + y c) ∧
        (∀ a ∈ Λ₁, ∀ e : ℕ, 0 < e → a ^ e = 1 → a = 1) ∧ ArithmeticGroupCohomology.IsLatticeSubgroup (ZMod l) Λ₀ y ∧
        (∀ a ∈ Λ₁, ∃ e : ℕ, e.Coprime l ∧ a ^ e ∈ Λ₀) ∧ ∀ p : ℕ, p.Prime → p ≠ l → ∀ c ∈ Λ₁, ∃ d ∈ Λ₁, d ^ p = c) :
  ∀ (O' A Z₁ σ : Type) [CommRing O'] [CommRing A] [Algebra O' A] [MulAction (Classicality.hU l S Jt) Z₁] [MulAction (siegel L) Z₁]
    (b : Classicality.OpenSiegelOrbit (Classicality.hU l S Jt) → Z₁) (J : Ideal A) (h : ℕ) (η : Fin h → A) (c : ℕ → Classicality.PlaceRankIndex q (2 * Rank.r) → Fin h → Classicality.LaurentRingAtQ O' q (2 * Rank.r))
    (Pk₁ : Classicality.CochainPackage 𝒬t J (siegel L) Z₁ η c) (Pk₀ : Classicality.CochainPackage 𝒬t J (siegel L) (Classicality.OpenSiegelOrbit (Classicality.hU l S Jt)) η c) τC τ
    (P : Classicality.HeckeMonoidDatum (UUq L) (Lc.G (2 * Rank.r)) σ), Classicality.IsUnipotentQuotient _ 𝒢.prA Z₁ b → (∀ a, η a ∈ J) →
    (l : A) ∈ J → Classicality.IsKernelInducedMap Pk₁ Pk₀ (fun z => {b z}) τC τ → Classicality.UnitaryDataAtPrime l 𝒢.jU Jt P → (∀ n r, Classicality.IsIntertwined τ n r r) →
    ∀ n (a : FiniteCoefficientModule A (P.comapGlobalGroup (siegel L).subtype).bare.Δ)
      (f : Classicality.indRep (P.comapGlobalGroup (siegel L).subtype).bare (Pk₁.𝒟.F n) a ⟶ Classicality.indRep (P.comapGlobalGroup (siegel L).subtype).bare (Pk₀.𝒟.F n) a),
    (Pk₁.𝒟.I • ⊤ : Submodule A a.X) = ⊥ →
    (∀ (v : Classicality.IndS (P.comapGlobalGroup (siegel L).subtype).bare (Pk₁.𝒟.F n) a) g,
      (show Classicality.IndS (P.comapGlobalGroup (siegel L).subtype).bare (Pk₀.𝒟.F n) a from f.hom v).1 g = τ n _ (v.1 g)) →
    ∃ (Λc : Type) (_ : CommRing Λc) (W : Rep.{0} Λc (UnitaryLevelSubgroup l S Jt))
      (gFun₁ : (Classicality.indRep (P.comapGlobalGroup (siegel L).subtype).bare (Pk₁.𝒟.F n) a).V →+ (Classicality.OpenSiegelOrbit (Classicality.hU l S Jt) → W.V))
      (gFun₀ : (Classicality.indRep (P.comapGlobalGroup (siegel L).subtype).bare (Pk₀.𝒟.F n) a).V →+ (Classicality.OpenSiegelOrbit (Classicality.hU l S Jt) → W.V)),
      Function.Injective gFun₁ ∧ Function.Injective gFun₀ ∧
      (∀ φ, φ ∈ Set.range gFun₀ ↔ φ ∈ FnL _ (UnitaryLevelSubgroup l S Jt) W) ∧ (∀ φ, φ ∈ Set.range gFun₁ ↔ φ ∈ FnL _ (UnitaryLevelSubgroup l S Jt) W ⊓ FnU _ (UlC 𝒢) W.V) ∧
      (∀ γ ∈ 𝒢.π.ker, ∀ v z, gFun₁ ((Classicality.indRep (P.comapGlobalGroup (siegel L).subtype).bare (Pk₁.𝒟.F n) a).ρ γ v) z = gFun₁ v (γ⁻¹ • z)) ∧
      (∀ γ ∈ 𝒢.π.ker, ∀ v z, gFun₀ ((Classicality.indRep (P.comapGlobalGroup (siegel L).subtype).bare (Pk₀.𝒟.F n) a).ρ γ v) z = gFun₀ v (γ⁻¹ • z)) ∧
      (∀ v, gFun₀ (f.hom v) = gFun₁ v) ∧
      (∀ u ∈ UlC 𝒢, ∀ (k : UnitaryLevelSubgroup l S Jt) (z : Classicality.OpenSiegelOrbit (Classicality.hU l S Jt)), u • z = (k : Classicality.hU l S Jt) • z → W.ρ k = 1) ∧
      ∀ (z : Classicality.OpenSiegelOrbit (Classicality.hU l S Jt)) (Λ₀ Λ₁ : Subgroup 𝒢.π.ker) (hle : Λ₀ ≤ Λ₁) (ρ : Representation Λc Λ₁ W.V),
        (∀ c, c ∈ Λ₀ ↔ ∃ k : UnitaryLevelSubgroup l S Jt, (c : siegel L) • z = (k : Classicality.hU l S Jt) • z) →
        (∀ c, c ∈ Λ₁ ↔ ∃ u ∈ UlC 𝒢, ∃ k : UnitaryLevelSubgroup l S Jt, (c : siegel L) • z = u • (k : Classicality.hU l S Jt) • z) →
        (∀ (c : Λ₁) (u : 𝒢.prA.ker) (k : UnitaryLevelSubgroup l S Jt), u ∈ UlC 𝒢 → ((c : 𝒢.π.ker) : siegel L) • z = u • (k : Classicality.hU l S Jt) • z →
          ρ c = W.ρ k⁻¹) →
        FunctionDecompositionStatements.LatticeRestrictionHypotheses Λc l Λ₀ Λ₁ (Rep.of ρ) := by
  intro O' A Z₁ σ _ _ _ _ _ b J h η c Pk₁ Pk₀ τC τ P hZ hηJ hlJ hKM hA hItw n a f hI hf
  have hJ1 : Pk₁.𝒟.I = J := Pk₁.hD.I.trans (Pk₁.hE.I.trans Pk₁.hC.I)
  have hkill : ∀ x ∈ J, ∀ v : a.X, x • v = 0 := fun x hx v => by
    have h1 : x • v ∈ (Pk₁.𝒟.I • ⊤ : Submodule A a.X) := Submodule.smul_mem_smul (by rw [hJ1]; exact hx) Submodule.mem_top
    rw [hI] at h1
    exact (Submodule.mem_bot A).1 h1
  have hη : ∀ i (v : a.X), η i • v = 0 := fun i v => hkill _ (hηJ i) v
  have hl : ∀ v : a.X, ((l : ℕ) : A) • v = 0 := fun v => hkill _ hlJ v
  obtain ⟨S₀, hS₀, hShp⟩ := hsh
  have hpk := IntegralDuality.packU L l S₀ S Jt hUnr hShp
  have hpr := hpk.choose_spec.1
  have hsec := @IntegralDuality.UnitaryLevelSectionAtL.exists_section_unitary _ L _ _ l S₀ Jt _ σ _ P 𝒢.jU hA hS₀ _ hpr
  have hs := IntegralDuality.QuotientSectionFunctors.sSec (S := S) 𝒢 P hA hS₀ _ hpr _ hsec.choose_spec.1 hsec.choose_spec.2
  let _ := IntegralDuality.SectionFunctorData.punitTrivialMulAction (Classicality.OpenSiegelOrbit (Classicality.hU l S Jt))
  have hs0 := IntegralDuality.SectionFunctorData.isCommutingSection_punit hs
  have he1 := IntegralDuality.QuotientSectionFunctors.sFn1 𝒢 P hZ Pk₁ hK n a hη
  have he0 := IntegralDuality.QuotientSectionFunctors.sFn0 P Pk₀ hK n a hη
  have : NeZero l := ⟨(Fact.out : l.Prime).ne_zero⟩
  have : Finite a.X := a.fin
  have hfin : Finite (ModuleCat.of A a.X) := a.fin
  have hη' : ∀ i (v : ModuleCat.of A a.X), η i • v = 0 := hη
  have hlX := IntegralDuality.PrimePowerQuotientFinite.red_l (X := a.X) (J ^ Λ.κ n) l hl
  have hKCl' := mem_KC_iff (S := S) 𝒢 P hA
  have hW : Finite (IntegralDuality.PrimePowerQuotientFinite.wRep l hlX ((IntegralDuality.LevelPartAtL.functorInducedAction (moduleReductionFunctor (J ^ Λ.κ n)) a).comp (jKOf (S := S) 𝒢 P hA))).V :=
    IntegralDuality.PrimePowerQuotientFinite.red_fin (X := a.X) _
  refine ⟨ZMod l, inferInstance, IntegralDuality.PrimePowerQuotientFinite.wRep l hlX ((IntegralDuality.LevelPartAtL.functorInducedAction (moduleReductionFunctor (J ^ Λ.κ n)) a).comp (jKOf (S := S) 𝒢 P hA)),
    IntegralDuality.SectionFunctorData.gFun (IntegralDuality.QuotientSectionFunctors.precompAddMonoidHom (Pk₁.g n (ModuleCat.of A a.X)) b) (IntegralDuality.QuotientSectionFunctors.pointPartAtL 𝒢),
    IntegralDuality.SectionFunctorData.gFun (Pk₀.g n (ModuleCat.of A a.X)) (IntegralDuality.QuotientSectionFunctors.pointPartAtL 𝒢), IntegralDuality.SectionFunctorData.G_inj he1 hs, IntegralDuality.SectionFunctorData.G_inj he0 hs0,
    IntegralDuality.FunctionRangeComparison.rng0 he0 hs0 hKCl' l hlX (jKOf (S := S) 𝒢 P hA) (fun k => rfl),
    IntegralDuality.FunctionRangeComparison.rng1 he1 hs hKCl' l hlX (jKOf (S := S) 𝒢 P hA) (fun k => rfl),
    fun γ _ v z => IntegralDuality.SectionFunctorData.G_act he1 hs γ v z, fun γ _ v z => IntegralDuality.SectionFunctorData.G_act he0 hs0 γ v z,
    IntegralDuality.FunctionRangeComparison.gFun_hom_eq_gFun_precomp P Pk₁ Pk₀ hKM n a hη f hf _,
    fun u hu k z huz => LinearMap.ext fun v => (IntegralDuality.SectionFunctorData.th_one (IntegralDuality.LevelPartAtL.functorInducedAction (moduleReductionFunctor (J ^ Λ.κ n)) a) (jKOf (S := S) 𝒢 P hA k)
      (IntegralDuality.StabilizerAndLatticeClauses.cl8 𝒢 u hu k z huz) v).trans (Module.End.one_apply v).symm,
    IntegralDuality.StabilizerAndLatticeClauses.cl9 𝒢 _ hLat⟩
end IntegralDuality.InducedFunctionCore
end
end
section

set_option linter.unusedVariables false
namespace IntegralDuality
theorem indFnC_of (hL : Classicality.LatticeComparisonStatement.LatC) : Classicality.OrbitFunctionStatements.IndFnC := by
  intro _ L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 hr hUnr hLoc hDbl hUUd hGLd hCompatibleLevels hix
  exact IntegralDuality.InducedFunctionCore.core 𝒢 hUnr hCompatibleLevels.shp hUUd.K
    (hL L l q U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E Lc pv κ 𝒢 hr hUnr hLoc hDbl hUUd hGLd hCompatibleLevels hix)

theorem indFnC : Classicality.OrbitFunctionStatements.IndFnC := indFnC_of Classicality.latticeComparison_holds
end IntegralDuality

end
section

namespace Classicality
namespace SiegelCochainTowers
theorem siegelZigzag_holds : T.SiegelZigzag := siegelZigzagOfParts_holds kerMap_holds packageRestriction_holds UnitaryCusps.qglEx IntegralDuality.existsUnipotentQuotient_holds (rMap_holds IntegralDuality.rmC IntegralDuality.rmN IntegralDuality.rmB) five_holds desc_holds
  (unipotentAwayQuasiIso_holds (IntegralDuality.unipotentQuasiIsoKilled_of (unipotentKernel_holds IntegralDuality.indFnC latRes_holds)))
theorem upB : T.UpB := T.upBOf_holds IntegralDuality.generalLinearCohomologyBounds_holds IntegralDuality.valuationKernelBounds_holds nuEx_holds IntegralDuality.unitaryCohomologyBounds_holds siegelZigzag_holds UnitaryCusps.globEx locIw_holds
theorem siegelDataOfZigzag_holds : T.SiegelDataOfZigzag := IntegralDuality.siegel_data_of_zigzag
theorem siegelStratumInflation_holds : T.SiegelStratumInflation := IntegralDuality.siegel_stratum_unitary
theorem levelIsInducedModule_holds : T.LevelIsInducedModule := IntegralDuality.unitary_level_induced
theorem topG : T.VanishingAboveDimension₂ := IntegralDuality.top_degree_vanishing
theorem intSh : T.IntSh := intSh_holds
theorem normsNatural_holds : T.NormsNatural := IntegralDuality.natQ
end SiegelCochainTowers
end Classicality
end
