import Gln.Reciprocity.RegularWeight.HeckeAlgebras.InducedModules.LevelChangedAtSplitPlaces
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.Statements
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Annihilators.LevelAnnihilation

open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂)
open Classicality IntegralDuality.FunctionModelKernelOperator
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality

set_option maxHeartbeats 1000000 in
theorem indU_of_unitaryLevelSPartGeometry (hP : IntegralDuality.UnitaryLevelSPartGeometry) : Classicality.T.LevelIsInducedModule := by
  intro _ L _ _ l q h _ U Λ S S₀ Jt 𝒬 ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hr hUnr hd hS₀ hS hA hη hl
  beta_reduce
  obtain ⟨pr, hpr, -⟩ := hP L l S₀ S Jt hUnr hS
  obtain ⟨sp, hsp, hcm⟩ := IntegralDuality.UnitaryLevelSectionAtL.exists_section_unitary hA hS₀ pr hpr
  refine ⟨sp, hsp, fun n => ?_⟩
  refine ⟨IntegralDuality.ChangedLevelShape.levelChangedAt (Λ.w n) (fun i => NormFunctor.IwahoriPowerSubgroup (v := Λ.w n i) (2 * Rank.r) (l ^ n)) Jt,
    fun w hw => IntegralDuality.ChangedLevelShape.levelChangedAt_of_ne _ _ _ w hw, fun i => IntegralDuality.ChangedLevelShape.levelChangedAt_apply (hd.inj n) _ _ i,
    fun Sn hSn => IntegralDuality.ChangedLevelShape.shp_levJ_iwahoriPowerSubgroup hS (Λ.w n) (hd.inj n) n (fun i => ⟨(hd.off n i).1, fun e => (hd.off n i).2 i e⟩) Sn hSn,
    fun a ha => ?_⟩
  have hK := IntegralDuality.UnitaryLevelSectionAtL.levEq (jp := jp) (P := P) hd hS hA n (fun i => NormFunctor.IwahoriPowerSubgroup (v := Λ.w n i) (2 * Rank.r) (l ^ n))
    (fun i => WeightedShifting.ParahoricBlockLemmas.iwahoriPowerSubgroup_le₃ _)
  have he := IntegralDuality.QuotientSection.fnId_of_reduction P (Pk.𝒞.F n) a (rationalToAdelicUnitary₂ L) (hU l S Jt).subtype ((𝒬.D n).lev (NormFunctor.IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n)))
    (J ^ Λ.κ n) ha (Pk.e n (ModuleCat.of A a.X) : _ →+ (UUa L → _)) (Pk.hC.inj n _) (fun f => Pk.hC.rng n _ f)
    (fun u x z => Pk.hC.nat n (ModuleCat.ofHom u) x z) (fun γ x z => Pk.hC.act n _ γ x z)
  have hs : SecD P (rationalToAdelicUnitary₂ L) (((𝒬.D n).lev (NormFunctor.IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n))).map (hU l S Jt).subtype) jp sp :=
    ⟨hA.iot, fun y => (hsp y).1, fun y => IntegralDuality.UnitaryLevelSectionAtL.mem_lev hd hS hS₀ n _ _ (hsp y).2, hcm⟩
  have hsm : ∀ (c : A) (v : FX P (Pk.𝒞.F n) a), algebraMap A (𝒬.R J n) c • v = fm (Pk.𝒞.F n) (c • LinearMap.id) v := by
    intro c v; rw [Pk.𝒞.smul n a.X c v, Pk.hC.s n]; rfl
  have hK1 : ∀ k ∈ unitaryProductLevel₂ (IntegralDuality.ChangedLevelShape.levelChangedAt (Λ.w n) (fun i => NormFunctor.IwahoriPowerSubgroup (v := Λ.w n i) (2 * Rank.r) (l ^ n)) Jt), jp k ∈ P.K :=
    fun k hk => ((hK k).1 hk).2
  refine ⟨kap P a jp _ hK1, ev P (Pk.𝒞.F n) a _ jp, indM_indRep he hs hsm hK, fun k hk => rfl, fun k => hK1 k.1 k.2, fun i => ?_,
    fun Z β hβ x g => ev_ker he hs Z β hβ x g⟩
  have hop : ∀ (x : FX P (Pk.𝒞.F n) a) (z : UUa L), (Pk.e n (ModuleCat.of A a.X) : _ →+ (UUa L → _)) (𝒬.op J n i • x) z =
      ((𝒬.X n i).map fun h => (Pk.e n (ModuleCat.of A a.X) : _ →+ (UUa L → _)) x (z * ((hU l S Jt).subtype h⁻¹)⁻¹)).sum :=
    fun x z => Pk.hC.operatorDatum n _ i x z
  have ht := IntegralDuality.QuotientSection.opQ P (Pk.𝒞.F n) a (hU l S Jt).subtype (J ^ Λ.κ n) ha _ (𝒬.op J n i) (𝒬.X n i) hop
  have := kerOp he hs (𝒬.op J n i) ((𝒬.X n i).map (hU l S Jt).subtype) ht
  have e1 : ((𝒬.X n i).map (hU l S Jt).subtype).map (fun h => Finsupp.single ((sp (jp h))⁻¹ * h) (1 : Module.End A a.X)) =
      (𝒬.X n i).map fun x => Finsupp.single ((sp (jp x.1))⁻¹ * x.1) 1 := by rw [Multiset.map_map]; rfl
  rw [e1] at this
  exact this
theorem unitary_level_induced : Classicality.T.LevelIsInducedModule := indU_of_unitaryLevelSPartGeometry IntegralDuality.packU
end IntegralDuality
