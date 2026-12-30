import Gln.Reciprocity.RegularWeight.Families.Classicality.RestrictionToCell
import Gln.Reciprocity.RegularWeight.Families.Classicality.QuotientTowers
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace LadderCommutativeSquares
open KernelRepresentationMaps CocycleMapSurjKernel ConstantCochainBijection CochainShortExactLift CochainTowerShortExact InflationTowerInjection LadderInjectionTowers
variable {R : ℕ → Type} [∀ n, CommRing (R n)] {Γ Γ' Y Y' : Type} [Group Γ] [Group Γ'] [MulAction Γ Y'] [MulAction Γ' Y]
  {π : Γ →* Γ'} {s : Γ' →* Γ} {𝒜' ℬ' : IntegralDuality.InvariantDownwardFamily Γ Y'} {𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ' Y} (hI : Infl π s 𝒜' ℬ' 𝒜 ℬ) (𝒩 : RepTower R Γ)
theorem cA (b n i j v) : (((zTowerToJTower hI.sec 𝒩 𝒜' ℬ' b).f n i).f j (((iaT hI 𝒩 b).f n i).f j v)) =
    ((icT hI 𝒩 b).f n i).f j (((acT π s 𝒩 𝒜 ℬ b).f n i).f j v) := by
  refine Subtype.ext (funext fun y => (coefficientChangeMap_val₂ 𝒜' ℬ' _ j _ y).trans ?_)
  by_cases hy : 𝒜'.fr.mem (Set.range y)
  · erw [iT_f_apply_coe, iT_f_apply_coe, if_pos hy, if_pos hy]
    exact (congrArg (icC hI.sec (𝒩.N n i) b).hom (coefficientChangeMap_val₂ 𝒜 ℬ (cocycleInclusion π s (𝒩.N n i) b) j v _)).symm
  · erw [iT_f_apply_coe, iT_f_apply_coe, if_neg hy, if_neg hy]
    rfl
theorem cB (b n i j v) : (((jTowerToZTowerSucc hI.sec 𝒩 𝒜' ℬ' b).f n i).f j (((icT hI 𝒩 b).f n i).f j v)) =
    ((iaT hI 𝒩 (b + 1)).f n i).f j (((bTowerToATowerSucc π s 𝒩 𝒜 ℬ b).f n i).f j (((cTowerToBTower π s 𝒩 𝒜 ℬ b).f n i).f j v)) := by
  refine Subtype.ext (funext fun y => Subtype.ext ?_)
  refine (congrArg Subtype.val (coefficientChangeMap_val₂ 𝒜' ℬ' _ j _ y)).trans ?_
  by_cases hy : 𝒜'.fr.mem (Set.range y)
  · erw [iT_f_apply_coe, iT_f_apply_coe, if_pos hy, if_pos hy]
    have e1 := coefficientChangeMap_val₂ 𝒜 ℬ (cbM π s (𝒩.N n i) b) j v (fun k => (π (y k).1, iPsi hI (y k).2))
    have e2 := coefficientChangeMap_val₂ 𝒜 ℬ (baM π s (𝒩.N n i) b) j (((cTowerToBTower π s 𝒩 𝒜 ℬ b).f n i).f j v)
      (fun k => (π (y k).1, iPsi hI (y k).2))
    refine Eq.trans ?_ (congrArg (fun w => ((cocycleInflation hI.sec (𝒩.N n i) (b + 1)).hom w).1)
      (e2.trans (congrArg (baM π s (𝒩.N n i) b).hom e1))).symm
    funext z
    exact ((IntegralDuality.dCo_val IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (Rep.res π.ker.subtype (𝒩.N n i)) b _ z).trans (if_pos trivial)).symm
  · erw [iT_f_apply_coe, iT_f_apply_coe, if_neg hy, if_neg hy]
    funext z
    simp
end LadderCommutativeSquares
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace LadderDataConstruction
open KernelRepresentationMaps CocycleMapSurjKernel LadderInjectionTowers LadderDataStatements
def ShapiroAcyclicity : Prop := ∀ (R : ℕ → Type) [∀ n, CommRing (R n)] (U : Ultrafilter ℕ) (Γ Γ' Y Y' : Type) [Group Γ] [Group Γ']
  [MulAction Γ Y'] [MulAction Γ' Y] (π : Γ →* Γ') (s : Γ' →* Γ) (𝒜' ℬ' : IntegralDuality.InvariantDownwardFamily Γ Y') (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ' Y) (𝒩 : RepTower R Γ)
  (hI : Infl π s 𝒜' ℬ' 𝒜 ℬ) (b i j : ℕ), ∀ᶠ n in (U : Filter ℕ),
    ∀ v : ((((jRepTower hI.sec 𝒩 b).cy 𝒜' ℬ').X n i).X j),
      (((jRepTower hI.sec 𝒩 b).cy 𝒜' ℬ').X n i).d j v ∈ LinearMap.range (((icT hI 𝒩 b).f n i).f (j + 1)) →
        ∃ c, v - ((icT hI 𝒩 b).f n i).f j c ∈ (((jRepTower hI.sec 𝒩 b).cy 𝒜' ℬ').X n i).B j
section
variable {R : ℕ → Type} [∀ n, CommRing (R n)] (U : Ultrafilter ℕ) {Γ Γ' Y Y' : Type} [Group Γ] [Group Γ']
  [MulAction Γ Y'] [MulAction Γ' Y] {π : Γ →* Γ'} {s : Γ' →* Γ} {𝒜' ℬ' : IntegralDuality.InvariantDownwardFamily Γ Y'} {𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ' Y}
  (hI : Infl π s 𝒜' ℬ' 𝒜 ℬ) (𝒩 : RepTower R Γ)
def mkD (hR : ShapiroAcyclicity) : TowerLadderData U (𝒩.cy 𝒜' ℬ') fun b => (𝒩.uH π s b).cy 𝒜 ℬ where
  Z b := (zTw hI.sec 𝒩 b).cy 𝒜' ℬ'
  J b := (jRepTower hI.sec 𝒩 b).cy 𝒜' ℬ'
  A b := (aTw π s 𝒩 b).cy 𝒜 ℬ
  C b := (cTw π s 𝒩 b).cy 𝒜 ℬ
  Bp b := (bTw π s 𝒩 b).cy 𝒜 ℬ
  zj b := zTowerToJTower hI.sec 𝒩 𝒜' ℬ' b
  jz b := jTowerToZTowerSucc hI.sec 𝒩 𝒜' ℬ' b
  ac b := acT π s 𝒩 𝒜 ℬ b
  cb b := cTowerToBTower π s 𝒩 𝒜 ℬ b
  ba b := bTowerToATowerSucc π s 𝒩 𝒜 ℬ b
  ah b := aTowerToCohomologyTower π s 𝒩 𝒜 ℬ b
  ia b := iaT hI 𝒩 b
  ic b := icT hI 𝒩 b
  t0 := t0T hI 𝒩
  t0' := zeroCocycleEvalTowerMap hI 𝒩
  g0 := zerothCohomologyToATower 𝒩
  sJ b := strictShortExact_zTowerToJTower hI.sec 𝒩 𝒜' ℬ' U b
  sC b := strictShortExact_cTowerToBTower π s 𝒩 𝒜 ℬ U b
  sA b := sA_all π s 𝒩 𝒜 ℬ b
  cA := LadderCommutativeSquares.cA hI 𝒩
  cB := LadderCommutativeSquares.cB hI 𝒩
  injA := eventually_injective_cocycleInflation hI 𝒩
  injC := injC hI 𝒩
  t0l := t0l hI 𝒩
  t0r := t0r hI 𝒩
  g0b := g0b 𝒩
  rel b i j := hR R U Γ Γ' Y Y' π s 𝒜' ℬ' 𝒜 ℬ 𝒩 hI b i j
end
theorem lDat_of (hR : ShapiroAcyclicity) : LadderDataStatements.T.TowerLadderDataExists := fun R _ U Γ Γ' Y Y' _ _ _ _ π s 𝒜' ℬ' 𝒜 ℬ 𝒩 hI =>
  ⟨mkD U hI 𝒩 hR⟩
end LadderDataConstruction
end Classicality
end
end
section

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace LadderShapiroAcyclicity
theorem shapiroAcyclicity_holds : LadderDataConstruction.ShapiroAcyclicity := fun R _ U Γ Γ' Y Y' _ _ _ _ π s 𝒜' ℬ' 𝒜 ℬ 𝒩 hI b i j =>
  Filter.Eventually.of_forall fun n v hv => CoboundaryPrismNaturality.rel_pt hI (𝒩.N n i) b j v hv
end LadderShapiroAcyclicity
theorem lDat_holds : LadderDataStatements.T.TowerLadderDataExists := LadderDataConstruction.lDat_of LadderShapiroAcyclicity.shapiroAcyclicity_holds
end Classicality
end
end
section

namespace Classicality
theorem ladderExists_holds : DegreewiseTowerProperties.T.LadderExists :=
  LadderDataStatements.ladderExists_of FormalLadderSecondSequence.formalLadder_holds (LadderDataConstruction.lDat_of LadderShapiroAcyclicity.shapiroAcyclicity_holds)
end Classicality
end
