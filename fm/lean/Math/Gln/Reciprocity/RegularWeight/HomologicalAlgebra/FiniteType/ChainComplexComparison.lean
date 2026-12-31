import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.FiniteType.TensorResolution
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.LevelChangeMap
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.FiniteType.HomologyViaResolution
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.SquareZeroRing
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CohomologyBounds.CoherentBaseChange
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.PerfectPairingCharacterModule
import Gln.Reciprocity.RegularWeight.Algebra.CommutativeRings.CoherentRings
import Gln.Reciprocity.RegularWeight.AutomorphicForms.TaylorWilesLevel.ResidualCohomologyFinite
import Gln.Reciprocity.RegularWeight.AutomorphicForms.TaylorWilesLevel.CongruenceGeometricDatum
section
open CategoryTheory MonoidalCategory
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.ChainComparisonHomotopyEquiv
open FreeResolutionFromExactness KerImHomotopyInvariance
variable {Γ S : Type} [Group Γ] [MulAction Γ S] (R : FiniteFreeGroupRingResolution Γ S)
local instance (priority := high) repModZ (M : Rep.{0} ℤ Γ) : Module ℤ M.V := M.hV2
local instance (priority := high) repLinZ : Linear ℤ (Rep.{0} ℤ Γ) := Rep.instLinear
variable (M : Rep.{0} ℤ Γ)
def inhomogeneousBarHomotopyEquiv : HomotopyEquiv (groupHomology.inhomogeneousChains (M ⊗ vRep Γ S))
    ((Rep.barComplex ℤ Γ).coinvariantsTensorObj (M ⊗ vRep Γ S)) :=
  HomotopyEquiv.ofIso (groupHomology.inhomogeneousChainsIso _)
def barStandardCoinvariantsComparison : (Rep.barComplex ℤ Γ).coinvariantsTensorObj (M ⊗ vRep Γ S) ≅
    (Rep.standardComplex ℤ Γ).coinvariantsTensorObj (M ⊗ vRep Γ S) :=
  (((Rep.coinvariantsTensor ℤ Γ).obj (M ⊗ vRep Γ S)).mapHomologicalComplex _).mapIso (Rep.barComplex.isoStandardComplex ℤ Γ)
def standardTensorCoinvariantsIso : (Rep.standardComplex ℤ Γ).coinvariantsTensorObj (M ⊗ vRep Γ S) ≅ (tStd (vRep Γ S)).coinvariantsTensorObj M :=
  HomologicalComplex.Hom.isoOfComponents (fun i => (Rep.coinvariantsFunctor ℤ Γ).mapIso (α_ M (vRep Γ S) _)) (by
    rintro i j (h : j + 1 = i)
    subst h
    simp only [Functor.mapHomologicalComplex_obj_d]
    change (Rep.coinvariantsFunctor ℤ Γ).map _ ≫ (Rep.coinvariantsFunctor ℤ Γ).map _ =
      (Rep.coinvariantsFunctor ℤ Γ).map _ ≫ (Rep.coinvariantsFunctor ℤ Γ).map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    exact (MonoidalCategory.associator_naturality_right _ _ _).symm)
def tensorStandardFreeHomotopyEquiv : HomotopyEquiv ((tStd (vRep Γ S)).coinvariantsTensorObj M) ((freeResolutionComplex R).coinvariantsTensorObj M) :=
  ((Rep.coinvariantsTensor ℤ Γ).obj M).mapHomotopyEquiv (ProjectiveResolution.homotopyEquiv (tRes (vRep Γ S)) (permutationProjectiveResolution R))
def chainsResolutionHomotopyEquiv : HomotopyEquiv (groupHomology.inhomogeneousChains (M ⊗ vRep Γ S)) ((freeResolutionComplex R).coinvariantsTensorObj M) :=
  ((inhomogeneousBarHomotopyEquiv M).trans (HomotopyEquiv.ofIso (barStandardCoinvariantsComparison M))).trans ((HomotopyEquiv.ofIso (standardTensorCoinvariantsIso M)).trans (tensorStandardFreeHomotopyEquiv R M))

def resolutionElement (r : ℕ) (g : Fin r → Γ) (v : vRep Γ S) : (freeResolutionComplex R).X r :=
  ((ProjectiveResolution.homotopyEquiv (tRes (vRep Γ S)) (permutationProjectiveResolution R)).hom.f r).hom
    (v ⊗ₜ ((Rep.barComplex.isoStandardComplex ℤ Γ).hom.f r).hom (Finsupp.single g (MonoidAlgebra.single 1 1)))
theorem chainsResolutionHomotopyEquiv_single (r : ℕ) (g : Fin r → Γ) (m : M) (v : vRep Γ S) :
    ((chainsResolutionHomotopyEquiv R M).hom.f r).hom (Finsupp.single g (m ⊗ₜ v)) = Rep.coinvariantsTensorMk M _ m (resolutionElement R r g v) := by
  have e1 : ((inhomogeneousBarHomotopyEquiv M).hom.f r).hom (Finsupp.single g (m ⊗ₜ v)) =
      Rep.coinvariantsTensorMk (M ⊗ vRep Γ S) ((Rep.barComplex ℤ Γ).X r) (m ⊗ₜ v)
        (Finsupp.single g (MonoidAlgebra.single 1 1)) := by
    show ((Rep.coinvariantsTensorFreeLEquiv (M ⊗ vRep Γ S) (Fin r → Γ)).toModuleIso.inv).hom
      (Finsupp.single g (m ⊗ₜ v)) = _
    exact Rep.finsuppToCoinvariantsTensorFree_single (A := M ⊗ vRep Γ S) g (m ⊗ₜ v)
  change ((tensorStandardFreeHomotopyEquiv R M).hom.f r).hom (((standardTensorCoinvariantsIso M).hom.f r).hom (((barStandardCoinvariantsComparison M).hom.f r).hom (((inhomogeneousBarHomotopyEquiv M).hom.f r).hom _))) = _
  rw [e1]
  rfl
theorem chainsResolutionHomotopyEquiv_nat {M' : Rep.{0} ℤ Γ} (u : M ⟶ M') (r : ℕ) :
    ((chainsResolutionHomotopyEquiv R M').hom.f r).hom ∘ₗ Finsupp.mapRange.linearMap (u ▷ vRep Γ S).hom.toLinearMap =
      (((Rep.coinvariantsTensor ℤ Γ).map u).app ((freeResolutionComplex R).X r)).hom ∘ₗ ((chainsResolutionHomotopyEquiv R M).hom.f r).hom := by
  refine Finsupp.lhom_ext' fun g => TensorProduct.ext' fun m v => ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]
  erw [chainsResolutionHomotopyEquiv_single R M' r g (u.hom m) v]
  change _ = (((Rep.coinvariantsTensor ℤ Γ).map u).app ((freeResolutionComplex R).X r)).hom (((chainsResolutionHomotopyEquiv R M).hom.f r).hom (Finsupp.single g (m ⊗ₜ v)))
  erw [chainsResolutionHomotopyEquiv_single R M r g m v]
  rfl
end IntegralDuality.ChainComparisonHomotopyEquiv

open CategoryTheory MonoidalCategory
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.CoinvariantChainIdentification
open FreeResolutionFromExactness KerImHomotopyInvariance ChainComparisonHomotopyEquiv FreeCoinvariantsNaturality CochainMapFunctoriality
variable {Γ S : Type} [Group Γ] [MulAction Γ S] (R : FiniteFreeGroupRingResolution Γ S)
local instance (priority := high) repModZ (M : Rep.{0} ℤ Γ) : Module ℤ M.V := M.hV2
local instance (priority := high) repLinZ : Linear ℤ (Rep.{0} ℤ Γ) := Rep.instLinear
local instance (priority := high) finsupp_intModule {α V : Type} [AddCommGroup V] [Module ℤ V] : Module ℤ (α →₀ V) :=
  Finsupp.module α V
variable (Γ S) in
def permutationModuleIso : permutationModuleRep ℤ Γ S ≅ vRep Γ S :=
  Rep.mkIso (Representation.Equiv.mk (LinearEquiv.refl ℤ (S →₀ ℤ)) fun g => by
    refine Finsupp.lhom_ext fun s c => ?_
    simp [vRho, Top.finRho])
def finsuppIsoTensorPermutation (M : Rep.{0} ℤ Γ) : Rep.of (Top.finRho S M.ρ) ≅ M ⊗ vRep Γ S :=
  ⟨finsuppToTensorPermutation M, tensorPermutationToFinsupp M, finsuppToTensorPermutation_comp_inv M, tensorPermutationToFinsupp_comp_inv M⟩ ≪≫ whiskerLeftIso M (permutationModuleIso Γ S)
theorem finsuppIsoTensorPermutation_naturality {M M' : Rep.{0} ℤ Γ} (u : M ⟶ M') : FinsuppRepMap u ≫ (finsuppIsoTensorPermutation M').hom = (finsuppIsoTensorPermutation M).hom ≫ (u ▷ vRep Γ S) := by
  have h0 : tensorPermutationToFinsupp M ≫ FinsuppRepMap u ≫ finsuppToTensorPermutation M' = u ▷ permutationModuleRep ℤ Γ S := by
    rw [← Category.assoc, ← nat u, Category.assoc, tensorPermutationToFinsupp_comp_inv, Category.comp_id]
  have h1 : FinsuppRepMap u ≫ finsuppToTensorPermutation M' = finsuppToTensorPermutation M ≫ u ▷ permutationModuleRep ℤ Γ S := by
    calc FinsuppRepMap u ≫ finsuppToTensorPermutation M' = (finsuppToTensorPermutation M ≫ tensorPermutationToFinsupp M) ≫ FinsuppRepMap u ≫ finsuppToTensorPermutation M' := by rw [finsuppToTensorPermutation_comp_inv, Category.id_comp]
      _ = finsuppToTensorPermutation M ≫ u ▷ permutationModuleRep ℤ Γ S := by rw [Category.assoc, h0]
  change FinsuppRepMap u ≫ finsuppToTensorPermutation M' ≫ M' ◁ (permutationModuleIso Γ S).hom = (finsuppToTensorPermutation M ≫ M ◁ (permutationModuleIso Γ S).hom) ≫ u ▷ vRep Γ S
  rw [← Category.assoc, h1, Category.assoc, ← whisker_exchange, Category.assoc]
variable (S) in
abbrev chainZ (M : Rep.{0} ℤ Γ) : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  groupHomology.inhomogeneousChains (Rep.of (Top.finRho S M.ρ))
def finsuppChainsHomotopyEquiv (M : Rep.{0} ℤ Γ) : HomotopyEquiv (chainZ S M) ((freeResolutionComplex R).coinvariantsTensorObj M) :=
  (HomotopyEquiv.ofIso ((groupHomology.chainsFunctor ℤ Γ).mapIso (finsuppIsoTensorPermutation M))).trans (chainsResolutionHomotopyEquiv R M)
def chainComparisonCoord (M : Rep.{0} ℤ Γ) (r : ℕ) (z : (Fin r → Γ) →₀ (S →₀ M.V)) : Fin (R.m r) → M.V :=
  finE M (R.m r) (((finsuppChainsHomotopyEquiv R M).hom.f r).hom z)
theorem chainComparisonCoord_naturality {M M' : Rep.{0} ℤ Γ} (u : M ⟶ M') (r : ℕ) (z : (Fin r → Γ) →₀ (S →₀ M.V)) :
    chainComparisonCoord R M' r (Finsupp.mapRange.linearMap (FinsuppRepMap u).hom.toLinearMap z) = fun j => u.hom (chainComparisonCoord R M r z j) := by
  have h1 : ∀ (M : Rep.{0} ℤ Γ) (w : (Fin r → Γ) →₀ (S →₀ M.V)), ((finsuppChainsHomotopyEquiv R M).hom.f r).hom w =
      ((chainsResolutionHomotopyEquiv R M).hom.f r).hom (Finsupp.mapRange.linearMap (finsuppIsoTensorPermutation M).hom.hom.toLinearMap w) := fun M w => by
    change ((chainsResolutionHomotopyEquiv R M).hom.f r).hom (((groupHomology.chainsMap (MonoidHom.id Γ) (finsuppIsoTensorPermutation M).hom).f r).hom w) = _
    rw [groupHomology.chainsMap_id_f_hom_eq_mapRange]
  have h2 : Finsupp.mapRange.linearMap (finsuppIsoTensorPermutation M').hom.hom.toLinearMap (Finsupp.mapRange.linearMap (FinsuppRepMap u).hom.toLinearMap z) =
      Finsupp.mapRange.linearMap (u ▷ vRep Γ S).hom.toLinearMap
        (Finsupp.mapRange.linearMap (finsuppIsoTensorPermutation M).hom.hom.toLinearMap z) := by
    have hc : ∀ a, (finsuppIsoTensorPermutation M').hom.hom ((FinsuppRepMap u).hom a) = (u ▷ vRep Γ S).hom ((finsuppIsoTensorPermutation M).hom.hom a) := fun a =>
      congrArg (fun f : Rep.of (Top.finRho S M.ρ) ⟶ M' ⊗ vRep Γ S => f.hom a) (finsuppIsoTensorPermutation_naturality u)
    refine Finsupp.ext fun g => ?_
    simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply]
    exact hc _
  unfold chainComparisonCoord
  rw [h1 M', h2, h1 M]
  have h3 := LinearMap.congr_fun (chainsResolutionHomotopyEquiv_nat R M u r) (Finsupp.mapRange.linearMap (finsuppIsoTensorPermutation M).hom.hom.toLinearMap z)
  exact (congrArg (finE M' (R.m r)) h3).trans (coinvariantsFreeEquiv_naturality M u _)
end IntegralDuality.CoinvariantChainIdentification
end
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.ShortComplexHomologyIso
open KerImHomotopyInvariance
section sc
variable {R : Type} [Ring R]
theorem iCycles_mem (S : ShortComplex (ModuleCat.{0} R)) (y : S.cycles) : S.iCycles.hom y ∈ LinearMap.ker S.g.hom :=
  LinearMap.mem_ker.2 (congrArg (fun f => f.hom y) S.iCycles_g)
theorem scIso_π (S : ShortComplex (ModuleCat.{0} R)) (y : S.cycles) :
    scIso S (S.homologyπ.hom y) = Submodule.Quotient.mk ⟨S.iCycles.hom y, iCycles_mem S y⟩ := by
  have h1 := congrArg (fun f => f.hom y) S.π_moduleCatCyclesIso_hom
  have h2 := congrArg (fun f => f.hom y) S.moduleCatCyclesIso_hom_i
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1 h2
  unfold scIso
  erw [LinearEquiv.trans_apply, Iso.toLinearEquiv_apply, h1]
  erw [Submodule.quotEquivOfEq_mk]
  exact congrArg Submodule.Quotient.mk (Subtype.ext h2)
variable {ι : Type} {c : ComplexShape ι}
theorem scIso_nat {K L : HomologicalComplex (ModuleCat.{0} R) c} (φ : K ⟶ L) (j : ι) (x : K.homology j) :
    scIso (L.sc j) ((HomologicalComplex.homologyMap φ j).hom x) = kerImMap φ j (scIso (K.sc j) x) := by
  obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ j)).1 inferInstance x
  have h1 := congrArg (fun f => f.hom y) (HomologicalComplex.homologyπ_naturality φ j)
  have h2 := congrArg (fun f => f.hom y) (HomologicalComplex.cyclesMap_i φ j)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1 h2
  change scIso (L.sc j) ((HomologicalComplex.homologyMap φ j).hom ((K.homologyπ j).hom y)) =
    kerImMap φ j (scIso (K.sc j) ((K.homologyπ j).hom y))
  rw [h1]
  erw [scIso_π, scIso_π]
  exact congrArg Submodule.Quotient.mk (Subtype.ext h2)
end sc
end IntegralDuality.ShortComplexHomologyIso

open CategoryTheory
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.IntegralChainIdentification
open KerImHomotopyInvariance FreeResolutionFromExactness ChainComparisonHomotopyEquiv FreeCoinvariantsNaturality CoinvariantChainIdentification ShortComplexHomologyIso CochainMapFunctoriality
variable {Γ S Λ N : Type} [Group Γ] [MulAction Γ S] [CommRing Λ] [AddCommGroup N] [Module Λ N]
def intRepresentation₂ (ρ : Representation Λ Γ N) : Representation ℤ Γ N where
  toFun γ := (ρ γ).toAddMonoidHom.toIntLinearMap
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
abbrev intRep₃ (ρ : Representation Λ Γ N) : Rep.{0} ℤ Γ := Rep.of (intRepresentation₂ ρ)
variable (S) in
abbrev chainL (ρ : Representation Λ Γ N) : ChainComplex (ModuleCat.{0} Λ) ℕ :=
  groupHomology.inhomogeneousChains (Rep.of (Top.finRho S ρ))
theorem smul_neg_one_pow {X : Type} [AddCommGroup X] [Module Λ X] (n : ℕ) (x : X) :
    ((-1 : Λ) ^ n) • x = ((-1 : ℤ) ^ n) • x := by
  rw [← Int.cast_smul_eq_zsmul Λ ((-1 : ℤ) ^ n) x]
  push_cast
  rfl
theorem chain_d_int_eq_chain_d (ρ : Representation Λ Γ N) (i j : ℕ) (x : (chainL S ρ).X i) :
    ((chainZ S (intRep₃ ρ)).d i j).hom x = ((chainL S ρ).d i j).hom x := by
  by_cases h : (ComplexShape.down ℕ).Rel i j
  · obtain rfl : i = j + 1 := h.symm
    rw [groupHomology.inhomogeneousChains.d_def, groupHomology.inhomogeneousChains.d_def]
    induction x using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | single g a =>
      rw [groupHomology.inhomogeneousChains.d_single, groupHomology.inhomogeneousChains.d_single]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      exact (int_smul_eq_zsmul _ _ _).trans (smul_neg_one_pow (Λ := Λ) _ _).symm
  · rw [HomologicalComplex.shape _ _ _ h, HomologicalComplex.shape _ _ _ h]
    rfl
variable (R : FiniteFreeGroupRingResolution Γ S) (ρ : Representation Λ Γ N) (r : ℕ)
def chainHomologyAddEquivInt : HqK (chainL S ρ) r ≃+ HqK (chainZ S (intRep₃ ρ)) r :=
  kerImAddEquiv (AddEquiv.refl _) (AddEquiv.refl _) (AddEquiv.refl _) (fun x => chain_d_int_eq_chain_d ρ _ _ x) (fun x => chain_d_int_eq_chain_d ρ _ _ x)
theorem next_eq : (ComplexShape.down ℕ).next r = r - 1 := by
  cases r with
  | zero => simp
  | succ r => simp
theorem idx_aux {Q : Type} [Ring Q] (K : ChainComplex (ModuleCat.{0} Q) ℕ) (i k : ℕ)
    (hi : (ComplexShape.down ℕ).prev r = i) (hk : (ComplexShape.down ℕ).next r = k) :
    ∃ e : HqK K r ≃+ KernelModRange (K.d i r).hom (K.d r k).hom, ∀ x hx hx',
      e (Submodule.Quotient.mk ⟨x, hx⟩) = Submodule.Quotient.mk ⟨x, hx'⟩ := by
  subst hi hk
  exact ⟨AddEquiv.refl _, fun _ _ _ => rfl⟩
def sIdx {Q : Type} [Ring Q] (K : ChainComplex (ModuleCat.{0} Q) ℕ) : HqK K r ≃+ KernelModRange (K.d (r + 1) r).hom (K.d r (r - 1)).hom :=
  (idx_aux r K (r + 1) (r - 1) (ChainComplex.prev ℕ r) (next_eq r)).choose
theorem sIdx_mk {Q : Type} [Ring Q] (K : ChainComplex (ModuleCat.{0} Q) ℕ) (x : K.X r) hx hx' :
    sIdx r K (Submodule.Quotient.mk ⟨x, hx⟩) = Submodule.Quotient.mk ⟨x, hx'⟩ :=
  (idx_aux r K (r + 1) (r - 1) (ChainComplex.prev ℕ r) (next_eq r)).choose_spec x hx hx'
theorem hfTr (x : ((freeResolutionComplex R).coinvariantsTensorObj (intRep₃ ρ)).X (r + 1)) :
    chainDifferentialLinear ρ (R.d r) (finE (intRep₃ ρ) (R.m (r + 1)) x) =
      finE (intRep₃ ρ) (R.m r) ((((freeResolutionComplex R).coinvariantsTensorObj (intRep₃ ρ)).d (r + 1) r).hom x) := by
  rw [Functor.mapHomologicalComplex_obj_d, freeResolutionComplex_d]
  exact (coinvariantsFreeEquiv_map_eq_sum (intRep₃ ρ) (R.d r) x).symm
theorem hgTr (x : ((freeResolutionComplex R).coinvariantsTensorObj (intRep₃ ρ)).X r) :
    dTo ρ R r (finE (intRep₃ ρ) (R.m r) x) =
      finE (intRep₃ ρ) (R.m (r - 1)) ((((freeResolutionComplex R).coinvariantsTensorObj (intRep₃ ρ)).d r (r - 1)).hom x) := by
  cases r with
  | zero =>
    rw [HomologicalComplex.shape _ _ _ (by simp)]
    exact (map_zero (finE (intRep₃ ρ) (R.m 0))).symm
  | succ r => exact hfTr R ρ r x
def sFin : KernelModRange ((((freeResolutionComplex R).coinvariantsTensorObj (intRep₃ ρ)).d (r + 1) r).hom)
    ((((freeResolutionComplex R).coinvariantsTensorObj (intRep₃ ρ)).d r (r - 1)).hom) ≃+ HqL (chainDifferentialLinear ρ (R.d r)) (dTo ρ R r) :=
  kerImAddEquiv (finE (intRep₃ ρ) (R.m (r + 1))) (finE (intRep₃ ρ) (R.m r)) (finE (intRep₃ ρ) (R.m (r - 1))) (hfTr R ρ r) (hgTr R ρ r)
def eAdd : HqK (chainL S ρ) r ≃+ HqL (chainDifferentialLinear ρ (R.d r)) (dTo ρ R r) :=
  (chainHomologyAddEquivInt ρ r).trans ((kerImEquivOfHomotopyEquiv (finsuppChainsHomotopyEquiv R (intRep₃ ρ)) r).toAddEquiv.trans ((sIdx r _).trans (sFin R ρ r)))
theorem eAdd_mk (z : (chainL S ρ).X r) hz h :
    eAdd R ρ r (Submodule.Quotient.mk ⟨z, hz⟩) = Submodule.Quotient.mk ⟨chainComparisonCoord R (intRep₃ ρ) r z, h⟩ := by
  change sFin R ρ r (sIdx r _ (Submodule.Quotient.mk ⟨((finsuppChainsHomotopyEquiv R (intRep₃ ρ)).hom.f r).hom z, _⟩)) = _
  refine (congrArg (sFin R ρ r) (sIdx_mk r _ _ _ ?_)).trans rfl
  refine LinearMap.mem_ker.2 ((finE (intRep₃ ρ) (R.m (r - 1))).injective ?_)
  rw [← hgTr]
  exact (LinearMap.mem_ker.1 h).trans (map_zero _).symm
end IntegralDuality.IntegralChainIdentification
end
end
end
section
open CategoryTheory
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.HomologyFiniteType
open KerImHomotopyInvariance FreeResolutionFromExactness ChainComparisonHomotopyEquiv FreeCoinvariantsNaturality CoinvariantChainIdentification ShortComplexHomologyIso IntegralChainIdentification CochainMapFunctoriality
variable {Γ S Λ N N' : Type} [Group Γ] [MulAction Γ S] [CommRing Λ] [AddCommGroup N] [Module Λ N] [AddCommGroup N']
  [Module Λ N'] (R : FiniteFreeGroupRingResolution Γ S) (ρ : Representation Λ Γ N) (ρ' : Representation Λ Γ N') (r : ℕ)
def uRep (u : N →ₗ[Λ] N') (hu : ∀ γ v, ρ' γ (u v) = u (ρ γ v)) : intRep₃ ρ ⟶ intRep₃ ρ' :=
  Rep.ofHom ⟨u.toAddMonoidHom.toIntLinearMap, fun g => LinearMap.ext fun v => (hu g v).symm⟩
theorem chainComparisonCoord_mapRange (u : N →ₗ[Λ] N') (hu : ∀ γ v, ρ' γ (u v) = u (ρ γ v)) (z : (chainL S ρ).X r) :
    chainComparisonCoord R (intRep₃ ρ') r (Finsupp.mapRange.linearMap (Finsupp.mapRange.linearMap u) z) = fun j => u (chainComparisonCoord R (intRep₃ ρ) r z j) :=
  chainComparisonCoord_naturality R (uRep ρ ρ' u hu) r z
theorem chainComparisonCoord_smul (c : Λ) (z : (chainL S ρ).X r) : chainComparisonCoord R (intRep₃ ρ) r (c • z) = c • chainComparisonCoord R (intRep₃ ρ) r z := by
  have h : c • z = Finsupp.mapRange.linearMap (Finsupp.mapRange.linearMap (c • LinearMap.id : N →ₗ[Λ] N)) z := by
    refine Finsupp.ext fun g => Finsupp.ext fun s => ?_
    simp
  rw [h, chainComparisonCoord_mapRange R ρ ρ r _ (fun γ v => by simp)]
  rfl
theorem chainComparisonCoord_mem_ker (z : (chainL S ρ).X r) (hz : z ∈ LinearMap.ker ((chainL S ρ).d r ((ComplexShape.down ℕ).next r)).hom) :
    chainComparisonCoord R (intRep₃ ρ) r z ∈ LinearMap.ker (dTo ρ R r) := by
  rw [LinearMap.mem_ker]
  unfold chainComparisonCoord
  rw [hgTr]
  have h1 : ((chainZ S (intRep₃ ρ)).d r ((ComplexShape.down ℕ).next r)).hom z = 0 := (chain_d_int_eq_chain_d ρ _ _ z).trans hz
  have h2 : ((chainZ S (intRep₃ ρ)).d r (r - 1)).hom z = 0 := by rw [← next_eq r]; exact h1
  have h4 : ((((freeResolutionComplex R).coinvariantsTensorObj (intRep₃ ρ)).d r (r - 1)).hom (((finsuppChainsHomotopyEquiv R (intRep₃ ρ)).hom.f r).hom z)) = 0 := by
    have h3 := congrArg (fun f => f.hom z) ((finsuppChainsHomotopyEquiv R (intRep₃ ρ)).hom.comm r (r - 1))
    exact h3.trans ((congrArg (((finsuppChainsHomotopyEquiv R (intRep₃ ρ)).hom.f (r - 1)).hom) h2).trans (map_zero _))
  exact (congrArg (finE (intRep₃ ρ) (R.m (r - 1))) h4).trans (map_zero _)
theorem eAdd_smul (c : Λ) (q : HqK (chainL S ρ) r) : eAdd R ρ r (c • q) = c • eAdd R ρ r q := by
  induction q using Submodule.Quotient.induction_on with | H x =>
  obtain ⟨z, hz⟩ := x
  have hcz : c • z ∈ LinearMap.ker ((chainL S ρ).d r ((ComplexShape.down ℕ).next r)).hom := Submodule.smul_mem _ c hz
  change eAdd R ρ r (Submodule.Quotient.mk ⟨c • z, hcz⟩) = c • eAdd R ρ r (Submodule.Quotient.mk ⟨z, hz⟩)
  rw [eAdd_mk R ρ r _ hcz (chainComparisonCoord_mem_ker R ρ r _ hcz), eAdd_mk R ρ r _ hz (chainComparisonCoord_mem_ker R ρ r _ hz)]
  change _ = Submodule.Quotient.mk (c • _)
  congr 1
  exact Subtype.ext (chainComparisonCoord_smul R ρ r c z)
def eLin : HqK (chainL S ρ) r ≃ₗ[Λ] HqL (chainDifferentialLinear ρ (R.d r)) (dTo ρ R r) :=
  { eAdd R ρ r with map_smul' := eAdd_smul R ρ r }
def eHom : groupHomology (Rep.of (Top.finRho S ρ)) r ≃ₗ[Λ] HqL (chainDifferentialLinear ρ (R.d r)) (dTo ρ R r) :=
  (scIso ((chainL S ρ).sc r)).trans (eLin R ρ r)
theorem eHom_apply (x : groupHomology (Rep.of (Top.finRho S ρ)) r) :
    eHom R ρ r x = eLin R ρ r (scIso ((chainL S ρ).sc r) x) := rfl
theorem map_apply (u : N →ₗ[Λ] N') (hu : ∀ γ v, ρ' γ (u v) = u (ρ γ v)) (x : groupHomology (Rep.of (Top.finRho S ρ)) r) :
    scIso ((chainL S ρ').sc r) ((groupHomology.map (MonoidHom.id Γ) (finHom ρ ρ' u hu) r).hom x) =
      kerImMap (groupHomology.chainsMap (MonoidHom.id Γ) (finHom ρ ρ' u hu)) r (scIso ((chainL S ρ).sc r) x) :=
  scIso_nat _ r x
theorem eHom_nat (u : N →ₗ[Λ] N') (hu : ∀ γ v, ρ' γ (u v) = u (ρ γ v))
    (hf : ∀ x, chainDifferentialLinear ρ' (R.d r) (u.compLeft _ x) = u.compLeft _ (chainDifferentialLinear ρ (R.d r) x))
    (hg : ∀ x, dTo ρ R r x = 0 → dTo ρ' R r (u.compLeft _ x) = 0) (x : groupHomology (Rep.of (Top.finRho S ρ)) r) :
    eHom R ρ' r ((groupHomology.map (MonoidHom.id Γ) (finHom ρ ρ' u hu) r).hom x) =
      kerImLinearMap (u.compLeft _) (u.compLeft _) hf hg (eHom R ρ r x) := by
  rw [eHom_apply, eHom_apply, map_apply]
  generalize scIso ((chainL S ρ).sc r) x = q
  induction q using Submodule.Quotient.induction_on with | H y =>
  obtain ⟨z, hz⟩ := y
  have hz' := map_ker (groupHomology.chainsMap (B := Rep.of (Top.finRho S ρ')) (MonoidHom.id Γ) (finHom ρ ρ' u hu)) r z hz
  change eAdd R ρ' r (Submodule.Quotient.mk ⟨_, hz'⟩) = kerImLinearMap (u.compLeft _) (u.compLeft _) hf hg
    (eAdd R ρ r (Submodule.Quotient.mk ⟨z, hz⟩))
  rw [eAdd_mk R ρ' r _ hz' (chainComparisonCoord_mem_ker R ρ' r _ hz'), eAdd_mk R ρ r _ hz (chainComparisonCoord_mem_ker R ρ r _ hz)]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change chainComparisonCoord R (intRep₃ ρ') r (((groupHomology.chainsMap (B := Rep.of (Top.finRho S ρ')) (MonoidHom.id Γ)
    (finHom ρ ρ' u hu)).f r).hom z) =
    fun j => u (chainComparisonCoord R (intRep₃ ρ) r z j)
  rw [groupHomology.chainsMap_id_f_hom_eq_mapRange]
  exact chainComparisonCoord_mapRange R ρ ρ' r u hu z
theorem groupHomology_finsupp_equiv_kerIm_holds : HomT := fun _ _ _ _ _ _ R r =>
  ⟨fun _ _ _ ρ => eHom R ρ r, fun _ _ _ _ _ _ ρ ρ' u hu hf hg x => eHom_nat R ρ ρ' r u hu hf hg x⟩
end IntegralDuality.HomologyFiniteType

open CategoryTheory
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.CompactCohomologyFiniteType
open KerImHomotopyInvariance FreeResolutionFromExactness FreeCoinvariantsNaturality IntegralChainIdentification
variable {Γ S Λ N : Type} [Group Γ] [MulAction Γ S] [CommRing Λ] [AddCommGroup N] [Module Λ N]
  (R : FiniteFreeGroupRingResolution Γ S) (ρ : Representation Λ Γ N)
theorem outgoing_comp_chainDifferentialLinear (r : ℕ) : dTo ρ R r ∘ₗ chainDifferentialLinear ρ (R.d r) = 0 := by
  cases r with
  | zero => exact LinearMap.zero_comp _
  | succ r =>
    refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := (finE (intRep₃ ρ) (R.m (r + 1 + 1))).surjective y
    change chainDifferentialLinear ρ (R.d r) (chainDifferentialLinear ρ (R.d (r + 1)) (finE (intRep₃ ρ) (R.m (r + 1 + 1)) x)) = 0
    rw [hfTr R ρ (r + 1) x, hfTr R ρ r]
    have h := congrArg (fun f => f.hom x) (((freeResolutionComplex R).coinvariantsTensorObj (intRep₃ ρ)).d_comp_d (r + 1 + 1) (r + 1) r)
    exact (congrArg (finE (intRep₃ ρ) (R.m r)) h).trans (map_zero _)
end IntegralDuality.CompactCohomologyFiniteType
namespace IntegralDuality.CompactCohomologyFiniteType
theorem compactCohomologyFiniteness_holds : CompactCohomologyFiniteness := by
  intro Γ Y S Λ N _ _ _ _ _ _ 𝒮 n X R ρ j
  have hD := Top.dual Γ Y S Λ N 𝒮 n X ρ
  refine ⟨fun h => ((hD j).1 h).2, fun hN => ?_, fun hC hF hFi => ?_⟩
  · by_cases hj : n < j
    · have := ((hD j).1 hj).2
      exact Finite.of_subsingleton
    · obtain ⟨e, -⟩ := (hD (n - j)).2 (Nat.sub_le n j)
      rw [Nat.sub_sub_self (Nat.le_of_not_lt hj)] at e
      have := hqFin Λ _ _ _ (chainDifferentialLinear ρ (R.d (n - j))) (dTo ρ R (n - j)) inferInstance
      exact Finite.of_equiv _ ((HomologyFiniteType.eHom R ρ (n - j)).symm.trans e).toEquiv
  · by_cases hj : n < j
    · have := ((hD j).1 hj).2
      exact Module.finitePresentation_of_projective _ _
    · obtain ⟨e, -⟩ := (hD (n - j)).2 (Nat.sub_le n j)
      rw [Nat.sub_sub_self (Nat.le_of_not_lt hj)] at e
      have := kerImFinitePresentation_holds Λ _ _ _ (chainDifferentialLinear ρ (R.d (n - j))) (dTo ρ R (n - j)) hC (outgoing_comp_chainDifferentialLinear R ρ (n - j)) inferInstance
        inferInstance inferInstance inferInstance inferInstance inferInstance
      exact Module.FinitePresentation.of_equiv ((HomologyFiniteType.eHom R ρ (n - j)).symm.trans e)
end IntegralDuality.CompactCohomologyFiniteType
end
end
end
section
namespace IntegralDuality
theorem groupHomology_finsupp_equiv_kerIm : HomT := HomologyFiniteType.groupHomology_finsupp_equiv_kerIm_holds
theorem hcsFin : CompactCohomologyFiniteness := CompactCohomologyFiniteType.compactCohomologyFiniteness_holds
end IntegralDuality
end
section
namespace IntegralDuality

theorem finTop (hD : IntegralDuality.Top.Dual) (hP : PiH) (hL : MapLaw) : FinTop :=
  CohomologyFinitePresentation.finTopP hD hP hL groupHomology_finsupp_equiv_kerIm hcsFin

theorem finPres (hD : IntegralDuality.Top.Dual) (hP : PiH) (hL : MapLaw) : FinPres :=
  CohomologyFinitePresentation.finPresP hD hP hL groupHomology_finsupp_equiv_kerIm hcsFin

theorem baseCh (hD : IntegralDuality.Top.Dual) (hP : PiH) (hL : MapLaw) : BaseCh := CohomologyBaseChangeLocalization.baseChange_of_duality hD hP hL

theorem locP (hD : IntegralDuality.Top.Dual) (hP : PiH) (hL : MapLaw) : CohomologyInvertingP := CohomologyBaseChangeLocalization.localization_of_duality hD hP hL
end IntegralDuality
end
section
noncomputable section
namespace IntegralDuality
theorem finTop_holds : FinTop := finTop Top.dual piH mapLaw
theorem finPres_holds : FinPres := finPres Top.dual piH mapLaw
theorem baseCh_holds : BaseCh := baseCh Top.dual piH mapLaw
theorem locP_holds : CohomologyInvertingP := locP Top.dual piH mapLaw
theorem vanP : TorsionFreeCoefficientVanishing := vanP_of finTop_holds finPres_holds coefficientLongExactSequence_holds
theorem vanQ : CohomologySeparatedness := vanQ_of finTop_holds finPres_holds
end IntegralDuality
end
end
section
noncomputable section
namespace IntegralDuality
theorem topFin_holds : NormFunctor.TopFin := topFin_of generalLinear_geometricData partGL pullS finTop_holds
theorem topC_holds : NormFunctor.TorsionSystemsToEigenclasses := topC_of generalLinear_geometricData partGL pullS finTop_holds baseCh_holds shP vanQ cohV psepV
end IntegralDuality
end
end
