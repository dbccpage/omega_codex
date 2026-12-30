import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCuspForms.KernelIntertwining
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.TraceCharacterisation
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.InducedModules.LevelChangedAtSplitPlaces
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.UnitRankSurjection
section

open CategoryTheory
open NormFunctor (IwahoriPowerSubgroupPi MaximalCompactAtQ)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace QuotientClassMap
open KernelOperatorDoubleCoset KernelInducedMap IntertwiningClosure KernelHeckeCompat LaurentIntertwiner
section cls
variable {A R Γ : Type} [CommRing A] [CommRing R] [Group Γ] {E C' : ModuleCat.{0} A ⥤ Rep.{0} R Γ} {I : Ideal R}
theorem cls_add (hEF : E = C' ⋙ idealQuotientRepFunctor I) (X : ModuleCat.{0} A)
    (hT : ((C'.obj X).V ⧸ (I • ⊤ : Submodule R (C'.obj X).V)) = (E.obj X).V) (x y : (C'.obj X).V) :
    cast hT (Submodule.Quotient.mk (x + y)) = cast hT (Submodule.Quotient.mk x) + cast hT (Submodule.Quotient.mk y) := by
  subst hEF; rfl
theorem cls_smul (hEF : E = C' ⋙ idealQuotientRepFunctor I) (X : ModuleCat.{0} A)
    (hT : ((C'.obj X).V ⧸ (I • ⊤ : Submodule R (C'.obj X).V)) = (E.obj X).V) (r : R) (x : (C'.obj X).V) :
    cast hT (Submodule.Quotient.mk (r • x)) = r • cast hT (Submodule.Quotient.mk x) := by
  subst hEF; rfl
theorem cls_eq (X : ModuleCat.{0} A) (hT : ((C'.obj X).V ⧸ (I • ⊤ : Submodule R (C'.obj X).V)) = (E.obj X).V) (x y : (C'.obj X).V) :
    cast hT (Submodule.Quotient.mk x) = cast hT (Submodule.Quotient.mk y) ↔ x - y ∈ (I • ⊤ : Submodule R (C'.obj X).V) := by
  rw [cast_inj, Submodule.Quotient.eq]
end cls
section clsE
variable {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ : Type} [Group ℋ]
  {𝒬 : GlobalLevelData Λ m ℋ} {A Γ : Type} [CommRing A] [Group Γ] {J : Ideal A} {𝒞 ℰ : PrimeToPFunctor A Γ U (𝒬.R J)} {M : ℕ → ℕ}
  {P : ∀ n, PlaceRankIndex q m → 𝒬.R J n} (hE : IsElim 𝒞 ℰ M (𝒬.δ J) P) (n : ℕ) (X : ModuleCat.{0} A)
theorem elimClass_add (x y : ((𝒞.F n).obj X).V) : eliminationClass hE n X (x + y) = eliminationClass hE n X x + eliminationClass hE n X y := by
  unfold eliminationClass; exact cls_add (hE.F n) X _ x y
theorem elimClass_smul (r : 𝒬.R J n) (x : ((𝒞.F n).obj X).V) : eliminationClass hE n X (r • x) = r • eliminationClass hE n X x := by
  unfold eliminationClass; exact cls_smul (hE.F n) X _ r x
theorem elimClass_eq_iff (x y : ((𝒞.F n).obj X).V) :
    eliminationClass hE n X x = eliminationClass hE n X y ↔ x - y ∈ (NormFunctor.diamondEliminationIdeal (𝒬.δ J n) (P n) • ⊤ : Submodule (𝒬.R J n) ((𝒞.F n).obj X).V) := by
  unfold eliminationClass; exact cls_eq X _ x y
theorem elimClass_zero : eliminationClass hE n X 0 = 0 := by
  have h := elimClass_add hE n X 0 0
  rw [add_zero] at h
  exact add_eq_left.1 h.symm
end clsE
end QuotientClassMap
end Classicality
end
end
section

open CategoryTheory
open NormFunctor (IwahoriPowerSubgroupPi MaximalCompactAtQ)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace KernelMapOnQuotients
open KernelOperatorDoubleCoset KernelInducedMap IntertwiningClosure KernelHeckeCompat LaurentIntertwiner QuotientClassMap
variable {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ ℋ' Γ Z Z' : Type} [Group ℋ]
  [Group ℋ'] [Group Γ] [MulAction ℋ Z] [MulAction Γ Z] [MulAction ℋ' Z'] [MulAction Γ Z'] {𝒬 : GlobalLevelData Λ m ℋ} {𝒬' : GlobalLevelData Λ m ℋ'}
  {k : Z' → Multiset Z} {A O O' : Type} [CommRing A] [CommRing O] [Algebra O A] [CommRing O'] [Algebra O' A] {J : Ideal A}
  {h h' : ℕ} {η : Fin h → A} {η' : Fin h' → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} {c' : ℕ → PlaceRankIndex q m → Fin h' → LaurentRingAtQ O' q m}
  (Pk : CochainPackage 𝒬 J Γ Z η c) (Pk' : CochainPackage 𝒬' J Γ Z' η' c') (hk : IsEquivariantKernel 𝒬 𝒬' Γ k)
  (hP : ∀ n z, IsIntertwined (tC Pk.hC Pk'.hC hk) n (𝒬.P J η c n z) (𝒬'.P J η' c' n z))
include hP in
theorem kernelMap_mem_elim_smul_top (n : ℕ) (X : ModuleCat.{0} A) (x : ((Pk.𝒞.F n).obj X).V)
    (hx : x ∈ (NormFunctor.diamondEliminationIdeal (𝒬.δ J n) (𝒬.P J η c n) • ⊤ : Submodule (𝒬.R J n) ((Pk.𝒞.F n).obj X).V)) :
    tC Pk.hC Pk'.hC hk n X x ∈ (NormFunctor.diamondEliminationIdeal (𝒬'.δ J n) (𝒬'.P J η' c' n) • ⊤ : Submodule (𝒬'.R J n) ((Pk'.𝒞.F n).obj X).V) := by
  have hg : ∀ z, IsIntertwined (tC Pk.hC Pk'.hC hk) n ((𝒬.δ J n z : 𝒬.R J n) - 1 - 𝒬.P J η c n z) ((𝒬'.δ J n z : 𝒬'.R J n) - 1 - 𝒬'.P J η' c' n z) :=
    fun z => intertwines_sub _ n (intertwines_sub _ n (itw_tC_delta Pk.hC Pk'.hC hk n z) (isIntertwined_one _ n)) (hP n z)
  have key : ∀ r ∈ NormFunctor.diamondEliminationIdeal (𝒬.δ J n) (𝒬.P J η c n), ∀ v, tC Pk.hC Pk'.hC hk n X (r • v) ∈
      (NormFunctor.diamondEliminationIdeal (𝒬'.δ J n) (𝒬'.P J η' c' n) • ⊤ : Submodule (𝒬'.R J n) ((Pk'.𝒞.F n).obj X).V) := by
    intro r hr
    induction hr using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨z, rfl⟩ := hx
      intro v
      rw [hg z X v]
      exact Submodule.smul_mem_smul (Ideal.subset_span ⟨z, rfl⟩) trivial
    | zero => intro v; rw [zero_smul, map_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => intro v; rw [add_smul, map_add]; exact Submodule.add_mem _ (ha v) (hb v)
    | smul a b _ hb => intro v; rw [smul_eq_mul, mul_comm, mul_smul]; exact hb _
  exact Submodule.smul_induction_on hx (fun r hr v _ => key r hr v) (fun x y hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
include hP in
theorem wd (n : ℕ) (X : ModuleCat.{0} A) (x y : ((Pk.𝒞.F n).obj X).V) (hxy : eliminationClass Pk.hE n X x = eliminationClass Pk.hE n X y) :
    eliminationClass Pk'.hE n X (tC Pk.hC Pk'.hC hk n X x) = eliminationClass Pk'.hE n X (tC Pk.hC Pk'.hC hk n X y) := by
  rw [elimClass_eq_iff] at hxy ⊢
  rw [← map_sub]
  exact kernelMap_mem_elim_smul_top Pk Pk' hk hP n X _ hxy
def tE (n : ℕ) (X : ModuleCat.{0} A) : ((Pk.ℰ.F n).obj X).V →+ ((Pk'.ℰ.F n).obj X).V where
  toFun y := eliminationClass Pk'.hE n X (tC Pk.hC Pk'.hC hk n X (Classical.choose (IntegralDuality.CosetRepresentativeAction.exists_clsE_eq Pk.hE n X y)))
  map_zero' := by
    rw [← elimClass_zero Pk'.hE n X, ← map_zero (tC Pk.hC Pk'.hC hk n X)]
    exact wd Pk Pk' hk hP n X _ _ ((Classical.choose_spec (IntegralDuality.CosetRepresentativeAction.exists_clsE_eq Pk.hE n X 0)).trans (elimClass_zero Pk.hE n X).symm)
  map_add' y₁ y₂ := by
    rw [← elimClass_add, ← map_add]
    refine wd Pk Pk' hk hP n X _ _ ?_
    rw [elimClass_add, Classical.choose_spec (IntegralDuality.CosetRepresentativeAction.exists_clsE_eq Pk.hE n X (y₁ + y₂)),
      Classical.choose_spec (IntegralDuality.CosetRepresentativeAction.exists_clsE_eq Pk.hE n X y₁), Classical.choose_spec (IntegralDuality.CosetRepresentativeAction.exists_clsE_eq Pk.hE n X y₂)]
theorem quotKernelMap_elimClass (n : ℕ) (X : ModuleCat.{0} A) (x : ((Pk.𝒞.F n).obj X).V) :
    tE Pk Pk' hk hP n X (eliminationClass Pk.hE n X x) = eliminationClass Pk'.hE n X (tC Pk.hC Pk'.hC hk n X x) :=
  wd Pk Pk' hk hP n X _ _ (Classical.choose_spec (IntegralDuality.CosetRepresentativeAction.exists_clsE_eq Pk.hE n X _))
end KernelMapOnQuotients
end Classicality
end
end
section

open CategoryTheory
open NormFunctor (IwahoriPowerSubgroupPi MaximalCompactAtQ)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace InducedMapEquivariance
open KernelOperatorDoubleCoset KernelInducedMap IntertwiningClosure KernelHeckeCompat LaurentIntertwiner QuotientClassMap KernelMapOnQuotients
variable {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ ℋ' Γ Z Z' : Type} [Group ℋ]
  [Group ℋ'] [Group Γ] [MulAction ℋ Z] [MulAction Γ Z] [MulAction ℋ' Z'] [MulAction Γ Z'] {𝒬 : GlobalLevelData Λ m ℋ} {𝒬' : GlobalLevelData Λ m ℋ'}
  {k : Z' → Multiset Z} {A O O' : Type} [CommRing A] [CommRing O] [Algebra O A] [CommRing O'] [Algebra O' A] {J : Ideal A}
  {h h' : ℕ} {η : Fin h → A} {η' : Fin h' → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} {c' : ℕ → PlaceRankIndex q m → Fin h' → LaurentRingAtQ O' q m}
  (Pk : CochainPackage 𝒬 J Γ Z η c) (Pk' : CochainPackage 𝒬' J Γ Z' η' c') (hk : IsEquivariantKernel 𝒬 𝒬' Γ k)
  (hP : ∀ n z, IsIntertwined (tC Pk.hC Pk'.hC hk) n (𝒬.P J η c n z) (𝒬'.P J η' c' n z))
theorem tE_naturality (n : ℕ) {X Y : ModuleCat.{0} A} (f : X ⟶ Y) (y) :
    tE Pk Pk' hk hP n Y (((Pk.ℰ.F n).map f).hom y) = ((Pk'.ℰ.F n).map f).hom (tE Pk Pk' hk hP n X y) := by
  obtain ⟨x, rfl⟩ := IntegralDuality.CosetRepresentativeAction.exists_clsE_eq Pk.hE n X y
  rw [IntegralDuality.CosetRepresentativeAction.map_clsE, quotKernelMap_elimClass, quotKernelMap_elimClass, kernelMap_natural, IntegralDuality.CosetRepresentativeAction.map_clsE]
theorem quotKernelMap_equivariant (n : ℕ) (X : ModuleCat.{0} A) (γ : Γ) (y) :
    tE Pk Pk' hk hP n X (((Pk.ℰ.F n).obj X).ρ γ y) = ((Pk'.ℰ.F n).obj X).ρ γ (tE Pk Pk' hk hP n X y) := by
  obtain ⟨x, rfl⟩ := IntegralDuality.CosetRepresentativeAction.exists_clsE_eq Pk.hE n X y
  rw [IntegralDuality.CosetRepresentativeAction.rho_clsE, quotKernelMap_elimClass, quotKernelMap_elimClass, kernelMap_equivariant, IntegralDuality.CosetRepresentativeAction.rho_clsE]
theorem tE_smul_of_intertwines (n : ℕ) (r : 𝒬.R J n) (r' : 𝒬'.R J n) (hr : IsIntertwined (tC Pk.hC Pk'.hC hk) n r r') (X : ModuleCat.{0} A) (y) :
    tE Pk Pk' hk hP n X (r • y) = r' • tE Pk Pk' hk hP n X y := by
  obtain ⟨x, rfl⟩ := IntegralDuality.CosetRepresentativeAction.exists_clsE_eq Pk.hE n X y
  rw [← elimClass_smul, quotKernelMap_elimClass, quotKernelMap_elimClass, hr X x, elimClass_smul]
theorem quotKernelMap_comm_weyl (n : ℕ) (σ : NormFunctor.WQ q m) (X : ModuleCat.{0} A) (y) :
    tE Pk Pk' hk hP n X (Pk.s n σ X y) = Pk'.s n σ X (tE Pk Pk' hk hP n X y) := by
  obtain ⟨x, rfl⟩ := IntegralDuality.CosetRepresentativeAction.exists_clsE_eq Pk.hE n X y
  obtain ⟨Y, hY⟩ := NormFunctor.SphericalDoubleCosets₂.exists_doubleCoset_reps_of_finite (𝒬.D n) (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (NormFunctor.permElementPi σ) (NormFunctor.AntitoneHeckeRelation.finite_heckeQuotient_iwahoriPowerSubgroupPi _)
  obtain ⟨x', hx'⟩ := DoubleCosetTranslateLift.weyLift 𝒬 J η c Pk n σ Y hY X x
  obtain ⟨Z₀, rfl, hY'⟩ := exists_doubleCoset_system_transfer (𝒬' := 𝒬') hY
  rw [Pk.weylOperator₃ n σ X x x' _ hY hx', quotKernelMap_elimClass, quotKernelMap_elimClass,
    Pk'.weylOperator₃ n σ X _ _ _ hY' (fun z' => tC_apply_eq_sum_translates Pk.hC Pk'.hC hk n X x x' Z₀ hx' z')]
theorem rng_i (n : ℕ) (X : ModuleCat.{0} A) (v : ((Pk.𝒟.F n).obj X).V) : ∃ v', Pk'.i n X v' = tE Pk Pk' hk hP n X (Pk.i n X v) := by
  obtain ⟨y, hy⟩ := (Pk.hD.rng n X (Pk.i n X v)).1 ⟨v, rfl⟩
  refine (Pk'.hD.rng n X _).2 ⟨tE Pk Pk' hk hP n X y, ?_⟩
  rw [← hy, map_sum]
  exact Finset.sum_congr rfl fun w _ => (quotKernelMap_comm_weyl Pk Pk' hk hP n w X y).symm
def tD (n : ℕ) (X : ModuleCat.{0} A) : ((Pk.𝒟.F n).obj X).V →+ ((Pk'.𝒟.F n).obj X).V where
  toFun v := Classical.choose (rng_i Pk Pk' hk hP n X v)
  map_zero' := Pk'.hD.inj n X (by rw [Classical.choose_spec (rng_i Pk Pk' hk hP n X 0), map_zero, map_zero, map_zero])
  map_add' v w := Pk'.hD.inj n X (by
    rw [Classical.choose_spec (rng_i Pk Pk' hk hP n X (v + w)), map_add, map_add, map_add,
      Classical.choose_spec (rng_i Pk Pk' hk hP n X v), Classical.choose_spec (rng_i Pk Pk' hk hP n X w)])
theorem inclusion_normKernelMap (n : ℕ) (X : ModuleCat.{0} A) (v) : Pk'.i n X (tD Pk Pk' hk hP n X v) = tE Pk Pk' hk hP n X (Pk.i n X v) :=
  Classical.choose_spec (rng_i Pk Pk' hk hP n X v)
end InducedMapEquivariance
end Classicality
end
end
section

open CategoryTheory
open NormFunctor (IwahoriPowerSubgroupPi MaximalCompactAtQ)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace InducedMapNaturality
open KernelOperatorDoubleCoset KernelInducedMap IntertwiningClosure KernelHeckeCompat LaurentIntertwiner QuotientClassMap KernelMapOnQuotients InducedMapEquivariance
variable {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ ℋ' Γ Z Z' : Type} [Group ℋ]
  [Group ℋ'] [Group Γ] [MulAction ℋ Z] [MulAction Γ Z] [MulAction ℋ' Z'] [MulAction Γ Z'] {𝒬 : GlobalLevelData Λ m ℋ} {𝒬' : GlobalLevelData Λ m ℋ'}
  {k : Z' → Multiset Z} {A O O' : Type} [CommRing A] [CommRing O] [Algebra O A] [CommRing O'] [Algebra O' A] {J : Ideal A}
  {h h' : ℕ} {η : Fin h → A} {η' : Fin h' → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} {c' : ℕ → PlaceRankIndex q m → Fin h' → LaurentRingAtQ O' q m}
  (Pk : CochainPackage 𝒬 J Γ Z η c) (Pk' : CochainPackage 𝒬' J Γ Z' η' c') (hk : IsEquivariantKernel 𝒬 𝒬' Γ k)
  (hP : ∀ n z, IsIntertwined (tC Pk.hC Pk'.hC hk) n (𝒬.P J η c n z) (𝒬'.P J η' c' n z))
theorem natC : SemilinearNatMap Pk.𝒞 Pk'.𝒞 (IsIntertwined (tC Pk.hC Pk'.hC hk)) (tC Pk.hC Pk'.hC hk) where
  nat n X Y f v := kernelMap_natural Pk.hC Pk'.hC hk n f v
  rho n X γ v := kernelMap_equivariant Pk.hC Pk'.hC hk n X γ v
  lin n X r r' v hr := hr X v
theorem isIntertwined_normKernelMap (n : ℕ) (r : 𝒬.WeylInvariantLevelRing J n) (r' : 𝒬'.WeylInvariantLevelRing J n) (hr : IsIntertwined (tC Pk.hC Pk'.hC hk) n (InvariantRing.val _ _ r) (InvariantRing.val _ _ r')) :
    IsIntertwined (tD Pk Pk' hk hP) n r r' := fun X v => Pk'.hD.inj n X (by
  rw [inclusion_normKernelMap, Pk.hD.lin, tE_smul_of_intertwines Pk Pk' hk hP n _ _ hr, Pk'.hD.lin, inclusion_normKernelMap])
theorem normKernelMap_natural : SemilinearNatMap Pk.𝒟 Pk'.𝒟 (IsIntertwined (tD Pk Pk' hk hP)) (tD Pk Pk' hk hP) where
  nat n X Y f v := Pk'.hD.inj n Y (by rw [inclusion_normKernelMap, Pk.hD.nat, tE_naturality, Pk'.hD.nat, inclusion_normKernelMap])
  rho n X γ v := Pk'.hD.inj n X (by rw [inclusion_normKernelMap, Pk.hD.rho, quotKernelMap_equivariant, Pk'.hD.rho, inclusion_normKernelMap])
  lin n X r r' v hr := hr X v
theorem i_tD_eq_clsE_tC (n : ℕ) (X : ModuleCat.{0} A) (v x) (hv : Pk.i n X v = eliminationClass Pk.hE n X x) :
    Pk'.i n X (tD Pk Pk' hk hP n X v) = eliminationClass Pk'.hE n X (tC Pk.hC Pk'.hC hk n X x) := by
  rw [inclusion_normKernelMap, hv, quotKernelMap_elimClass]
theorem g_tD_eq_kerZ_g (n : ℕ) (X : ModuleCat.{0} A) (hX : Finite X) (hη : ∀ a (v : X), η a • v = 0) (hη' : ∀ a (v : X), η' a • v = 0)
    (v : ((Pk.𝒟.F n).obj X).V) : Pk'.g n X (tD Pk Pk' hk hP n X v) = kernelSum k (Pk.g n X v) := by
  obtain ⟨Y, hY1, hY2⟩ := IntegralDuality.CosetRepresentativeAction.exists_iwahoriPower_coset_representatives (Λ.w n) m (l ^ n)
  obtain ⟨x, hx, hg⟩ := IntegralDuality.CosetRepresentativeAction.g_rep Pk n X hX hη v
  have h2 : Pk'.i n X (tD Pk Pk' hk hP n X v) = ∑ σ, Pk'.s n σ X (eliminationClass Pk'.hE n X (tC Pk.hC Pk'.hC hk n X x)) := by
    rw [inclusion_normKernelMap, hx, map_sum]
    exact Finset.sum_congr rfl fun σ _ => by rw [quotKernelMap_comm_weyl, quotKernelMap_elimClass]
  funext z'
  rw [Pk'.g_val n X hX hη' _ _ Y hY1 hY2 h2, funext (hg Y hY1 hY2), kernelSum_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [kernelMap_eq_kernelSum, ← map_inv, ← map_inv]
  exact ((hk n _ _ (invariant_under_level_bot Pk.hC n X x)).2.1 y⁻¹ z').symm
end InducedMapNaturality
end Classicality
end
end
section

open CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace SubalgebraGeneration
open KernelOperatorDoubleCoset KernelInducedMap IntertwiningClosure KernelHeckeCompat LaurentIntertwiner
theorem zsmul_mem {G : Type} [AddCommGroup G] (P : AddSubmonoid G) {x : G} (hx : x ∈ P) (hx' : -x ∈ P) (b : ℤ) : b • x ∈ P := by
  have e : b • x = b.toNat • x + (-b).toNat • (-x) := by
    rw [smul_neg, ← sub_eq_add_neg, ← natCast_zsmul, ← natCast_zsmul, ← sub_smul, Int.toNat_sub_toNat_neg]
  rw [e]; exact P.add_mem (AddSubmonoid.nsmul_mem _ hx _) (AddSubmonoid.nsmul_mem _ hx' _)
theorem top_of {T ι : Type} [CommRing T] [Fintype ι] {M : ℕ} (S : Subalgebra T (NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra T ι M))
    (hd : ∀ z, ((NormFunctor.DiamondLaurentRing.diamondLaurentDeltaUnit z : (NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra T ι M)ˣ) : NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra T ι M) ∈ S)
    (hdi : ∀ z, ((NormFunctor.DiamondLaurentRing.diamondLaurentDeltaUnit z)⁻¹ : (NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra T ι M)ˣ).val ∈ S)
    (ht : ∀ z, ((NormFunctor.DiamondLaurentRing.tUnit z : (NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra T ι M)ˣ) : NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra T ι M) ∈ S)
    (hi : ∀ z, ((NormFunctor.DiamondLaurentRing.tUnit z)⁻¹ : (NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra T ι M)ˣ).val ∈ S) : S = ⊤ := by
  let P : AddSubmonoid (NormFunctor.DiamondLaurentRing.DiamondLaurentExponent ι M) :=
    { carrier := {p | AddMonoidAlgebra.single p (1 : T) ∈ S}
      add_mem' := fun {p p'} hp hp' => by
        simp only [Set.mem_setOf_eq] at hp hp' ⊢
        have := S.mul_mem hp hp'
        rwa [AddMonoidAlgebra.single_mul_single, one_mul] at this
      zero_mem' := S.one_mem }
  have h1 : ∀ z (c : ZMod M), ((Pi.single z c, 0) : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent ι M) ∈ P := by
    intro z c
    have e : ((Pi.single z c, 0) : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent ι M) = (ZMod.cast c : ℤ) • ((Pi.single z 1, 0) : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent ι M) := by
      refine Prod.ext ?_ (by simp)
      rw [Prod.smul_fst, ← Pi.single_smul, zsmul_eq_mul, mul_one, ZMod.intCast_zmod_cast]
    rw [e]; exact zsmul_mem P (hd z) (hdi z) _
  have h2 : ∀ z (b : ℤ), ((0, Pi.single z b) : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent ι M) ∈ P := by
    intro z b
    have e : ((0, Pi.single z b) : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent ι M) = b • ((0, Pi.single z 1) : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent ι M) := by
      refine Prod.ext (by simp) ?_
      rw [Prod.smul_snd, ← Pi.single_smul, smul_eq_mul, mul_one]
    refine e ▸ zsmul_mem P (ht z) ?_ _
    rw [Prod.neg_mk, neg_zero]; exact hi z
  have hall : ∀ p : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent ι M, p ∈ P := by
    intro p
    have e : p = ∑ z, (((Pi.single z (p.1 z), 0) : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent ι M) + (0, Pi.single z (p.2 z))) := by
      rw [Finset.sum_add_distrib]
      ext y
      · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [e]
    exact AddSubmonoid.sum_mem _ fun z _ => P.add_mem (h1 z _) (h2 z _)
  suffices hx : ∀ x, x ∈ S from eq_top_iff.2 fun x _ => hx x
  intro x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => exact S.zero_mem
  | add f g hf hg => exact S.add_mem hf hg
  | single p c =>
    have e : AddMonoidAlgebra.single p c = algebraMap T _ c * AddMonoidAlgebra.single p 1 := by
      rw [show algebraMap T (NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra T ι M) c = AddMonoidAlgebra.single 0 c from rfl, AddMonoidAlgebra.single_mul_single]
      simp
    rw [e]
    exact S.mul_mem (S.algebraMap_mem c) (hall p)
end SubalgebraGeneration
end Classicality
end
end
section

open CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace IdentityKernelOperator₂
open KernelOperatorDoubleCoset KernelInducedMap IntertwiningClosure KernelHeckeCompat LaurentIntertwiner SubalgebraGeneration
variable {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ Γ Z Z' : Type} [Group ℋ]
  [Group Γ] [MulAction ℋ Z] [MulAction Γ Z] [MulAction ℋ Z'] [MulAction Γ Z'] {𝒬 : GlobalLevelData Λ m ℋ}
  {k : Z' → Multiset Z} {A : Type} [CommRing A] {J : Ideal A}
  {𝒞 : PrimeToPFunctor A Γ U (𝒬.R J)} {e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (Z → CoefficientReduction Λ J n X)} (hC : IsC 𝒬 J Γ Z 𝒞 e)
  {𝒞' : PrimeToPFunctor A Γ U (𝒬.R J)} {e' : ∀ n (X : ModuleCat.{0} A), ((𝒞'.F n).obj X).V →+ (Z' → CoefficientReduction Λ J n X)} (hC' : IsC 𝒬 J Γ Z' 𝒞' e')
  (hk : IsEquivariantKernel 𝒬 𝒬 Γ k)
theorem isIntertwined_kernelMap_self (hop : ∀ n i, KerOp 𝒬 𝒬 k n i i) (n : ℕ) (r : 𝒬.R J n) : IsIntertwined (tC hC hC' hk) n r r := by
  have halg : ∀ c : 𝒬.T J n, IsIntertwined (tC hC hC' hk) n (algebraMap _ (𝒬.R J n) c) (algebraMap _ (𝒬.R J n) c) := by
    intro c
    induction c using MvPolynomial.induction_on with
    | C s =>
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective s
      exact itw_tC_o hC hC' hk n a
    | add p p' hp hp' => rw [map_add]; exact isIntertwined_add _ n hp hp'
    | mul_X p i hp => rw [map_mul]; exact isIntertwined_mul _ n hp (itw_tC_op_of_kerOp hC hC' hk n i i (hop n i))
  let S : Subalgebra (𝒬.T J n) (NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra (𝒬.T J n) (PlaceRankIndex q m) (l ^ n)) :=
    { carrier := {r | IsIntertwined (tC hC hC' hk) n r r}, mul_mem' := fun ha hb => isIntertwined_mul _ n ha hb, add_mem' := fun ha hb => isIntertwined_add _ n ha hb, algebraMap_mem' := halg }
  have hS : S = ⊤ := top_of S (fun z => itw_tC_delta hC hC' hk n z) (fun z => intertwines_units_inv _ n (itw_tC_delta hC hC' hk n z))
    (fun z => itw_tC_t hC hC' hk n z) (fun z => itw_tC_t_inv hC hC' hk n z)
  have hr : r ∈ S := by rw [hS]; trivial
  exact hr
end IdentityKernelOperator₂
namespace IdentityKernelOperator₂
theorem kernelSum_singleton {Z V : Type} [AddCommGroup V] (f : Z → V) : kernelSum (fun z => ({z} : Multiset Z)) f = f := by
  funext z; simp [kernelSum]
variable {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ Γ Z : Type} [Group ℋ]
  [Group Γ] [MulAction ℋ Z] [MulAction Γ Z] (𝒬 : GlobalLevelData Λ m ℋ)
theorem isEquivariantKernel_id : IsEquivariantKernel 𝒬 𝒬 Γ (fun z : Z => ({z} : Multiset Z)) := by
  intro n V _ f hf
  simp only [kernelSum_singleton]
  exact ⟨hf, by simp, by simp⟩
theorem kerOp_id (n : ℕ) (i : 𝒬.I n) : KerOp 𝒬 𝒬 (fun z : Z => ({z} : Multiset Z)) n i i := by
  intro V _ f hf z'
  simp only [kernelSum_singleton]
end IdentityKernelOperator₂
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace InteriorKillingAssembly
open EliminationNormStatements

theorem elim_eq {R ι : Type} [CommRing R] (δ : ι → Rˣ) (Pl : ι → R) : NormFunctor.diamondEliminationIdeal δ Pl = relationIdealOn δ Pl Set.univ := by
  simp [NormFunctor.diamondEliminationIdeal, relationIdealOn, Set.image_univ]

theorem intSh_of (hE : ElimSh) (hN : NormSh) : T.IntSh := by
  intro A Γ 𝒢 σ Y ι W κ _ _ _ _ _ _ _ _ U R _ _ 𝒞 ℰ 𝒟 M δ Pl s i P 𝒮 n q g a t Z βC βD hEl hNo hI hK hZ hC
  have := ℰ.add n
  have hex : ∀ k, ∃ β, IsKer P (ℰ.F n) a (Z k) β := fun k =>
    (kerLaw_holds A (R n) Γ 𝒢 σ P (ℰ.F n) a).1 (Z k) (hZ k).1
  choose βE hβE using hex
  have hEq : ℰ.F n = VanishingShiftDefs.QuotientByRelations (𝒞.F n) (δ n) (Pl n) Set.univ := by
    rw [hEl.F n, VanishingShiftDefs.QuotientByRelations, elim_eq]
  have h1 := hE A (R n) Γ 𝒢 σ Y ι κ (𝒞.F n) (ℰ.F n) (M n) (δ n) (Pl n) P 𝒮 q (InvariantRing.val _ W g) a
    (fun k => InvariantRing.val _ W (t k)) Z βC βE hEq (hEl.ct n) (fun j hj x => hK j hj a hI x)
    (fun k => ⟨(hZ k).2.1, hβE k⟩) hC
  have hv : ∀ k, InvariantRing.val _ W (g ^ (q + 1) ^ Fintype.card ι * t k) =
      InvariantRing.val _ W g ^ (q + 1) ^ Fintype.card ι * InvariantRing.val _ W (t k) := fun k => by
    rw [map_mul, map_pow]
  have h2 := hN A (R n) Γ 𝒢 σ Y W κ (ℰ.F n) (𝒟.F n) (s n) (i n) P 𝒮 q (g ^ (q + 1) ^ Fintype.card ι) a t Z βE βD
    (hNo.s_nat n) (hNo.s_rho n) (hNo.s_smul n) (hNo.s_one n) (hNo.s_mul n) (hNo.inj n) (hNo.rng n) (hNo.nat n) (hNo.rho n)
    (hNo.lin n) (fun k => ⟨hβE k, (hZ k).2.2⟩) (by simp only [hv]; exact h1)
  exact h2

end InteriorKillingAssembly
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace InteriorClassKilling₂
section
variable {T Γ Y : Type} [CommRing T] [Group Γ] [MulAction Γ Y]

abbrev iMor (𝒮 : IntegralDuality.InvariantDownwardFamily Γ Y) : IntegralDuality.Mor (IntegralDuality.InvariantDownwardFamily.all : IntegralDuality.InvariantDownwardFamily Γ Y) IntegralDuality.InvariantDownwardFamily.emp IntegralDuality.InvariantDownwardFamily.all 𝒮 :=
  IntegralDuality.Mor.ofLe (𝒜 := IntegralDuality.InvariantDownwardFamily.all) (ℬ := 𝒮) (𝒜' := IntegralDuality.InvariantDownwardFamily.all) (ℬ' := IntegralDuality.InvariantDownwardFamily.emp) (fun _ x => x) fun _ _ x => False.elim x

def pc (𝒮 : IntegralDuality.InvariantDownwardFamily Γ Y) {N : Rep.{0} T Γ} (β : N ⟶ N) {q : ℕ} (u : (cyC IntegralDuality.InvariantDownwardFamily.all 𝒮 N).X q) :
    (cyC (Y := Y) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp N).X q :=
  (coefficientChangeMap IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp β).f q ((cyM (iMor 𝒮) (𝟙 N)).f q u)

theorem cochainEndo_apply (𝒮 : IntegralDuality.InvariantDownwardFamily Γ Y) {N : Rep.{0} T Γ} (β : N ⟶ N) {q : ℕ} (u : (cyC IntegralDuality.InvariantDownwardFamily.all 𝒮 N).X q) (z) :
    (pc 𝒮 β u).1 z = β.hom (u.1 z) := by
  show (if _ then β.hom (if _ then _ else 0) else 0) = _
  split_ifs with h1 h2
  · rfl
  · exact absurd trivial h2
  · exact absurd trivial h1

theorem killsInteriorClasses_iff (𝒮 : IntegralDuality.InvariantDownwardFamily Γ Y) {N : Rep.{0} T Γ} (β : N ⟶ N) (q : ℕ) :
    KillsInteriorClasses 𝒮 q β ↔ ∀ u : (cyC IntegralDuality.InvariantDownwardFamily.all 𝒮 N).X q, (cyC IntegralDuality.InvariantDownwardFamily.all 𝒮 N).d q u = 0 →
      pc 𝒮 β u ∈ (cyC (Y := Y) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp N).B q := by
  constructor
  · intro h u hu
    have h1 := h _ ⟨Submodule.Quotient.mk ⟨u, hu⟩, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero (p := ((cyC (Y := Y) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp N).B q).submoduleOf
      (LinearMap.ker ((cyC (Y := Y) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp N).d q)))
      (x := NonnegCochainMap.cocycleMap₃ (coefficientChangeMap IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp β) q (NonnegCochainMap.cocycleMap₃ (cyM (iMor 𝒮) (𝟙 N)) q ⟨u, hu⟩))).1 h1
  · rintro h x ⟨y, rfl⟩
    obtain ⟨⟨u, hu⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact (Submodule.Quotient.mk_eq_zero (p := ((cyC (Y := Y) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp N).B q).submoduleOf
      (LinearMap.ker ((cyC (Y := Y) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp N).d q)))
      (x := NonnegCochainMap.cocycleMap₃ (coefficientChangeMap IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp β) q (NonnegCochainMap.cocycleMap₃ (cyM (iMor 𝒮) (𝟙 N)) q ⟨u, hu⟩))).2 (h u hu)

end
end InteriorClassKilling₂
end Classicality
end
end
