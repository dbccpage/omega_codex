import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.FunctionSpaces
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.LevelwiseDescent
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.LevelIdeal
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.NormFunctor.Statements
section

open CategoryTheory
open NormFunctor (diamondEliminationIdeal)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace IdealQuotientMaps
section
variable {R R' V V' : Type} [CommRing R] [CommRing R'] [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R' V']
theorem map_mem_ideal_smul_top₂ (ρ : R →+* R') (f : V →+ V') (hf : ∀ (r : R) v, f (r • v) = ρ r • f v) (I : Ideal R) (I' : Ideal R')
    (hI : I.map ρ ≤ I') : ∀ v ∈ (I • ⊤ : Submodule R V), f v ∈ (I' • ⊤ : Submodule R' V') := by
  intro v hv
  refine Submodule.smul_induction_on hv (fun r hr n _ => ?_) (fun x y hx hy => ?_)
  · rw [hf]; exact Submodule.smul_mem_smul (hI (Ideal.mem_map_of_mem ρ hr)) trivial
  · rw [map_add]; exact add_mem hx hy
theorem map_mem_smul_top_of_mem_span_smul_top (ρ : R →+* R') (f : V' →+ V) (hf : ∀ (r : R) v, f (ρ r • v) = r • f v) {ι : Type} (g : ι → R) (I : Ideal R)
    (hg : ∀ z, g z ∈ I) : ∀ v ∈ (Ideal.span (Set.range fun z => ρ (g z)) • ⊤ : Submodule R' V'), f v ∈ (I • ⊤ : Submodule R V) := by
  intro v hv
  refine Submodule.smul_induction_on hv (fun r hr n _ => ?_) (fun x y hx hy => ?_)
  · induction hr using Submodule.span_induction generalizing n with
    | mem x hx => obtain ⟨z, rfl⟩ := hx; rw [hf]; exact Submodule.smul_mem_smul (hg z) trivial
    | zero => rw [zero_smul, map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [add_smul, map_add]; exact add_mem (hx n trivial) (hy n trivial)
    | smul a x _ hx => rw [smul_eq_mul, mul_comm, mul_smul]; exact hx _ trivial
  · rw [map_add]; exact add_mem hx hy
end
section
variable {R R' ι : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (δ : ι → Rˣ) (P : ι → R) (δ' : ι → R'ˣ) (P' : ι → R')
theorem elim_map (hδ : ∀ z, ρ (δ z) = δ' z) (hP : ∀ z, ρ (P z) = P' z) : (diamondEliminationIdeal δ P).map ρ ≤ diamondEliminationIdeal δ' P' := by
  unfold NormFunctor.diamondEliminationIdeal
  rw [Ideal.map_span]
  refine Ideal.span_mono ?_
  rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
  exact ⟨z, by simp only [map_sub, map_one, hδ, hP]⟩
theorem elim_eq (hδ : ∀ z, ρ (δ z) = δ' z) (hP : ∀ z, ρ (P z) = P' z) :
    diamondEliminationIdeal δ' P' = Ideal.span (Set.range fun z => ρ ((δ z : R) - 1 - P z)) := by
  unfold NormFunctor.diamondEliminationIdeal
  congr 1
  ext y
  simp only [Set.mem_range, map_sub, map_one, hδ, hP]
theorem elim_mem (z : ι) : (δ z : R) - 1 - P z ∈ diamondEliminationIdeal δ P := Ideal.subset_span ⟨z, rfl⟩
end
end IdealQuotientMaps
end Classicality
end
end
section

open CategoryTheory
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace QuotientClassSurjection
section
variable {A R Γ : Type} [CommRing A] [CommRing R] [Group Γ] {C E : ModuleCat.{0} A ⥤ Rep.{0} R Γ} {I : Ideal R}
def cls (hE : E = C ⋙ idealQuotientRepFunctor I) (X : ModuleCat.{0} A) (x : (C.obj X).V) : (E.obj X).V :=
  cast (by rw [hE]; rfl) (Submodule.Quotient.mk x : (C.obj X).V ⧸ (I • ⊤ : Submodule R (C.obj X).V))
theorem cls_surj (hE : E = C ⋙ idealQuotientRepFunctor I) (X : ModuleCat.{0} A) (y : (E.obj X).V) : ∃ x, cls hE X x = y := by
  subst hE; exact Submodule.Quotient.mk_surjective _ y
theorem cls_add (hE : E = C ⋙ idealQuotientRepFunctor I) (X : ModuleCat.{0} A) (x y : (C.obj X).V) : cls hE X (x + y) = cls hE X x + cls hE X y := by
  subst hE; rfl
theorem cls_smul (hE : E = C ⋙ idealQuotientRepFunctor I) (X : ModuleCat.{0} A) (r : R) (x : (C.obj X).V) : cls hE X (r • x) = r • cls hE X x := by
  subst hE; rfl
theorem cls_rho (hE : E = C ⋙ idealQuotientRepFunctor I) (X : ModuleCat.{0} A) (γ : Γ) (x : (C.obj X).V) :
    cls hE X ((C.obj X).ρ γ x) = (E.obj X).ρ γ (cls hE X x) := by
  subst hE; rfl
theorem quotientClass_map (hE : E = C ⋙ idealQuotientRepFunctor I) {N N' : Type} [AddCommGroup N] [Module A N] [AddCommGroup N'] [Module A N'] (f : N →ₗ[A] N')
    (x : (C.obj (ModuleCat.of A N)).V) : cls hE _ (fm C f x) = fm E f (cls hE _ x) := by
  subst hE; rfl
end
section
variable {A A' R R' Γ : Type} [CommRing A] [CommRing A'] [CommRing R] [CommRing R'] [Group Γ] {C E : ModuleCat.{0} A ⥤ Rep.{0} R Γ}
  {C' E' : ModuleCat.{0} A' ⥤ Rep.{0} R' Γ} {I : Ideal R} {I' : Ideal R'}
def dE (hE : E = C ⋙ idealQuotientRepFunctor I) (hE' : E' = C' ⋙ idealQuotientRepFunctor I') (X : ModuleCat.{0} A) (X' : ModuleCat.{0} A') (f : (C.obj X).V →+ (C'.obj X').V)
    (hf : ∀ v ∈ (I • ⊤ : Submodule R (C.obj X).V), f v ∈ (I' • ⊤ : Submodule R' (C'.obj X').V)) : (E.obj X).V →+ (E'.obj X').V := by
  subst hE hE'
  exact QuotientAddGroup.map (I • ⊤ : Submodule R (C.obj X).V).toAddSubgroup (I' • ⊤ : Submodule R' (C'.obj X').V).toAddSubgroup f
    fun v hv => hf v hv
theorem dE_cls_eq_cls_map (hE : E = C ⋙ idealQuotientRepFunctor I) (hE' : E' = C' ⋙ idealQuotientRepFunctor I') (X : ModuleCat.{0} A) (X' : ModuleCat.{0} A') f hf x :
    dE hE hE' X X' f hf (cls hE X x) = cls hE' X' (f x) := by
  subst hE hE'; rfl
end
section
variable {D D' V V' : Type} [AddCommGroup D] [AddCommGroup D'] [AddCommGroup V] [AddCommGroup V']
def restrictedAddHom (i : D →+ V) (i' : D' →+ V') (hi' : Function.Injective i') (f : V →+ V') (hf : ∀ v, f (i v) ∈ Set.range i') : D →+ D' where
  toFun v := (hf v).choose
  map_zero' := hi' (by rw [(hf 0).choose_spec, map_zero, map_zero, map_zero])
  map_add' x y := hi' (by rw [(hf _).choose_spec, map_add, map_add, map_add, (hf x).choose_spec, (hf y).choose_spec])
theorem apply_dD_eq_map (i : D →+ V) (i' : D' →+ V') (hi' : Function.Injective i') (f : V →+ V') hf v : i' (restrictedAddHom i i' hi' f hf v) = f (i v) :=
  (hf v).choose_spec
end
end QuotientClassSurjection
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory MvPolynomial IsDedekindDomain NumberField
open NormFunctor (IwahoriPowerSubgroupPi permElementPi)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace QuotientFunctorLifting
open T CoeffBaseChangeDefs LevelwiseBaseChange LevelwiseMaps
def DLiftR : Prop := ∀ (O A A' Γ F ℋ Z : Type) [CommRing O] [CommRing A] [Algebra O A] [CommRing A'] [Algebra O A'] [Group Γ]
  [Field F] [NumberField F] [Group ℋ] [MulAction ℋ Z] [MulAction Γ Z] (l q m h : ℕ) (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData F l q U)
  (𝒬 : GlobalLevelData Λ m ℋ) (J : Ideal A) (J' : Ideal A') (η : Fin h → A) (η' : Fin h → A') (c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m)
  (Pk : CochainPackage 𝒬 J Γ Z η c) (Pk' : CochainPackage 𝒬 J' Γ Z η' c) (ρ : ∀ n, 𝒬.WeylInvariantLevelRing J n →+* 𝒬.WeylInvariantLevelRing J' n) (ρ' : ∀ n, 𝒬.R J n →+* 𝒬.R J' n)
  (𝒢 σ : Type) [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ) (M : ProfiniteCoefficientModule A P.Δ) (M' : ProfiniteCoefficientModule A' P.Δ) (L : LevelwiseSemilinearMaps Pk.𝒞 Pk'.𝒞 ρ' P M M'),
  IsCompatibleLevelRingMap (c := c) η η' ρ ρ' → PreservesWeylRelations Pk Pk' P M M' L.φ → PreservesWeylRelations Pk' Pk P M' M L.ψ →
  (∀ n (w : NormFunctor.WQ q m), ∃ Y : Multiset ℋ, (𝒬.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (permElementPi w) Y) →
  (∀ n i (w : NormFunctor.WQ q m) (Y : Multiset ℋ), (𝒬.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (permElementPi w) Y → ∀ x : DepthQuotientValues Pk.𝒞 P M n i,
    ∃ x' : DepthQuotientValues Pk.𝒞 P M n i, ∀ z, Pk.e n _ x' z = (Y.map fun g => Pk.e n _ x (g⁻¹ • z)).sum) →
  (∀ n i (w : NormFunctor.WQ q m) (Y : Multiset ℋ), (𝒬.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (permElementPi w) Y → ∀ x : DepthQuotientValues Pk'.𝒞 P M' n i,
    ∃ x' : DepthQuotientValues Pk'.𝒞 P M' n i, ∀ z, Pk'.e n _ x' z = (Y.map fun g => Pk'.e n _ x (g⁻¹ • z)).sum) →
  Nonempty (LevelwiseSemilinearMaps Pk.𝒟 Pk'.𝒟 ρ P M M')
end QuotientFunctorLifting
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory
open NormFunctor (IwahoriPowerSubgroupPi permElementPi)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace QuotientFunctorInverseMaps
open T CoeffBaseChangeDefs LevelwiseBaseChange LevelwiseMaps IdealQuotientMaps QuotientClassSurjection
variable {O A A' Γ F ℋ Z : Type} [CommRing O] [CommRing A] [Algebra O A] [CommRing A'] [Algebra O A'] [Group Γ] [Field F]
  [NumberField F] [Group ℋ] [MulAction ℋ Z] [MulAction Γ Z] {l q m h : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {𝒬 : GlobalLevelData Λ m ℋ}
  {J : Ideal A} {J' : Ideal A'} {η : Fin h → A} {η' : Fin h → A'} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m}
  {Pk : CochainPackage 𝒬 J Γ Z η c} {Pk' : CochainPackage 𝒬 J' Γ Z η' c} {ρ : ∀ n, 𝒬.WeylInvariantLevelRing J n →+* 𝒬.WeylInvariantLevelRing J' n} {ρ' : ∀ n, 𝒬.R J n →+* 𝒬.R J' n}
  {𝒢 σ : Type} [Group 𝒢] {P : HeckeMonoidDatum Γ 𝒢 σ} {M : ProfiniteCoefficientModule A P.Δ} {M' : ProfiniteCoefficientModule A' P.Δ}
  (L : LevelwiseSemilinearMaps Pk.𝒞 Pk'.𝒞 ρ' P M M') (hR : IsCompatibleLevelRingMap (c := c) η η' ρ ρ')
def phE (n i : ℕ) : DepthQuotientValues Pk.ℰ P M n i →+ DepthQuotientValues Pk'.ℰ P M' n i :=
  dE (Pk.hE.F n) (Pk'.hE.F n) _ _ (L.φ n i)
    (map_mem_ideal_smul_top₂ (ρ' n) (L.φ n i) (L.φs n i) _ _ (elim_map (ρ' n) _ _ _ _ (hR.2.1 n) (hR.2.2 n)))
def psE (n i : ℕ) : DepthQuotientValues Pk'.ℰ P M' n i →+ DepthQuotientValues Pk.ℰ P M n i :=
  dE (Pk'.hE.F n) (Pk.hE.F n) _ _ (L.ψ n i) (by
    rw [elim_eq (ρ' n) _ _ _ _ (hR.2.1 n) (hR.2.2 n)]
    exact map_mem_smul_top_of_mem_span_smul_top (ρ' n) (L.ψ n i) (L.ψs n i) _ _ (elim_mem _ _))
theorem quotientPhi_class (n i : ℕ) (x : DepthQuotientValues Pk.𝒞 P M n i) : phE L hR n i (cls (Pk.hE.F n) _ x) = cls (Pk'.hE.F n) _ (L.φ n i x) :=
  dE_cls_eq_cls_map _ _ _ _ _ _ _
theorem quotientPsi_class (n i : ℕ) (x : DepthQuotientValues Pk'.𝒞 P M' n i) : psE L hR n i (cls (Pk'.hE.F n) _ x) = cls (Pk.hE.F n) _ (L.ψ n i x) :=
  dE_cls_eq_cls_map _ _ _ _ _ _ _
theorem quotientPhi_smul (n i : ℕ) (r : 𝒬.R J n) (y : DepthQuotientValues Pk.ℰ P M n i) : phE L hR n i (r • y) = ρ' n r • phE L hR n i y := by
  obtain ⟨x, rfl⟩ := cls_surj (Pk.hE.F n) _ y
  rw [← cls_smul, quotientPhi_class, quotientPhi_class, L.φs, cls_smul]
theorem quotientPsi_smul (n i : ℕ) (r : 𝒬.R J n) (y : DepthQuotientValues Pk'.ℰ P M' n i) : psE L hR n i (ρ' n r • y) = r • psE L hR n i y := by
  obtain ⟨x, rfl⟩ := cls_surj (Pk'.hE.F n) _ y
  rw [← cls_smul, quotientPsi_class, quotientPsi_class, L.ψs, cls_smul]
theorem quotientPhi_equivariant (n i : ℕ) (γ : Γ) (y : DepthQuotientValues Pk.ℰ P M n i) :
    phE L hR n i (((Pk.ℰ.F n).obj _).ρ γ y) = ((Pk'.ℰ.F n).obj _).ρ γ (phE L hR n i y) := by
  obtain ⟨x, rfl⟩ := cls_surj (Pk.hE.F n) _ y
  rw [← cls_rho, quotientPhi_class, quotientPhi_class, L.φρ, cls_rho]
theorem quotientPsi_equivariant (n i : ℕ) (γ : Γ) (y : DepthQuotientValues Pk'.ℰ P M' n i) :
    psE L hR n i (((Pk'.ℰ.F n).obj _).ρ γ y) = ((Pk.ℰ.F n).obj _).ρ γ (psE L hR n i y) := by
  obtain ⟨x, rfl⟩ := cls_surj (Pk'.hE.F n) _ y
  rw [← cls_rho, quotientPsi_class, quotientPsi_class, L.ψρ, cls_rho]
theorem quotientPhi_act (n i : ℕ) (δ : P.Δ) (y : DepthQuotientValues Pk.ℰ P M n i) :
    phE L hR n i (fm (Pk.ℰ.F n) ((M.q i).act δ) y) = fm (Pk'.ℰ.F n) ((M'.q i).act δ) (phE L hR n i y) := by
  obtain ⟨x, rfl⟩ := cls_surj (Pk.hE.F n) _ y
  rw [← quotientClass_map, quotientPhi_class, quotientPhi_class, L.φδ, quotientClass_map]
theorem quotientPsi_act (n i : ℕ) (δ : P.Δ) (y : DepthQuotientValues Pk'.ℰ P M' n i) :
    psE L hR n i (fm (Pk'.ℰ.F n) ((M'.q i).act δ) y) = fm (Pk.ℰ.F n) ((M.q i).act δ) (psE L hR n i y) := by
  obtain ⟨x, rfl⟩ := cls_surj (Pk'.hE.F n) _ y
  rw [← quotientClass_map, quotientPsi_class, quotientPsi_class, L.ψδ, quotientClass_map]
theorem quotientPhi_quotientTransition (i i' : ℕ) (hi : i ≤ i') : ∀ᶠ n in (U : Filter ℕ), ∀ v,
    phE L hR n i (fm (Pk.ℰ.F n) (quotientTransition M hi).1 v) = fm (Pk'.ℰ.F n) (quotientTransition M' hi).1 (phE L hR n i' v) := by
  filter_upwards [L.tr i i' hi] with n hn v
  obtain ⟨x, rfl⟩ := cls_surj (Pk.hE.F n) _ v
  rw [← quotientClass_map, quotientPhi_class, quotientPhi_class, hn, quotientClass_map]
theorem inv_E (i : ℕ) : ∀ᶠ n in (U : Filter ℕ),
    (∀ v, psE L hR n i (phE L hR n i v) = v) ∧ ∀ v, phE L hR n i (psE L hR n i v) = v := by
  filter_upwards [L.inv i] with n hn
  refine ⟨fun v => ?_, fun v => ?_⟩
  · obtain ⟨x, rfl⟩ := cls_surj (Pk.hE.F n) _ v
    rw [quotientPhi_class, quotientPsi_class, hn.1]
  · obtain ⟨x, rfl⟩ := cls_surj (Pk'.hE.F n) _ v
    rw [quotientPsi_class, quotientPhi_class, hn.2]
end QuotientFunctorInverseMaps
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory
open NormFunctor (IwahoriPowerSubgroupPi permElementPi)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace QuotientFunctorNormRange
open T CoeffBaseChangeDefs LevelwiseBaseChange LevelwiseMaps IdealQuotientMaps QuotientClassSurjection QuotientFunctorInverseMaps
variable {O A A' Γ F ℋ Z : Type} [CommRing O] [CommRing A] [Algebra O A] [CommRing A'] [Algebra O A'] [Group Γ] [Field F]
  [NumberField F] [Group ℋ] [MulAction ℋ Z] [MulAction Γ Z] {l q m h : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {𝒬 : GlobalLevelData Λ m ℋ}
  {J : Ideal A} {J' : Ideal A'} {η : Fin h → A} {η' : Fin h → A'} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m}
  {Pk : CochainPackage 𝒬 J Γ Z η c} {Pk' : CochainPackage 𝒬 J' Γ Z η' c} {ρ : ∀ n, 𝒬.WeylInvariantLevelRing J n →+* 𝒬.WeylInvariantLevelRing J' n} {ρ' : ∀ n, 𝒬.R J n →+* 𝒬.R J' n}
  {𝒢 σ : Type} [Group 𝒢] {P : HeckeMonoidDatum Γ 𝒢 σ} {M : ProfiniteCoefficientModule A P.Δ} {M' : ProfiniteCoefficientModule A' P.Δ}
  (L : LevelwiseSemilinearMaps Pk.𝒞 Pk'.𝒞 ρ' P M M') (hR : IsCompatibleLevelRingMap (c := c) η η' ρ ρ')
  (hY : ∀ n (w : NormFunctor.WQ q m), ∃ Y : Multiset ℋ, (𝒬.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (permElementPi w) Y)
include hY in
theorem quotientPhi_weyl (hW : PreservesWeylRelations Pk Pk' P M M' L.φ)
    (hX : ∀ n i (w : NormFunctor.WQ q m) (Y : Multiset ℋ), (𝒬.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (permElementPi w) Y → ∀ x : DepthQuotientValues Pk.𝒞 P M n i,
      ∃ x' : DepthQuotientValues Pk.𝒞 P M n i, ∀ z, Pk.e n _ x' z = (Y.map fun g => Pk.e n _ x (g⁻¹ • z)).sum)
    (n i : ℕ) (w : NormFunctor.WQ q m) (y : DepthQuotientValues Pk.ℰ P M n i) : phE L hR n i (Pk.s n w _ y) = Pk'.s n w _ (phE L hR n i y) := by
  obtain ⟨x, rfl⟩ := cls_surj (Pk.hE.F n) _ y
  obtain ⟨Y, hYw⟩ := hY n w
  obtain ⟨x', hx'⟩ := hX n i w Y hYw x
  have e1 : Pk.s n w _ (cls (Pk.hE.F n) _ x) = cls (Pk.hE.F n) _ x' := Pk.weylOperator₃ n w _ x x' Y hYw hx'
  have e2 : Pk'.s n w _ (cls (Pk'.hE.F n) _ (L.φ n i x)) = cls (Pk'.hE.F n) _ (L.φ n i x') :=
    Pk'.weylOperator₃ n w _ (L.φ n i x) (L.φ n i x') Y hYw (hW n i w Y hYw x x' hx')
  rw [e1, quotientPhi_class, quotientPhi_class, e2]
include hY in
theorem quotientPsi_weyl (hW' : PreservesWeylRelations Pk' Pk P M' M L.ψ)
    (hX' : ∀ n i (w : NormFunctor.WQ q m) (Y : Multiset ℋ), (𝒬.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (permElementPi w) Y → ∀ x : DepthQuotientValues Pk'.𝒞 P M' n i,
      ∃ x' : DepthQuotientValues Pk'.𝒞 P M' n i, ∀ z, Pk'.e n _ x' z = (Y.map fun g => Pk'.e n _ x (g⁻¹ • z)).sum)
    (n i : ℕ) (w : NormFunctor.WQ q m) (y : DepthQuotientValues Pk'.ℰ P M' n i) : psE L hR n i (Pk'.s n w _ y) = Pk.s n w _ (psE L hR n i y) := by
  obtain ⟨x, rfl⟩ := cls_surj (Pk'.hE.F n) _ y
  obtain ⟨Y, hYw⟩ := hY n w
  obtain ⟨x', hx'⟩ := hX' n i w Y hYw x
  have e1 : Pk'.s n w _ (cls (Pk'.hE.F n) _ x) = cls (Pk'.hE.F n) _ x' := Pk'.weylOperator₃ n w _ x x' Y hYw hx'
  have e2 : Pk.s n w _ (cls (Pk.hE.F n) _ (L.ψ n i x)) = cls (Pk.hE.F n) _ (L.ψ n i x') :=
    Pk.weylOperator₃ n w _ (L.ψ n i x) (L.ψ n i x') Y hYw (hW' n i w Y hYw x x' hx')
  rw [e1, quotientPsi_class, quotientPsi_class, e2]
theorem rng_gen {Pa : CochainPackage 𝒬 J Γ Z η c} {Pb : CochainPackage 𝒬 J' Γ Z η' c} {N : ProfiniteCoefficientModule A P.Δ} {N' : ProfiniteCoefficientModule A' P.Δ} {n i : ℕ}
    (f : DepthQuotientValues Pa.ℰ P N n i →+ DepthQuotientValues Pb.ℰ P N' n i) (hf : ∀ w y, f (Pa.s n w _ y) = Pb.s n w _ (f y)) (v : DepthQuotientValues Pa.𝒟 P N n i) :
    f (Pa.i n _ v) ∈ Set.range (Pb.i n _) := by
  obtain ⟨x, hx⟩ := (Pa.hD.rng n _ _).1 ⟨v, rfl⟩
  refine (Pb.hD.rng n _ _).2 ⟨f x, ?_⟩
  rw [← hx, map_sum]
  exact Finset.sum_congr rfl fun w _ => (hf w x).symm
end QuotientFunctorNormRange
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory
open NormFunctor (IwahoriPowerSubgroupPi permElementPi)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace QuotientFunctorLevelMaps
open T CoeffBaseChangeDefs LevelwiseBaseChange LevelwiseMaps IdealQuotientMaps QuotientClassSurjection QuotientFunctorInverseMaps QuotientFunctorNormRange
variable {O A A' Γ F ℋ Z : Type} [CommRing O] [CommRing A] [Algebra O A] [CommRing A'] [Algebra O A'] [Group Γ] [Field F]
  [NumberField F] [Group ℋ] [MulAction ℋ Z] [MulAction Γ Z] {l q m h : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {𝒬 : GlobalLevelData Λ m ℋ}
  {J : Ideal A} {J' : Ideal A'} {η : Fin h → A} {η' : Fin h → A'} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m}
  {Pk : CochainPackage 𝒬 J Γ Z η c} {Pk' : CochainPackage 𝒬 J' Γ Z η' c} {ρ : ∀ n, 𝒬.WeylInvariantLevelRing J n →+* 𝒬.WeylInvariantLevelRing J' n} {ρ' : ∀ n, 𝒬.R J n →+* 𝒬.R J' n}
  {𝒢 σ : Type} [Group 𝒢] {P : HeckeMonoidDatum Γ 𝒢 σ} {M : ProfiniteCoefficientModule A P.Δ} {M' : ProfiniteCoefficientModule A' P.Δ}
theorem inclusion_naturality {B : Type} [CommRing B] [Algebra O B] {I : Ideal B} {θ : Fin h → B} (Pa : CochainPackage 𝒬 I Γ Z θ c) (n : ℕ) {N N' : Type}
    [AddCommGroup N] [Module B N] [AddCommGroup N'] [Module B N'] (g : N →ₗ[B] N') (v : ((Pa.𝒟.F n).obj (ModuleCat.of B N)).V) :
    Pa.i n _ (fm (Pa.𝒟.F n) g v) = fm (Pa.ℰ.F n) g (Pa.i n _ v) :=
  Pa.hD.nat n (ModuleCat.ofHom g) v
def lv (L : LevelwiseSemilinearMaps Pk.𝒞 Pk'.𝒞 ρ' P M M') (hR : IsCompatibleLevelRingMap (c := c) η η' ρ ρ') (hW : PreservesWeylRelations Pk Pk' P M M' L.φ)
    (hW' : PreservesWeylRelations Pk' Pk P M' M L.ψ) (hY : ∀ n (w : NormFunctor.WQ q m), ∃ Y : Multiset ℋ, (𝒬.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (permElementPi w) Y)
    (hX : ∀ n i (w : NormFunctor.WQ q m) (Y : Multiset ℋ), (𝒬.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (permElementPi w) Y → ∀ x : DepthQuotientValues Pk.𝒞 P M n i,
      ∃ x' : DepthQuotientValues Pk.𝒞 P M n i, ∀ z, Pk.e n _ x' z = (Y.map fun g => Pk.e n _ x (g⁻¹ • z)).sum)
    (hX' : ∀ n i (w : NormFunctor.WQ q m) (Y : Multiset ℋ), (𝒬.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (permElementPi w) Y → ∀ x : DepthQuotientValues Pk'.𝒞 P M' n i,
      ∃ x' : DepthQuotientValues Pk'.𝒞 P M' n i, ∀ z, Pk'.e n _ x' z = (Y.map fun g => Pk'.e n _ x (g⁻¹ • z)).sum) :
    LevelwiseSemilinearMaps Pk.𝒟 Pk'.𝒟 ρ P M M' where
  φ n i := restrictedAddHom (Pk.i n _) (Pk'.i n _) (Pk'.hD.inj n _) (phE L hR n i) (rng_gen (phE L hR n i) (quotientPhi_weyl L hR hY hW hX n i))
  ψ n i := restrictedAddHom (Pk'.i n _) (Pk.i n _) (Pk.hD.inj n _) (psE L hR n i) (rng_gen (psE L hR n i) (quotientPsi_weyl L hR hY hW' hX' n i))
  φρ n i γ v := Pk'.hD.inj n _ (by rw [Pk'.hD.rho, apply_dD_eq_map, apply_dD_eq_map, Pk.hD.rho, quotientPhi_equivariant])
  ψρ n i γ v := Pk.hD.inj n _ (by rw [Pk.hD.rho, apply_dD_eq_map, apply_dD_eq_map, Pk'.hD.rho, quotientPsi_equivariant])
  φs n i r v := Pk'.hD.inj n _ (by rw [Pk'.hD.lin, apply_dD_eq_map, apply_dD_eq_map, Pk.hD.lin, quotientPhi_smul, hR.1])
  ψs n i r v := Pk.hD.inj n _ (by rw [Pk.hD.lin, apply_dD_eq_map, apply_dD_eq_map, Pk'.hD.lin, hR.1, quotientPsi_smul])
  φδ n i δ v := Pk'.hD.inj n _ (by rw [inclusion_naturality, apply_dD_eq_map, apply_dD_eq_map, inclusion_naturality, quotientPhi_act])
  ψδ n i δ v := Pk.hD.inj n _ (by rw [inclusion_naturality, apply_dD_eq_map, apply_dD_eq_map, inclusion_naturality, quotientPsi_act])
  tr i i' hi := by
    filter_upwards [quotientPhi_quotientTransition L hR i i' hi] with n hn v
    exact Pk'.hD.inj n _ (by rw [inclusion_naturality, apply_dD_eq_map, apply_dD_eq_map, inclusion_naturality, hn])
  inv i := by
    filter_upwards [inv_E L hR i] with n hn
    exact ⟨fun v => Pk.hD.inj n _ (by rw [apply_dD_eq_map, apply_dD_eq_map, hn.1]), fun v => Pk'.hD.inj n _ (by rw [apply_dD_eq_map, apply_dD_eq_map, hn.2])⟩
end QuotientFunctorLevelMaps
end Classicality
end
end
section

open NormFunctor
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace InvariantSumRepresentatives
variable {F : Type} [Field F] [NumberField F] {q m : ℕ} {w : Fin q → IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)}
  {ℋ : Type} [Group ℋ] {K : Subgroup ℋ} (D : HyperspecialFactorData w m ℋ K) (J : Subgroup (GQ w m)) (g : GQ w m) (Zs : Finset (GQ w m))
def cosetRepresentativeIn (u : GQ w m) : GQ w m := if h : ∃ z ∈ Zs, z⁻¹ * u ∈ J then h.choose else 1
theorem cosetRepresentativeIn_spec (hZ1 : ∀ z ∈ Zs, ∃ c ∈ J, ∃ c' ∈ J, z = c * g * c') (hZ2 : ∀ c ∈ J, ∃! z, z ∈ Zs ∧ z⁻¹ * (c * g) ∈ J)
    (u : GQ w m) (c₁ : GQ w m) (h₁ : c₁ ∈ J) (c₁' : GQ w m) (h₁' : c₁' ∈ J) (hu : u = c₁ * g * c₁') :
    (cosetRepresentativeIn J Zs u ∈ Zs ∧ (cosetRepresentativeIn J Zs u)⁻¹ * u ∈ J) ∧ ∀ z ∈ Zs, z⁻¹ * u ∈ J → z = cosetRepresentativeIn J Zs u := by
  have key : ∀ z, z⁻¹ * u ∈ J ↔ z⁻¹ * (c₁ * g) ∈ J := fun z => by
    rw [hu, ← mul_assoc]
    exact ⟨fun h => by simpa [mul_assoc] using J.mul_mem h (J.inv_mem h₁'), fun h => J.mul_mem h h₁'⟩
  obtain ⟨z₀, ⟨hz₀, hz₀'⟩, huniq⟩ := hZ2 c₁ h₁
  have hex : ∃ z ∈ Zs, z⁻¹ * u ∈ J := ⟨z₀, hz₀, (key z₀).2 hz₀'⟩
  have hr : cosetRepresentativeIn J Zs u = hex.choose := dif_pos hex
  have hs := hex.choose_spec
  refine ⟨by rw [hr]; exact hs, fun z hz hzu => ?_⟩
  rw [hr, huniq z ⟨hz, (key z).1 hzu⟩, huniq _ ⟨hs.1, (key _).1 hs.2⟩]
theorem sum_inv {V Z : Type} [AddCommMonoid V] [MulAction ℋ Z] (hJK : J ≤ MaximalCompactAtQ w m)
    (hZ1 : ∀ z ∈ Zs, ∃ c ∈ J, ∃ c' ∈ J, z = c * g * c') (hZ2 : ∀ c ∈ J, ∃! z, z ∈ Zs ∧ z⁻¹ * (c * g) ∈ J) (f0 : Z → V)
    (hf : ∀ k ∈ D.lev J, ∀ z, f0 (k • z) = f0 z) (k : ℋ) (hk : k ∈ D.lev J) (z : Z) :
    ∑ y ∈ Zs, f0 ((D.j y)⁻¹ • k • z) = ∑ y ∈ Zs, f0 ((D.j y)⁻¹ • z) := by
  obtain ⟨hkK, hkp⟩ := Subgroup.mem_inf.1 hk
  have hkp' : D.p k ∈ J := Subgroup.mem_comap.1 hkp
  set c := D.p k with hcdef
  set k' := (D.j c)⁻¹ * k with hk'def
  have hk'p : D.p k' = 1 := by rw [hk'def, map_mul, map_inv, D.pj, inv_mul_cancel]
  have hjK : ∀ t ∈ J, D.j t ∈ D.lev J := fun t ht =>
    Subgroup.mem_inf.2 ⟨D.jK t (hJK ht), Subgroup.mem_comap.2 (by rw [D.pj]; exact ht)⟩
  have hk'lev : k' ∈ D.lev J :=
    Subgroup.mem_inf.2 ⟨K.mul_mem (K.inv_mem (D.jK c (hJK hkp'))) hkK, Subgroup.mem_comap.2 (by rw [hk'p]; exact J.one_mem)⟩
  have hσ : ∀ y ∈ Zs, (cosetRepresentativeIn J Zs (c⁻¹ * y) ∈ Zs ∧ (cosetRepresentativeIn J Zs (c⁻¹ * y))⁻¹ * (c⁻¹ * y) ∈ J) ∧
      ∀ z ∈ Zs, z⁻¹ * (c⁻¹ * y) ∈ J → z = cosetRepresentativeIn J Zs (c⁻¹ * y) := fun y hy => by
    obtain ⟨c₁, h₁, c₁', h₁', hy'⟩ := hZ1 y hy
    exact cosetRepresentativeIn_spec J g Zs hZ1 hZ2 _ (c⁻¹ * c₁) (J.mul_mem (J.inv_mem hkp') h₁) c₁' h₁' (by rw [hy']; group)
  have hτ : ∀ y ∈ Zs, (cosetRepresentativeIn J Zs (c * y) ∈ Zs ∧ (cosetRepresentativeIn J Zs (c * y))⁻¹ * (c * y) ∈ J) ∧
      ∀ z ∈ Zs, z⁻¹ * (c * y) ∈ J → z = cosetRepresentativeIn J Zs (c * y) := fun y hy => by
    obtain ⟨c₁, h₁, c₁', h₁', hy'⟩ := hZ1 y hy
    exact cosetRepresentativeIn_spec J g Zs hZ1 hZ2 _ (c * c₁) (J.mul_mem hkp' h₁) c₁' h₁' (by rw [hy']; group)
  refine Finset.sum_nbij' (fun y => cosetRepresentativeIn J Zs (c⁻¹ * y)) (fun y => cosetRepresentativeIn J Zs (c * y)) (fun y hy => (hσ y hy).1.1)
    (fun y hy => (hτ y hy).1.1) (fun y hy => ?_) (fun y hy => ?_) (fun y hy => ?_)
  · refine ((hτ _ (hσ y hy).1.1).2 y hy ?_).symm
    have := J.inv_mem (hσ y hy).1.2
    simpa [mul_assoc] using this
  · refine ((hσ _ (hτ y hy).1.1).2 y hy ?_).symm
    have := J.inv_mem (hτ y hy).1.2
    simpa [mul_assoc] using this
  · set s := cosetRepresentativeIn J Zs (c⁻¹ * y) with hs
    set t := s⁻¹ * (c⁻¹ * y) with ht
    have htJ : t ∈ J := (hσ y hy).1.2
    have hc : Commute k' (D.j s⁻¹) := D.cm k' _ hk'p
    have e1 : t⁻¹ * s⁻¹ = y⁻¹ * c := by rw [ht]; group
    have eq : (D.j y)⁻¹ * k = (D.j t⁻¹ * k') * D.j s⁻¹ := by
      rw [mul_assoc, hc.eq, ← mul_assoc, ← map_mul, e1, map_mul, map_inv, hk'def]
      group
    show f0 ((D.j y)⁻¹ • k • z) = f0 ((D.j s)⁻¹ • z)
    rw [← mul_smul, eq, mul_smul, hf _ ((D.lev J).mul_mem (hjK _ (J.inv_mem htJ)) hk'lev), map_inv]
end InvariantSumRepresentatives
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory
open NormFunctor (IwahoriPowerSubgroupPi permElementPi MaximalCompactAtQ)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace DoubleCosetTranslateSum
open T CoeffBaseChangeDefs LevelwiseBaseChange
variable {O Γ F ℋ Z : Type} [CommRing O] [Group Γ] [Field F] [NumberField F] [Group ℋ] [MulAction ℋ Z] [MulAction Γ Z]
  {l q m h : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {𝒬 : GlobalLevelData Λ m ℋ} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m}
theorem k1_le (n : ℕ) : IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n) ≤ MaximalCompactAtQ (Λ.w n) m := (NormFunctor.PermutationDoubleCosets.iwahoriPowerSubgroupPi_le_iwahoriPi _).trans NormFunctor.PermutationDoubleCosets.iwahoriPi_le_maximalCompactAtQ
theorem exists_doubleCosetSystem_permElementPi (n : ℕ) (w : NormFunctor.WQ q m) : ∃ Y : Multiset ℋ, (𝒬.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (permElementPi w) Y :=
  NormFunctor.SphericalDoubleCosets₂.exists_doubleCoset_reps_of_finite (𝒬.D n) _ (permElementPi w) (NormFunctor.AntitoneHeckeRelation.finite_heckeQuotient_iwahoriPowerSubgroupPi (permElementPi w))
theorem exists_eq_sum_translates {B : Type} [CommRing B] [Algebra O B] {I : Ideal B} {θ : Fin h → B} (Pa : CochainPackage 𝒬 I Γ Z θ c) (n : ℕ)
    (X : ModuleCat.{0} B) (g : NormFunctor.GQ (Λ.w n) m) (Y : Multiset ℋ) (hY : (𝒬.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) g Y)
    (x : ((Pa.𝒞.F n).obj X).V) : ∃ x', ∀ z, Pa.e n X x' z = (Y.map fun g => Pa.e n X x (g⁻¹ • z)).sum := by
  obtain ⟨Zs, rfl, hZ1, hZ2⟩ := hY
  have hinv : ∀ k ∈ (𝒬.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)), ∀ z, Pa.e n X x (k • z) = Pa.e n X x z :=
    (Pa.hC.rng n X _).1 ⟨x, rfl⟩
  obtain ⟨x', hx'⟩ := (Pa.hC.rng n X (fun z => (((Zs.val.map (𝒬.D n).j)).map fun g => Pa.e n X x (g⁻¹ • z)).sum)).2
    (fun k hk z => by
      simp only [Multiset.map_map]
      exact InvariantSumRepresentatives.sum_inv (𝒬.D n) _ g Zs (k1_le n) hZ1 hZ2 (Pa.e n X x) hinv k hk z)
  exact ⟨x', fun z => congrFun hx' z⟩
end DoubleCosetTranslateSum
end Classicality
end
end
