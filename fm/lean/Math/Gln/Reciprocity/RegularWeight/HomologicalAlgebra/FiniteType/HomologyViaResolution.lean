import Gln.Reciprocity.RegularWeight.Statements.ArithmeticCohomology.FormalProperties
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CompactSupports.FiniteKernels
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.EquivariantCochains.Defs
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.FiniteType.TensorResolution
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.LevelChangeMap
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CohomologyBounds.CoherentBaseChange
section
open CategoryTheory
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
section defs
variable {Γ Λ N N' : Type} [Group Γ] [CommRing Λ] [AddCommGroup N] [Module Λ N] [AddCommGroup N'] [Module Λ N']
def chainDifferentialLinear (ρ : Representation Λ Γ N) {a b : ℕ} (A : Matrix (Fin a) (Fin b) (MonoidAlgebra ℤ Γ)) :
    (Fin a → N) →ₗ[Λ] (Fin b → N) where
  toFun := dT ρ A
  map_add' y y' := funext fun j => by
    simp only [dT, Pi.add_apply, map_add, smul_add, Finsupp.sum_add, Finset.sum_add_distrib]
  map_smul' c y := funext fun j => by
    simp only [dT, Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum, Finsupp.smul_sum, smul_comm c]
def dTo (ρ : Representation Λ Γ N) {S : Type} [MulAction Γ S] (R : FiniteFreeGroupRingResolution Γ S) :
    ∀ r : ℕ, (Fin (R.m r) → N) →ₗ[Λ] (Fin (R.m (r - 1)) → N)
  | 0 => 0
  | r + 1 => chainDifferentialLinear ρ (R.d r)
def finHom {S : Type} [MulAction Γ S] (ρ : Representation Λ Γ N) (ρ' : Representation Λ Γ N') (u : N →ₗ[Λ] N')
    (hu : ∀ γ v, ρ' γ (u v) = u (ρ γ v)) : Rep.of (Top.finRho S ρ) ⟶ Rep.of (Top.finRho S ρ') :=
  Rep.ofHom ⟨Finsupp.mapRange.linearMap u, fun γ => Finsupp.lhom_ext fun σ v => by
    simp [Top.finRho, Finsupp.mapRange_single, Finsupp.mapDomain_single, hu]⟩
end defs
section hq
variable {Λ A B D A' B' D' : Type} [CommRing Λ] [AddCommGroup A] [Module Λ A] [AddCommGroup B] [Module Λ B]
  [AddCommGroup D] [Module Λ D] [AddCommGroup A'] [Module Λ A'] [AddCommGroup B'] [Module Λ B'] [AddCommGroup D']
  [Module Λ D']
def kerImLinearMap {f : A →ₗ[Λ] B} {g : B →ₗ[Λ] D} {f' : A' →ₗ[Λ] B'} {g' : B' →ₗ[Λ] D'} (a : A →ₗ[Λ] A') (b : B →ₗ[Λ] B')
    (hf : ∀ x, f' (a x) = b (f x)) (hg : ∀ x, g x = 0 → g' (b x) = 0) : HqL f g →ₗ[Λ] HqL f' g' :=
  Submodule.mapQ _ _ (b.restrict fun x hx => hg x hx) fun x hx => by
    obtain ⟨z, hz⟩ := hx
    exact ⟨a z, by rw [hf]; exact congrArg b hz⟩
end hq
def HomT : Prop := ∀ (Γ S Λ : Type) [Group Γ] [MulAction Γ S] [CommRing Λ] (R : FiniteFreeGroupRingResolution Γ S) (r : ℕ),
  ∃ e : ∀ (N : Type) [AddCommGroup N] [Module Λ N] (ρ : Representation Λ Γ N),
      groupHomology (Rep.of (Top.finRho S ρ)) r ≃ₗ[Λ] HqL (chainDifferentialLinear ρ (R.d r)) (dTo ρ R r),
    ∀ (N N' : Type) [AddCommGroup N] [Module Λ N] [AddCommGroup N'] [Module Λ N'] (ρ : Representation Λ Γ N)
      (ρ' : Representation Λ Γ N') (u : N →ₗ[Λ] N') (hu : ∀ γ v, ρ' γ (u v) = u (ρ γ v))
      (hf : ∀ x, chainDifferentialLinear ρ' (R.d r) (u.compLeft _ x) = u.compLeft _ (chainDifferentialLinear ρ (R.d r) x))
      (hg : ∀ x, dTo ρ R r x = 0 → dTo ρ' R r (u.compLeft _ x) = 0) (x : groupHomology (Rep.of (Top.finRho S ρ)) r),
      e N' ρ' ((groupHomology.map (MonoidHom.id Γ) (finHom ρ ρ' u hu) r).hom x) =
        kerImLinearMap (u.compLeft _) (u.compLeft _) hf hg (e N ρ x)
def CompactCohomologyFiniteness : Prop := ∀ (Γ Y S Λ N : Type) [Group Γ] [MulAction Γ Y] [MulAction Γ S] [CommRing Λ] [AddCommGroup N]
  [Module Λ N] (𝒮 : InvariantDownwardFamily Γ Y) (n : ℕ) (X : HoroballGeometricDatum S 𝒮 n) (R : FiniteFreeGroupRingResolution Γ S) (ρ : Representation Λ Γ N) (j : ℕ),
  (n < j → Subsingleton (Hcs 𝒮 (ArithmeticGroupCohomology.funRep S (Rep.of ρ)) j)) ∧
  (Finite N → Finite (Hcs 𝒮 (ArithmeticGroupCohomology.funRep S (Rep.of ρ)) j)) ∧
  (Coh Λ → Module.Free Λ N → Module.Finite Λ N → Module.FinitePresentation Λ (Hcs 𝒮 (ArithmeticGroupCohomology.funRep S (Rep.of ρ)) j))
end IntegralDuality

open CategoryTheory MonoidalCategory
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.FreeCoinvariantsNaturality
variable {k Γ : Type} [CommRing k] [Group Γ] (A : Rep.{0} k Γ)
def groupRingRightAction (a : MonoidAlgebra k Γ) (v : A) : A := a.coeff.sum fun g c => c • A.ρ g⁻¹ v
theorem groupRingRightAction_zero (a : MonoidAlgebra k Γ) : groupRingRightAction A a 0 = 0 := by simp [groupRingRightAction]
theorem coinvariantsTensorFreeToFinsupp_mk_single {α : Type} [DecidableEq α] (l : α) (a : MonoidAlgebra k Γ) (m : A) :
    Rep.coinvariantsTensorFreeToFinsupp A α (Rep.coinvariantsTensorMk A (Rep.free k Γ α) m (Finsupp.single l a)) =
      Finsupp.single l (groupRingRightAction A a m) := by
  unfold groupRingRightAction
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [Finsupp.single_add, map_add, map_add, ha, hb, ← Finsupp.single_add, MonoidAlgebra.coeff_add]
    congr 1
    exact (Finsupp.sum_add_index' (fun _ => by rw [zero_smul]) (fun _ _ _ => by rw [add_smul])).symm
  | single g c =>
    rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by rw [zero_smul])]
    exact Rep.coinvariantsTensorFreeToFinsupp_mk_tmul_single A m l g c
def finE (n : ℕ) : ((Rep.coinvariantsTensor k Γ).obj A).obj (Rep.free k Γ (Fin n)) ≃+ (Fin n → A) :=
  (Rep.coinvariantsTensorFreeLEquiv A (Fin n)).toAddEquiv.trans (Finsupp.linearEquivFunOnFinite k A (Fin n)).toAddEquiv
theorem coinvariantsFreeEquiv_apply {n : ℕ} (x : ((Rep.coinvariantsTensor k Γ).obj A).obj (Rep.free k Γ (Fin n))) :
    finE A n x = ⇑(Rep.coinvariantsTensorFreeToFinsupp A (Fin n) x) := rfl
theorem coinvariantsFreeEquiv_mk {n : ℕ} (l : Fin n) (a : MonoidAlgebra k Γ) (m : A) :
    finE A n (Rep.coinvariantsTensorMk A (Rep.free k Γ (Fin n)) m (Finsupp.single l a)) = Pi.single l (groupRingRightAction A a m) := by
  rw [coinvariantsFreeEquiv_apply, coinvariantsTensorFreeToFinsupp_mk_single, Finsupp.single_eq_pi_single]
theorem coinvariantsFreeEquiv_symm_single {n : ℕ} (i : Fin n) (m : A) :
    (finE A n).symm (Pi.single i m) =
      Rep.coinvariantsTensorMk A (Rep.free k Γ (Fin n)) m (Finsupp.single i (MonoidAlgebra.single 1 1)) := by
  change (Rep.coinvariantsTensorFreeLEquiv A (Fin n)).symm ((Finsupp.linearEquivFunOnFinite k A (Fin n)).symm
    (Pi.single i m)) = _
  rw [Finsupp.linearEquivFunOnFinite_symm_single]
  exact Rep.finsuppToCoinvariantsTensorFree_single (A := A) i m
def freeM {a b : ℕ} (D : Matrix (Fin a) (Fin b) (MonoidAlgebra k Γ)) : Rep.free k Γ (Fin a) ⟶ Rep.free k Γ (Fin b) :=
  Rep.freeLift k Γ (Rep.free k Γ (Fin b)) (fun i => ∑ l, Finsupp.single l (D i l))
theorem finE_key {a b : ℕ} (D : Matrix (Fin a) (Fin b) (MonoidAlgebra k Γ)) (i : Fin a) (m : A) :
    finE A b ((((Rep.coinvariantsTensor k Γ).obj A).map (freeM D)).hom ((finE A a).symm (Pi.single i m))) =
      fun j => groupRingRightAction A (D i j) m := by
  rw [coinvariantsFreeEquiv_symm_single]
  change finE A b (Rep.coinvariantsTensorMk A (Rep.free k Γ (Fin b)) m ((freeM D).hom _)) = _
  rw [freeM, TensorResolutionHomotopyEquiv.freeLift_one, map_sum, map_sum]
  exact (Finset.sum_congr rfl fun l _ => coinvariantsFreeEquiv_mk A l (D i l) m).trans (Finset.univ_sum_single (fun l => groupRingRightAction A (D i l) m))
theorem coinvariantsFreeEquiv_map_eq_sum {a b : ℕ} (D : Matrix (Fin a) (Fin b) (MonoidAlgebra k Γ))
    (x : ((Rep.coinvariantsTensor k Γ).obj A).obj (Rep.free k Γ (Fin a))) :
    finE A b ((((Rep.coinvariantsTensor k Γ).obj A).map (freeM D)).hom x) = fun j => ∑ i, groupRingRightAction A (D i j) (finE A a x i) := by
  obtain ⟨y, rfl⟩ := (finE A a).symm.surjective x
  rw [AddEquiv.apply_symm_apply]
  conv_lhs => rw [← Finset.univ_sum_single y]
  rw [map_sum, map_sum, map_sum]
  simp only [finE_key]
  funext j
  rw [Finset.sum_apply]
theorem groupRingRightAction_one (v : A) : groupRingRightAction A (MonoidAlgebra.single 1 1) v = v := by
  rw [groupRingRightAction, MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by rw [zero_smul]), one_smul, inv_one, map_one,
    Module.End.one_apply]
theorem coinvariantsFreeEquiv_naturality_single {A' : Rep.{0} k Γ} (u : A ⟶ A') {n : ℕ} (i : Fin n) (m : A) :
    finE A' n ((((Rep.coinvariantsTensor k Γ).map u).app (Rep.free k Γ (Fin n))).hom ((finE A n).symm (Pi.single i m))) =
      Pi.single i (u.hom m) := by
  rw [coinvariantsFreeEquiv_symm_single]
  exact (coinvariantsFreeEquiv_mk A' i _ (u.hom m)).trans (by rw [groupRingRightAction_one])
theorem coinvariantsFreeEquiv_naturality {A' : Rep.{0} k Γ} (u : A ⟶ A') {n : ℕ} (x : ((Rep.coinvariantsTensor k Γ).obj A).obj (Rep.free k Γ (Fin n))) :
    finE A' n ((((Rep.coinvariantsTensor k Γ).map u).app (Rep.free k Γ (Fin n))).hom x) = fun j => u.hom (finE A n x j) := by
  obtain ⟨y, rfl⟩ := (finE A n).symm.surjective x
  rw [AddEquiv.apply_symm_apply]
  conv_lhs => rw [← Finset.univ_sum_single y]
  rw [map_sum, map_sum, map_sum]
  simp only [coinvariantsFreeEquiv_naturality_single]
  funext j
  conv_rhs => rw [← Finset.univ_sum_single y]
  rw [Finset.sum_apply, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : j = i
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]
end IntegralDuality.FreeCoinvariantsNaturality
end
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.TorsionCohomologyVanishing
open CategoryTheory MonoidalCategory IntegralDuality.TensorShortExact IntegralDuality.CochainMapFunctoriality
open scoped Classical
variable {k Γ S : Type} [CommRing k] [Group Γ] [MulAction Γ S]
theorem FR_comp {N N' N'' : Rep.{0} k Γ} (p : N ⟶ N') (q : N' ⟶ N'') : FinsuppRepMap (S := S) (p ≫ q) = FinsuppRepMap p ≫ FinsuppRepMap q := by
  ext x s; simp [FinsuppRepMap]
theorem FR_id (N : Rep.{0} k Γ) : FinsuppRepMap (S := S) (𝟙 N) = 𝟙 _ := by
  ext x s; simp [FinsuppRepMap]
variable (S) in
def finsuppHomologyMap {N N' : Rep.{0} k Γ} (p : N ⟶ N') (r : ℕ) :
    groupHomology (Rep.of (IntegralDuality.Top.finRho S N.ρ)) r →ₗ[k] groupHomology (Rep.of (IntegralDuality.Top.finRho S N'.ρ)) r :=
  (groupHomology.map (B := Rep.of (IntegralDuality.Top.finRho S N'.ρ)) (MonoidHom.id Γ) (FinsuppRepMap (S := S) p) r).hom
theorem finsuppHomologyMap_comp {N N' N'' : Rep.{0} k Γ} (p : N ⟶ N') (q : N' ⟶ N'') (r : ℕ)
    (x : groupHomology (Rep.of (IntegralDuality.Top.finRho S N.ρ)) r) : finsuppHomologyMap S (p ≫ q) r x = finsuppHomologyMap S q r (finsuppHomologyMap S p r x) := by
  simp only [finsuppHomologyMap]
  rw [FR_comp, groupHomology.map_id_comp, ModuleCat.comp_apply]
theorem finsuppHomologyMap_id (N : Rep.{0} k Γ) (r : ℕ) (x : groupHomology (Rep.of (IntegralDuality.Top.finRho S N.ρ)) r) : finsuppHomologyMap S (𝟙 N) r x = x := by
  simp only [finsuppHomologyMap]
  rw [FR_id, groupHomology.map_id]
  rfl
theorem finsuppHomologyMap_pi_bijective (hD : _root_.IntegralDuality.Top.Dual) (hP : PiH) (hL : MapLaw) {Y : Type} [MulAction Γ Y] {𝒮 : InvariantDownwardFamily Γ Y} {n : ℕ}
    (X : HoroballGeometricDatum S 𝒮 n) {J : Type} (N : J → Rep.{0} k Γ) (r : ℕ) :
    Function.Bijective fun (x : groupHomology (Rep.of (IntegralDuality.Top.finRho S (piRep N).ρ)) r) j =>
      finsuppHomologyMap S (piProj N j) r x := by
  obtain ⟨h1, h2⟩ := hD Γ Y S k (piRep N) 𝒮 n X (piRep N).ρ r
  by_cases hr : n < r
  · have s1 := (h1 hr).1
    have : ∀ j, Subsingleton (groupHomology (Rep.of (IntegralDuality.Top.finRho S (N j).ρ)) r) := fun j =>
      ((hD Γ Y S k (N j) 𝒮 n X (N j).ρ r).1 hr).1
    exact ⟨fun a b _ => Subsingleton.elim a b, fun z => ⟨0, funext fun j => Subsingleton.elim _ _⟩⟩
  · obtain ⟨e, he⟩ := h2 (not_lt.1 hr)
    refine IntegralDuality.CochainMapFunctoriality.transp e.toAddEquiv
      (fun j => (finsuppHomologyMap S (piProj N j) r).toAddMonoidHom)
      (fun j => (finsuppHomologyMap S (inj N j) r).toAddMonoidHom)
      (fun j => (coefMap InvariantDownwardFamily.all 𝒮 (funRepMap (S := S) (piProj N j)) (n - r)).toAddMonoidHom)
      (fun j => (coefMap InvariantDownwardFamily.all 𝒮 (funRepMap (S := S) (inj N j)) (n - r)).toAddMonoidHom) ?_ ?_ ?_ ?_
    · intro j x
      simp only [LinearMap.toAddMonoidHom_coe]
      rw [← finsuppHomologyMap_comp, inj_proj, finsuppHomologyMap_id]
    · intro j x
      simp only [LinearMap.toAddMonoidHom_coe]
      rw [← cm_comp hL, ← funRepMap_comp, inj_proj, funRepMap_id, cm_id hL]
    · intro j x
      simp only [LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_toAddEquiv]
      rw [← finsuppHomologyMap_comp, ← cm_comp hL, ← funRepMap_comp]
      exact he _ _ _ (phi_ker _) (phi_bd X _) (phi_F _) (phi_G _) x
    · exact hP Γ Y k InvariantDownwardFamily.all 𝒮 (ArithmeticGroupCohomology.funRep S (piRep N)) J (fun j => ArithmeticGroupCohomology.funRep S (N j)) (fun j => funRepMap (piProj N j))
        (funRepMap_pi N) (n - r)
end IntegralDuality.TorsionCohomologyVanishing
namespace IntegralDuality.TorsionCohomologyVanishing
open CategoryTheory MonoidalCategory IntegralDuality.TensorShortExact IntegralDuality.ProductComparisonFG IntegralDuality.CochainMapFunctoriality
open scoped Classical
variable {k Γ S : Type} [CommRing k] [Group Γ] [MulAction Γ S]
variable (S) in
def tN (N : Rep.{0} k Γ) (r : ℕ) : groupHomology (N ⊗ permutationModuleRep k Γ S) r →ₗ[k] groupHomology (Rep.of (IntegralDuality.Top.finRho S N.ρ)) r :=
  (groupHomology.map (B := Rep.of (IntegralDuality.Top.finRho S N.ρ)) (MonoidHom.id Γ) (tensorPermutationToFinsupp N) r).hom
theorem tN_bijective (N : Rep.{0} k Γ) (r : ℕ) : Function.Bijective (tN S N r) := by
  let u := (groupHomology.map (B := N ⊗ permutationModuleRep k Γ S) (MonoidHom.id Γ) (finsuppToTensorPermutation (S := S) N) r).hom
  have h1 : ∀ x, u (tN S N r x) = x := fun x => by
    simp only [u, tN]
    rw [← ModuleCat.comp_apply, ← groupHomology.map_id_comp, tensorPermutationToFinsupp_comp_inv, groupHomology.map_id]
    rfl
  have h2 : ∀ y, tN S N r (u y) = y := fun y => by
    simp only [u, tN]
    rw [← ModuleCat.comp_apply, ← groupHomology.map_id_comp, finsuppToTensorPermutation_comp_inv, groupHomology.map_id]
    rfl
  exact ⟨Function.LeftInverse.injective h1, Function.RightInverse.surjective h2⟩
theorem tN_naturality {N N' : Rep.{0} k Γ} (p : N ⟶ N') (r : ℕ) (x : groupHomology (N ⊗ permutationModuleRep k Γ S) r) :
    tN S N' r ((groupHomology.map (B := N' ⊗ permutationModuleRep k Γ S) (MonoidHom.id Γ) (p ▷ permutationModuleRep k Γ S) r).hom x) =
      finsuppHomologyMap S p r (tN S N r x) := by
  simp only [tN, finsuppHomologyMap]
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← groupHomology.map_id_comp, ← groupHomology.map_id_comp, nat]
theorem good_permutationModuleRep (hD : _root_.IntegralDuality.Top.Dual) (hP : PiH) (hL : MapLaw) {Y : Type} [MulAction Γ Y] {𝒮 : InvariantDownwardFamily Γ Y} {n : ℕ}
    (X : HoroballGeometricDatum S 𝒮 n) : _root_.IntegralDuality.FreeLiftKernelStep.Good (permutationModuleRep k Γ S) := by
  refine ⟨inferInstanceAs (Module.Projective k (S →₀ k)), fun r J N => ?_⟩
  have key : ∀ x j, tN S (N j) r (_root_.IntegralDuality.ProductComparisonFG.cmp N (permutationModuleRep k Γ S) r x j) = finsuppHomologyMap S (piProj N j) r (tN S (piRep N) r x) :=
    fun x j => tN_naturality (piProj N j) r x
  obtain ⟨c1, c2⟩ := finsuppHomologyMap_pi_bijective hD hP hL X N r
  refine ⟨fun a b h => (tN_bijective _ r).1 (c1 (funext fun j => ?_)), fun z => ?_⟩
  · show finsuppHomologyMap S (piProj N j) r (tN S (piRep N) r a) = finsuppHomologyMap S (piProj N j) r (tN S (piRep N) r b)
    rw [← key, ← key, h]
  · obtain ⟨y, hy⟩ := c2 fun j => tN S (N j) r (z j)
    obtain ⟨x, rfl⟩ := (tN_bijective _ r).2 y
    exact ⟨x, funext fun j => (tN_bijective _ r).1 ((key x j).trans (congrFun hy j))⟩
end IntegralDuality.TorsionCohomologyVanishing
namespace IntegralDuality.TorsionCohomologyVanishing
variable {Λ A B D : Type} [CommRing Λ] [AddCommGroup A] [Module Λ A] [AddCommGroup B] [Module Λ B] [AddCommGroup D]
  [Module Λ D]
theorem subsingleton_homology_of_exact (f : A →ₗ[Λ] B) (g : B →ₗ[Λ] D) (h : ∀ y, g y = 0 → ∃ w, f w = y) : Subsingleton (HqL f g) := by
  refine Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun x _ => ?_)
  obtain ⟨w, hw⟩ := h x.1 x.2
  exact ⟨w, hw⟩
theorem exists_preimage_of_subsingleton_homology (f : A →ₗ[Λ] B) (g : B →ₗ[Λ] D) [Subsingleton (HqL f g)] (y : B) (hy : g y = 0) : ∃ w, f w = y := by
  have h := Submodule.Quotient.subsingleton_iff.1 ‹Subsingleton (HqL f g)›
  have : (⟨y, hy⟩ : LinearMap.ker g) ∈ (LinearMap.range f).comap (LinearMap.ker g).subtype := h ▸ Submodule.mem_top
  exact this
theorem torVan (hD : _root_.IntegralDuality.Top.Dual) (hH : HomT) {Γ Y S : Type} [Group Γ] [MulAction Γ Y] [MulAction Γ S] {𝒮 : InvariantDownwardFamily Γ Y}
    {n : ℕ} (X : HoroballGeometricDatum S 𝒮 n) (R : FiniteFreeGroupRingResolution Γ S) (N : Type) [AddCommGroup N] (ρ : Representation ℤ Γ N) (r : ℕ)
    (hr : n ≤ r) (y : Fin (R.m (r + 1)) → N) (hy : dT ρ (R.d r) y = 0) : ∃ w, y = dT ρ (R.d (r + 1)) w := by
  obtain ⟨e, -⟩ := hH Γ S ℤ R (r + 1)
  have : Subsingleton (groupHomology (Rep.of (IntegralDuality.Top.finRho S ρ)) (r + 1)) :=
    ((hD Γ Y S ℤ N 𝒮 n X ρ (r + 1)).1 (by omega)).1
  have : Subsingleton (HqL (chainDifferentialLinear ρ (R.d (r + 1))) (dTo ρ R (r + 1))) := (e N ρ).toEquiv.symm.subsingleton
  obtain ⟨w, hw⟩ := exists_preimage_of_subsingleton_homology (chainDifferentialLinear ρ (R.d (r + 1))) (dTo ρ R (r + 1)) y hy
  exact ⟨w, hw.symm⟩
theorem cohVan (hD : _root_.IntegralDuality.Top.Dual) (hH : HomT) (hC : CohFin) {Γ Y S : Type} [Group Γ] [MulAction Γ Y] [MulAction Γ S]
    {𝒮 : InvariantDownwardFamily Γ Y} {n : ℕ} (X : HoroballGeometricDatum S 𝒮 n) (R : FiniteFreeGroupRingResolution Γ S) (Λ N : Type) [CommRing Λ] [AddCommGroup N] [Module Λ N]
    (ρ : Representation Λ Γ N) (i : ℕ) (hi : n ≤ i) : Subsingleton (groupCohomology (ArithmeticGroupCohomology.funRep S (Rep.of ρ)) (i + 1)) := by
  obtain ⟨e⟩ := hC Γ S Λ N R ρ (i + 1)
  have : Subsingleton (IntegralCochainIdentification.finiteComplexCohomology R ρ (i + 1)) := subsingleton_homology_of_exact _ _ fun φ hφ => by
    obtain ⟨ψ, hψ⟩ := exists_coboundary_of_tor_vanishing R.m R.d R.ex n (torVan hD hH X R) Λ N ρ i hi φ hφ
    exact ⟨ψ, hψ.symm⟩
  exact e.toEquiv.subsingleton
end IntegralDuality.TorsionCohomologyVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
theorem fpRes (hD : IntegralDuality.Top.Dual) (hP : PiH) (hL : MapLaw) {Γ Y S : Type} [Group Γ] [MulAction Γ Y] [MulAction Γ S]
    {𝒮 : InvariantDownwardFamily Γ Y} {n : ℕ} (X : HoroballGeometricDatum S 𝒮 n) : Nonempty (FiniteFreeGroupRingResolution Γ S) :=
  IntegralDuality.FiniteFreeResolution.nonempty_freeResolution_of_good (IntegralDuality.TorsionCohomologyVanishing.good_permutationModuleRep (k := ℤ) hD hP hL X)
theorem cdLe_of_mapLaw_homT_cohFin (hD : IntegralDuality.Top.Dual) (hP : PiH) (hL : MapLaw) (hH : HomT) (hC : CohFin) {Γ Y S : Type} [Group Γ]
    [MulAction Γ Y] [MulAction Γ S] {𝒮 : InvariantDownwardFamily Γ Y} {n : ℕ} (X : HoroballGeometricDatum S 𝒮 n) : CohomologicalDimensionLe Γ S 𝒮 n := by
  intro Λ N _ _ _ ρ j hj
  obtain ⟨R⟩ := fpRes hD hP hL X
  refine ⟨?_, ((hD Γ Y S Λ N 𝒮 n X ρ j).1 hj).2⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  exact IntegralDuality.TorsionCohomologyVanishing.cohVan hD hH hC X R Λ N ρ i (by omega)
end IntegralDuality
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level)
open ArithmeticGroupCohomology.Top (Cos)
open AutomorphicCohomology (coefficientCohomology coefficientModule)
open scoped Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.CohomologyFinitePresentation
open IntegralCochainIdentification CohomologyResolutionIso CosetFunctionCohomology GroupRingExtSplitting

theorem cochainDifferentialLinear_comp_incomingDifferential {Γ S Λ N : Type} [Group Γ] [MulAction Γ S] [CommRing Λ] [AddCommGroup N] [Module Λ N] (R : FiniteFreeGroupRingResolution Γ S)
    (ρ : Representation Λ Γ N) (j : ℕ) : cochainDifferentialLinear ρ (R.d j) ∘ₗ incomingDifferential R ρ j = 0 := by
  cases j with
  | zero => exact LinearMap.comp_zero _
  | succ k =>
    have hM : R.d (k + 1) * R.d k = 0 := by
      funext i l
      have h := congrFun ((R.ex k (R.d (k + 1) i)).2 ⟨Pi.single i 1, by
        funext l'; simp [Matrix.vecMul, dotProduct, Pi.single_apply]⟩) l
      simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using h
    refine LinearMap.ext fun c => ?_
    change dH ρ (R.d (k + 1)) (dH ρ (R.d k) c) = 0
    rw [← matrix_action_mul, hM]
    funext i; simp [dH, groupRingAction_zero_left]

theorem finitePresentation_finiteComplexCohomology {Γ S Λ N : Type} [Group Γ] [MulAction Γ S] [CommRing Λ] [AddCommGroup N] [Module Λ N] (R : FiniteFreeGroupRingResolution Γ S)
    (ρ : Representation Λ Γ N) (j : ℕ) (hC : Coh Λ) [Module.Free Λ N] [Module.Finite Λ N] :
    Module.FinitePresentation Λ (finiteComplexCohomology R ρ j) :=
  kerImFinitePresentation_holds Λ _ _ _ (incomingDifferential R ρ j) (cochainDifferentialLinear ρ (R.d j)) hC (cochainDifferentialLinear_comp_incomingDifferential R ρ j) inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance

theorem fp_restrict {Λ T : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] (X : ModuleCat.{0} T) {M : Type}
    [AddCommGroup M] [Module Λ M] [Module.FinitePresentation Λ M] (e : RestrictScalars Λ T X ≃ₗ[Λ] M) :
    Module.FinitePresentation Λ (RestrictScalars Λ T X) :=
  @Module.FinitePresentation.of_equiv Λ M (RestrictScalars Λ T X) _ _ _ (X.isAddCommGroup : AddCommGroup (RestrictScalars Λ T X))
    (RestrictScalars.module Λ T X : @Module Λ (RestrictScalars Λ T X) _ (@AddCommGroup.toAddCommMonoid _ X.isAddCommGroup))
    e.symm _

section main
variable (hD : IntegralDuality.Top.Dual) (hP : PiH) (hL : MapLaw) (hH : HomT) (hHc : CompactCohomologyFiniteness)
variable {Λ T Γ 𝒢 N Y : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] [Group Γ] [Group 𝒢] [AddCommGroup N] [Module Λ N]
  [MulAction Γ Y] {L : Level Λ 𝒢} (a : L.Act T) (ρ : Representation Λ Γ N) (ι : Γ →* 𝒢) {𝒮 : InvariantDownwardFamily Γ Y} {n : ℕ}

include hD hP hL hH hHc in
theorem fin_all (X : HoroballGeometricDatum (Cos ι L.K) 𝒮 n) (hχ : ∀ k, L.χ k = 1) (j : ℕ) :
    (n < j → Subsingleton (coefficientCohomology a ρ ι j) ∧ Subsingleton (Hcs 𝒮 (coefficientModule a ρ ι) j)) ∧
    (Finite N → Finite (coefficientCohomology a ρ ι j) ∧ Finite (Hcs 𝒮 (coefficientModule a ρ ι) j)) ∧
    (Coh Λ → Module.Free Λ N → Module.Finite Λ N →
      Module.FinitePresentation Λ (RestrictScalars Λ T (coefficientCohomology a ρ ι j)) ∧
      Module.FinitePresentation Λ (RestrictScalars Λ T (Hcs 𝒮 (coefficientModule a ρ ι) j))) := by
  obtain ⟨R⟩ := fpRes hD hP hL X
  let e1 := (cohTrans a ρ ι hχ j).trans (cohIso R ρ j)
  let e2 := equivariantCohomologyCosetFunEquiv a ρ ι InvariantDownwardFamily.all.fr 𝒮.fr hχ j
  have hc := hHc Γ Y (Cos ι L.K) Λ N 𝒮 n X R ρ j
  refine ⟨fun hj => ⟨?_, ?_⟩, fun hN => ⟨?_, ?_⟩, fun hC hF hFi => ⟨?_, ?_⟩⟩
  · have := (cdLe_of_mapLaw_homT_cohFin hD hP hL hH cohFin X Λ N ρ j hj).1
    exact (cohTrans a ρ ι hχ j).toEquiv.subsingleton
  · have := hc.1 hj
    exact e2.toEquiv.subsingleton
  · have : Finite (finiteComplexCohomology R ρ j) := hqFin Λ _ _ _ _ _ inferInstance
    exact Finite.of_equiv _ e1.toEquiv.symm
  · have := hc.2.1 hN
    exact Finite.of_equiv _ e2.toEquiv.symm
  · have := finitePresentation_finiteComplexCohomology R ρ j hC
    exact fp_restrict _ e1
  · have := hc.2.2 hC hF hFi
    exact fp_restrict _ e2
end main
theorem finTopP (hD : IntegralDuality.Top.Dual) (hP : PiH) (hL : MapLaw) (hH : HomT) (hHc : CompactCohomologyFiniteness) : FinTop := by
  intro Λ T Γ 𝒢 N Y _ _ _ _ _ _ _ _ L a ρ ι 𝒮 n hG hχ1 j
  obtain ⟨X, -⟩ := hG
  have hχ : ∀ k, L.χ k = 1 := fun k => by rw [hχ1]; rfl
  obtain ⟨h1, h2, h3⟩ := CohomologyFinitePresentation.fin_all hD hP hL hH hHc a ρ ι X hχ j
  exact ⟨h1, h2, fun hC hF hFi => ⟨by have := (h3 hC hF hFi).1; infer_instance,
    by have := (h3 hC hF hFi).2; infer_instance⟩⟩

theorem finPresP (hD : IntegralDuality.Top.Dual) (hP : PiH) (hL : MapLaw) (hH : HomT) (hHc : CompactCohomologyFiniteness) : FinPres := by
  intro Λ T Γ 𝒢 N Y _ _ _ _ _ _ _ _ L a ρ ι 𝒮 n hG hχ1 j
  obtain ⟨X, -⟩ := hG
  have hχ : ∀ k, L.χ k = 1 := fun k => by rw [hχ1]; rfl
  exact (CohomologyFinitePresentation.fin_all hD hP hL hH hHc a ρ ι X hχ j).2.2
end IntegralDuality.CohomologyFinitePresentation
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level)
open ArithmeticGroupCohomology.Top (Cos)
open AutomorphicCohomology (coefficientCohomology coefficientModule)
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.CoefficientChangeNaturality
open KerImHomotopyInvariance IntegralCochainIdentification CohomologyResolutionIso CosetFunctionCohomology GroupRingExtSplitting
section act
variable {Γ : Type} [Group Γ] {Λ N Λ' N' : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] [CommRing Λ']
  [AddCommGroup N'] [Module Λ' N'] {ρ : Representation Λ Γ N} {ρ' : Representation Λ' Γ N'} (u : N →+ N')
  (hu : ∀ g v, u (ρ g v) = ρ' g (u v))
include hu

theorem map_groupRingAction (r : MonoidAlgebra ℤ Γ) (v : N) : u (groupRingAction₂ ρ r v) = groupRingAction₂ ρ' r (u v) := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => rw [groupRingAction_zero_left, groupRingAction_zero_left, map_zero]
  | add a b ha hb => rw [groupRingAction_add_left, groupRingAction_add_left, map_add, ha, hb]
  | single g c => rw [groupRingAction_single, groupRingAction_single, map_zsmul, hu]

theorem dH_naturality {a b : ℕ} (A : Matrix (Fin a) (Fin b) (MonoidAlgebra ℤ Γ)) (c : Fin b → N) :
    dH ρ' A (fun l => u (c l)) = fun i => u (dH ρ A c i) := by
  funext i
  simp only [dH, map_sum, map_groupRingAction u hu]
end act

section phi
variable {Λ T Γ 𝒢 N : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] [Group Γ] [Group 𝒢] [AddCommGroup N] [Module Λ N]
  {L : Level Λ 𝒢} (a : L.Act T) (ρ : Representation Λ Γ N) (ι : Γ →* 𝒢) (hχ : ∀ k, L.χ k = 1) (R : FiniteFreeGroupRingResolution Γ (Cos ι L.K))
  (j : ℕ)

def cohomologyEquivFiniteComplex : RestrictScalars Λ T (coefficientCohomology a ρ ι j) ≃ₗ[Λ] finiteComplexCohomology R ρ j := (cohTrans a ρ ι hχ j).trans (cohIso R ρ j)

theorem cohomologyEquivFiniteComplex_mk (z : groupCohomology.cocycles (coefficientModule a ρ ι) j)
    (h : tMap R ρ j (inhomogeneousCosetFunEquiv a ρ ι hχ j ((groupCohomology.iCocycles _ j).hom z)) ∈ LinearMap.ker (cochainDifferentialLinear ρ (R.d j))) :
    cohomologyEquivFiniteComplex a ρ ι hχ R j ((groupCohomology.π _ j).hom z) = Submodule.Quotient.mk ⟨_, h⟩ := by
  have h1 := scIso_π ((groupCohomology.inhomogeneousCochains (coefficientModule a ρ ι)).sc j) z
  refine (congrArg (eLin R ρ j) (LinearEquiv.apply_symm_apply (scIso ((cxL (Cos ι L.K) ρ).sc j))
    (kerImAddEquiv (inhomogeneousCosetFunEquiv a ρ ι hχ _) (inhomogeneousCosetFunEquiv a ρ ι hχ _) (inhomogeneousCosetFunEquiv a ρ ι hχ _) (fun x => inhomogeneousCosetFunEquiv_d a ρ ι hχ _ _ x)
      (fun x => inhomogeneousCosetFunEquiv_d a ρ ι hχ _ _ x)
      (scIso ((groupCohomology.inhomogeneousCochains (coefficientModule a ρ ι)).sc j) ((groupCohomology.π _ j).hom z))))).trans ?_
  refine (congrArg (fun q => eLin R ρ j (kerImAddEquiv (inhomogeneousCosetFunEquiv a ρ ι hχ _) (inhomogeneousCosetFunEquiv a ρ ι hχ _) (inhomogeneousCosetFunEquiv a ρ ι hχ _)
    (fun x => inhomogeneousCosetFunEquiv_d a ρ ι hχ _ _ x) (fun x => inhomogeneousCosetFunEquiv_d a ρ ι hχ _ _ x) q)) h1).trans ?_
  rfl

theorem inhomogeneousCosetFunEquiv_ker (z : groupCohomology.cocycles (coefficientModule a ρ ι) j) :
    inhomogeneousCosetFunEquiv a ρ ι hχ j ((groupCohomology.iCocycles _ j).hom z) ∈
      LinearMap.ker ((cxL (Cos ι L.K) ρ).d j ((ComplexShape.up ℕ).next j)).hom := by
  rw [LinearMap.mem_ker, inhomogeneousCosetFunEquiv_d]
  have := congrArg (fun f => f.hom z) ((groupCohomology.inhomogeneousCochains (coefficientModule a ρ ι)).iCycles_d j
    ((ComplexShape.up ℕ).next j))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at this
  rw [show ((groupCohomology.iCocycles _ j).hom z) = _ from rfl, this, map_zero]

theorem cohomologyEquivFiniteComplex_mk_cosetFun (z : groupCohomology.cocycles (coefficientModule a ρ ι) j) :
    cohomologyEquivFiniteComplex a ρ ι hχ R j ((groupCohomology.π _ j).hom z) =
      Submodule.Quotient.mk ⟨_, tMap_ker R ρ j _ (inhomogeneousCosetFunEquiv_ker a ρ ι hχ j z)⟩ :=
  cohomologyEquivFiniteComplex_mk a ρ ι hχ R j z _
end phi

section fin
variable {Γ S Λ N Λ' N' : Type} [Group Γ] [MulAction Γ S] [CommRing Λ] [AddCommGroup N] [Module Λ N] [CommRing Λ']
  [AddCommGroup N'] [Module Λ' N'] (R : FiniteFreeGroupRingResolution Γ S) {ρ : Representation Λ Γ N} {ρ' : Representation Λ' Γ N'}
  (u : N →+ N') (hu : ∀ g v, u (ρ g v) = ρ' g (u v)) (j : ℕ)
include hu

theorem dIn_nat (c : Fin (R.m (j - 1)) → N) : incomingDifferential R ρ' j (fun l => u (c l)) = fun i => u (incomingDifferential R ρ j c i) := by
  cases j with
  | zero => funext i; simp [incomingDifferential]
  | succ k => exact dH_naturality u hu (R.d k) c

def finMap : finiteComplexCohomology R ρ j →+ finiteComplexCohomology R ρ' j :=
  kerImAddHom (AddMonoidHom.compLeft u _) (AddMonoidHom.compLeft u _) (fun c => dIn_nat R u hu j c) (fun c hc => by
    change dH ρ' (R.d j) (fun l => u (c l)) = 0
    rw [dH_naturality u hu]
    have hc' : dH ρ (R.d j) c = 0 := hc
    funext i; rw [hc']; exact map_zero u)

theorem finMap_mk (c : Fin (R.m j) → N) (hc : c ∈ LinearMap.ker (cochainDifferentialLinear ρ (R.d j)))
    (hc' : (fun i => u (c i)) ∈ LinearMap.ker (cochainDifferentialLinear ρ' (R.d j))) :
    finMap R u hu j (Submodule.Quotient.mk ⟨c, hc⟩) = Submodule.Quotient.mk ⟨fun i => u (c i), hc'⟩ := rfl
end fin

section nat
variable {Λ T Γ 𝒢 N : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] [Group Γ] [Group 𝒢] [AddCommGroup N] [Module Λ N]
  {L : Level Λ 𝒢} (a : L.Act T) (ρ : Representation Λ Γ N) (ι : Γ →* 𝒢) (hχ : ∀ k, L.χ k = 1) (R : FiniteFreeGroupRingResolution Γ (Cos ι L.K))
  (j : ℕ) {Λ' T' N' : Type} [CommRing Λ'] [CommRing T'] [Algebra Λ' T'] [AddCommGroup N'] [Module Λ' N']
  (χ' : L.K →* Λ'ˣ) (a' : (⟨L.K, χ'⟩ : Level Λ' 𝒢).Act T') (ρ' : Representation Λ' Γ N') (hχ' : ∀ k, χ' k = 1)
  (u : N →+ N') (hu : ∀ g v, u (ρ g v) = ρ' g (u v))

def bMap : ArithmeticGroupCohomology.Fn a N →+ ArithmeticGroupCohomology.Fn a' N' where
  toFun f := ⟨fun g => u (f.val g), fun k g => by
    have := f.2 k g
    show u (f.val (g * k)) = (χ' k).val • u (f.val g)
    rw [hχ', Units.val_one, one_smul]
    change f.val (g * k) = (L.χ k).val • f.val g at this
    rw [this, hχ, Units.val_one, one_smul]⟩
  map_zero' := ArithmeticGroupCohomology.Fn.ext fun g => map_zero u
  map_add' f f' := ArithmeticGroupCohomology.Fn.ext fun g => map_add u _ _

theorem fn_b (f : ArithmeticGroupCohomology.Fn a N) :
    fnEquiv a' ι hχ' (bMap a hχ χ' a' hχ' u f) = fun x => u (fnEquiv a ι hχ f x) := by
  funext x
  induction x using Quotient.inductionOn' with | h g => rfl

include hu in
theorem cohomologyEquivFiniteComplex_naturality (β : coefficientCohomology a ρ ι j →+ coefficientCohomology a' ρ' ι j) (hβ : IsInducedCohomologyMap a a' ρ ρ' ι u j β) (x : coefficientCohomology a ρ ι j) :
    cohomologyEquivFiniteComplex a' ρ' ι hχ' R j (β x) = finMap R u hu j (cohomologyEquivFiniteComplex a ρ ι hχ R j x) := by
  induction x using groupCohomology_induction_on with | h z =>
  obtain ⟨z', hz', hβz⟩ := hβ (bMap a hχ χ' a' hχ' u) (fun f g => rfl) z
  rw [hβz]
  erw [cohomologyEquivFiniteComplex_mk_cosetFun a' ρ' ι hχ' R j z', cohomologyEquivFiniteComplex_mk_cosetFun a ρ ι hχ R j z]
  rw [finMap_mk]
  congr 2
  have e1 : inhomogeneousCosetFunEquiv a' ρ' ι hχ' j ((groupCohomology.iCocycles _ j).hom z') =
      fun g s => u (inhomogeneousCosetFunEquiv a ρ ι hχ j ((groupCohomology.iCocycles _ j).hom z) g s) := by
    funext g
    show fnEquiv a' ι hχ' (((groupCohomology.iCocycles _ j).hom z') g) = _
    rw [hz' g]
    exact fn_b a ι hχ χ' a' hχ' u _
  rw [e1, tMap_nat R ρ u hu j]
  case hc' =>
    change dH ρ' (R.d j) (fun i => u _) = 0
    rw [dH_naturality u hu]
    have hc : dH ρ (R.d j) (tMap R ρ j ((inhomogeneousCosetFunEquiv a ρ ι hχ j) ((groupCohomology.iCocycles _ j).hom z))) = 0 :=
      tMap_ker R ρ j _ (inhomogeneousCosetFunEquiv_ker a ρ ι hχ j z)
    funext i; rw [hc]; exact map_zero u
end nat
end IntegralDuality.CoefficientChangeNaturality
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level)
open ArithmeticGroupCohomology.Top (Cos)
open AutomorphicCohomology (coefficientCohomology coefficientModule)
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.CohomologyBaseChangeLocalization
open KerImHomotopyInvariance IntegralCochainIdentification CohomologyResolutionIso CosetFunctionCohomology CoefficientChangeNaturality

theorem isBaseChange_compLeft {Λ Λ' N N' : Type} [CommRing Λ] [CommRing Λ'] [Algebra Λ Λ'] [AddCommGroup N] [Module Λ N]
    [AddCommGroup N'] [Module Λ' N'] [Module Λ N'] [IsScalarTower Λ Λ' N'] (u : N →ₗ[Λ] N') (hu : IsBaseChange Λ' u)
    (m : ℕ) : IsBaseChange Λ' (LinearMap.compLeft u (Fin m)) :=
  IsBaseChange.of_equiv ((TensorProduct.piRight Λ Λ' Λ' (fun _ : Fin m => N)).trans
      (LinearEquiv.piCongrRight fun _ => hu.equiv)) fun x => by
    funext i
    simp [IsBaseChange.equiv_tmul]

theorem loc_pi {Λ N N' : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] [AddCommGroup N'] [Module Λ N']
    (S : Submonoid Λ) (u : N →ₗ[Λ] N') [hu : IsLocalizedModule S u] (m : ℕ) :
    IsLocalizedModule S (LinearMap.compLeft u (Fin m)) where
  map_units x := by
    rw [Module.End.isUnit_iff]
    have hb := (Module.End.isUnit_iff _).1 (hu.map_units x)
    constructor
    · intro f g h
      funext i
      exact hb.1 (by simpa [Module.algebraMap_end_apply] using congrFun h i)
    · intro g
      choose f hf using fun i => hb.2 (g i)
      exact ⟨f, funext fun i => by simpa [Module.algebraMap_end_apply] using hf i⟩
  surj y := by
    choose x hx using fun i => IsLocalizedModule.surj S u (y i)
    refine ⟨(fun i => ((∏ j ∈ Finset.univ.erase i, (x j).2 : S) : Λ) • (x i).1, ∏ j, (x j).2), funext fun i => ?_⟩
    have h := hx i
    rw [Submonoid.smul_def] at h
    simp only [Pi.smul_apply, LinearMap.compLeft_apply, Function.comp_apply, map_smul, Submonoid.smul_def]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Submonoid.coe_mul, mul_comm, mul_smul, h]
  exists_of_eq {x₁ x₂} h := by
    choose c hc using fun i => IsLocalizedModule.exists_of_eq (S := S) (f := u) (congrFun h i)
    refine ⟨∏ j, c j, funext fun i => ?_⟩
    have h := hc i
    simp only [Submonoid.smul_def] at h ⊢
    simp only [Pi.smul_apply]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Submonoid.coe_mul, mul_comm, mul_smul, mul_smul, h]

def cohomologyAddEquivFiniteComplex {Λ T Γ 𝒢 N : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] [Group Γ] [Group 𝒢] [AddCommGroup N] [Module Λ N]
    {L : Level Λ 𝒢} (a : L.Act T) (ρ : Representation Λ Γ N) (ι : Γ →* 𝒢) (hχ : ∀ k, L.χ k = 1)
    (R : FiniteFreeGroupRingResolution Γ (Cos ι L.K)) (j : ℕ) : coefficientCohomology a ρ ι j ≃+ finiteComplexCohomology R ρ j :=
  (RestrictScalars.addEquiv Λ T _).symm.trans (cohomologyEquivFiniteComplex a ρ ι hχ R j).toAddEquiv

theorem cohomologyAddEquivFiniteComplex_smul {Λ T Γ 𝒢 N : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] [Group Γ] [Group 𝒢] [AddCommGroup N]
    [Module Λ N] {L : Level Λ 𝒢} (a : L.Act T) (ρ : Representation Λ Γ N) (ι : Γ →* 𝒢) (hχ : ∀ k, L.χ k = 1)
    (R : FiniteFreeGroupRingResolution Γ (Cos ι L.K)) (j : ℕ) (c : Λ) (w : coefficientCohomology a ρ ι j) :
    cohomologyAddEquivFiniteComplex a ρ ι hχ R j (algebraMap Λ T c • w) = c • cohomologyAddEquivFiniteComplex a ρ ι hχ R j w := by
  simp only [cohomologyAddEquivFiniteComplex, AddEquiv.trans_apply, LinearEquiv.coe_toAddEquiv]
  rw [RestrictScalars.addEquiv_symm_map_algebraMap_smul]
  exact (cohomologyEquivFiniteComplex a ρ ι hχ R j).map_smul c _
open CohomologyFinitePresentation

theorem baseChange_of_duality (hD : IntegralDuality.Top.Dual) (hP : PiH) (hL : MapLaw) : BaseCh := by
  intro Λ T Γ 𝒢 N Y _ _ _ _ _ _ _ _ L a ρ ι 𝒮 n hG hχ1 Λ' T' N' _ _ _ _ _ _ _ _ L' a' ρ' u j β hfl hbc hfree hfin hK
    hχ' hρ hβ
  obtain ⟨X, -⟩ := hG
  obtain ⟨R⟩ := fpRes hD hP hL X
  have hχ : ∀ k, L.χ k = 1 := fun k => by rw [hχ1]; rfl
  obtain ⟨K', χ'⟩ := L'
  simp only at hK
  subst hK
  have hχ'' : ∀ k, χ' k = 1 := fun k => Units.ext (by
    have := hχ' k.1 k.2 k.2
    simp only at this
    rw [this, hχ]; simp)
  have hu : ∀ g v, u.toAddMonoidHom (ρ g v) = ρ' g (u.toAddMonoidHom v) := fun g v => (hρ g v).symm
  have nat := cohomologyEquivFiniteComplex_naturality a ρ ι hχ R j χ' a' ρ' hχ'' u.toAddMonoidHom hu β hβ
  obtain ⟨Hspan, Heq⟩ := kerImFlatBaseChange_holds Λ Λ' _ _ _ _ _ _ (incomingDifferential R ρ j) (cochainDifferentialLinear ρ (R.d j)) (incomingDifferential R ρ' j) (cochainDifferentialLinear ρ' (R.d j))
    (LinearMap.compLeft u _) (LinearMap.compLeft u _) (LinearMap.compLeft u _) (finMap R u.toAddMonoidHom hu j) hfl
    (isBaseChange_compLeft u hbc _) (isBaseChange_compLeft u hbc _) (isBaseChange_compLeft u hbc _) (cochainDifferentialLinear_comp_incomingDifferential R ρ j) (fun c => (dIn_nat R u.toAddMonoidHom hu j c))
    (fun c => (dH_naturality u.toAddMonoidHom hu (R.d j) c)) (fun x hx hx' => finMap_mk R u.toAddMonoidHom hu j x hx hx')
  have nat' : ∀ x, cohomologyAddEquivFiniteComplex a' ρ' ι hχ'' R j (β x) = finMap R u.toAddMonoidHom hu j (cohomologyAddEquivFiniteComplex a ρ ι hχ R j x) := nat
  refine ⟨fun y => ?_, fun m c x hx => ?_⟩
  · obtain ⟨m, c, x', hy⟩ := Hspan (cohomologyAddEquivFiniteComplex a' ρ' ι hχ'' R j y)
    refine ⟨m, c, fun i => (cohomologyAddEquivFiniteComplex a ρ ι hχ R j).symm (x' i), (cohomologyAddEquivFiniteComplex a' ρ' ι hχ'' R j).injective ?_⟩
    rw [hy, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cohomologyAddEquivFiniteComplex_smul, nat', AddEquiv.apply_symm_apply]
  · have h0 : ∑ i, c i • finMap R u.toAddMonoidHom hu j (cohomologyAddEquivFiniteComplex a ρ ι hχ R j (x i)) = 0 := by
      have := congrArg (cohomologyAddEquivFiniteComplex a' ρ' ι hχ'' R j) hx
      rw [map_sum, map_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [cohomologyAddEquivFiniteComplex_smul, nat']
    obtain ⟨m', A, d, hc, hA⟩ := Heq m c (fun i => cohomologyAddEquivFiniteComplex a ρ ι hχ R j (x i)) h0
    refine ⟨m', A, d, hc, fun l => (cohomologyAddEquivFiniteComplex a ρ ι hχ R j).injective ?_⟩
    rw [map_sum, map_zero, ← hA l]
    exact Finset.sum_congr rfl fun i _ => cohomologyAddEquivFiniteComplex_smul a ρ ι hχ R j _ _

theorem localization_of_duality (hD : IntegralDuality.Top.Dual) (hP : PiH) (hL : MapLaw) : CohomologyInvertingP := by
  intro Λ T Γ 𝒢 N Y _ _ _ _ _ _ _ _ L a ρ ι 𝒮 n hG hχ1 N' _ _ ρ' u p j β hloc hfree hfin hρ hβ
  obtain ⟨K, χ⟩ := L
  obtain ⟨X, -⟩ := hG
  obtain ⟨R⟩ := fpRes hD hP hL X
  have hχ : ∀ k, χ k = 1 := fun k => by simp only at hχ1; rw [hχ1]; rfl
  have hu : ∀ g v, u.toAddMonoidHom (ρ g v) = ρ' g (u.toAddMonoidHom v) := fun g v => (hρ g v).symm
  have nat : ∀ x, cohomologyAddEquivFiniteComplex a ρ' ι hχ R j (β x) = finMap R u.toAddMonoidHom hu j (cohomologyAddEquivFiniteComplex a ρ ι hχ R j x) :=
    cohomologyEquivFiniteComplex_naturality a ρ ι hχ R j χ a ρ' hχ u.toAddMonoidHom hu β hβ
  have hl1 := loc_pi (Submonoid.powers p) u (R.m (j - 1))
  have hl2 := loc_pi (Submonoid.powers p) u (R.m j)
  have hl3 := loc_pi (Submonoid.powers p) u (R.m (j + 1))
  obtain ⟨H1, H2⟩ := hqLoc Λ _ _ _ _ _ _ (incomingDifferential R ρ j) (cochainDifferentialLinear ρ (R.d j)) (incomingDifferential R ρ' j) (cochainDifferentialLinear ρ' (R.d j))
    (LinearMap.compLeft u _) (LinearMap.compLeft u _) (LinearMap.compLeft u _) p (finMap R u.toAddMonoidHom hu j)
    hl1 hl2 hl3 (cochainDifferentialLinear_comp_incomingDifferential R ρ j) (fun c => (dIn_nat R u.toAddMonoidHom hu j c))
    (fun c => (dH_naturality u.toAddMonoidHom hu (R.d j) c)) (fun x hx hx' => finMap_mk R u.toAddMonoidHom hu j x hx hx')
  refine ⟨fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨s, hs⟩ := H1 (cohomologyAddEquivFiniteComplex a ρ ι hχ R j x) (by rw [← nat, hx, map_zero])
    exact ⟨s, (cohomologyAddEquivFiniteComplex a ρ ι hχ R j).injective (by rw [cohomologyAddEquivFiniteComplex_smul, hs, map_zero])⟩
  · obtain ⟨s, x', hx'⟩ := H2 (cohomologyAddEquivFiniteComplex a ρ' ι hχ R j y)
    refine ⟨s, (cohomologyAddEquivFiniteComplex a ρ ι hχ R j).symm x', (cohomologyAddEquivFiniteComplex a ρ' ι hχ R j).injective ?_⟩
    rw [nat, AddEquiv.apply_symm_apply, hx', cohomologyAddEquivFiniteComplex_smul]
end IntegralDuality.CohomologyBaseChangeLocalization
end
end
