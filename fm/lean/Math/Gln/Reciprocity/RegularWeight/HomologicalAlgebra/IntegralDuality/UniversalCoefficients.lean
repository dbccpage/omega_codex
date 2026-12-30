import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib
section
open CategoryTheory
noncomputable section
namespace IntegralDuality
namespace ContragredientCharacterModule
variable {Λ Γ : Type} [CommRing Λ] [Group Γ]
def chRho (A : Rep.{0} Λ Γ) : Representation Λ Γ (CharacterModule A) where
  toFun γ := CharacterModule.dual (A.ρ γ⁻¹)
  map_one' := by
    ext φ a
    show φ (A.ρ 1⁻¹ a) = φ a
    rw [inv_one, map_one]; rfl
  map_mul' γ δ := by
    ext φ a
    show φ (A.ρ (γ * δ)⁻¹ a) = φ (A.ρ δ⁻¹ (A.ρ γ⁻¹ a))
    rw [mul_inv_rev, map_mul]; rfl
abbrev chRep (A : Rep.{0} Λ Γ) : Rep.{0} Λ Γ := Rep.of (chRho A)
theorem chRho_apply (A : Rep.{0} Λ Γ) (γ : Γ) (φ : CharacterModule A) (a : A) :
    chRho A γ φ a = φ (A.ρ γ⁻¹ a) := rfl
def chMap {A B : Rep.{0} Λ Γ} (f : A ⟶ B) : chRep B ⟶ chRep A :=
  Rep.ofHom
    { toLinearMap := CharacterModule.dual f.hom.toLinearMap
      isIntertwining' := fun γ => by
        ext φ a
        show φ (B.ρ γ⁻¹ (f.hom a)) = φ (f.hom (A.ρ γ⁻¹ a))
        rw [Rep.hom_comm_apply] }
theorem chMap_apply {A B : Rep.{0} Λ Γ} (f : A ⟶ B) (φ : CharacterModule B) (a : A) :
    (chMap f).hom φ a = φ (f.hom a) := rfl
end ContragredientCharacterModule
open ContragredientCharacterModule
def UniversalCoefficientDuality : Prop := ∀ (Λ Γ : Type) [CommRing Λ] [Group Γ] (r : ℕ),
  ∃ e : ∀ A : Rep.{0} Λ Γ, groupCohomology (chRep A) r ≃+ CharacterModule (groupHomology A r),
    ∀ (A B : Rep.{0} Λ Γ) (f : A ⟶ B) (x : groupCohomology (chRep B) r),
      e A ((groupCohomology.map (A := chRep B) (B := chRep A) (MonoidHom.id Γ) (chMap f) r).hom x) =
        (e B x).comp (groupHomology.map (MonoidHom.id Γ) f r).hom.toAddMonoidHom
def UniversalCoefficientKilling : Prop := ∀ (Λ Γ : Type) [CommRing Λ] [Group Γ] (A : Rep.{0} Λ Γ) (F : A ⟶ A) (r : ℕ),
  (groupHomology.map (MonoidHom.id Γ) F r = 0 ↔ groupCohomology.map (A := chRep A) (B := chRep A) (MonoidHom.id Γ) (chMap F) r = 0) ∧
    (Subsingleton (groupHomology A r) ↔ Subsingleton (groupCohomology (chRep A) r))
end IntegralDuality
end
end
section
open CategoryTheory
noncomputable section
namespace IntegralDuality
namespace UniversalCoefficientPairing
variable {k : Type} [CommRing k]
section quot
variable {M : Type} [AddCommGroup M] [Module k M]
def characterQuotientDescent (N : Submodule k M) (χ : CharacterModule M) (h : ∀ n ∈ N, χ n = 0) : CharacterModule (M ⧸ N) :=
  QuotientAddGroup.lift N.toAddSubgroup χ h
theorem characterQuotientDescent_mk (N : Submodule k M) (χ : CharacterModule M) (h : ∀ n ∈ N, χ n = 0) (m : M) :
    characterQuotientDescent N χ h (Submodule.Quotient.mk m) = χ m := rfl
theorem characterModule_quotient_ext (N : Submodule k M) {χ χ' : CharacterModule (M ⧸ N)}
    (h : ∀ m, χ (Submodule.Quotient.mk m) = χ' (Submodule.Quotient.mk m)) : χ = χ' := by
  ext q
  induction q using Submodule.Quotient.induction_on with
  | H m => exact h m
end quot
section main
variable {X Y : Type} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  (ZX : Submodule k X) (BX : Submodule k ZX) (ZY : Submodule k Y) (BY : Submodule k ZY)
  (P : Y →ₗ[k] CharacterModule X)
def cocyclePairingCharacter (hA : ∀ y, y ∈ ZY ↔ ∀ b ∈ BX, P y (b : X) = 0) : ZY →ₗ[k] CharacterModule (ZX ⧸ BX) where
  toFun z := characterQuotientDescent BX ((P z).comp ZX.subtype.toAddMonoidHom) (fun b hb => (hA z).1 z.2 b hb)
  map_add' z w := characterModule_quotient_ext BX fun m => by
    simp only [Submodule.coe_add, map_add]
    rfl
  map_smul' c z := characterModule_quotient_ext BX fun m => by
    simp only [Submodule.coe_smul, map_smul, RingHom.id_apply, CharacterModule.smul_apply]
    rfl
theorem cocyclePairingCharacter_mk (hA : ∀ y, y ∈ ZY ↔ ∀ b ∈ BX, P y (b : X) = 0) (z : ZY) (x : ZX) :
    cocyclePairingCharacter ZX BX ZY P hA z (Submodule.Quotient.mk x) = P z x := rfl
theorem exists_quotient_equiv_characterModule (hA : ∀ y, y ∈ ZY ↔ ∀ b ∈ BX, P y (b : X) = 0) (hB : ∀ z : ZY, z ∈ BY ↔ ∀ x ∈ ZX, P z x = 0)
    (hP : Function.Surjective P) :
    ∃ Q : (ZY ⧸ BY) ≃ₗ[k] CharacterModule (ZX ⧸ BX), ∀ z x,
      Q (Submodule.Quotient.mk z) (Submodule.Quotient.mk x) = P z x := by
  have hle : BY ≤ LinearMap.ker (cocyclePairingCharacter ZX BX ZY P hA) := by
    intro z hz
    rw [LinearMap.mem_ker]
    exact characterModule_quotient_ext BX fun m => by
      rw [cocyclePairingCharacter_mk]
      exact (hB z).1 hz m m.2
  refine ⟨LinearEquiv.ofBijective (BY.liftQ _ hle) ⟨?_, ?_⟩, fun z x => rfl⟩
  · rw [injective_iff_map_eq_zero]
    intro q hq
    induction q using Submodule.Quotient.induction_on with
    | H z =>
      rw [Submodule.liftQ_apply] at hq
      rw [Submodule.Quotient.mk_eq_zero, hB]
      intro x hx
      have := congrArg (fun χ : CharacterModule (ZX ⧸ BX) => χ (Submodule.Quotient.mk ⟨x, hx⟩)) hq
      exact this
  · intro χ
    obtain ⟨ψ, hψ⟩ := CharacterModule.dual_surjective_of_injective ZX.subtype (Submodule.injective_subtype _)
      (CharacterModule.dual BX.mkQ χ)
    obtain ⟨y, rfl⟩ := hP ψ
    have hy : y ∈ ZY := by
      rw [hA]
      intro b hb
      have := congrArg (fun φ : CharacterModule ZX => φ b) hψ
      simp only [CharacterModule.dual_apply] at this
      refine this.trans ?_
      show χ (Submodule.Quotient.mk b) = 0
      rw [(Submodule.Quotient.mk_eq_zero BX).2 hb, map_zero]
    refine ⟨Submodule.Quotient.mk ⟨y, hy⟩, characterModule_quotient_ext BX fun m => ?_⟩
    have := congrArg (fun φ : CharacterModule ZX => φ m) hψ
    simp only [CharacterModule.dual_apply] at this
    exact this
end main
section sc
variable (S T : ShortComplex (ModuleCat.{0} k)) (P : T.X₂ →ₗ[k] CharacterModule S.X₂)
theorem shortComplex_dual_homology_pairing (hP : Function.Surjective P)
    (hA : ∀ y, T.g.hom y = 0 ↔ ∀ x, P y (S.f.hom x) = 0)
    (hB : ∀ y, T.g.hom y = 0 → ((∃ w, T.f.hom w = y) ↔ ∀ x, S.g.hom x = 0 → P y x = 0)) :
    ∃ Φ : T.homology ≃ₗ[k] CharacterModule S.homology, ∀ z c,
      Φ (T.homologyπ.hom z) (S.homologyπ.hom c) = P (T.iCycles.hom z) (S.iCycles.hom c) := by
  obtain ⟨Q, hQ⟩ := exists_quotient_equiv_characterModule (LinearMap.ker S.g.hom) (LinearMap.range S.moduleCatToCycles) (LinearMap.ker T.g.hom)
    (LinearMap.range T.moduleCatToCycles) P (fun y => by
      rw [LinearMap.mem_ker, hA]
      constructor
      · rintro h _ ⟨x, rfl⟩
        exact h x
      · intro h x
        exact h _ ⟨x, rfl⟩) (fun z => by
      rw [LinearMap.mem_range]
      exact ⟨fun ⟨w, hw⟩ => (hB z z.2).1 ⟨w, congrArg Subtype.val hw⟩,
        fun h => let ⟨w, hw⟩ := (hB z z.2).2 h; ⟨w, Subtype.ext hw⟩⟩) hP
  refine ⟨T.moduleCatHomologyIso.toLinearEquiv ≪≫ₗ Q ≪≫ₗ
    CharacterModule.congr S.moduleCatHomologyIso.toLinearEquiv.symm, fun z c => ?_⟩
  show Q (T.moduleCatHomologyIso.hom.hom (T.homologyπ.hom z)) (S.moduleCatHomologyIso.hom.hom (S.homologyπ.hom c)) = _
  rw [ShortComplex.π_moduleCatCyclesIso_hom_apply, ShortComplex.π_moduleCatCyclesIso_hom_apply]
  erw [hQ]
  rw [← ShortComplex.moduleCatCyclesIso_hom_i_apply, ← ShortComplex.moduleCatCyclesIso_hom_i_apply]
  rfl
end sc
section cx
variable (K : ChainComplex (ModuleCat.{0} k) ℕ) (L : CochainComplex (ModuleCat.{0} k) ℕ)
  (e : ∀ n, L.X n ≃ₗ[k] CharacterModule (K.X n))
  (he : ∀ i j y, e j ((L.d i j).hom y) = CharacterModule.dual (K.d j i).hom (e i y))
include he
theorem cxA (r j j' : ℕ) (hj : j = j') (y : L.X r) :
    (L.d r j).hom y = 0 ↔ ∀ x : K.X j', e r y ((K.d j' r).hom x) = 0 := by
  subst hj
  rw [← (e j).map_eq_zero_iff, he]
  constructor
  · intro h x
    exact congrArg (fun φ : CharacterModule (K.X j) => φ x) h
  · intro h
    ext x
    exact h x
theorem cxB (r i i' : ℕ) (hi : i = i') (y : L.X r) :
    (∃ w : L.X i, (L.d i r).hom w = y) ↔ ∀ x : K.X r, (K.d r i').hom x = 0 → e r y x = 0 := by
  subst hi
  constructor
  · rintro ⟨w, rfl⟩ x hx
    rw [he, CharacterModule.dual_apply]
    show e i w ((K.d r i).hom x) = 0
    rw [hx, map_zero]
  · intro h
    set D := (K.d r i).hom
    let χ0 := characterQuotientDescent (LinearMap.ker D) (e r y) h
    let χ1 : CharacterModule (LinearMap.range D) := χ0.comp D.quotKerEquivRange.symm.toLinearMap.toAddMonoidHom
    obtain ⟨ψ, hψ⟩ := CharacterModule.dual_surjective_of_injective (LinearMap.range D).subtype
      (Submodule.injective_subtype _) χ1
    refine ⟨(e i).symm ψ, (e r).injective ?_⟩
    rw [he, LinearEquiv.apply_symm_apply]
    ext x
    have := congrArg (fun φ : CharacterModule (LinearMap.range D) => φ ⟨D x, LinearMap.mem_range_self D x⟩) hψ
    simp only [CharacterModule.dual_apply] at this
    refine this.trans ?_
    show χ0 (D.quotKerEquivRange.symm ⟨D x, LinearMap.mem_range_self D x⟩) = _
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
theorem dualComplex_homology_pairing (r : ℕ) : ∃ Φ : L.homology r ≃ₗ[k] CharacterModule (K.homology r), ∀ z c,
    Φ ((L.homologyπ r).hom z) ((K.homologyπ r).hom c) = e r ((L.iCycles r).hom z) ((K.iCycles r).hom c) :=
  shortComplex_dual_homology_pairing (K.sc r) (L.sc r) (e r).toLinearMap (e r).surjective
    (fun y => cxA K L e he r _ _
      (((ComplexShape.up ℕ).next_eq' rfl).trans ((ComplexShape.down ℕ).prev_eq' rfl).symm) y)
    (fun y _ => cxB K L e he r _ _ (by
      rcases r with _ | n
      · rw [CochainComplex.prev_nat_zero, ChainComplex.next_nat_zero]
      · rw [CochainComplex.prev_nat_succ, ChainComplex.next_nat_succ]) y)
end cx
section grp
open ContragredientCharacterModule
variable {Λ Γ : Type} [CommRing Λ] [Group Γ]
def chainCharacterOfCochain (A : Rep.{0} Λ Γ) (n : ℕ) (y : (Fin n → Γ) → CharacterModule A) : CharacterModule ((Fin n → Γ) →₀ A) :=
  Finsupp.liftAddHom (fun g => (show A →+ AddCircle (1 : ℚ) from y g))
theorem chainCharacterOfCochain_single (A : Rep.{0} Λ Γ) (n : ℕ) (y : (Fin n → Γ) → CharacterModule A) (g : Fin n → Γ) (a : A) :
    chainCharacterOfCochain A n y (Finsupp.single g a) = y g a :=
  Finsupp.liftAddHom_apply_single _ _ _
theorem chainCharacterOfCochain_ext (A : Rep.{0} Λ Γ) (n : ℕ) {χ χ' : CharacterModule ((Fin n → Γ) →₀ A)}
    (h : ∀ g a, χ (Finsupp.single g a) = χ' (Finsupp.single g a)) : χ = χ' := by
  ext v
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add v w hv hw => simp only [map_add, hv, hw]
  | single g a => exact h g a
theorem chainCharacterOfCochain_apply (A : Rep.{0} Λ Γ) {ι : Type} (s : Finset ι) (f : ι → CharacterModule A) (a : A) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, ← ih]
    rfl
def dualCochainEquivChainCharacter (A : Rep.{0} Λ Γ) (n : ℕ) :
    ((Fin n → Γ) → CharacterModule A) ≃ₗ[Λ] CharacterModule ((Fin n → Γ) →₀ A) where
  toFun := chainCharacterOfCochain A n
  invFun χ g := (show ((Fin n → Γ) →₀ A) →+ AddCircle (1 : ℚ) from χ).comp (Finsupp.singleAddHom g)
  map_add' y y' := chainCharacterOfCochain_ext A n fun g a => by
    rw [chainCharacterOfCochain_single]
    show _ = chainCharacterOfCochain A n y (Finsupp.single g a) + chainCharacterOfCochain A n y' (Finsupp.single g a)
    rw [chainCharacterOfCochain_single, chainCharacterOfCochain_single]
    rfl
  map_smul' c y := chainCharacterOfCochain_ext A n fun g a => by
    rw [chainCharacterOfCochain_single]
    show _ = chainCharacterOfCochain A n y (c • Finsupp.single g a)
    rw [Finsupp.smul_single, chainCharacterOfCochain_single]
    rfl
  left_inv y := by
    funext g
    ext a
    exact chainCharacterOfCochain_single A n y g a
  right_inv χ := chainCharacterOfCochain_ext A n fun g a => chainCharacterOfCochain_single A n _ g a
theorem dualCochainEquivChainCharacter_single (A : Rep.{0} Λ Γ) (n : ℕ) (y : (Fin n → Γ) → CharacterModule A) (g : Fin n → Γ) (a : A) :
    dualCochainEquivChainCharacter A n y (Finsupp.single g a) = y g a :=
  chainCharacterOfCochain_single A n y g a
theorem dualCochainEquivChainCharacter_d (A : Rep.{0} Λ Γ) (i j : ℕ) (y : (groupCohomology.inhomogeneousCochains (chRep A)).X i) :
    dualCochainEquivChainCharacter A j (((groupCohomology.inhomogeneousCochains (chRep A)).d i j).hom y) =
      CharacterModule.dual ((groupHomology.inhomogeneousChains A).d j i).hom (dualCochainEquivChainCharacter A i y) := by
  by_cases h : i + 1 = j
  · subst h
    rw [groupCohomology.inhomogeneousCochains.d_def, groupHomology.inhomogeneousChains.d_def]
    refine chainCharacterOfCochain_ext A (i + 1) fun g a => ?_
    rw [dualCochainEquivChainCharacter_single, CharacterModule.dual_apply]
    show _ = dualCochainEquivChainCharacter A i y ((groupHomology.inhomogeneousChains.d A i).hom (Finsupp.single g a))
    rw [groupHomology.inhomogeneousChains.d_single, map_add, map_sum, dualCochainEquivChainCharacter_single]
    simp only [inhomogeneousCochains.d_hom_apply]
    rw [show ∀ φ ψ : CharacterModule A, (φ + ψ) a = φ a + ψ a from fun _ _ => rfl, chainCharacterOfCochain_apply]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finsupp.smul_single, dualCochainEquivChainCharacter_single]
    rfl
  · rw [(groupCohomology.inhomogeneousCochains (chRep A)).shape i j h,
      (groupHomology.inhomogeneousChains A).shape j i h]
    simp
theorem dualCochainEquivChainCharacter_nat {A B : Rep.{0} Λ Γ} (f : A ⟶ B) (n : ℕ) (y : (groupCohomology.inhomogeneousCochains (chRep B)).X n)
    (v : (groupHomology.inhomogeneousChains A).X n) :
    dualCochainEquivChainCharacter A n (((groupCohomology.cochainsMap (A := chRep B) (B := chRep A) (MonoidHom.id Γ) (chMap f)).f n).hom y) v =
      dualCochainEquivChainCharacter B n y (((groupHomology.chainsMap (MonoidHom.id Γ) f).f n).hom v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add v w hv hw => simp only [map_add, hv, hw]
  | single g a =>
    rw [groupHomology.chainsMap_f_single, dualCochainEquivChainCharacter_single]
    erw [dualCochainEquivChainCharacter_single]
    rfl
theorem universalCoefficient_cocycle_cycle_pairing (A : Rep.{0} Λ Γ) (r : ℕ) :
    ∃ Φ : groupCohomology (chRep A) r ≃ₗ[Λ] CharacterModule (groupHomology A r), ∀ z c,
      Φ ((groupCohomology.π (chRep A) r).hom z) ((groupHomology.π A r).hom c) =
        dualCochainEquivChainCharacter A r (((groupCohomology.inhomogeneousCochains (chRep A)).iCycles r).hom z)
          (((groupHomology.inhomogeneousChains A).iCycles r).hom c) :=
  UniversalCoefficientPairing.dualComplex_homology_pairing (groupHomology.inhomogeneousChains A) (groupCohomology.inhomogeneousCochains (chRep A))
    (dualCochainEquivChainCharacter A) (dualCochainEquivChainCharacter_d A) r
end grp
end UniversalCoefficientPairing
end IntegralDuality
end
end
section
open CategoryTheory
noncomputable section
namespace IntegralDuality
open ContragredientCharacterModule UniversalCoefficientPairing
theorem uctDual_of : UniversalCoefficientDuality := by
  intro Λ Γ _ _ r
  choose Φ hΦ using fun A : Rep.{0} Λ Γ => universalCoefficient_cocycle_cycle_pairing A r
  refine ⟨fun A => (Φ A).toAddEquiv, fun A B f x => ?_⟩
  ext h
  induction x using groupCohomology_induction_on with | h z => ?_
  induction h using groupHomology_induction_on with | h c => ?_
  show Φ A ((groupCohomology.map (A := chRep B) (B := chRep A) (MonoidHom.id Γ) (chMap f) r).hom
      ((groupCohomology.π (chRep B) r).hom z)) ((groupHomology.π A r).hom c) =
    Φ B ((groupCohomology.π (chRep B) r).hom z) ((groupHomology.map (MonoidHom.id Γ) f r).hom ((groupHomology.π A r).hom c))
  have h1 := congrArg (fun g => g.hom z) (groupCohomology.π_map (A := chRep B) (B := chRep A) (MonoidHom.id Γ) (chMap f) r)
  have h2 := congrArg (fun g => g.hom c) (groupHomology.π_map (MonoidHom.id Γ) f r)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1 h2
  rw [h1, h2, hΦ, hΦ]
  have h3 := congrArg (fun g => g.hom z)
    (HomologicalComplex.cyclesMap_i (groupCohomology.cochainsMap (A := chRep B) (B := chRep A) (MonoidHom.id Γ) (chMap f)) r)
  have h4 := congrArg (fun g => g.hom c) (HomologicalComplex.cyclesMap_i (groupHomology.chainsMap (MonoidHom.id Γ) f) r)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h3 h4
  rw [h3, h4, dualCochainEquivChainCharacter_nat]
namespace SubsingletonIffCharacterDual
theorem subsingleton_iff_characterModule (M : Type) [AddCommGroup M] : Subsingleton M ↔ Subsingleton (CharacterModule M) := by
  constructor
  · intro hM
    refine ⟨fun χ χ' => ?_⟩
    ext v
    rw [Subsingleton.elim v 0, map_zero, map_zero]
  · intro hC
    exact ⟨fun v w => sub_eq_zero.1 (CharacterModule.eq_zero_of_character_apply fun χ => by
      rw [Subsingleton.elim χ 0]; rfl)⟩
end SubsingletonIffCharacterDual
theorem uctKill_of : UniversalCoefficientKilling := by
  intro Λ Γ _ _ A F r
  obtain ⟨e, he⟩ := uctDual_of Λ Γ r
  refine ⟨⟨fun hF => ?_, fun hF => ?_⟩, ?_⟩
  · refine ModuleCat.hom_ext (LinearMap.ext fun x => (e A).injective ?_)
    rw [he A A F x, hF]
    ext v
    simp only [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]
    exact map_zero (e A x)
  · refine ModuleCat.hom_ext (LinearMap.ext fun v => CharacterModule.eq_zero_of_character_apply fun χ => ?_)
    obtain ⟨x, rfl⟩ := (e A).surjective χ
    have := he A A F x
    rw [hF] at this
    have h0 := congrArg (fun φ : CharacterModule (groupHomology A r) => φ v) this
    simp only [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero] at h0
    exact h0.symm
  · rw [SubsingletonIffCharacterDual.subsingleton_iff_characterModule, (e A).subsingleton_congr]
end IntegralDuality
end
end
section
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
open scoped Classical
open Matrix
noncomputable section
namespace IntegralDuality
namespace LocalZModIdempotent
theorem zmod_val_cast_eq_zero_of_not_isUnit (p k : ℕ) [hp : Fact p.Prime] (hk : 0 < k) (a : ZMod (p ^ k)) (h : ¬ IsUnit a) :
    ((a.val : ℕ) : ZMod p) = 0 := by
  rw [ZMod.natCast_eq_zero_iff]
  have h2 : ¬ IsUnit ((a.val : ℕ) : ZMod (p ^ k)) := by rwa [ZMod.natCast_zmod_val]
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff hk, Nat.coprime_comm, hp.out.coprime_iff_not_dvd] at h2
  exact not_not.mp h2
theorem localZMod (p k : ℕ) [hp : Fact p.Prime] (hk : 0 < k) :
    haveI : Fact (1 < p ^ k) := ⟨Nat.one_lt_pow hk.ne' hp.out.one_lt⟩
    IsLocalRing (ZMod (p ^ k)) := by
  haveI : Fact (1 < p ^ k) := ⟨Nat.one_lt_pow hk.ne' hp.out.one_lt⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  by_contra h
  rw [not_or] at h
  have f := ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)
  have e1 := zmod_val_cast_eq_zero_of_not_isUnit p k hk a h.1
  have e2 := zmod_val_cast_eq_zero_of_not_isUnit p k hk (1 - a) h.2
  have c : ∀ b : ZMod (p ^ k), ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p) b = ((b.val : ℕ) : ZMod p) := by
    intro b
    conv_lhs => rw [← ZMod.natCast_zmod_val b]
    rw [map_natCast]
  have := congrArg (ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)) (add_sub_cancel a 1)
  rw [map_add, c, c, e1, e2, map_one] at this
  simp at this
theorem idem_proj (p k : ℕ) [hp : Fact p.Prime] (hk : 0 < k) {N t : ℕ} (E : Matrix (Fin N) (Fin N) (ZMod (p ^ k)))
    (hE : E * E = E) (hc : Nat.card (LinearMap.range (Matrix.toLin' E)) = (p ^ k) ^ t) :
    ∃ P P' : Matrix (Fin N) (Fin N) (ZMod (p ^ k)), P * P' = 1 ∧ P' * P = 1 ∧
      ∀ v, P *ᵥ (E *ᵥ v) = fun i => if N - t ≤ i.val then (P *ᵥ v) i else 0 := by
  haveI : Fact (1 < p ^ k) := ⟨Nat.one_lt_pow hk.ne' hp.out.one_lt⟩
  haveI := localZMod p k hk
  set f := Matrix.toLin' E with hfdef
  have ff : ∀ x, f (f x) = f x := fun x => by
    rw [hfdef, Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hE]
  have hC : IsCompl (LinearMap.ker f) (LinearMap.range f) := by
    have hf : IsIdempotentElem f := LinearMap.ext fun x => ff x
    exact (LinearMap.IsIdempotentElem.isCompl hf).symm
  haveI : Module.Projective (ZMod (p ^ k)) (LinearMap.range f) :=
    Module.Projective.of_split (LinearMap.range f).subtype f.rangeRestrict
      (LinearMap.ext fun x => by rcases x with ⟨_, z, rfl⟩; exact Subtype.ext (ff z))
  haveI : Module.Projective (ZMod (p ^ k)) (LinearMap.ker f) :=
    Module.Projective.of_split (LinearMap.ker f).subtype
      (LinearMap.codRestrict (LinearMap.ker f) (LinearMap.id - f) (fun x => by simp [ff]))
      (LinearMap.ext fun x => Subtype.ext (by
        have : f x = 0 := x.2
        simp [this]))
  haveI : Module.Free (ZMod (p ^ k)) (LinearMap.range f) := Module.free_of_flat_of_isLocalRing
  haveI : Module.Free (ZMod (p ^ k)) (LinearMap.ker f) := Module.free_of_flat_of_isLocalRing
  have two : 2 ≤ p ^ k := (Fact.out : 1 < p ^ k)
  have cardB : ∀ {M : Type} [AddCommGroup M] [Module (ZMod (p ^ k)) M] {ι : Type} [Fintype ι] (bs : Module.Basis ι (ZMod (p ^ k)) M),
      Nat.card M = (p ^ k) ^ Fintype.card ι := by
    intro M _ _ ι _ bs
    rw [Nat.card_congr bs.equivFun.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card]
  let bI := Module.Free.chooseBasis (ZMod (p ^ k)) (LinearMap.range f)
  let bK := Module.Free.chooseBasis (ZMod (p ^ k)) (LinearMap.ker f)
  have cI : Fintype.card (Module.Free.ChooseBasisIndex (ZMod (p ^ k)) (LinearMap.range f)) = t :=
    Nat.pow_right_injective two ((cardB bI).symm.trans hc)
  have cT : Fintype.card (Module.Free.ChooseBasisIndex (ZMod (p ^ k)) (LinearMap.ker f)) + t = N := by
    apply Nat.pow_right_injective two
    show (p ^ k) ^ _ = (p ^ k) ^ N
    rw [pow_add, ← cardB bK, ← cI, ← cardB bI, ← Nat.card_prod,
      ← Nat.card_congr (Submodule.prodEquivOfIsCompl _ _ hC).toEquiv.symm, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have cK : Fintype.card (Module.Free.ChooseBasisIndex (ZMod (p ^ k)) (LinearMap.ker f)) = N - t := by omega
  let eqv : Module.Free.ChooseBasisIndex (ZMod (p ^ k)) (LinearMap.ker f) ⊕ Module.Free.ChooseBasisIndex (ZMod (p ^ k)) (LinearMap.range f) ≃ Fin N :=
    (Equiv.sumCongr (Fintype.equivFinOfCardEq cK) (Fintype.equivFinOfCardEq cI)).trans
      (finSumFinEquiv.trans (finCongr (by omega)))
  let B := ((bK.prod bI).map (Submodule.prodEquivOfIsCompl _ _ hC)).reindex eqv
  have hsym : ∀ v, (Submodule.prodEquivOfIsCompl _ _ hC).symm v =
      (⟨v - f v, by simp [ff]⟩, ⟨f v, LinearMap.mem_range_self f v⟩) := by
    intro v
    rw [LinearEquiv.symm_apply_eq]
    simp
  refine ⟨LinearMap.toMatrix' B.equivFun.toLinearMap, LinearMap.toMatrix' B.equivFun.symm.toLinearMap, ?_, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp]; simp
  · rw [← LinearMap.toMatrix'_comp]; simp
  · intro v
    ext i
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
    obtain ⟨s, rfl⟩ := eqv.surjective i
    have h1 : E *ᵥ v = f v := rfl
    rw [h1]
    rcases s with j | j
    · have hv : (eqv (Sum.inl j)).val < N - t := by simp [eqv]
      rw [if_neg (by omega)]
      simp [B, hsym, ff]
      rw [show (⟨0, _⟩ : LinearMap.ker f) = 0 from rfl, map_zero]; rfl
    · have hv : N - t ≤ (eqv (Sum.inr j)).val := by simp [eqv]
      rw [if_pos hv]
      simp [B, hsym, ff]
end LocalZModIdempotent
end IntegralDuality
end
end
section
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
open scoped Classical
open Matrix Finset
noncomputable section
namespace IntegralDuality
namespace IdempotentRankReduction
theorem idem_rank (p k : ℕ) [hp : Fact p.Prime] (hk : 0 < k) {N : ℕ} (E : Matrix (Fin N) (Fin N) (ZMod (p ^ k)))
    (hE : E * E = E) : ∃ t, t ≤ N ∧ Nat.card (LinearMap.range (Matrix.toLin' E)) = (p ^ k) ^ t := by
  haveI : Fact (1 < p ^ k) := ⟨Nat.one_lt_pow hk.ne' hp.out.one_lt⟩
  haveI := LocalZModIdempotent.localZMod p k hk
  set f := Matrix.toLin' E with hfdef
  have ff : ∀ x, f (f x) = f x := fun x => by
    rw [hfdef, Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hE]
  have hC : IsCompl (LinearMap.ker f) (LinearMap.range f) := by
    have hf : IsIdempotentElem f := LinearMap.ext fun x => ff x
    exact (LinearMap.IsIdempotentElem.isCompl hf).symm
  haveI : Module.Projective (ZMod (p ^ k)) (LinearMap.range f) :=
    Module.Projective.of_split (LinearMap.range f).subtype f.rangeRestrict
      (LinearMap.ext fun x => by rcases x with ⟨_, z, rfl⟩; exact Subtype.ext (ff z))
  haveI : Module.Projective (ZMod (p ^ k)) (LinearMap.ker f) :=
    Module.Projective.of_split (LinearMap.ker f).subtype
      (LinearMap.codRestrict (LinearMap.ker f) (LinearMap.id - f) (fun x => by simp [ff]))
      (LinearMap.ext fun x => Subtype.ext (by
        have : f x = 0 := x.2
        simp [this]))
  haveI : Module.Free (ZMod (p ^ k)) (LinearMap.range f) := Module.free_of_flat_of_isLocalRing
  haveI : Module.Free (ZMod (p ^ k)) (LinearMap.ker f) := Module.free_of_flat_of_isLocalRing
  have two : 2 ≤ p ^ k := (Fact.out : 1 < p ^ k)
  have cardB : ∀ {M : Type} [AddCommGroup M] [Module (ZMod (p ^ k)) M] {ι : Type} [Fintype ι] (bs : Module.Basis ι (ZMod (p ^ k)) M),
      Nat.card M = (p ^ k) ^ Fintype.card ι := by
    intro M _ _ ι _ bs
    rw [Nat.card_congr bs.equivFun.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card]
  let bI := Module.Free.chooseBasis (ZMod (p ^ k)) (LinearMap.range f)
  let bK := Module.Free.chooseBasis (ZMod (p ^ k)) (LinearMap.ker f)
  have cT : Fintype.card (Module.Free.ChooseBasisIndex (ZMod (p ^ k)) (LinearMap.ker f)) +
      Fintype.card (Module.Free.ChooseBasisIndex (ZMod (p ^ k)) (LinearMap.range f)) = N := by
    apply Nat.pow_right_injective two
    show (p ^ k) ^ _ = (p ^ k) ^ N
    rw [pow_add, ← cardB bK, ← cardB bI, ← Nat.card_prod,
      ← Nat.card_congr (Submodule.prodEquivOfIsCompl _ _ hC).toEquiv.symm, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  exact ⟨_, by omega, cardB bI⟩

theorem card_ge (n N t : ℕ) : #{i : Fin N | N - t ≤ i.val} = min N t := by
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N))) (fun i : Fin N => N - t ≤ i.val)
  have h2 : #{i : Fin N | ¬ (N - t ≤ i.val)} = min N (N - t) := by
    simp only [not_le]
    exact Fin.card_filter_val_lt
  rw [h2, Finset.card_univ, Fintype.card_fin] at h1
  omega
def lastCoordinatesProjection (R : Type) [CommRing R] (N t : ℕ) : Matrix (Fin N) (Fin N) R :=
  Matrix.diagonal fun i => if N - t ≤ i.val then 1 else 0
theorem dP_apply {R : Type} [CommRing R] (N t : ℕ) (x : Fin N → R) :
    lastCoordinatesProjection R N t *ᵥ x = fun i => if N - t ≤ i.val then x i else 0 := by
  funext i
  rw [lastCoordinatesProjection, Matrix.mulVec_diagonal]
  split_ifs <;> simp
theorem card_dP (n N t : ℕ) [NeZero n] (ht : t ≤ N) :
    Nat.card (LinearMap.range (Matrix.toLin' (lastCoordinatesProjection (ZMod n) N t))) = n ^ t := by
  have e : LinearMap.range (Matrix.toLin' (lastCoordinatesProjection (ZMod n) N t)) ≃ ({i : Fin N // N - t ≤ i.val} → ZMod n) :=
    { toFun := fun x i => x.1 i.1
      invFun := fun g => ⟨fun i => if h : N - t ≤ i.val then g ⟨i, h⟩ else 0,
        ⟨fun i => if h : N - t ≤ i.val then g ⟨i, h⟩ else 0, by
          rw [Matrix.toLin'_apply, dP_apply]; funext i; split_ifs <;> rfl⟩⟩
      left_inv := fun x => by
        obtain ⟨_, v, rfl⟩ := x
        apply Subtype.ext
        funext i
        simp only [Matrix.toLin'_apply, dP_apply]
        split_ifs <;> rfl
      right_inv := fun g => by
        funext i
        simp [i.2] }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_subtype, card_ge n N t,
    min_eq_right ht]
theorem conj_form (p k : ℕ) [hp : Fact p.Prime] (hk : 0 < k) {N t : ℕ} (E : Matrix (Fin N) (Fin N) (ZMod (p ^ k)))
    (hE : E * E = E) (hc : Nat.card (LinearMap.range (Matrix.toLin' E)) = (p ^ k) ^ t) :
    ∃ P P' : Matrix (Fin N) (Fin N) (ZMod (p ^ k)), P * P' = 1 ∧ P' * P = 1 ∧ E = P' * lastCoordinatesProjection _ N t * P := by
  obtain ⟨P, P', h1, h2, h3⟩ := LocalZModIdempotent.idem_proj p k hk E hE hc
  have h4 : P * E = lastCoordinatesProjection _ N t * P := by
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun v => ?_
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h3, dP_apply]
  refine ⟨P, P', h1, h2, ?_⟩
  rw [Matrix.mul_assoc, ← h4, ← Matrix.mul_assoc, h2, Matrix.one_mul]
theorem trace_dP {R : Type} [CommRing R] (N t : ℕ) (ht : t ≤ N) : (lastCoordinatesProjection R N t).trace = (t : R) := by
  rw [lastCoordinatesProjection, Matrix.trace_diagonal, Finset.sum_boole, card_ge 0 N t, min_eq_right ht]
theorem trace_idem (p k : ℕ) [hp : Fact p.Prime] (hk : 0 < k) {N t : ℕ} (E : Matrix (Fin N) (Fin N) (ZMod (p ^ k)))
    (hE : E * E = E) (hc : Nat.card (LinearMap.range (Matrix.toLin' E)) = (p ^ k) ^ t) (ht : t ≤ N) :
    E.trace = (t : ZMod (p ^ k)) := by
  obtain ⟨P, P', h1, h2, h3⟩ := conj_form p k hk E hE hc
  rw [h3, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul, trace_dP N t ht]
theorem card_conj {R : Type} [CommRing R] {N : ℕ} (A D P P' : Matrix (Fin N) (Fin N) R) (h1 : P * P' = 1) (h2 : P' * P = 1)
    (h3 : A = P' * D * P) :
    Nat.card (LinearMap.range (Matrix.toLin' A)) = Nat.card (LinearMap.range (Matrix.toLin' D)) := by
  have hPA : P * A = D * P := by
    rw [h3, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  let e : (Fin N → R) ≃ (Fin N → R) :=
    { toFun := fun x => P *ᵥ x
      invFun := fun x => P' *ᵥ x
      left_inv := fun x => by dsimp only; rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
      right_inv := fun x => by dsimp only; rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec] }
  refine Nat.card_congr (Equiv.subtypeEquiv e fun x => ?_)
  simp only [LinearMap.mem_range, Matrix.toLin'_apply]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨P *ᵥ v, by simp only [e, Equiv.coe_fn_mk]; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hPA]⟩
  · rintro ⟨u, hu⟩
    refine ⟨P' *ᵥ u, ?_⟩
    have hx : x = P' *ᵥ (P *ᵥ x) := by rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
    simp only [e, Equiv.coe_fn_mk] at hu
    rw [hx, ← hu, h3, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one]
theorem dP_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (N t : ℕ) : (lastCoordinatesProjection R N t).map φ = lastCoordinatesProjection S N t := by
  ext i j
  simp only [lastCoordinatesProjection, Matrix.map_apply, Matrix.diagonal_apply]
  split_ifs <;> simp
theorem red_rank (p k K : ℕ) [hp : Fact p.Prime] (hk : 0 < k) (hkK : k ≤ K) {N t : ℕ} (E : Matrix (Fin N) (Fin N) (ZMod (p ^ K)))
    (hE : E * E = E) (hc : Nat.card (LinearMap.range (Matrix.toLin' E)) = (p ^ K) ^ t) (ht : t ≤ N) :
    E.map (ZMod.castHom (pow_dvd_pow p hkK) (ZMod (p ^ k))) * E.map (ZMod.castHom (pow_dvd_pow p hkK) (ZMod (p ^ k))) =
      E.map (ZMod.castHom (pow_dvd_pow p hkK) (ZMod (p ^ k))) ∧
    Nat.card (LinearMap.range (Matrix.toLin' (E.map (ZMod.castHom (pow_dvd_pow p hkK) (ZMod (p ^ k)))))) = (p ^ k) ^ t := by
  set φ := ZMod.castHom (pow_dvd_pow p hkK) (ZMod (p ^ k))
  refine ⟨by rw [← Matrix.map_mul, hE], ?_⟩
  obtain ⟨P, P', h1, h2, h3⟩ := conj_form p K (lt_of_lt_of_le hk hkK) E hE hc
  have m1 : P.map φ * P'.map φ = 1 := by rw [← Matrix.map_mul, h1, Matrix.map_one _ (map_zero φ) (map_one φ)]
  have m2 : P'.map φ * P.map φ = 1 := by rw [← Matrix.map_mul, h2, Matrix.map_one _ (map_zero φ) (map_one φ)]
  have m3 : E.map φ = P'.map φ * lastCoordinatesProjection _ N t * P.map φ := by rw [h3, Matrix.map_mul, Matrix.map_mul, dP_map]
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  rw [card_conj _ _ _ _ m1 m2 m3, card_dP (p ^ k) N t ht]
end IdempotentRankReduction
end IntegralDuality
end
end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
open Matrix
noncomputable section
namespace IntegralDuality
namespace SplitTraceBijection
theorem trPi {ι N : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup N] [Module ℚ N] [FiniteDimensional ℚ N]
    (g : N →ₗ[ℚ] N) :
    LinearMap.trace ℚ (ι → N) (LinearMap.pi fun i => g ∘ₗ LinearMap.proj i) = Fintype.card ι * LinearMap.trace ℚ N g := by
  let T := TensorProduct.piScalarRight ℚ ℚ N ι
  have hT : ∀ y, T (TensorProduct.map g LinearMap.id y) = (LinearMap.pi fun i => g ∘ₗ LinearMap.proj i) (T y) := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a v => funext i; simp [T]
    | add y z hy hz => rw [map_add, map_add, hy, hz, map_add, map_add]
  have h : T.conj (TensorProduct.map g LinearMap.id) = LinearMap.pi fun i => g ∘ₗ LinearMap.proj i := by
    apply LinearMap.ext; intro x
    rw [LinearEquiv.conj_apply_apply, hT, LinearEquiv.apply_symm_apply]
  rw [← h, LinearMap.trace_conj', LinearMap.trace_tensorProduct', LinearMap.trace_id, Module.finrank_fintype_fun_eq_card,
    mul_comm]
theorem traceSmul {F : Type} [Field F] [NumberField F] (r : ℕ) (c : F) :
    LinearMap.trace ℚ (Matrix (Fin r) (Fin r) F) (c • LinearMap.id) = (r : ℚ) ^ 2 * Algebra.trace ℚ F c := by
  let g : F →ₗ[ℚ] F := LinearMap.mulLeft ℚ c
  let g1 : (Fin r → F) →ₗ[ℚ] (Fin r → F) := LinearMap.pi fun j => g ∘ₗ LinearMap.proj j
  let e : Matrix (Fin r) (Fin r) F ≃ₗ[ℚ] (Fin r → Fin r → F) := (Matrix.ofLinearEquiv ℚ).symm
  have h : e.conj (c • LinearMap.id) = LinearMap.pi fun i => g1 ∘ₗ LinearMap.proj i := by
    apply LinearMap.ext; intro Y
    funext i j
    simp [g1, g, e, LinearEquiv.conj_apply_apply, LinearMap.pi_apply, LinearMap.mulLeft_apply]
  rw [← LinearMap.trace_conj' _ e, h, trPi, trPi, Fintype.card_fin, Algebra.trace_apply]
  ring_nf
  rfl
section skewHermitianSubmodule
variable {F : Type} [Field F] [NumberField F] [StarRing F] (r : ℕ)
theorem star_qsmul (q : ℚ) (x : F) : star (q • x) = q • star x := by
  rw [Rat.smul_def, Rat.smul_def, star_mul', star_ratCast, mul_comm]
def skewHermitianSubmodule : Submodule ℚ (Matrix (Fin r) (Fin r) F) where
  carrier := {Y | Yᴴ = -Y}
  add_mem' {Y Z} hY hZ := by
    simp only [Set.mem_ofPred_eq] at *
    rw [Matrix.conjTranspose_add, hY, hZ, neg_add]
  zero_mem' := by simp
  smul_mem' q Y hY := by
    simp only [Set.mem_ofPred_eq] at *
    ext i j
    have := congrFun (congrFun hY i) j
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply] at this
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.neg_apply, star_qsmul, this, smul_neg]
theorem mem_skewHermitianSubmodule {Y : Matrix (Fin r) (Fin r) F} : Y ∈ skewHermitianSubmodule r ↔ Yᴴ = -Y := Iff.rfl
theorem smul_mem_skewHermitianSubmodule {c : F} (hc : star c = c) {Y : Matrix (Fin r) (Fin r) F} (hY : Y ∈ skewHermitianSubmodule r) : c • Y ∈ skewHermitianSubmodule r := by
  rw [mem_skewHermitianSubmodule] at *
  rw [Matrix.conjTranspose_smul, hc, hY, smul_neg]
def smulSkew {c : F} (hc : star c = c) : skewHermitianSubmodule (F := F) r →ₗ[ℚ] skewHermitianSubmodule (F := F) r :=
  (c • LinearMap.id : Matrix (Fin r) (Fin r) F →ₗ[ℚ] Matrix (Fin r) (Fin r) F).restrict fun Y hY => smul_mem_skewHermitianSubmodule r hc hY
end skewHermitianSubmodule
section split
variable {F : Type} [Field F] [NumberField F] [StarRing F] (r : ℕ)
def pairMap (δ : F) : (skewHermitianSubmodule (F := F) r × skewHermitianSubmodule (F := F) r) →ₗ[ℚ] Matrix (Fin r) (Fin r) F :=
  (skewHermitianSubmodule (F := F) r).subtype.coprod ((δ • LinearMap.id : Matrix (Fin r) (Fin r) F →ₗ[ℚ] Matrix (Fin r) (Fin r) F) ∘ₗ
    (skewHermitianSubmodule (F := F) r).subtype)
theorem phi_apply (δ : F) (x : skewHermitianSubmodule (F := F) r × skewHermitianSubmodule (F := F) r) : pairMap r δ x = (x.1 : Matrix (Fin r) (Fin r) F) + δ • (x.2 : Matrix (Fin r) (Fin r) F) := by
  simp [pairMap]
theorem star_two_inv : star ((2 : F)⁻¹) = (2 : F)⁻¹ := by
  rw [star_inv₀, star_ofNat]
theorem phi_bij {δ : F} (hδ : star δ = -δ) (hδ0 : δ ≠ 0) : Function.Bijective (pairMap r δ) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ h
    rw [phi_apply] at h
    simp only at h
    rw [mem_skewHermitianSubmodule] at hA hB
    have h2 := congrArg Matrix.conjTranspose h
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hA, hB, hδ, Matrix.conjTranspose_zero] at h2
    have hB0 : B = 0 := by
      have h3 : (2 * δ) • B = 0 := by
        have := congrArg₂ (· + ·) h h2
        simp only [add_zero, neg_smul_neg] at this
        calc (2 * δ) • B = A + δ • B + (-A + δ • B) := by rw [mul_smul, two_smul]; abel
          _ = 0 := this
      rcases smul_eq_zero.1 h3 with h4 | h4
      · exact absurd h4 (mul_ne_zero two_ne_zero hδ0)
      · exact h4
    subst hB0
    simp only [smul_zero, add_zero] at h
    subst h
    rfl
  · intro Y
    refine ⟨(⟨(2 : F)⁻¹ • (Y - Yᴴ), ?_⟩, ⟨(2 : F)⁻¹ • (δ⁻¹ • (Y + Yᴴ)), ?_⟩), ?_⟩
    · rw [mem_skewHermitianSubmodule, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose, star_two_inv,
        ← smul_neg, neg_sub]
    · rw [mem_skewHermitianSubmodule, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
        Matrix.conjTranspose_conjTranspose, star_two_inv, star_inv₀, hδ, inv_neg, neg_smul, smul_neg, add_comm]
    · rw [phi_apply]
      simp only
      rw [smul_comm δ, smul_smul δ, mul_inv_cancel₀ hδ0, one_smul, ← smul_add]
      rw [show Y - Yᴴ + (Y + Yᴴ) = (2 : F) • Y by rw [two_smul]; abel, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
theorem tr_split {c δ : F} (hc : star c = c) (hδ : star δ = -δ) (hδ0 : δ ≠ 0) :
    LinearMap.trace ℚ (Matrix (Fin r) (Fin r) F) (c • LinearMap.id) = 2 * LinearMap.trace ℚ (skewHermitianSubmodule (F := F) r) (smulSkew r hc) := by
  let e := LinearEquiv.ofBijective (pairMap r δ) (phi_bij r hδ hδ0)
  have hcomm : ∀ x, pairMap r δ (LinearMap.prodMap (smulSkew r hc) (smulSkew r hc) x) = c • pairMap r δ x := by
    intro x
    rw [phi_apply, phi_apply]
    simp [smulSkew, smul_add, smul_comm c δ]
  have h : e.conj (LinearMap.prodMap (smulSkew r hc) (smulSkew r hc)) = c • LinearMap.id := by
    apply LinearMap.ext; intro Y
    rw [LinearEquiv.conj_apply_apply]
    show pairMap r δ _ = _
    rw [hcomm]
    show c • e (e.symm Y) = c • Y
    rw [LinearEquiv.apply_symm_apply]
  rw [← h, LinearMap.trace_conj', LinearMap.trace_prodMap', two_mul]
end split
end SplitTraceBijection
end IntegralDuality
end
end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
open Matrix
noncomputable section
namespace IntegralDuality
namespace SkewHermitianTraceBasis
open SplitTraceBijection
section lat
variable {F : Type} [Field F] [NumberField F] [StarRing F] {r N : ℕ} (L : AddSubgroup (Matrix (Fin r) (Fin r) F))
  (b : Module.Basis (Fin N) ℤ L) (skewLc : ∀ Y ∈ L, Y ∈ skewHermitianSubmodule (F := F) r)
def vecQ (j : Fin N) : skewHermitianSubmodule (F := F) r := ⟨((b j : L) : Matrix (Fin r) (Fin r) F), skewLc _ (b j).2⟩
theorem linearIndependent_vecQ : LinearIndependent ℚ (vecQ L b skewLc) := by
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ]
  have h1 : LinearIndependent ℤ (fun j => ((b j : L) : Matrix (Fin r) (Fin r) F)) :=
    b.linearIndependent.map' (L.subtype.toIntLinearMap) (by
      rw [LinearMap.ker_eq_bot]; exact Subtype.val_injective)
  exact LinearIndependent.of_comp (((skewHermitianSubmodule (F := F) r).subtype).restrictScalars ℤ) h1
theorem sum_b (Y : L) : (Y : Matrix (Fin r) (Fin r) F) = ∑ j, (b.repr Y j) • ((b j : L) : Matrix (Fin r) (Fin r) F) := by
  conv_lhs => rw [← b.sum_repr Y]
  rw [← L.subtype_apply, map_sum]
  simp
theorem sum_q (ℓ : Matrix (Fin r) (Fin r) F) (hℓ : ℓ ∈ L) :
    (⟨ℓ, skewLc ℓ hℓ⟩ : skewHermitianSubmodule (F := F) r) = ∑ j, ((b.repr ⟨ℓ, hℓ⟩ j : ℤ) : ℚ) • vecQ L b skewLc j := by
  apply Subtype.ext
  rw [Submodule.coe_sum]
  simp only [Submodule.coe_smul, vecQ]
  refine (sum_b L b ⟨ℓ, hℓ⟩).trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [Int.cast_smul_eq_zsmul]
variable (spanLc : ∀ Y ∈ skewHermitianSubmodule (F := F) r, ∃ n : ℕ, 0 < n ∧ n • Y ∈ L)
include spanLc in
theorem top_le_span_vecQ : ⊤ ≤ Submodule.span ℚ (Set.range (vecQ L b skewLc)) := by
  rintro ⟨Y, hY⟩ -
  obtain ⟨n, hn, hnY⟩ := spanLc Y hY
  have e1 := sum_q L b skewLc _ hnY
  have e2 : (⟨Y, hY⟩ : skewHermitianSubmodule (F := F) r) = ((n : ℚ)⁻¹) • (⟨n • Y, skewLc _ hnY⟩ : skewHermitianSubmodule (F := F) r) := by
    apply Subtype.ext
    simp only [Submodule.coe_smul]
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hn.ne'), one_smul]
  rw [e2, e1]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
end lat
section trl
variable {F : Type} [Field F] [NumberField F] [StarRing F] {r N : ℕ} (L : AddSubgroup (Matrix (Fin r) (Fin r) F))
  (b : Module.Basis (Fin N) ℤ L) (skewLc : ∀ Y ∈ L, Y ∈ skewHermitianSubmodule (F := F) r)
  (spanLc : ∀ Y ∈ skewHermitianSubmodule (F := F) r, ∃ n : ℕ, 0 < n ∧ n • Y ∈ L)
def basisQ : Module.Basis (Fin N) ℚ (skewHermitianSubmodule (F := F) r) := Module.Basis.mk (linearIndependent_vecQ L b skewLc) (top_le_span_vecQ L b skewLc spanLc)
theorem repr_q (ℓ : Matrix (Fin r) (Fin r) F) (hℓ : ℓ ∈ L) (j : Fin N) :
    (basisQ L b skewLc spanLc).repr ⟨ℓ, skewLc ℓ hℓ⟩ j = ((b.repr ⟨ℓ, hℓ⟩ j : ℤ) : ℚ) := by
  have e : (⟨ℓ, skewLc ℓ hℓ⟩ : skewHermitianSubmodule (F := F) r) = ∑ j, ((b.repr ⟨ℓ, hℓ⟩ j : ℤ) : ℚ) • basisQ L b skewLc spanLc j := by
    rw [sum_q L b skewLc ℓ hℓ]
    simp [basisQ]
  rw [e, Module.Basis.repr_sum_self]
include skewLc spanLc in
theorem tr_eq {c : F} (hc : star c = c) (n : ℕ) (hn : ∀ j, n • (c • ((b j : L) : Matrix (Fin r) (Fin r) F)) ∈ L) :
    (n : ℚ) * LinearMap.trace ℚ (skewHermitianSubmodule (F := F) r) (smulSkew r hc) = ∑ i, ((b.repr ⟨_, hn i⟩ i : ℤ) : ℚ) := by
  rw [LinearMap.trace_eq_matrix_trace ℚ (basisQ L b skewLc spanLc), Matrix.trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, ← repr_q L b skewLc spanLc _ (hn i)]
  have : (⟨n • (c • ((b i : L) : Matrix (Fin r) (Fin r) F)), skewLc _ (hn i)⟩ : skewHermitianSubmodule (F := F) r) =
      (n : ℚ) • smulSkew r hc (basisQ L b skewLc spanLc i) := by
    apply Subtype.ext
    simp [smulSkew, basisQ, vecQ, Nat.cast_smul_eq_nsmul]
  rw [this, map_smul]
  rfl
end trl
end SkewHermitianTraceBasis
end IntegralDuality
end
end
