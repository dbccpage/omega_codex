import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.LevelChangeMap
import Gln.Reciprocity.RegularWeight.Heights.UnitaryReduction.HadamardInequality
import Gln.Reciprocity.RegularWeight.Algebra.CommutativeRings.UniversalResultant
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.GlobalData
open NumberField Matrix
open IwahoriModel (Rank)
open IwahoriModel.VH (UUq siegel)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality.UnitarySiegelStratum
variable [Rank] {E : Type} [Field E] [NumberField E] [IsCMField E]
def jS : (Fin Rank.r → E) →ₗ[E] (UnitaryLift.EvenUnitaryIndex Rank.r → E) where
  toFun v := Sum.elim v 0
  map_add' v w := by ext (i | i) <;> simp
  map_smul' c v := by ext (i | i) <;> simp
theorem jS_injective : Function.Injective (jS (E := E)) := fun v w h => funext fun i => congrFun h (Sum.inl i)
theorem mem_range_siegelInclusion {x : UnitaryLift.EvenUnitaryIndex Rank.r → E} : x ∈ LinearMap.range (jS (E := E)) ↔ ∀ i, x (Sum.inr i) = 0 := by
  constructor
  · rintro ⟨v, rfl⟩ i
    rfl
  · intro h
    refine ⟨fun i => x (Sum.inl i), funext fun i => ?_⟩
    rcases i with i | i
    · rfl
    · exact (h i).symm
theorem unitaryStandardRep_apply (γ : UUq E) (v : UnitaryLift.EvenUnitaryIndex Rank.r → E) :
    (unitaryStandardRep E).comp (MonoidHom.id _) γ v = UnitaryLift.mat γ *ᵥ v := rfl
theorem stdRep_apply {ι : Type} [Fintype ι] [DecidableEq ι] (g : GL ι E) (v : ι → E) : stdRep E ι g v = g.val *ᵥ v := rfl
theorem isotropic_range_jS : (unitaryIsotropicSubspaces E (MonoidHom.id _)).mem (LinearMap.range (jS (E := E))) := by
  rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
  simp [standardHermitianForm, UnitaryLift.EvenFormMatrix, jS, dotProduct, mulVec, Fintype.sum_sum_type, fromBlocks]
theorem finrank_le (W : Submodule E (UnitaryLift.EvenUnitaryIndex Rank.r → E)) (hW : (unitaryIsotropicSubspaces E (MonoidHom.id _)).mem W) :
    Module.finrank E W ≤ Rank.r := by
  obtain ⟨γ, hγ⟩ := (UnitaryCusps.UnitarySymmetricSpace₂.HadamardSmallHeight.smallU_of E).2 W hW
  have h1 : W.map ((unitaryStandardRep E).comp (MonoidHom.id _) γ) ≤ LinearMap.range (jS (E := E)) := by
    rintro _ ⟨v, hv, rfl⟩
    exact mem_range_siegelInclusion.2 (hγ v hv)
  have h2 := (Submodule.equivMapOfInjective ((unitaryStandardRep E).comp (MonoidHom.id _) γ) (rep_inj _ γ) W).finrank_eq
  have h3 := Submodule.finrank_mono h1
  rw [LinearMap.finrank_range_of_inj jS_injective, Module.finrank_fin_fun] at h3
  omega
theorem stab_mem (γ : UUq E) (h : (LinearMap.range (jS (E := E))).map ((unitaryStandardRep E).comp (MonoidHom.id _) γ) =
    LinearMap.range jS) : γ ∈ (siegel E).subtype.range := by
  refine ⟨⟨γ, ?_⟩, rfl⟩
  show (UnitaryLift.mat γ).toBlocks₂₁ = 0
  ext i k
  show UnitaryLift.mat γ (Sum.inr i) (Sum.inl k) = 0
  have h1 : (unitaryStandardRep E).comp (MonoidHom.id _) γ (jS (Pi.single k 1)) ∈ LinearMap.range (jS (E := E)) :=
    h ▸ Submodule.mem_map_of_mem (LinearMap.mem_range_self jS _)
  have h2 := mem_range_siegelInclusion.1 h1 i
  rw [unitaryStandardRep_apply] at h2
  simpa [jS, mulVec, dotProduct, Fintype.sum_sum_type, Pi.single_apply] using h2
theorem jS_equivariant (π : siegel E →* GL (Fin Rank.r) E) (hπ : WeightedShifting.IsSiegelProjection π) (γ : siegel E) (v : Fin Rank.r → E) :
    jS ((stdRep E (Fin Rank.r)).comp π γ v) = (unitaryStandardRep E).comp (MonoidHom.id _) ((siegel E).subtype γ) (jS v) := by
  have h0 : ∀ i k, UnitaryLift.mat γ.1 (Sum.inr i) (Sum.inl k) = 0 := fun i k => congrFun (congrFun γ.2 i) k
  rw [unitaryStandardRep_apply]
  ext (i | i)
  · simp only [jS, LinearMap.coe_mk, AddHom.coe_mk, MonoidHom.coe_comp, Function.comp_apply, stdRep_apply, Sum.elim_inl]
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr rfl fun k _ => congrArg (· * v k) (hπ γ i k)
  · simp [jS, mulVec, dotProduct, Fintype.sum_sum_type, h0]
section gen
variable {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V] {Γ : Type} [Group Γ]
theorem spn_univ_eq_top (σ : Representation F Γ V) : spn (Set.univ : Set (RepresentationLines σ)) = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  by_cases hv : v = 0
  · exact hv ▸ Submodule.zero_mem _
  · have h1 : v ∈ RepresentationLines.sub (σ := σ) (Projectivization.mk F v hv) := by
      show v ∈ (Projectivization.mk F v hv).submodule
      rw [Projectivization.submodule_mk]
      exact Submodule.mem_span_singleton_self v
    exact (le_biSup (fun ℓ : RepresentationLines σ => ℓ.sub) (Set.mem_univ _)) h1
theorem spn_union_eq_sup {σ : Representation F Γ V} (A B : Set (RepresentationLines σ)) : spn (A ∪ B) = spn A ⊔ spn B := by
  simp only [spn, iSup_union]
theorem nonempty_lines_pi {ι : Type} (i : ι) (σ : Representation F Γ (ι → F)) : Nonempty (RepresentationLines σ) := by
  classical
  exact ⟨Projectivization.mk F (Pi.single i 1) (by simp)⟩
end gen
end IntegralDuality.UnitarySiegelStratum
namespace IntegralDuality
open UnitarySiegelStratum in
theorem siegel_stratum_unitary : Classicality.T.SiegelStratumInflation := by
  intro _ L _ _ π s hr hπ hs
  have i0 : Fin Rank.r := ⟨0, hr⟩
  obtain ⟨m, hφ, hm⟩ := IntegralDuality.siegU L (UUq L) (siegel L) (UnitaryLift.EvenUnitaryIndex Rank.r → L) (Fin Rank.r → L)
    ((unitaryStandardRep L).comp (MonoidHom.id _)) ((stdRep L (Fin Rank.r)).comp π) (unitaryIsotropicSubspaces L (MonoidHom.id _)) (siegel L).subtype
    jS Rank.r (Subgroup.subtype_injective _) jS_injective (Module.finrank_fin_fun L) (jS_equivariant π hπ) isotropic_range_jS finrank_le stab_mem
  have hP : Nonempty (RepresentationLines ((stdRep L (Fin Rank.r)).comp π)) := nonempty_lines_pi i0 _
  refine ⟨⟨m, hφ, hm, fun B hB => hB.1, ?_⟩, hP, nonempty_lines_pi i0 _, nonempty_lines_pi (Sum.inl i0) _, ?_, ?_, ?_⟩
  · intro B _ _ hB _
    obtain ⟨γ, hγ⟩ := (UnitaryCusps.UnitarySymmetricSpace₂.HadamardSmallHeight.smallU_of L).2 (spn B) hB
    obtain ⟨δ, hδ⟩ := (UnitaryCusps.UnitarySymmetricSpace₂.HadamardSmallHeight.smallU_of L).2 (spn (m.ψ '' Set.univ)) (m.hA Set.univ trivial)
    have hX : (unitaryIsotropicSubspaces L (MonoidHom.id _)).spanDownwardFamily.mem ((γ • ·) '' B ∪ (δ • ·) '' (m.ψ '' Set.univ)) := by
      show (unitaryIsotropicSubspaces L (MonoidHom.id _)).mem (spn _)
      refine (unitaryIsotropicSubspaces L (MonoidHom.id _)).down _ _ ?_ isotropic_range_jS
      rw [spn_union_eq_sup, spn_image_smul, spn_image_smul]
      refine sup_le ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        exact mem_range_siegelInclusion.2 (hγ v hv)
      · rintro _ ⟨v, hv, rfl⟩
        exact mem_range_siegelInclusion.2 (hδ v hv)
    have hX' := (unitaryIsotropicSubspaces L (MonoidHom.id _)).spanDownwardFamily.inv δ⁻¹ _ hX
    have hsub := hm.coh Set.univ _ Set.univ_nonempty (fun h => h (spn_univ_eq_top _)) (by
      rintro _ ⟨y, _, rfl⟩
      exact ⟨δ • m.ψ y, Or.inr ⟨_, ⟨y, trivial, rfl⟩, rfl⟩, inv_smul_smul δ _⟩) hX'
    refine ⟨δ⁻¹ * γ, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    exact hsub ⟨γ • b, Or.inl ⟨b, hb, rfl⟩, (mul_smul _ _ _).symm⟩
  · exact ⟨hs, ⟨Equiv.refl _, fun γ y => rfl, fun A => Iff.rfl, fun A => Iff.rfl⟩⟩
  · refine ⟨hs, ⟨Equiv.refl _, fun γ y => rfl, fun A => Iff.rfl, fun A => ?_⟩⟩
    show spn A ≠ ⊤ ↔ spn _ ≠ ⊤
    simp only [spn, iSup_image]
    exact Iff.rfl
  · refine ⟨hs, ⟨Equiv.refl _, fun γ y => rfl, fun A => ?_, fun A => Iff.rfl⟩⟩
    show spn A ≠ ⊤ ↔ spn _ ≠ ⊤
    simp only [spn, iSup_image]
    exact Iff.rfl
end IntegralDuality
end
