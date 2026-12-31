import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.NeronOggShafarevich.StepStatements
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.BaseChange
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.GroupLaws
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.JacobianExistenceOfFiniteBySections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveEmbeddings.FiniteIsomorphismInvariance
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveEmbeddings.FinitePullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModulePullback.TensorPower

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂
open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry MonObj GoodReductionJacobian MainClauses.AbelianCuspForms

namespace Ample

theorem inv_comp_eq_zero_iff {X : Scheme.{0}} {M N P : X.Modules} (e : M ≅ N) (g : M ⟶ P) : e.inv ≫ g = 0 ↔ g = 0 :=
  Preadditive.IsIso.comp_left_eq_zero _ _

theorem pullbackSection_eq_zero_iff {X X' : Scheme.{0}} (F : X' ⟶ X) {M : X.Modules} (s : 𝟙_ X.Modules ⟶ M) :
    Scheme.Modules.pullbackSection F s = 0 ↔ (Scheme.Modules.pullback F).map s = 0 :=
  inv_comp_eq_zero_iff (Scheme.Modules.pullbackUnitIso F) ((Scheme.Modules.pullback F).map s)

theorem pullbackSection_comp_eq_zero_iff {X X' X'' : Scheme.{0}} (G : X'' ⟶ X') (F : X' ⟶ X) {M : X.Modules} (s : 𝟙_ X.Modules ⟶ M) :
    Scheme.Modules.pullbackSection G (Scheme.Modules.pullbackSection F s) = 0 ↔ Scheme.Modules.pullbackSection (G ≫ F) s = 0 := by
  rw [pullbackSection_eq_zero_iff, pullbackSection_eq_zero_iff]
  have h1 : (Scheme.Modules.pullback G).map (Scheme.Modules.pullbackSection F s) = 0 ↔
      (Scheme.Modules.pullback G).map ((Scheme.Modules.pullback F).map s) = 0 :=
    (Eq.congr_left ((Scheme.Modules.pullback G).map_comp (Scheme.Modules.pullbackUnitIso F).inv ((Scheme.Modules.pullback F).map s))).trans
      (inv_comp_eq_zero_iff ((Scheme.Modules.pullback G).mapIso (Scheme.Modules.pullbackUnitIso F)) _)
  have h2 := (Scheme.Modules.pullbackComp G F).hom.naturality s
  exact h1.trans ((Preadditive.IsIso.comp_right_eq_zero ((Scheme.Modules.pullback F ⋙ Scheme.Modules.pullback G).map s)
    ((Scheme.Modules.pullbackComp G F).hom.app M)).symm.trans ((Eq.congr_left h2).trans (Preadditive.IsIso.comp_left_eq_zero _ _)))

theorem cube (k : Type) [Field k] [IsAlgClosed k] {X : Scheme.{0}} (t : X ⟶ Spec (.of k)) [GrpObj (Over.mk t)] [IsCommMonObj (Over.mk t)]
    (hA : AbelianSchemePropertyBundle k t) (L : X.Modules) (hL : L.IsInvertible) (θ : 𝟙_ X.Modules ⟶ L) (U : X.Opens) (hU : IsAffineOpen U)
    (he : (1 : Over.mk (𝟙 (Spec (.of k))) ⟶ Over.mk t).left (IsLocalRing.closedPoint k) ∈ U)
    (hθ : ∀ z : Spec (.of k) ⟶ X, Scheme.Modules.pullbackSection z θ = 0 ↔ z (IsLocalRing.closedPoint k) ∉ U) :
    (L.tensorPow 3).FiniteBySections t := by
  have : IsProper t := hA.proper
  have : IsIntegral X := hA.isIntegral_of_field
  have : GeometricallyIntegral t := hA.geometricallyIntegral
  have hgc : GeometricallyConnected t :=
    FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_isInvertible_finiteBySections.AbelianVarietyFiniteBySections.geometricallyConnected_of_geometricallyIntegral t
  have h0 : θ ≠ 0 := by
    rintro rfl
    exact (hθ _).1 ((pullbackSection_eq_zero_iff _ _).2 (Functor.map_zero _ _ _)) he
  have hfin := Scheme.finite_setOf_forall_mem_iff_mul_mem_of_isClosed_of_compl_subset_of_isAffineOpen k t
    ((U : Set X)ᶜ) U.isOpen.isClosed_compl U hU (by rw [compl_compl]) (fun h => h he)
  have hsq := fun x y => Scheme.Modules.forall_nonempty_pullback_translate_tensor_iso k t hA.smooth hA.proper hgc L hL x y
  obtain ⟨N, σ, W, hW, hframe⟩ := Scheme.Modules.exists_isFrameOn_tensorPow_three_of_forall_nonempty_pullback_tensor_iso k t L hL hsq θ h0
  obtain ⟨𝔓, -, -⟩ := Scheme.Modules.exists_projPresentation_of_iSup_eq_top t (L.tensorPow 3) N σ W hW (fun i V hV => hframe i le_top hV)
  exact ⟨N, 𝔓, Scheme.Modules.ProjPresentation.isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff k t L hL hsq θ
    (hfin.subset fun x hx z => (iff_congr (hθ z.left) (hθ (z * x).left)).1 (hx z)) 𝔓⟩

end Ample

theorem ample : LAmple := by
  intro K _ A
  have := A.smooth
  have : IsIntegral A.X.left := (to_bundle.1 K A).1.isIntegral_of_field
  let o : Spec (.of K) ⟶ A.X.left := (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.X).left
  obtain ⟨_, ⟨U, hU, rfl⟩, heU, -⟩ := A.X.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (o (IsLocalRing.closedPoint K))) isOpen_univ
  obtain ⟨L, hL, θ, hθ⟩ := Scheme.Modules.exists_isInvertible_pullbackSection_eq_zero_iff_notMem_of_isAffineOpen K A.X.hom U hU
  refine ⟨L.tensorPow 3, hL.tensorPow 3, fun k _ _ ψ Y f' c hc => ?_⟩
  obtain ⟨B, pr, hB, -⟩ := base_change.1 K k ψ A.X
  have : IsAffineHom pr := MorphismProperty.of_isPullback (P := @IsAffineHom) hB.isPullback.flip inferInstance
  let o' : Spec (.of k) ⟶ B.X.left := (1 : Over.mk (𝟙 (Spec (.of k))) ⟶ B.X).left
  have ho : Spec.map (CommRingCat.ofHom ψ) ≫ o = o' ≫ pr :=
    hB.one_left (Over.mk (𝟙 _)) (Over.mk (𝟙 _)) (Spec.map (CommRingCat.ofHom ψ)) ((Category.comp_id _).trans (Category.id_comp _).symm)
  have he : o' (IsLocalRing.closedPoint k) ∈ pr ⁻¹ᵁ U := by
    have h1 : pr (o' (IsLocalRing.closedPoint k)) = o (IsLocalRing.closedPoint K) :=
      ((Scheme.Hom.comp_apply o' pr _).symm.trans (congrArg (fun g : Spec (.of k) ⟶ A.X.left => g (IsLocalRing.closedPoint k)) ho.symm)).trans
        ((Scheme.Hom.comp_apply _ o _).trans (congrArg o (Subsingleton.elim (α := PrimeSpectrum K) _ _)))
    exact pr.mem_preimage.2 ((congrArg (· ∈ U) h1).mpr heU)
  have h3 := @Ample.cube k _ _ _ B.X.hom B.grp (isCommMonObj_of_isProper_of_geometricallyIntegral B.X) (to_bundle.1 k B).1 _ (hL.pullback pr)
    (Scheme.Modules.pullbackSection pr θ) (pr ⁻¹ᵁ U) (hU.preimage pr) he
    (fun z => ((Ample.pullbackSection_comp_eq_zero_iff z pr θ).trans (hθ k _)).trans
      (not_congr ((congrArg (· ∈ U) (Scheme.Hom.comp_apply z pr _)).to_iff.trans pr.mem_preimage.symm)))
  obtain ⟨e⟩ := Scheme.Modules.nonempty_pullback_tensorPow_iso pr L 3
  let i := hc.isoIsPullback _ _ hB.isPullback
  have h4 := ((h3.of_iso e.symm).pullback_of_isFinite i.hom).of_iso ((Scheme.Modules.pullbackComp i.hom pr).app (L.tensorPow 3))
  rwa [hc.isoIsPullback_hom_fst, hc.isoIsPullback_hom_snd] at h4

end AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂
