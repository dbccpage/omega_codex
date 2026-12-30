import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.TateModule.WeilRestriction
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.GroupObject
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.NeronModels.JacobianAffineNeighbourhoodHenselian

noncomputable section
namespace AbelianMotives.ClassicalResults₂.WeilRes
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ShtukaTheory.Abelian GoodReductionJacobian

theorem henselianLocalRing_powerSeries (L : Type) [Field L] : HenselianLocalRing (PowerSeries L) where
  is_henselian f hf a h₁ h₂ := by
    rw [PowerSeries.maximalIdeal_eq_span_X] at h₁ ⊢
    exact HenselianRing.is_henselian f hf a h₁ (h₂.map _)

theorem affine : StAffine := by
  classical
  intro L _ Y F
  have := henselianLocalRing_powerSeries L
  have : Smooth Y.X.hom := @smooth_of_grpObj L _ _ Y.X.hom _ Y.group _
  let ι : Spec (.of (PowerSeries L)) ⟶ Spec (.of L) := spec (PowerSeries.C : L →+* PowerSeries L)
  let c : Spec (.of L) ⟶ Spec (.of (PowerSeries L)) := spec (PowerSeries.constantCoeff : PowerSeries L →+* L)
  have hc : c ≫ ι = 𝟙 _ := by
    rw [← Spec.map_comp, ← Spec.map_id]
    rfl
  let s : Y.X.left ⟶ pullback Y.X.hom ι :=
    pullback.lift (𝟙 _) (Y.X.hom ≫ c) (by rw [Category.id_comp, Category.assoc, hc]; exact (Category.comp_id _).symm)
  have hs : s ≫ pullback.fst _ _ = 𝟙 _ := pullback.lift_fst _ _ _
  have : IsAffineHom (s ≫ pullback.fst _ _) := by
    rw [hs]
    infer_instance
  have : IsAffineHom s := IsAffineHom.of_comp s (pullback.fst _ _)
  obtain ⟨U, hU, h⟩ := RelativeGroupLaw.exists_isAffineOpen_forall_mem_of_smooth_of_henselianLocalRing
    (g := pullback.snd Y.X.hom ι)
    (RelativeGroupLaw.baseChange ι (@relativeGroupLawOfGrpObj L _ _ Y.X.hom Y.group)) (F.image s)
  exact ⟨s ⁻¹ᵁ U, hU.preimage s, fun x hx => h _ (Finset.mem_image_of_mem _ hx)⟩

end AbelianMotives.ClassicalResults₂.WeilRes
