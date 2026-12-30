import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Statements
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.BaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisationKernel.MemBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisationKernel.MemIffTranslationIsoAlgClosed
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveEmbeddings.ClosedImmersionBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.FibreSections.BaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.FibreSections.OverField
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianKrullRelativeDimensionOfFibreDimension

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.VersalFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj NeronModelInfra GoodReductionJacobian
open MainClauses.AbelianCuspForms (AbelianScheme IsBaseChange Ample law homAsPoint specAlong)

namespace FramedAbelianSchemeFibres

theorem memKernel_congr {S R : Type} [CommRing S] [CommRing R] {A : Scheme.{0}} (f : A ⟶ Spec (.of S)) (L : RelativeGroupLaw S f) (𝓛 : A.Modules)
    {t t' : Spec (.of R) ⟶ Spec (.of S)} (y : SchemeHomOver t f) (y' : SchemeHomOver t' f) (h : y.1 = y'.1) :
    Polarisation.MemKernel f L 𝓛 t y ↔ Polarisation.MemKernel f L 𝓛 t' y' := by
  obtain rfl : t = t' := by rw [← y.2, h, y'.2]
  obtain rfl : y = y' := Subtype.ext h
  rfl

variable {S k : Type} [CommRing S] [Field k] {𝒳 : AbelianScheme S} {φ : S →+* k} (F : Fibre 𝒳 φ)

theorem memKernel_iff [IsAlgClosed k] (𝓛 : 𝒳.X.left.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (x : F.B.Pt)
    (y : SchemeHomOver (sp φ) 𝒳.X.hom) (h : y.1 = F.pt x) : Polarisation.MemKernel 𝒳.X.hom (law 𝒳.X) 𝓛 (sp φ) y ↔
      Nonempty ((Scheme.Modules.pullback (RiemannForm.translation F.B.X.hom (law F.B.X) (homAsPoint x))).obj (F.pull 𝓛) ≅ F.pull 𝓛) := by
  have h1 := Polarisation.memKernel_iff_memKernel_comp_of_isPullback φ F.isBase.isPullback (law 𝒳.X) (law F.B.X) (fun {T} t P Q => by
    obtain ⟨a, rfl⟩ := MainClauses.AbelianCuspForms.toPt_surjective (T := Over.mk t) P
    obtain ⟨b, rfl⟩ := MainClauses.AbelianCuspForms.toPt_surjective (T := Over.mk t) Q
    exact (F.isBase.mul (Over.mk t) a b (F.isBase.down a) (F.isBase.down b) rfl rfl).symm) 𝓛 h𝓛 (F.pull 𝓛) (Iso.refl _) _ (homAsPoint x)
  have h2 := Polarisation.memKernel_iff_nonempty_pullback_translation_iso_of_isAlgClosed k F.B.X.hom (law F.B.X)
    (MainClauses.AbelianCuspForms.to_bundle.1 k F.B).2.1 (F.pull 𝓛) (h𝓛.pullback F.pr) (RelativeGroupLaw.AlgPoints.ofPoint (homAsPoint x))
  exact (memKernel_congr _ _ _ _ _ h).trans (h1.symm.trans h2)

theorem h0_eq (𝓛 : 𝒳.X.left.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) :
    MainClauses.AbelianCuspForms.h0 F.B (F.pull 𝓛) = Scheme.Modules.geomFibreH0Finrank 𝒳.X.hom 𝓛 k φ :=
  (Scheme.Modules.geomFibreH0Finrank_id_eq_finrank_sections k F.B.X.hom (F.pull 𝓛) (h𝓛.pullback F.pr)).symm.trans
    (Scheme.Modules.geomFibreH0Finrank_eq_of_isPullback φ 𝒳.X.hom F.B.X.hom F.pr F.isBase.isPullback 𝓛 (F.pull 𝓛) (Iso.refl _) k (RingHom.id k))

end FramedAbelianSchemeFibres

theorem abelianScheme_fibre_properties : AbelianSchemeFibreProperties := by
  intro g N S _ X
  have hl : law (toAbelianScheme X).X = X.L := MainClauses.AbelianCuspForms.law_grpObjOverMk X.L
  refine ⟨X.L.isCommMonObj_grpObjOverMk_iff_mul_comm.2 X.comm, hl, fun k _ φ => ⟨?_, fun F => ?_⟩⟩
  · obtain ⟨B, pr, h, -⟩ := MainClauses.AbelianCuspForms.base_change.1 S k φ (toAbelianScheme X).X
    exact ⟨⟨B, pr, h⟩⟩
  have hs := X.bundle.smooth
  have hv : (F.pull X.pol).ClosedImmersionBySections F.B.X.hom := X.pol_veryAmple.pullback_of_isPullback φ F.pr F.isBase.isPullback
  refine ⟨(smoothOfRelativeDimension_isStableUnderBaseChange g).of_isPullback F.isBase.isPullback
    (X.L.smoothOfRelativeDimension_of_forall_topologicalKrullDim_eq g X.dim_fibre), ⟨X.pol_isInvertible.pullback F.pr, ?_⟩, hv, fun _ =>
    ⟨(FramedAbelianSchemeFibres.h0_eq F X.pol X.pol_isInvertible).trans (X.pol_finrank k φ), fun x y h => ?_⟩⟩
  · obtain ⟨n, 𝔓, h⟩ := hv
    exact ⟨n, 𝔓, inferInstance⟩
  · rw [← hl]
    exact FramedAbelianSchemeFibres.memKernel_iff F X.pol X.pol_isInvertible x y h

end AbelianMotives.ClassicalResults₂.VersalFamily
