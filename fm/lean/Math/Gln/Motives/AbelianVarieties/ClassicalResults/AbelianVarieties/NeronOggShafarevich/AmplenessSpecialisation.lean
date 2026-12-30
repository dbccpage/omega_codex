import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.NeronOggShafarevich.StepStatements
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.PolarisationTypeSpecialisation
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.LineBundleSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ProjectiveEmbedding.CubeFiniteBySections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveEmbeddings.FinitePullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModulePullback.TensorPowerMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.JacobianExtensionOverDiscreteValuationRing

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian MainClauses.AbelianCuspForms
open VersalFamily (Fibre sp)

namespace Special
variable {R : Type} [CommRing R] {𝒜 : AbelianScheme R} {𝓜 : 𝒜.X.left.Modules}

theorem nonempty_fibre (𝒜 : AbelianScheme R) {k : Type} [Field k] (ψ : R →+* k) : Nonempty (Fibre 𝒜 ψ) :=
  let ⟨B, pr, h, _⟩ := base_change.1 R k ψ 𝒜.X; ⟨⟨B, pr, h⟩⟩

theorem geomAmple (h : ∀ (k : Type) [Field k] [IsAlgClosed k] (ψ : R →+* k) (F : Fibre 𝒜 ψ), (F.pull 𝓜).FiniteBySections F.B.X.hom) :
    GeomAmple 𝒜.X.hom 𝓜 := by
  intro k _ _ ψ Y f c hc
  obtain ⟨F⟩ := nonempty_fibre 𝒜 ψ
  rw [← hc.isoIsPullback_hom_snd _ _ F.isBase.isPullback]
  exact ((h k ψ F).pullback_of_isFinite _).of_iso ((Scheme.Modules.pullbackComp _ F.pr).app 𝓜 ≪≫
    (Scheme.Modules.pullbackCongr (hc.isoIsPullback_hom_fst _ _ F.isBase.isPullback)).app 𝓜)

theorem cube [IsNoetherianRing R] [IsDomain R] [IsLocalRing R] (h𝓜 : 𝓜.IsInvertible) {Ω : Type} [Field Ω] [IsAlgClosed Ω] {φ : R →+* Ω}
    (hφ : Function.Injective φ) (F : Fibre 𝒜 φ) (h : (F.pull 𝓜).FiniteBySections F.B.X.hom) : GeomAmple 𝒜.X.hom (𝓜.tensorPow 3) := by
  refine geomAmple fun k _ _ ψ F' => ?_
  obtain ⟨hB, hc, -⟩ := to_bundle.1 Ω F.B
  obtain ⟨hB', hc', -⟩ := to_bundle.1 k F'.B
  have hi : (F.pull 𝓜).IsInvertible := h𝓜.pullback F.pr
  have hi' : (F'.pull 𝓜).IsInvertible := h𝓜.pullback F'.pr
  obtain ⟨𝒦⟩ := CanonicalLifts₂.SExtendAux.cover F.B
  obtain ⟨𝒦'⟩ := CanonicalLifts₂.SExtendAux.cover F'.B
  obtain ⟨χ, hχ⟩ := CanonicalLifts₂.SExtendAux.euler h𝓜
  obtain ⟨hK, hpos⟩ := PSections.finite_and_pos F.B (F.pull 𝓜) ⟨hi, h⟩
  have h1 : ((h0 F.B (F.pull 𝓜) : ℕ) : ℤ) = _ :=
    OModulePresheaf.finrank_sections_eq_eulerChar_of_iso_of_forall_subsingleton_HSucc F.B.X.hom _ _ (Iso.refl (F.pull 𝓜)) 𝒦
      (Polarisation.subsingleton_HSucc_of_iso_tensorPow_of_finite_kernelPts_of_finrank_pos Ω _ (law F.B.X) hc hB _ hi hK hpos 1 one_pos _
        (F.pull 𝓜).tensorPowOneIso.symm 𝒦)
  have hpos' : 0 < h0 F'.B (F'.pull 𝓜) := by
    rw [VersalFamily.FramedAbelianSchemeFibres.h0_eq F' 𝓜 h𝓜]
    exact (bundle_of 𝒜.X).geomFibreH0Finrank_pos_of_pos_of_injective_of_isDomain (law 𝒜.X) 𝓜 h𝓜 Ω φ hφ
      (by rwa [← VersalFamily.FramedAbelianSchemeFibres.h0_eq F 𝓜 h𝓜]) k ψ
  obtain ⟨e⟩ := Scheme.Modules.nonempty_pullback_tensorPow_iso_monoidalV2 F'.pr 𝓜 3
  exact Polarisation.finiteBySections_of_iso_tensorPow_three_of_finite_kernelPts_of_finrank_pos k _ (law F'.B.X) hc' hB' _ hi'
    (FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_isClosedImmersion_isFinite_forall_iff_isInStabilizer_of_eulerChar_ne_zero.kernelPts_finite_of_eulerChar_ne_zero
      k _ hB' _ hi' 𝒦' (by rw [hχ, ← hχ Ω φ F 𝒦, ← h1]; exact_mod_cast hpos.ne')) hpos' _ e

open MonoidalCategory in
theorem tensorPow_iso {X : Scheme.{0}} {M N : X.Modules} (e : M ≅ N) : ∀ n, Nonempty (M.tensorPow n ≅ N.tensorPow n)
  | 0 => ⟨Iso.refl _⟩
  | n + 1 => (tensorPow_iso e n).map fun j => tensorIso j e

end Special

theorem special : LSpecial := by
  intro R K _ _ _ _ _ _ A 𝒜 p 𝓛 hp h𝓛 hA
  have sq := hp.isPullback
  obtain ⟨𝓜, h𝓜, ⟨e⟩⟩ :=
    AbelianSchemePropertyBundle.exists_isInvertible_pullback_iso_of_isDiscreteValuationRing R K _ (bundle_of 𝒜.X) _ p sq 𝓛 h𝓛
  let ι := algebraMap K (AlgebraicClosure K)
  obtain ⟨F⟩ := Special.nonempty_fibre 𝒜 (ι.comp (algebraMap R K))
  have big : IsPullback F.pr F.B.X.hom 𝒜.X.hom (sp ι ≫ sp (algebraMap R K)) := by
    rw [← Spec.map_comp]
    exact F.isBase.isPullback
  have hc := big.of_right' sq
  refine ⟨_, h𝓜.tensorPow_monoidalV2 3, Special.cube h𝓜 (ι.injective.comp (IsFractionRing.injective R K)) F
    ((hA _ ι _ _ _ hc).of_iso ((Scheme.Modules.pullback _).mapIso e.symm ≪≫ (Scheme.Modules.pullbackComp _ p).app 𝓜 ≪≫
      (Scheme.Modules.pullbackCongr (sq.lift_fst _ _ _)).app 𝓜)), ?_⟩
  obtain ⟨i⟩ := Scheme.Modules.nonempty_pullback_tensorPow_iso_monoidalV2 p 𝓜 3
  exact (Special.tensorPow_iso e 3).map fun j => i ≪≫ j

end AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂
