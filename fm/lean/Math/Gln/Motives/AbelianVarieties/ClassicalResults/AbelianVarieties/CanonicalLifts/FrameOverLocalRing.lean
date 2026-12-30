import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.AbelianSchemeFibres
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.PolarisationKernel
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Lefschetz
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamilySchemes.AbelianSchemesOpen
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ThetaGroup.LocalThetaStructureOfSymmetric
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.TensorPowerVanishingAndRank
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.VeryAmpleVanishing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.KernelIffTorsion
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisationKernel.FiniteOfTrivial
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.EulerCharacteristic.SectionsRankOfVanishing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CohomologyBaseChange.VanishingDescendsFieldExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.OrderedAffineCover.ExistsOfCompact
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.TransportIso
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentCohomology.GlobalSectionsBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentCohomology.ProjectiveSectionsOfVanishing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.JacobianVeryAmpleOfGeometricFibres
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannRoch.JacobianEulerCharacteristicOfTrivialKernel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianCommutativity
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianPullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.JacobianSectionBasisPullback

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalLifts₂
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory NeronModelInfra GoodReductionJacobian
open MainClauses.AbelianCuspForms (AbelianScheme law homAsPoint h0)
open VersalFamily (AV Fibre Framed sp toAbelianScheme)

namespace SFrameAux

section
variable {k : Type} [Field k] [IsAlgClosed k] {B : AV k} {𝓛 : B.X.left.Modules}

theorem cube_veryAmple (h : Cube B 𝓛) (h2 : (2 : k) ≠ 0) : 𝓛.ClosedImmersionBySections B.X.hom := by
  obtain ⟨𝓜, i, K, p, ⟨e⟩⟩ := h
  obtain ⟨b, c, -⟩ := MainClauses.AbelianCuspForms.to_bundle.1 k B
  exact VersalFamily.lefschetz_three k h2 _ _ c b 𝓜 i K p 3 le_rfl 𝓛 e

theorem cube_h0 (h : Cube B 𝓛) (g : ℕ) [SmoothOfRelativeDimension g B.X.hom] : h0 B 𝓛 = 3 ^ g := by
  obtain ⟨𝓜, i, K, p, ⟨e⟩⟩ := h
  obtain ⟨b, c, -⟩ := MainClauses.AbelianCuspForms.to_bundle.1 k B
  have fin := Polarisation.kernelPts_finite_of_kernelTrivial k _ _ 𝓜 i K
  have key := Polarisation.subsingleton_HSucc_and_finrank_eq_pow_mul_of_iso_tensorPow
    k _ _ c b g 𝓜 i fin p
  have : CompactSpace B.X.left := QuasiCompact.compactSpace_of_compactSpace B.X.hom
  obtain ⟨𝒦⟩ := Scheme.OrderedAffineCover.nonempty_of_compactSpace B.X.left
  have eu : (h0 B 𝓜 : ℤ) = _ := OModulePresheaf.finrank_sections_eq_eulerChar_of_iso_of_forall_subsingleton_HSucc B.X.hom 𝓜 𝓜
    (Iso.refl _) 𝒦 ((key 1 one_pos 𝓜 𝓜.tensorPowOneIso.symm).1 𝒦)
  have sq := b.eulerChar_sq_eq_one_of_kernelTrivial k _ _ 𝒦 𝓜 i K
  rw [← eu] at sq
  have one : h0 B 𝓜 = 1 := (pow_eq_one_iff_of_nonneg (Nat.zero_le _) two_ne_zero).1 (by exact_mod_cast sq)
  have : h0 B 𝓛 = 3 ^ g * h0 B 𝓜 := (key 3 three_pos 𝓛 e).2
  rw [this, one, mul_one]

open MonObj in
theorem cube_kernel (h : Cube B 𝓛) (hi : Scheme.Modules.IsInvertible 𝓛) (x : B.Pt)
    (hx : Nonempty ((Scheme.Modules.pullback (RiemannForm.translation B.X.hom (law B.X) (homAsPoint x))).obj 𝓛 ≅ 𝓛)) : x ^ 3 = 1 := by
  obtain ⟨𝓜, i, K, -, ⟨e⟩⟩ := h
  obtain ⟨b, c, -⟩ := MainClauses.AbelianCuspForms.to_bundle.1 k B
  have m := (Polarisation.memKernel_iff_nonempty_pullback_translation_iso_of_isAlgClosed k B.X.hom (law B.X) c 𝓛 hi
    (RelativeGroupLaw.AlgPoints.ofPoint (homAsPoint x))).2 hx
  have := (Polarisation.memKernel_iff_nsmul_add_eq_one_of_kernelTrivial B.X.hom (law B.X) c b 𝓜 i K 3 0
    (by norm_num) 𝓛 (e ≪≫ (ρ_ (𝓜.tensorPow 3)).symm) k _ _).1 m
  exact MainClauses.AbelianCuspForms.toPt_injective ((MainClauses.AbelianCuspForms.toPt_pow x 3).trans this)
end

variable {R : Type} [CommRing R] {𝒜 : AbelianScheme R} {𝓛 : 𝒜.X.left.Modules}

theorem nonempty_fibre {k : Type} [Field k] (ψ : R →+* k) : Nonempty (Fibre 𝒜 ψ) :=
  let ⟨B, pr, h, _⟩ := MainClauses.AbelianCuspForms.base_change.1 R k ψ 𝒜.X; ⟨⟨B, pr, h⟩⟩

theorem veryAmple_of_isPullback {k : Type} [Field k] {ψ : R →+* k} (F : Fibre 𝒜 ψ) (h : (F.pull 𝓛).ClosedImmersionBySections F.B.X.hom)
    {A : Scheme.{0}} {f : A ⟶ Spec (.of k)} {q : A ⟶ 𝒜.X.left} (hq : IsPullback q f 𝒜.X.hom (sp ψ)) {𝓝 : A.Modules}
    (e : (Scheme.Modules.pullback q).obj 𝓛 ≅ 𝓝) : 𝓝.ClosedImmersionBySections f := by
  let j := hq.isoIsPullback _ _ F.isBase.isPullback
  have sq : IsPullback j.hom f F.B.X.hom (Spec.map (CommRingCat.ofHom (RingHom.id k))) := by
    have : IsIso (Spec.map (CommRingCat.ofHom (RingHom.id k))) := by simp only [CommRingCat.ofHom_id, Spec.map_id]; infer_instance
    exact IsPullback.of_horiz_isIso ⟨by simp [j]⟩
  obtain ⟨n, 𝔓, c⟩ := h.pullback_of_isPullback _ j.hom sq
  obtain ⟨𝔔, t, -⟩ := 𝔓.exists_of_iso ((Scheme.Modules.pullbackComp j.hom F.pr).app 𝓛 ≪≫
    (Scheme.Modules.pullbackCongr (hq.isoIsPullback_hom_fst _ _ F.isBase.isPullback)).app 𝓛 ≪≫ e)
  exact ⟨n, 𝔔, t ▸ c⟩

theorem veryAmple [IsNoetherianRing R] (hi : Scheme.Modules.IsInvertible 𝓛)
    (h : ∀ (k : Type) [Field k] [IsAlgClosed k] (ψ : R →+* k) (F : Fibre 𝒜 ψ), (F.pull 𝓛).ClosedImmersionBySections F.B.X.hom) :
    𝓛.ClosedImmersionBySections 𝒜.X.hom := by
  have b := MainClauses.AbelianCuspForms.to_bundle.2 R 𝒜
  have hN := Scheme.Modules.finite_projective_sections_and_baseChange_of_vanishing
    𝒜.X.hom 𝓛 hi.1 fun K _ _ => by
      have s := IsPullback.of_hasPullback 𝒜.X.hom (Scheme.TwoAffineOpenCover.specMap R K)
      have b₁ := b.of_isPullback s
      have := b₁.proper
      have s' := IsPullback.of_hasPullback (pullback.snd 𝒜.X.hom (Scheme.TwoAffineOpenCover.specMap R K))
        (Scheme.TwoAffineOpenCover.specMap K (AlgebraicClosure K))
      have := QuasiCompact.compactSpace_of_compactSpace (pullback.snd 𝒜.X.hom (Scheme.TwoAffineOpenCover.specMap R K))
      obtain ⟨𝒲⟩ := Scheme.OrderedAffineCover.nonempty_of_compactSpace (pullback 𝒜.X.hom (Scheme.TwoAffineOpenCover.specMap R K))
      obtain ⟨F⟩ := nonempty_fibre (𝒜 := 𝒜) ((algebraMap K (AlgebraicClosure K)).comp (algebraMap R K))
      have t := s'.paste_horiz s
      rw [← Spec.map_comp] at t
      exact ⟨𝒲, OModulePresheaf.subsingleton_HSucc_of_forall_subsingleton_HSucc_baseChange_of_field _ 𝒲 _ (hi.pullback _).1
        (AlgebraicClosure K) (Polarisation.subsingleton_HSucc_of_closedImmersionBySections_of_isAlgClosed _ _
          (((law 𝒜.X).baseChange _).baseChange _) (b₁.of_isPullback s') _ ((hi.pullback _).pullback _)
          (veryAmple_of_isPullback F (h _ _ F) t ((Scheme.Modules.pullbackComp _ _).app 𝓛).symm) _)⟩
  refine b.closedImmersionBySections_of_forall_geometricFibre_of_finite_of_forall_isPullback _ hi (fun k _ _ ψ => ?_) ?_
    fun S _ φ A f q hq => Scheme.Modules.exists_linearEquiv_tensorProduct_sections_pullback_of_isPullback _ _ hN.2 S φ A f q hq
  · obtain ⟨F⟩ := nonempty_fibre (𝒜 := 𝒜) ψ
    exact veryAmple_of_isPullback F (h _ _ F) (IsPullback.of_hasPullback _ _) (Iso.refl _)
  · rw [show 𝒜.X.hom.appTop = 𝒜.X.hom.appLE ⊤ ⊤ le_top from Scheme.Hom.app_eq_appLE 𝒜.X.hom]
    exact hN.1

theorem exists_basis [IsLocalRing R] (hi : Scheme.Modules.IsInvertible 𝓛) (hv : 𝓛.ClosedImmersionBySections 𝒜.X.hom) :
    ∃ (m : ℕ) (σ : Fin m → Γ(𝓛, ⊤)), Scheme.Modules.IsSectionBasis 𝒜.X.hom 𝓛 σ := by
  have h := (AbelianSchemePropertyBundle.sections_finite_projective_basis_pullback_universe_zero (law 𝒜.X)
    (MainClauses.AbelianCuspForms.to_bundle.2 R 𝒜) 𝓛 hi hv).1
  rw [show 𝒜.X.hom.appTop = 𝒜.X.hom.appLE ⊤ ⊤ le_top from Scheme.Hom.app_eq_appLE 𝒜.X.hom] at h
  let _ : Module R Γ(𝓛, ⊤) := Module.compHom _ ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ 𝒜.X.hom.appLE ⊤ ⊤ le_top).hom
  obtain ⟨_, _⟩ := h
  have : Module.Free R Γ(𝓛, ⊤) := Module.free_of_flat_of_isLocalRing
  let b := Module.finBasis R Γ(𝓛, ⊤)
  refine ⟨_, b, ?_⟩
  have := b.equivFun.symm.bijective
  rw [show (b.equivFun.symm : _ → _) = fun c => ∑ i, c i • b i from funext b.equivFun_symm_apply] at this
  exact this

end SFrameAux
open SFrameAux SiegelFamily.AbelianSchemesOpenness

theorem sFrame : SFrame := by
  intro R _ _ _ 𝒜 𝓛 g N hN six sm hi h
  have b := MainClauses.AbelianCuspForms.to_bundle.2 R 𝒜
  have u : IsUnit (2 : R) ∧ IsUnit (3 : R) := IsUnit.mul_iff.1 (by rwa [show (2 * 3 : R) = 6 by norm_num])
  have hv := veryAmple hi fun k _ _ ψ F => cube_veryAmple (h k ψ F) (map_ofNat ψ 2 ▸ (u.1.map ψ).ne_zero)
  have rank (k : Type) [Field k] [IsAlgClosed k] (ψ : R →+* k) : Scheme.Modules.geomFibreH0Finrank 𝒜.X.hom 𝓛 k ψ = N + 1 := by
    obtain ⟨F⟩ := nonempty_fibre (𝒜 := 𝒜) ψ
    have : SmoothOfRelativeDimension g F.B.X.hom :=
      (smoothOfRelativeDimension_isStableUnderBaseChange g).of_isPullback F.isBase.isPullback sm
    rw [← VersalFamily.FramedAbelianSchemeFibres.h0_eq F 𝓛 hi, cube_h0 (h k ψ F) g, hN]
  obtain ⟨m, σ, hσ⟩ := exists_basis hi hv
  obtain rfl : m = N + 1 := ((AbelianSchemePropertyBundle.sections_finite_projective_basis_pullback_universe_zero (law 𝒜.X)
    b 𝓛 hi hv).2.2.2 σ hσ (AlgebraicClosure (IsLocalRing.ResidueField R)) (algebraMap _ _)).symm.trans (rank _ _)
  obtain ⟨𝔓, rfl, c⟩ := Scheme.Modules.exists_projPresentation_sigma_eq_isClosedImmersion_of_isSectionBasis _ 𝓛 hi hv σ hσ
  let Y : Framed g N R :=
    { A := 𝒜.X.left
      f := 𝒜.X.hom
      L := law 𝒜.X
      comm := b.isCommutative _
      bundle := b
      dim_fibre := fun s => SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_eq _ g s (b.connectedFibres s).nonempty
      P := fun _ => (law 𝒜.X).one _
      P_torsion := fun _ => nsmul_one _ _ _
      P_indep := fun _ _ _ _ _ _ _ => Subsingleton.elim _ _
      P_span := fun _ _ _ _ Q hQ => ⟨fun _ => 0, (finComb_zero _ _ _).trans (hQ.symm.trans (nsmul_one _ _ Q))⟩
      pol := 𝓛
      pol_isInvertible := hi
      pol_veryAmple := hv
      pol_finrank := rank
      frame := 𝔓
      frame_isClosedImmersion := c
      frame_basis := hσ }
  refine ⟨Y, Iso.refl _, ⟨by exact_mod_cast u.2, fun k _ _ ψ y hy => ?_⟩, ?_, ⟨(Scheme.Modules.pullbackId _).app 𝓛⟩⟩
  · obtain ⟨F⟩ := nonempty_fibre (𝒜 := 𝒜) ψ
    obtain ⟨e, he, hx⟩ := VersalFamily.LTypeAux.points F
    obtain ⟨x, rfl⟩ := he y
    exact ((hx x).2 3).2 (cube_kernel (h k ψ F) (hi.pullback _) x ((VersalFamily.FramedAbelianSchemeFibres.memKernel_iff F 𝓛 hi x _ (hx x).1).1 hy))
  · have hl : law (toAbelianScheme Y).X = law 𝒜.X := MainClauses.AbelianCuspForms.law_grpObjOverMk _
    refine MainClauses.AbelianCuspForms.isMonHom_of_points (X := (toAbelianScheme Y).X) (Y := 𝒜.X) _ fun T x y => MainClauses.AbelianCuspForms.toPt_injective ?_
    exact (congrArg homAsPoint (Category.comp_id _)).trans ((MainClauses.AbelianCuspForms.toPt_mul (X := (toAbelianScheme Y).X) x y).trans
      ((congrArg (fun L => L.mul T.hom (homAsPoint x) (homAsPoint y)) hl).trans (congrArg₂ (fun a b : T ⟶ 𝒜.X =>
        (law 𝒜.X).mul T.hom (homAsPoint a) (homAsPoint b)) (Category.comp_id x).symm (Category.comp_id y).symm)))

end AbelianMotives.ClassicalResults₂.CanonicalLifts₂
