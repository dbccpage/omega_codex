import Gln.Results.Clauses.AbelianVarieties.Statements.SubgroupSteps
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.GroupLaws
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisationKernel.FiniteOfFiniteBySections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.TensorPowerVanishing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.TensorPowerVanishingAndRank
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisationKernel.MemIffTranslateIso
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.EulerCharacteristic.SectionsRankOfVanishing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PicZero.TorsionNontrivialOnSubvariety
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.OrderedAffineCover.ExistsOfCompactSmall
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.FibreSections.OverField
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveEmbeddings.FiniteIsomorphismInvariance
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.EndomorphismDegree.JacobianMultiplicationDegreeInvertible
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveEmbeddings.FiniteTensor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.Pullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.ExistsFrame
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.TensorMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.TensorPowerMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.ExistsFrameMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheaf.FunctionFieldPresentation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.TensorSectionsMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannRoch.JacobianEulerCharacteristicSquareStabilizerRank
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.JacobianStabilizerFiniteOfEulerCharacteristic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry MonObj NeronModelInfra GoodReductionJacobian

namespace PSections

theorem locallyIsoOver_pullback {X T : Scheme.{0}} {q : X ⟶ T} (u : X ⟶ X) (hu : u ≫ q = q) {M M' : X.Modules} (h : Scheme.Modules.LocallyIsoOver q M M') :
    Scheme.Modules.LocallyIsoOver q ((Scheme.Modules.pullback u).obj M) ((Scheme.Modules.pullback u).obj M') := by
  intro τ
  obtain ⟨U, hτ, ⟨e⟩⟩ := h τ
  have hle : q ⁻¹ᵁ U ≤ u ⁻¹ᵁ (q ⁻¹ᵁ U) := by rw [← Scheme.Hom.comp_preimage, hu]
  have hv : u.resLE (q ⁻¹ᵁ U) (q ⁻¹ᵁ U) hle ≫ (q ⁻¹ᵁ U).ι = (q ⁻¹ᵁ U).ι ≫ u := Scheme.Hom.resLE_comp_ι u hle
  let j := fun N : X.Modules => (Scheme.Modules.pullbackComp (q ⁻¹ᵁ U).ι u).app N ≪≫ (Scheme.Modules.pullbackCongr hv.symm).app N ≪≫
    ((Scheme.Modules.pullbackComp (u.resLE (q ⁻¹ᵁ U) (q ⁻¹ᵁ U) hle) (q ⁻¹ᵁ U).ι).app N).symm
  exact ⟨U, hτ, ⟨j M ≪≫ (Scheme.Modules.pullback (u.resLE (q ⁻¹ᵁ U) (q ⁻¹ᵁ U) hle)).mapIso e ≪≫ (j M').symm⟩⟩

section
variable {R : Type} [CommRing R] {T X : Over (Spec (.of R))} [GrpObj X] (𝓛 : X.left.Modules)

theorem translate_mul (z x : T ⟶ X) (h : (law X).IsInStabilizer 𝓛 T.hom (homAsPoint x)) :
    Scheme.Modules.LocallyIsoOver (pullback.snd X.hom T.hom) ((Scheme.Modules.pullback ((law X).mulRight T.hom (homAsPoint (z * x)))).obj 𝓛)
      ((Scheme.Modules.pullback ((law X).mulRight T.hom (homAsPoint z))).obj 𝓛) := by
  let P : Over (Spec (.of R)) := Over.mk (pullback.snd X.hom T.hom ≫ T.hom)
  let a : P ⟶ X := Over.homMk (pullback.fst X.hom T.hom) pullback.condition
  let b : P ⟶ T := Over.homMk (pullback.snd X.hom T.hom) rfl
  have hm : ∀ w : T ⟶ X, (law X).mulRight T.hom (homAsPoint w) = (a * (b ≫ w)).left := fun w => rfl
  let u₀ : pullback X.hom T.hom ⟶ pullback X.hom T.hom := pullback.lift (a * (b ≫ z)).left (pullback.snd X.hom T.hom) (Over.w (a * (b ≫ z)))
  have h1 : u₀ ≫ pullback.fst X.hom T.hom = (a * (b ≫ z)).left := pullback.lift_fst _ _ _
  have h2 : u₀ ≫ pullback.snd X.hom T.hom = pullback.snd X.hom T.hom := pullback.lift_snd _ _ _
  let u : P ⟶ P := Over.homMk u₀ ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ T.hom) h2))
  have ha : u ≫ a = a * (b ≫ z) := Over.OverMorphism.ext h1
  have hb : u ≫ b = b := Over.OverMorphism.ext h2
  have h3 : u ≫ (a * (b ≫ x)) = a * (b ≫ (z * x)) := by
    rw [MonObj.comp_mul, ha, ← Category.assoc, hb, MonObj.comp_mul, _root_.mul_assoc]
  have h4 : u₀ ≫ (law X).mulRight T.hom (homAsPoint x) = (law X).mulRight T.hom (homAsPoint (z * x)) := by
    rw [hm, hm, ← h3]; rfl
  have h5 : u₀ ≫ pullback.fst X.hom T.hom = (law X).mulRight T.hom (homAsPoint z) := h1.trans (hm z).symm
  exact ((Scheme.Modules.LocallyIsoOver.of_iso _ ((Scheme.Modules.pullbackComp _ _).app 𝓛 ≪≫ (Scheme.Modules.pullbackCongr h4).app 𝓛).symm).trans
    (locallyIsoOver_pullback u₀ h2 h)).trans
    (Scheme.Modules.LocallyIsoOver.of_iso _ ((Scheme.Modules.pullbackComp _ _).app 𝓛 ≪≫ (Scheme.Modules.pullbackCongr h5).app 𝓛))

theorem stabilizer_one : (law X).IsInStabilizer 𝓛 T.hom (homAsPoint (1 : T ⟶ X)) := (law X).isInStabilizer_one 𝓛 T.hom

theorem stabilizer_div (x y : T ⟶ X) (hx : (law X).IsInStabilizer 𝓛 T.hom (homAsPoint x)) (hy : (law X).IsInStabilizer 𝓛 T.hom (homAsPoint y)) :
    (law X).IsInStabilizer 𝓛 T.hom (homAsPoint (x * y⁻¹)) := by
  have h := translate_mul 𝓛 (x * y⁻¹) y hy
  rw [inv_mul_cancel_right] at h
  exact h.symm.trans hx
end

theorem isInvertible_of_iso {X : Scheme.{0}} {M N : X.Modules} (e : N ≅ M) (h : Scheme.Modules.IsInvertible M) : Scheme.Modules.IsInvertible N :=
  ⟨fun x => by
    obtain ⟨U, hx, ⟨j⟩⟩ := h.1 x
    exact ⟨U, hx, ⟨(Scheme.Modules.pullback U.ι).mapIso e ≪≫ j⟩⟩⟩

theorem finiteBySections_tensorPow {R : Type} [CommRing R] {X : Scheme.{0}} {f : X ⟶ Spec (.of R)} {M : X.Modules} (h : M.FiniteBySections f) (n : ℕ) :
    (M.tensorPow (n + 1)).FiniteBySections f := by
  induction n with
  | zero => exact Scheme.Modules.FiniteBySections.of_iso (Scheme.Modules.tensorPowOneIso M).symm h
  | succ n ih => exact Scheme.Modules.FiniteBySections.tensor ih h

theorem exists_presentation_pullback {R : Type} [CommRing R] {X Y : Scheme.{0}} {f : X ⟶ Spec (.of R)} {f' : Y ⟶ Spec (.of R)} (p : Y ⟶ X) (hp : p ≫ f = f') {M : X.Modules}
    (h : M.FiniteBySections f) : ∃ N, Nonempty (((Scheme.Modules.pullback p).obj M).ProjPresentation f' N) := by
  subst hp
  obtain ⟨N, 𝔓, -⟩ := h
  obtain ⟨𝔓', -⟩ := 𝔓.exists_projPresentation_pullback_sigma_eq_toProj_eq p
  exact ⟨N, ⟨𝔓'⟩⟩

theorem restrict_ne_zero {X : Scheme.{0}} [IsIntegral X] {M : X.Modules} (hM : Scheme.Modules.IsInvertible M) (W : X.Opens) (hW : Nonempty W) {m : Γ(M, ⊤)} (hm : m ≠ 0) :
    M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op m ≠ 0 := by
  obtain ⟨φ, h1, -, h3⟩ := Scheme.Modules.IsInvertible.exists_functionField_presentation M hM
  intro h
  have h4 := h1 ⊤ W le_top hW m
  rw [h, map_zero] at h4
  obtain ⟨x, -⟩ := hW
  exact hm (h3 ⊤ ⟨⟨x, trivial⟩⟩ (h4.symm.trans (map_zero _).symm))

theorem tensorSections_ne_zero {X : Scheme.{0}} [IsIntegral X] {M N : X.Modules} (hM : Scheme.Modules.IsInvertible M) (hN : Scheme.Modules.IsInvertible N)
    {m : Γ(M, ⊤)} {s : Γ(N, ⊤)} (hm : m ≠ 0) (hs : s ≠ 0) : Scheme.Modules.tensorSections m s ≠ 0 := by
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨U, a, hU, ha⟩ := hM.exists_isFrameOn_monoidalV2 x
  obtain ⟨V, b, hV, hb⟩ := hN.exists_isFrameOn_monoidalV2 x
  have hW : Nonempty ↥(U ⊓ V) := ⟨⟨x, hU, hV⟩⟩
  have ha' := (ha.map (homOfLE (inf_le_left : U ⊓ V ≤ U))).mono (inf_le_left : U ⊓ V ≤ U)
  have hb' := (hb.map (homOfLE (inf_le_right : U ⊓ V ≤ V))).mono (inf_le_right : U ⊓ V ≤ V)
  obtain ⟨g, hg, -⟩ := ha'.existsUnique le_rfl le_rfl (M.presheaf.map (homOfLE (le_top : U ⊓ V ≤ ⊤)).op m)
  obtain ⟨g', hg', -⟩ := hb'.existsUnique le_rfl le_rfl (N.presheaf.map (homOfLE (le_top : U ⊓ V ≤ ⊤)).op s)
  have h0 : g ≠ 0 := fun h => restrict_ne_zero hM _ hW hm (by rw [← hg, h, zero_smul])
  have h0' : g' ≠ 0 := fun h => restrict_ne_zero hN _ hW hs (by rw [← hg', h, zero_smul])
  have : IsDomain Γ(X, U ⊓ V) := @IsIntegral.component_integral X _ (U ⊓ V) ⟨⟨x, hU, hV⟩⟩
  intro h
  have h1 := Scheme.Modules.map_homOfLE_tensorSections (le_top : U ⊓ V ≤ ⊤) m s
  rw [h, map_zero, ← hg, ← hg', Scheme.Modules.tensorSections_smul_left, Scheme.Modules.tensorSections_smul_right, smul_smul,
    ← Scheme.Modules.map_homOfLE_tensorSections] at h1
  exact mul_ne_zero h0 h0' (((ha'.tensorSections_monoidalV2 hb').smul_eq_zero_iff le_rfl le_rfl _).1 h1.symm)

variable {k : Type} [Field k]

theorem isIntegral_of {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (h : GeometricallyIntegral f) : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton f

theorem isIntegral (A : AbelianVariety k) : IsIntegral A.X.left := isIntegral_of A.X.hom A.geomIntegral

theorem compactSpace_of {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (h : IsProper f) : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f

theorem finite_and_pos [IsAlgClosed k] (A : AbelianVariety k) (𝓜 : A.X.left.Modules) (h : Ample A 𝓜) :
    (Polarisation.kernelPts A.X.hom (law A.X) 𝓜).Finite ∧ 0 < h0 A 𝓜 := by
  obtain ⟨hA, hc, -, hd⟩ := to_bundle.1 k A
  obtain ⟨g, hg, -, -⟩ := dimension k A
  obtain ⟨h1, h2⟩ := Polarisation.kernelPts_finite_and_geomFibreH0Finrank_pos_of_finiteBySections k A.X.hom (law A.X) hc hA g (hd g hg) 𝓜 h.1 h.2
  exact ⟨h1, (h2 k (RingHom.id k)).trans_eq (Scheme.Modules.geomFibreH0Finrank_id_eq_finrank_sections k A.X.hom 𝓜 h.1)⟩

end PSections
open PSections

theorem theta_kernel : St_theta_kernel := by
  intro k _ _ A 𝓜 h
  obtain ⟨hA, hc, -, -⟩ := to_bundle.1 k A
  obtain ⟨g, hg, -, -⟩ := dimension k A
  obtain ⟨hK, hpos⟩ := finite_and_pos A 𝓜 h
  have : CompactSpace A.X.left := compactSpace_of A.X.hom A.isProper
  obtain ⟨𝒦⟩ := Scheme.nonempty_orderedAffineCover_of_compactSpace A.X.left
  have hχ : ((h0 A 𝓜 : ℕ) : ℤ) = (OModulePresheaf.ofModules A.X.hom 𝓜).eulerChar 𝒦 :=
    OModulePresheaf.finrank_sections_eq_eulerChar_of_iso_of_forall_subsingleton_HSucc A.X.hom 𝓜 𝓜 (Iso.refl _) 𝒦 fun i =>
      Polarisation.subsingleton_HSucc_of_iso_tensorPow_of_finite_kernelPts_of_finrank_pos k A.X.hom (law A.X) hc hA 𝓜 h.1 hK hpos 1 one_pos 𝓜 (Scheme.Modules.tensorPowOneIso 𝓜).symm 𝒦 i
  obtain ⟨G, κ, h1, h2, h3⟩ := RelativeGroupLaw.exists_isClosedImmersion_isFinite_forall_iff_isInStabilizer_of_eulerChar_ne_zero k (law A.X) hA 𝓜 h.1 𝒦
    (by rw [← hχ]; exact_mod_cast hpos.ne')
  refine ⟨hpos, G, κ, ⟨h1, fun T => ⟨(h3 T.hom (homAsPoint 1)).2 (stabilizer_one 𝓜), fun x y hx hy =>
    (h3 T.hom (homAsPoint (x * y⁻¹))).2 (stabilizer_div 𝓜 x y ((h3 T.hom (homAsPoint x)).1 hx) ((h3 T.hom (homAsPoint y)).1 hy))⟩⟩, h2, ?_, fun x => ?_⟩
  · have h4 := hA.eulerChar_sq_eq_finrank_of_isInStabilizer_iff_universe_zero k A.X.hom (law A.X) hc g 𝒦 𝓜 h.1 κ h1 h2 fun R _ t x => h3 t x
    rw [← hχ] at h4
    unfold schemeRank
    exact_mod_cast h4.symm
  · have h5 := (RiemannForm.translation_eq_translate_toUnitPt_and_translate_eq_translation_ofUnitPt k A.X.hom (law A.X)).1 (homAsPoint x)
    rw [h5, ← Polarisation.mem_kernelPts_iff_nonempty_pullback_translate_iso]
    exact h3 (𝟙 _) (RiemannForm.toUnitPt A.X.hom (homAsPoint x))

theorem riemann_roch : St_riemann_roch := by
  intro k _ _ A g n 𝓛 𝓝 hg h hn ⟨e⟩
  obtain ⟨hA, hc, -, -⟩ := to_bundle.1 k A
  obtain ⟨hK, hpos⟩ := finite_and_pos A 𝓛 h
  refine ⟨⟨isInvertible_of_iso e (h.1.tensorPow_monoidalV2 n), ?_⟩,
    (Polarisation.subsingleton_HSucc_and_finrank_eq_pow_mul_of_iso_tensorPow k A.X.hom (law A.X) hc hA g 𝓛 h.1 hK hpos n hn 𝓝 e).2⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact Scheme.Modules.FiniteBySections.of_iso e.symm (finiteBySections_tensorPow h.2 m)

theorem pull_sections : St_pull_sections := by
  intro k _ _ A x 𝓛 𝓜 h h'
  have := isIntegral A
  obtain ⟨N, ⟨𝔓⟩⟩ := exists_presentation_pullback x.left (Over.w x) h.2
  refine ⟨h.1.pullback _, ⟨h'.1.tensor_monoidalV2 (h.1.pullback _), h'.2.tensor_of_projPresentation_monoidalV2 𝔓⟩, ?_⟩
  obtain ⟨a⟩ : Nonempty A.X.left := inferInstance
  obtain ⟨i, U, ha, hU⟩ := 𝔓.exists_mem_isFrameOn a
  have : Nonempty U := ⟨⟨a, ha⟩⟩
  refine ⟨𝔓.σ i, fun h0 => one_ne_zero ((hU.smul_eq_zero_iff le_top le_rfl 1).1 ?_)⟩
  rw [h0, map_zero, smul_zero]

theorem h0_mono : GlobalSectionsTensorMonotone := by
  intro k _ A 𝓜 𝓝 𝓠 s hM hN hs ⟨e⟩ hpos
  have := isIntegral A
  unfold h0 at hpos ⊢
  let _ : Algebra k Γ(A.X.left, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ A.X.hom.appLE ⊤ ⊤ le_top).hom.toAlgebra
  let _ : Module k Γ(𝓜, ⊤) := Module.compHom _ (algebraMap k Γ(A.X.left, ⊤))
  let _ : Module k Γ(𝓠, ⊤) := Module.compHom _ (algebraMap k Γ(A.X.left, ⊤))
  have : Module.Finite k Γ(𝓠, ⊤) := Module.finite_of_finrank_pos hpos
  let F : Γ(𝓜, ⊤) →ₗ[k] Γ(𝓠, ⊤) :=
    { toFun := fun m => e.inv.app ⊤ (Scheme.Modules.tensorSections m s)
      map_add' := fun m m' => by rw [Scheme.Modules.tensorSections_add_left, map_add]
      map_smul' := fun r m => by
        change e.inv.app ⊤ (Scheme.Modules.tensorSections (algebraMap k Γ(A.X.left, ⊤) r • m) s) = algebraMap k Γ(A.X.left, ⊤) r • e.inv.app ⊤ (Scheme.Modules.tensorSections m s)
        rw [Scheme.Modules.tensorSections_smul_left, Scheme.Modules.Hom.app_smul] }
  refine LinearMap.finrank_le_finrank_of_injective (f := F) ((injective_iff_map_eq_zero F).2 fun m hm => ?_)
  by_contra h0
  refine tensorSections_ne_zero hM hN h0 hs ?_
  have h1 : (e.inv.app ⊤ ≫ e.hom.app ⊤) (Scheme.Modules.tensorSections m s) = Scheme.Modules.tensorSections m s := by
    rw [← Scheme.Modules.Hom.comp_app, e.inv_hom_id, Scheme.Modules.Hom.id_app]; rfl
  have h2 : e.inv.app ⊤ (Scheme.Modules.tensorSections m s) = 0 := hm
  rw [← h1]
  change e.hom.app ⊤ (e.inv.app ⊤ (Scheme.Modules.tensorSections m s)) = 0
  rw [h2, map_zero]

end MainClauses.AbelianCuspForms
