import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.NeronOggShafarevich.StepStatements
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.LineBundleSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CohomologyBaseChange.VanishingDescendsFieldExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.OrderedAffineCover.ExistsOfCompact
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentCohomology.GlobalSectionsBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentCohomology.ProjectiveSectionsOfVanishing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.JacobianVeryAmpleOfGeometricFibres
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianPullback

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian MainClauses.AbelianCuspForms

namespace Generate

theorem vanishing {k : Type} [Field k] [IsAlgClosed k] {X : Scheme.{0}} {f : X ⟶ Spec (.of k)} (L : RelativeGroupLaw k f)
    (b : AbelianSchemePropertyBundle k f) {M : X.Modules} (hi : M.IsInvertible) (h : M.FiniteBySections f) (𝒰 : X.OrderedAffineCover) (i : ℕ) :
    Subsingleton ((OModulePresheaf.ofModules f M).HSucc 𝒰 i) := by
  obtain ⟨h₁, h₂, -⟩ := of_bundle.1 k X f L b
  let A := @AbelianVariety.mk k _ (Over.mk f) L.grpObjOverMk h₁ h₂
  obtain ⟨hA, hc, -⟩ := to_bundle.1 k A
  obtain ⟨hK, hpos⟩ := PSections.finite_and_pos A M ⟨hi, h⟩
  exact Polarisation.subsingleton_HSucc_of_iso_tensorPow_of_finite_kernelPts_of_finrank_pos k A.X.hom _ hc hA M hi hK hpos 1 one_pos M
    (Scheme.Modules.tensorPowOneIso M).symm 𝒰 i

theorem of_frames {R : Type} [CommRing R] {X : Scheme.{0}} (f : X ⟶ Spec (.of R)) (M : X.Modules) {n : ℕ} (σ : Fin (n + 1) → Γ(M, ⊤))
    (h : ∀ x : X, ∃ (i : Fin (n + 1)) (U : X.Opens), x ∈ U ∧ Scheme.Modules.IsFrameOn (σ i) U) : Nonempty (M.ProjPresentation f n) := by
  let U : Fin (n + 1) → X.Opens := fun i => ⨆ V : {V : X.Opens // Scheme.Modules.IsFrameOn (σ i) V}, V.1
  have hU : ∀ i, Scheme.Modules.IsFrameOn (σ i) (U i) := fun i =>
    Scheme.Modules.IsFrameOn.of_iSup_monoidalV2 (fun V : {V : X.Opens // Scheme.Modules.IsFrameOn (σ i) V} => V.1) fun V => V.2
  have ht : iSup U = ⊤ := by
    refine top_le_iff.mp fun x _ => ?_
    obtain ⟨i, V, hxV, hV⟩ := h x
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨V, hV⟩, hxV⟩⟩
  obtain ⟨𝔓, -⟩ := Scheme.Modules.exists_projPresentation_of_iSup_eq_top f M n σ U ht fun i V hV => hU i le_top hV
  exact ⟨𝔓⟩

end Generate
open Generate

theorem generate : LGenerate := by
  intro R _ _ 𝒜 𝓝 hi h
  have b := to_bundle.2 R 𝒜
  have hN := Scheme.Modules.finite_projective_sections_and_baseChange_of_vanishing
    𝒜.X.hom 𝓝 hi.1 fun K _ _ => by
      have s := IsPullback.of_hasPullback 𝒜.X.hom (Scheme.TwoAffineOpenCover.specMap R K)
      have b₁ := b.of_isPullback s
      have := b₁.proper
      have s' := IsPullback.of_hasPullback (pullback.snd 𝒜.X.hom (Scheme.TwoAffineOpenCover.specMap R K))
        (Scheme.TwoAffineOpenCover.specMap K (AlgebraicClosure K))
      have := QuasiCompact.compactSpace_of_compactSpace (pullback.snd 𝒜.X.hom (Scheme.TwoAffineOpenCover.specMap R K))
      obtain ⟨𝒲⟩ := Scheme.OrderedAffineCover.nonempty_of_compactSpace (pullback 𝒜.X.hom (Scheme.TwoAffineOpenCover.specMap R K))
      have t := s'.paste_horiz s
      rw [← Spec.map_comp] at t
      exact ⟨𝒲, OModulePresheaf.subsingleton_HSucc_of_forall_subsingleton_HSucc_baseChange_of_field _ 𝒲 _ (hi.pullback _).1
        (AlgebraicClosure K) (vanishing (((law 𝒜.X).baseChange _).baseChange _) (b₁.of_isPullback s') ((hi.pullback _).pullback _)
          (Scheme.Modules.FiniteBySections.of_iso ((Scheme.Modules.pullbackComp _ _).app 𝓝).symm
            (h _ ((algebraMap K (AlgebraicClosure K)).comp (algebraMap R K)) _ _ _ t)) _)⟩
  have hf : letI : Module R Γ(𝓝, ⊤) := Module.compHom _ ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ 𝒜.X.hom.appTop).hom
      Module.Finite R Γ(𝓝, ⊤) := by
    rw [show 𝒜.X.hom.appTop = 𝒜.X.hom.appLE ⊤ ⊤ le_top from Scheme.Hom.app_eq_appLE 𝒜.X.hom]
    exact hN.1.1
  let _ : Module R Γ(𝓝, ⊤) := Module.compHom _ ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ 𝒜.X.hom.appTop).hom
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := Γ(𝓝, ⊤))
  let σ : Fin (n + 1) → Γ(𝓝, ⊤) := Fin.cons 0 s
  have hσ : Submodule.span R (Set.range σ) = ⊤ := by
    refine eq_top_iff.mpr (hs ▸ Submodule.span_mono ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨i.succ, rfl⟩
  refine ⟨n, of_frames _ _ σ
    (Scheme.Modules.IsInvertible.exists_isFrameOn_of_forall_geometricFibre_exists_isFrameOn_of_forall_eq_sum_smul_pullbackLocalSection
      𝒜.X.hom 𝓝 hi σ (fun k _ _ ψ x => ?_) fun k _ _ ψ t => ?_)⟩
  · obtain ⟨_, 𝔔, -⟩ := h k ψ _ _ _ (IsPullback.of_hasPullback _ _)
    obtain ⟨j, U, hx, hU⟩ := 𝔔.exists_mem_isFrameOn x
    exact ⟨𝔔.σ j, U, hx, hU⟩
  · exact Scheme.Modules.forall_exists_eq_sum_smul_pullbackLocalSection_of_span_eq_top_of_linearEquiv_tensorProduct 𝒜.X.hom 𝓝 σ hσ k ψ _ _ _
      (IsPullback.of_hasPullback _ _)
      (Scheme.Modules.exists_linearEquiv_tensorProduct_sections_pullback_of_isPullback _ _ hN.2 k ψ _ _ _ (IsPullback.of_hasPullback _ _)) t

end AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂
