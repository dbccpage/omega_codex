import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamilySchemes.Defs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.QuasiProjectiveRepresentability
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.BaseChange

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open VersalFamily (Framed sp PP)

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AbelianSchemesOpenness

theorem mem_of_isOpen {O k : Type} [CommRing O] [IsLocalRing O] [Field k] (h : O →+* k) (hh : Function.Surjective h)
    {U : Set (PrimeSpectrum O)} (hU : IsOpen U) (hm : Set.range (PrimeSpectrum.comap h) ⊆ U) (t : PrimeSpectrum O) : t ∈ U := by
  have : IsLocalHom h := IsLocalHom.of_surjective h hh
  exact (IsLocalRing.specializes_closedPoint t).mem_open hU (hm ⟨_, IsLocalRing.comap_closedPoint h⟩)

theorem nsmul_one {S : Type} [CommRing S] {A T : Scheme.{0}} {f : A ⟶ Spec (.of S)} (L : RelativeGroupLaw S f)
    (t : T ⟶ Spec (.of S)) (x : SchemeHomOver t f) : L.nsmul t 1 x = x := by
  rw [RelativeGroupLaw.nsmul_succ, RelativeGroupLaw.nsmul_zero, L.one_mul]

theorem finComb_zero {S : Type} [CommRing S] {A T : Scheme.{0}} {f : A ⟶ Spec (.of S)} (L : RelativeGroupLaw S f)
    (t : T ⟶ Spec (.of S)) {m : ℕ} (x : Fin m → SchemeHomOver t f) : L.finComb t x (fun _ => 0) = L.one t := by
  let _ := L.pointGroup t
  refine List.prod_eq_one fun y hy => ?_
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hy
  exact pow_zero _

theorem isPullback_id {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (.of S)) :
    IsPullback (𝟙 A) f f (Spec.map (CommRingCat.ofHom (RingHom.id S))) := by
  simpa using IsPullback.of_horiz_isIso ⟨by simp⟩

theorem smooth_of_restrict_top {X Y : Scheme.{0}} (f : X ⟶ Y) (h : Smooth (f ∣_ ⊤)) : Smooth f := by
  have h₁ : Smooth ((f ⁻¹ᵁ ⊤).ι ≫ f) := by rw [← morphismRestrict_ι]; infer_instance
  have h₂ : Smooth (X.topIso.hom ≫ f) := h₁
  rw [← X.topIso.inv_hom_id_assoc f]
  infer_instance

end AbelianSchemesOpenness
open AbelianSchemesOpenness

theorem sOpen' : AbelianClosedFibreOpenness := by
  intro g N O k _ _ _ _ h Z ι s Y e hh hι hflat hlfp exists_place_above₆ hs hone
  obtain ⟨hpb, hemb⟩ := exists_place_above₆
  let _ := h.toAlgebra
  have : IsProper (ι ≫ ProjSpace.π O N) := inferInstance
  have hproj : ∃ (N' : ℕ) (ι' : Z ⟶ PP O N'),
      IsClosedImmersion ι' ∧ ι' ≫ ProjSpace.π O N' = ι ≫ ProjSpace.π O N := ⟨N, ι, hι, rfl⟩
  obtain ⟨hop, hbc⟩ := AbelianSchemePropertyBundle.isOpen_setOf_abelian_geometricFibre_and_preimage_eq_of_isPullback
    (ι ≫ ProjSpace.π O N) hproj g ⟨s, hs⟩
  have hab := mem_of_isOpen h hh hop (by
    rintro _ ⟨t, rfl⟩
    exact (Set.ext_iff.1 (hbc k h Y.A Y.f e hpb) t).1 fun k' _ _ x hx =>
      AbelianSchemePropertyBundle.smooth_irreducibleSpace_geometricFibre_of_topologicalKrullDim_eq
        Y.L Y.bundle g Y.dim_fibre t k' x hx)
  obtain ⟨L, hL, hcomm, -⟩ := exists_relativeGroupLaw_one_eq_and_isCommutative_of_forall_abelian_geometricFibre
    (ι ≫ ProjSpace.π O N) hproj g ⟨s, hs⟩ hab
  have hsm : Smooth (ι ≫ ProjSpace.π O N) := by
    obtain ⟨-, hV⟩ := isOpen_setOf_smooth_irreducibleSpace_geometricFibre_of_isProper_of_flat (ι ≫ ProjSpace.π O N) g
    have htop : Smooth ((ι ≫ ProjSpace.π O N) ∣_ ⊤) :=
      hV ⊤ (fun t _ k _ _ x hx => let h := hab t k x hx; ⟨h.1, h.2.1, h.2.2.1⟩)
    exact smooth_of_restrict_top _ htop
  have htop := isConnected_preimage_and_topologicalKrullDim_eq_of_forall_geometricFibre (ι ≫ ProjSpace.π O N) g
    (fun t k _ _ x hx => let h := hab t k x hx; ⟨h.1, h.2.1, h.2.2.1⟩)
  have hb : AbelianSchemePropertyBundle O (ι ≫ ProjSpace.π O N) := ⟨hsm, inferInstance, fun t => (htop t).1, ⟨L⟩⟩
  obtain ⟨M, 𝔓, h𝔓, hM⟩ := ProjSpace.exists_projPresentation_toProj_eq_and_locallyTrivial ι
  have hinv : Scheme.Modules.IsInvertible M := ⟨hM⟩
  have hva : Scheme.Modules.ClosedImmersionBySections M (ι ≫ ProjSpace.π O N) := ⟨N, 𝔓, by rw [h𝔓]; exact hι⟩
  have hemb' : e ≫ 𝔓.toProj = Y.frame.toProj ≫ ProjSpace.map O k N := by rw [h𝔓]; exact hemb
  have hbasis : Scheme.Modules.IsSectionBasis (ι ≫ ProjSpace.π O N) M 𝔓.σ := by
    obtain ⟨U, hU, hiff⟩ := AbelianSchemePropertyBundle.exists_isOpen_forall_isSectionBasisOn_pullback_iff L hb M hinv hva 𝔓.σ
    have hk := (AbelianSchemePropertyBundle.sections_finite_projective_basis_pullback_universe_zero Y.L Y.bundle Y.pol
      Y.pol_isInvertible Y.pol_veryAmple).2.2.1 Y.frame.σ Y.frame_basis k (RingHom.id k) Y.A Y.f (𝟙 _) (isPullback_id _)
    have hk' := (hiff k h Y.A Y.f (𝟙 _ ≫ e) (by rw [Category.id_comp]; exact hpb)).1
      ((Scheme.Modules.isSectionBasisOn_pullback_comp_iff_of_toProj_comp_eq 𝔓 Y.frame e hemb' Y.f (𝟙 _)).2 hk)
    exact Scheme.Modules.isSectionBasis_of_isSectionBasisOn_pullback_id _ _ _
      ((hiff O (RingHom.id O) Z _ (𝟙 _) (isPullback_id _)).2 fun t _ => mem_of_isOpen h hh hU hk' t)
  have hone' : (Y.L.one (𝟙 _)).1 ≫ e = Spec.map (CommRingCat.ofHom h) ≫ (L.one (𝟙 _)).1 := by rw [hL]; exact hone
  refine ⟨{ A := Z
            f := ι ≫ ProjSpace.π O N
            L := L
            comm := hcomm
            bundle := hb
            dim_fibre := fun t => (htop t).2
            P := fun _ => L.one _
            P_torsion := fun _ => nsmul_one L _ _
            P_indep := fun _ _ _ _ _ _ _ => Subsingleton.elim _ _
            P_span := fun _ _ _ _ Q hQ => ⟨fun _ => 0, (finComb_zero L _ _).trans (hQ.symm.trans (nsmul_one L _ Q))⟩
            pol := M
            pol_isInvertible := hinv
            pol_veryAmple := hva
            pol_finrank := fun k' _ _ x =>
              (AbelianSchemePropertyBundle.sections_finite_projective_basis_pullback_universe_zero L hb M hinv
                hva).2.2.2 𝔓.σ hbasis k' x
            frame := 𝔓
            frame_isClosedImmersion := by rw [h𝔓]; exact hι
            frame_basis := hbasis }, Iso.refl Z, (Category.id_comp _).trans h𝔓.symm, ?_, e, hpb, ?_, fun i => ?_, ?_, hemb'.symm⟩
  · change (L.one (𝟙 _)).1 ≫ 𝔓.toProj = s ≫ ι
    rw [hL, h𝔓]
  · exact fun t x y => RelativeGroupLaw.mul_comp_eq_mul_of_isPullback_of_one_comp_eq h e hpb L Y.L Y.bundle hone' t x y
  · rw [(nsmul_one Y.L _ (Y.P i)).symm.trans (Y.P_torsion i)]
    exact hone'
  · obtain ⟨𝔔, -, h𝔔, -⟩ := Scheme.Modules.ProjPresentation.exists_baseChange_of_isPullback (R := O) (A := k) hpb 𝔓
    exact Scheme.Modules.ProjPresentation.nonempty_iso_of_toProj_eq 𝔔 Y.frame
      ((ProjSpace.isPullback_map O k N).hom_ext (h𝔔.trans hemb') (𝔔.toProj_π.trans Y.frame.toProj_π.symm))

theorem sOpen : VersalFamilyInputs → AbelianClosedFibreOpenness := fun _ => sOpen'

end AbelianMotives.ClassicalResults₂.SiegelFamily
