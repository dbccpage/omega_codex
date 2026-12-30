import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.TensorPowerSeparatesPoints
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisationKernel.MemIffTranslateIso
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.IsoMatchingSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.Pullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModulePullback.UnitIsoLocalSectionMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ZeroScheme.IdealTensorProduct
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModuleTensor.ZeroSchemeIdealIsoMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ZeroScheme.IdealPullbackMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ZeroScheme.GenericPointNotInSupportMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ZeroScheme.PrincipalIdealOnFrame
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ZeroScheme.InverseIdealModule
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.ExistsFrame
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.IdealSheaves.ComapProduct
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.StalkNormal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.IntegralReduced.IntegrallyClosedSections

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.VersalFamily

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra
  GoodReductionJacobian AlgebraicGeometry.Polarisation

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace LefschetzPointSeparation

variable {X : Scheme.{u}}

theorem app_naturality {M N : X.Modules} (φ : M ⟶ N) {U V : X.Opens} (i : V ⟶ U) (x : Γ(M, U)) :
    N.presheaf.map i.op (φ.app U x) = φ.app V (M.presheaf.map i.op x) := by
  have h := (φ.mapPresheaf).naturality i.op
  exact (congrFun (congrArg (fun f => (ConcreteCategory.hom f : Γ(M, U) → Γ(N, V))) h) x).symm

theorem unit_hom_ext {N : X.Modules} (u v : 𝟙_ X.Modules ⟶ N)
    (h : u.app ⊤ (Scheme.Modules.toUnitSection ⊤ 1) = v.app ⊤ (Scheme.Modules.toUnitSection ⊤ 1)) :
    u = v := by
  apply Scheme.Modules.hom_ext
  intro W
  ext y
  have hy : y = (Scheme.Modules.ofUnitSection W y) • Scheme.Modules.toUnitSection W 1 := by
    apply Scheme.Modules.ofUnitSection_injective W
    rw [Scheme.Modules.ofUnitSection_smul, Scheme.Modules.ofUnitSection_toUnitSection, mul_one]
  have h1 : Scheme.Modules.toUnitSection W (1 : Γ(X, W)) =
      (𝟙_ X.Modules).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (Scheme.Modules.toUnitSection ⊤ 1) := by
    change Scheme.Modules.toUnitSection W 1 =
      Scheme.Modules.toUnitSection W ((X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom 1)
    rw [map_one]
  rw [hy, Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul, h1, ← app_naturality u,
    ← app_naturality v, h]

theorem pullbackSection_app_one {Y : Scheme.{u}} (t : Y ⟶ X) {M : X.Modules} (s : 𝟙_ X.Modules ⟶ M)
    (U : X.Opens) :
    (Scheme.Modules.pullbackSection t s).app (t ⁻¹ᵁ U) (Scheme.Modules.toUnitSection _ 1) =
      Scheme.Modules.pullbackLocalSection t (s.app U (Scheme.Modules.toUnitSection U 1)) := by
  have hinv : (Scheme.Modules.pullbackUnitIso t).inv.app (t ⁻¹ᵁ U) (Scheme.Modules.toUnitSection _ 1) =
      Scheme.Modules.pullbackLocalSection t (Scheme.Modules.toUnitSection U 1) := by
    have h := Scheme.Modules.pullbackUnitIso_hom_app_pullbackLocalSection_toUnitSection_monoidalV2 t U 1
    rw [map_one] at h
    have e1 : ((Scheme.Modules.pullbackUnitIso t).hom ≫ (Scheme.Modules.pullbackUnitIso t).inv).app (t ⁻¹ᵁ U)
        (Scheme.Modules.pullbackLocalSection t (Scheme.Modules.toUnitSection U 1)) =
        (Scheme.Modules.pullbackUnitIso t).inv.app (t ⁻¹ᵁ U) ((Scheme.Modules.pullbackUnitIso t).hom.app (t ⁻¹ᵁ U)
          (Scheme.Modules.pullbackLocalSection t (Scheme.Modules.toUnitSection U 1))) := rfl
    have e2 : ((Scheme.Modules.pullbackUnitIso t).hom ≫ (Scheme.Modules.pullbackUnitIso t).inv).app (t ⁻¹ᵁ U)
        (Scheme.Modules.pullbackLocalSection t (Scheme.Modules.toUnitSection U 1)) =
        Scheme.Modules.pullbackLocalSection t (Scheme.Modules.toUnitSection U 1) := by
      exact congrArg (fun g => Scheme.Modules.Hom.app g (t ⁻¹ᵁ U)
        (Scheme.Modules.pullbackLocalSection t (Scheme.Modules.toUnitSection U 1)))
        (Scheme.Modules.pullbackUnitIso t).hom_inv_id
    rw [← h]
    exact e1.symm.trans e2
  have e : (Scheme.Modules.pullbackSection t s).app (t ⁻¹ᵁ U) (Scheme.Modules.toUnitSection _ 1) =
      ((Scheme.Modules.pullback t).map s).app (t ⁻¹ᵁ U)
        ((Scheme.Modules.pullbackUnitIso t).inv.app (t ⁻¹ᵁ U) (Scheme.Modules.toUnitSection _ 1)) := rfl
  rw [e, hinv, ← Scheme.Modules.pullbackLocalSection_app]

theorem exists_iso_fixing_sections {R : Type u} [CommRing R] {f : X ⟶ Spec (CommRingCat.of R)}
    {M : X.Modules} {N : ℕ} (𝔓 : M.ProjPresentation f N) (hσ : Scheme.Modules.IsSectionBasis f M 𝔓.σ)
    (t : X ⟶ X) (ht : t ≫ f = f) (hT : t ≫ 𝔓.toProj = 𝔓.toProj) :
    ∃ φ : (Scheme.Modules.pullback t).obj M ≅ M,
      ∀ s : 𝟙_ X.Modules ⟶ M, Scheme.Modules.pullbackSection t s ≫ φ.hom = s := by
  obtain ⟨Q, hQσ, hQ⟩ := 𝔓.exists_projPresentation_pullback_sigma_eq_toProj_eq t
  let Q' : ((Scheme.Modules.pullback t).obj M).ProjPresentation f N :=
    { σ := Q.σ, toProj := Q.toProj, toProj_π := Q.toProj_π.trans ht, frame := Q.frame,
      app_ratio_smul := Q.app_ratio_smul }
  obtain ⟨φ, hφ⟩ := Q'.exists_iso_forall_app_eq_of_toProj_eq 𝔓 (hQ.trans hT)
  refine ⟨φ, fun s => unit_hom_ext _ _ ?_⟩
  obtain ⟨c, hc⟩ := hσ.2 (s.app ⊤ (Scheme.Modules.toUnitSection ⊤ 1))
  have hc' : s.app ⊤ (Scheme.Modules.toUnitSection ⊤ 1) =
      ∑ i, ((f.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom (c i))) • 𝔓.σ i :=
    hc.symm
  have h1 := pullbackSection_app_one t s ⊤
  rw [hc', Scheme.Modules.pullbackLocalSection_sum] at h1
  have hs : ∀ (r : Γ(Spec (CommRingCat.of R), ⊤)),
      (t.appTop).hom ((f.appLE ⊤ ⊤ le_top).hom r) = (f.appLE ⊤ ⊤ le_top).hom r := by
    intro r
    have e1 : f.appLE ⊤ ⊤ le_top = f.appTop := (Scheme.Hom.appLE_eq_app (f := f) (U := ⊤))
    have e2 : f.appTop ≫ t.appTop = f.appTop := by rw [← Scheme.Hom.comp_appTop, ht]
    rw [e1]
    exact congrArg (fun g => g.hom r) e2
  have h2 : ∀ i, φ.hom.app ⊤ (Scheme.Modules.pullbackLocalSection t
      (((f.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom (c i))) • 𝔓.σ i)) =
      ((f.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom (c i))) • 𝔓.σ i := by
    intro i
    have a1 := Scheme.Modules.pullbackLocalSection_smul t
      ((f.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom (c i))) (𝔓.σ i)
    have a2 : Scheme.Modules.pullbackLocalSection t (𝔓.σ i) = Q'.σ i := (hQσ i).symm
    have a3 : φ.hom.app ⊤ ((t.appTop).hom ((f.appLE ⊤ ⊤ le_top).hom
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom (c i))) • Q'.σ i) =
        ((f.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom (c i))) • 𝔓.σ i := by
      rw [Scheme.Modules.Hom.app_smul, hφ i, hs]
    rw [a2] at a1
    exact (congrArg (fun z => φ.hom.app ⊤ z) a1).trans a3
  have h3 : (Scheme.Modules.pullbackSection t s ≫ φ.hom).app ⊤ (Scheme.Modules.toUnitSection ⊤ 1) =
      φ.hom.app ⊤ ((Scheme.Modules.pullbackSection t s).app (t ⁻¹ᵁ ⊤)
        (Scheme.Modules.toUnitSection _ 1)) := rfl
  rw [h3, hc']
  refine (congrArg (fun z => φ.hom.app ⊤ z) h1).trans ?_
  exact (map_sum (φ.hom.app ⊤).hom _ Finset.univ).trans (Finset.sum_congr rfl fun i _ => h2 i)

theorem exists_forall_ideal_eq_span {M : X.Modules} (hM : Scheme.Modules.IsInvertible M)
    (s : 𝟙_ X.Modules ⟶ M) (x : X) :
    ∃ V : X.Opens, x ∈ V ∧ ∀ U : X.affineOpens, U.1 ≤ V →
      ∃ g : Γ(X, U.1), (Scheme.Modules.zeroSchemeIdeal s).ideal U = Ideal.span {g} := by
  obtain ⟨V, Ω, hx, hΩ⟩ := hM.exists_isFrameOn x
  obtain ⟨c, hc⟩ := (hΩ le_rfl le_rfl).2 (s.app V (Scheme.Modules.toUnitSection V 1))
  have hid : M.presheaf.map (homOfLE (le_refl V)).op Ω = Ω := by
    have : homOfLE (le_refl V) = 𝟙 _ := rfl
    rw [this, op_id, CategoryTheory.Functor.map_id]
    rfl
  have hc' : s.app V (Scheme.Modules.toUnitSection V 1) = c • Ω :=
    hc.symm.trans (congrArg (fun z => c • z) hid)
  exact ⟨V, hx, fun U hU => ⟨_, hM.ideal_zeroSchemeIdeal_eq_span_of_app_eq_smul Ω hΩ s c hc' U hU⟩⟩

theorem isInvertible_zeroSchemeIdeal [IsIntegral X] {M : X.Modules} (hM : Scheme.Modules.IsInvertible M)
    (s : 𝟙_ X.Modules ⟶ M) (hs : s ≠ 0) : (Scheme.Modules.zeroSchemeIdeal s).IsInvertible := by
  intro x
  obtain ⟨V, hx, hV⟩ := exists_forall_ideal_eq_span hM s x
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx V.isOpen
  have hx1 : x ∈ X.basicOpen (1 : Γ(X, U)) := by simpa using hxU
  obtain ⟨g, hg⟩ := hV (X.affineBasicOpen (U := ⟨U, hU⟩) 1) ((X.basicOpen_le _).trans hUV)
  refine ⟨⟨U, hU⟩, 1, hx1, g, ?_, hg⟩
  have : Nonempty (X.affineBasicOpen (U := ⟨U, hU⟩) 1).1 := ⟨⟨x, hx1⟩⟩
  refine mem_nonZeroDivisors_of_ne_zero ?_
  rintro rfl
  apply hM.genericPoint_notMem_support_zeroSchemeIdeal_monoidalV2 s hs
  have hη : genericPoint X ∈ (X.affineBasicOpen (U := ⟨U, hU⟩) 1).1 :=
    (genericPoint_specializes x).mem_open (X.affineBasicOpen (U := ⟨U, hU⟩) 1).1.isOpen hx1
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hη, hg, Scheme.zeroLocus_span,
    Scheme.zeroLocus_singleton, Scheme.basicOpen_zero]
  exact not_false

theorem zeroSchemeIdeal_eq_of_mul_self_eq [IsIntegral X]
    (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) {M M' : X.Modules}
    (hM : Scheme.Modules.IsInvertible M) (hM' : Scheme.Modules.IsInvertible M')
    (s : 𝟙_ X.Modules ⟶ M) (s' : 𝟙_ X.Modules ⟶ M')
    (h : Scheme.Modules.zeroSchemeIdeal s * Scheme.Modules.zeroSchemeIdeal s =
      Scheme.Modules.zeroSchemeIdeal s' * Scheme.Modules.zeroSchemeIdeal s') :
    Scheme.Modules.zeroSchemeIdeal s = Scheme.Modules.zeroSchemeIdeal s' := by
  have key : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      (Scheme.Modules.zeroSchemeIdeal s).ideal U = (Scheme.Modules.zeroSchemeIdeal s').ideal U := by
    intro x
    obtain ⟨V, hx, hV⟩ := exists_forall_ideal_eq_span hM s x
    obtain ⟨V', hx', hV'⟩ := exists_forall_ideal_eq_span hM' s' x
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ V ⊓ V' from ⟨hx, hx'⟩) (V ⊓ V').isOpen
    obtain ⟨g, hg⟩ := hV ⟨U, hU⟩ fun y hy => (hUV hy).1
    obtain ⟨g', hg'⟩ := hV' ⟨U, hU⟩ fun y hy => (hUV hy).2
    refine ⟨⟨U, hU⟩, hxU, ?_⟩
    have : Nonempty U := ⟨⟨x, hxU⟩⟩
    have : IsIntegrallyClosed Γ(X, U) :=
      IsIntegral.isIntegrallyClosed_sections_of_forall_isIntegrallyClosed_stalk hn U hU
    have h2 : (Scheme.Modules.zeroSchemeIdeal s).ideal ⟨U, hU⟩ * (Scheme.Modules.zeroSchemeIdeal s).ideal ⟨U, hU⟩ =
        (Scheme.Modules.zeroSchemeIdeal s').ideal ⟨U, hU⟩ * (Scheme.Modules.zeroSchemeIdeal s').ideal ⟨U, hU⟩ :=
      congrArg (fun I : X.IdealSheafData => I.ideal ⟨U, hU⟩) h
    rw [hg, hg', Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton,
      ← sq, ← sq] at h2
    rw [hg, hg']
    exact (Ideal.span_singleton_eq_span_singleton (α := Γ(X, U))).2
      ((Associated.pow_iff (R := Γ(X, U)) two_ne_zero).1
        ((Ideal.span_singleton_eq_span_singleton (α := Γ(X, U))).1 h2))
  choose U hxU hU using key
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top U ?_ hU
  exact top_le_iff.1 fun x _ => TopologicalSpace.Opens.mem_iSup.2 ⟨x, hxU x⟩

theorem nonempty_pullback_iso [IsIntegral X]
    (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) {M : X.Modules}
    (hM : Scheme.Modules.IsInvertible M) (θ : 𝟙_ X.Modules ⟶ M) (hθ : θ ≠ 0) (t : X ⟶ X)
    (φ : (Scheme.Modules.pullback t).obj (M.tensorPow 2) ≅ M.tensorPow 2)
    (hφ : ∀ s : 𝟙_ X.Modules ⟶ M.tensorPow 2, Scheme.Modules.pullbackSection t s ≫ φ.hom = s) :
    Nonempty ((Scheme.Modules.pullback t).obj M ≅ M) := by
  let ψ : M ⊗ M ≅ M.tensorPow 2 := (whiskerRightIso (Scheme.Modules.tensorPowOneIso M) M).symm
  let s : 𝟙_ X.Modules ⟶ M.tensorPow 2 := ((λ_ (𝟙_ X.Modules)).inv ≫ (θ ⊗ₘ θ)) ≫ ψ.hom
  have hs : Scheme.Modules.zeroSchemeIdeal s =
      Scheme.Modules.zeroSchemeIdeal θ * Scheme.Modules.zeroSchemeIdeal θ :=
    (Scheme.Modules.zeroSchemeIdeal_comp_eq_of_isIso_monoidalV2 _ ψ.hom).trans
      (hM.zeroSchemeIdeal_tensorHom_monoidalV2 hM θ θ)
  have h1 : (Scheme.Modules.zeroSchemeIdeal s).comap t = Scheme.Modules.zeroSchemeIdeal s := by
    rw [(hM.tensorPow_monoidalV2 2).comap_zeroSchemeIdeal_monoidalV2 t s,
      ← Scheme.Modules.zeroSchemeIdeal_comp_eq_of_isIso_monoidalV2 _ φ.hom, hφ s]
  rw [hs, Scheme.IdealSheafData.comap_mul, hM.comap_zeroSchemeIdeal_monoidalV2 t θ] at h1
  have h2 := zeroSchemeIdeal_eq_of_mul_self_eq hn (hM.pullback t) hM _ θ h1
  have hI := isInvertible_zeroSchemeIdeal hM θ hθ
  obtain ⟨e, -⟩ := hM.exists_iso_invModule_zeroSchemeIdeal θ hI
  obtain ⟨e', -⟩ := (hM.pullback t).exists_iso_invModule_zeroSchemeIdeal
    (Scheme.Modules.pullbackSection t θ) (h2 ▸ hI)
  exact ⟨e' ≪≫ eqToIso (by rw [h2]) ≪≫ e.symm⟩

theorem exists_translate_comp_toProj_eq
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓛₀ : A.Modules) (h𝓛₀ : Scheme.Modules.IsInvertible 𝓛₀)
    (hpos : letI : Algebra k Γ(A, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ le_top).hom.toAlgebra
      letI : Module k Γ(𝓛₀, ⊤) := Module.compHom _ (algebraMap k Γ(A, ⊤))
      0 < Module.finrank k Γ(𝓛₀, ⊤))
    (j n : ℕ) (hj : 2 ≤ j) (hjn : j + 1 ≤ n) (𝓝 : A.Modules) (e : 𝓝 ≅ 𝓛₀.tensorPow n)
    (a b : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f)
    (H : ∀ s : 𝟙_ A.Modules ⟶ 𝓝,
      Scheme.Modules.pullbackSection a.1 s = 0 → Scheme.Modules.pullbackSection b.1 s = 0) :
    ∃ (N : ℕ) (𝔓 : Scheme.Modules.ProjPresentation (𝓛₀.tensorPow j) f N),
      Scheme.Modules.IsSectionBasis f (𝓛₀.tensorPow j) 𝔓.σ ∧
      L.translate (letI := L.pointGroup (𝟙 (Spec (CommRingCat.of k))); b * a⁻¹) ≫ 𝔓.toProj = 𝔓.toProj := by
  letI grp : Group (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) := L.pointGroup (𝟙 (Spec (CommRingCat.of k)))
  have : IsIntegral A := hA.isIntegral_of_field
  have : IsProper f := hA.proper
  obtain ⟨θ, u₀, hu₀f, hθ⟩ :=
    AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_pullbackSection_ne_zero_of_finrank_pos k f 𝓛₀ h𝓛₀ hpos
  obtain ⟨N₀, σ, V, hV, hfr⟩ :=
    AlgebraicGeometry.Polarisation.exists_isFrameOn_iSup_eq_top_of_iso_tensorPow_of_finrank_pos
      k f L hc hA 𝓛₀ h𝓛₀ hpos j hj (𝓛₀.tensorPow j) (Iso.refl _)
  have hInv : Scheme.Modules.IsInvertible (𝓛₀.tensorPow j) := h𝓛₀.tensorPow_monoidalV2 j
  have hfin := AlgebraicGeometry.Scheme.Modules.IsInvertible.finite_sections_of_isProper k f (𝓛₀.tensorPow j) hInv
  have hne : Nonempty A := by
    obtain ⟨x, -⟩ := (hA.connectedFibres ⟨⊥, Ideal.isPrime_bot⟩).nonempty
    exact ⟨x⟩
  obtain ⟨N, 𝔓, hσ⟩ :=
    AlgebraicGeometry.Scheme.Modules.exists_projPresentation_isSectionBasis_of_finite_sections_of_forall_exists_isFrameOn
      k f hne (𝓛₀.tensorPow j) hInv hfin (fun x => by
        have hx : x ∈ (iSup V : A.Opens) := by rw [hV]; trivial
        obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
        exact ⟨σ i, V i, hi, hfr i⟩)
  let u₀' : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f := ⟨u₀, hu₀f⟩
  let u : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f := b⁻¹ * u₀'
  have hbu : b * u = u₀' := mul_inv_cancel_left b u₀'
  have hZ : IsClosed ((Scheme.Modules.zeroSchemeIdeal θ).support : Set ↥A) :=
    (Scheme.Modules.zeroSchemeIdeal θ).support.isClosed
  have hu₀Z : u₀'.1.base (IsLocalRing.closedPoint k) ∉ ((Scheme.Modules.zeroSchemeIdeal θ).support : Set ↥A) :=
    fun h => hθ ((h𝓛₀.pullbackSection_eq_zero_iff_mem_support_monoidalV2 θ u₀).mpr h)
  obtain ⟨U, hUd, hUx⟩ :=
    GoodReductionJacobian.AbelianSchemePropertyBundle.exists_opens_dense_forall_mul_pow_inv_mul_pow_inv_notMem
      k f L hc hA _ hZ u₀' hu₀Z b u j (n - j - 1) (by omega)
  have hagree : ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
      x.1.base (IsLocalRing.closedPoint k) ∈ U → (a * x).1 ≫ 𝔓.toProj = (b * x).1 ≫ 𝔓.toProj := by
    intro x hxU
    refine AlgebraicGeometry.Polarisation.mul_comp_toProj_eq_mul_comp_toProj_of_forall_pullbackSection_eq_zero_imp_of_ne_zero
      k f L hc hA 𝓛₀ h𝓛₀ j n hjn 𝓝 e 𝔓 a b H θ x u ?_ ?_
    · rw [hbu]; exact hθ
    · exact fun h0 => hUx x hxU ((h𝓛₀.pullbackSection_eq_zero_iff_mem_support_monoidalV2 θ _).mp h0)
  have : IsSeparated (ProjSpace.π k N) := by unfold ProjSpace.π; infer_instance
  have hFG : L.translate a ≫ 𝔓.toProj = L.translate b ≫ 𝔓.toProj := by
    refine AlgebraicGeometry.Scheme.Hom.eq_of_forall_comp_eq_of_dense_of_isAlgClosed k f
      (L.translate a ≫ 𝔓.toProj) (L.translate b ≫ 𝔓.toProj) (ProjSpace.π k N) ?_ U hUd ?_
    · simp only [Category.assoc, 𝔓.toProj_π, RelativeGroupLaw.translate_over]
    · intro y hy hyU
      have key : ∀ c : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f, y ≫ L.translate c = (c * ⟨y, hy⟩).1 := by
        intro c
        have h1 := L.comp_translate_eq_mul (𝟙 (Spec (CommRingCat.of k))) ⟨y, hy⟩ c
        have h2 : GoodReductionJacobian.schemeHomOverComp (𝟙 (Spec (CommRingCat.of k))) (Category.comp_id _) c = c :=
          Subtype.ext (Category.id_comp _)
        rw [h2] at h1
        rw [h1]
        exact congrArg Subtype.val (hc.mul_comm _ _ _)
      rw [← Category.assoc, ← Category.assoc, key a, key b]
      exact hagree ⟨y, hy⟩ hyU
  have hTc : L.translate (b * a⁻¹) ≫ 𝔓.toProj = 𝔓.toProj := by
    have hcomm : b * a⁻¹ = a⁻¹ * b := hc.mul_comm _ _ _
    have hcancel : L.translate a⁻¹ ≫ L.translate a = 𝟙 A := by
      rw [← L.translate_mul]
      have : a⁻¹ * a = 1 := inv_mul_cancel a
      exact (congrArg L.translate this).trans L.translate_one
    rw [hcomm, show a⁻¹ * b = L.mul _ a⁻¹ b from rfl, L.translate_mul, Category.assoc, ← hFG, ← Category.assoc,
      hcancel, Category.id_comp]
  exact ⟨N, 𝔓, hσ, hTc⟩

end LefschetzPointSeparation

theorem lefschetz_points
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓛₀ : A.Modules) (h𝓛₀ : Scheme.Modules.IsInvertible 𝓛₀) (hK : KernelTrivial f L 𝓛₀)
    (hpos : letI : Algebra k Γ(A, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ le_top).hom.toAlgebra
      letI : Module k Γ(𝓛₀, ⊤) := Module.compHom _ (algebraMap k Γ(A, ⊤))
      0 < Module.finrank k Γ(𝓛₀, ⊤))
    (n : ℕ) (hn : 3 ≤ n) (𝓝 : A.Modules) (e : 𝓝 ≅ 𝓛₀.tensorPow n)
    (a b : Spec (CommRingCat.of k) ⟶ A) (ha : a ≫ f = 𝟙 _) (hb : b ≫ f = 𝟙 _) (hab : a ≠ b) :
    ∃ s : 𝟙_ A.Modules ⟶ 𝓝,
      Scheme.Modules.pullbackSection a s = 0 ∧ Scheme.Modules.pullbackSection b s ≠ 0 := by
  by_contra H
  push Not at H
  let a' : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f := ⟨a, ha⟩
  let b' : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f := ⟨b, hb⟩
  letI : Group (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) := L.pointGroup (𝟙 (Spec (CommRingCat.of k)))
  have : IsIntegral A := hA.isIntegral_of_field
  have : IsProper f := hA.proper
  have : Smooth f := hA.smooth
  have hnorm : ∀ x : A, IsIntegrallyClosed (A.presheaf.stalk x) := by
    have hF : IsField Γ(Spec (CommRingCat.of k), ⊤) :=
      (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.toMulEquiv.isField (Field.toIsField k)
    letI : Field Γ(Spec (CommRingCat.of k), ⊤) := hF.toField
    exact fun x => (AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk f x).2
  obtain ⟨θ, u₀, -, hθ⟩ :=
    Scheme.Modules.IsInvertible.exists_pullbackSection_ne_zero_of_finrank_pos k f 𝓛₀ h𝓛₀ hpos
  have hθ0 : θ ≠ 0 := by
    rintro rfl
    apply hθ
    rw [Scheme.Modules.pullbackSection_def]
    erw [Functor.map_zero]
    exact comp_zero
  obtain ⟨N, 𝔓, hσ, hT⟩ := LefschetzPointSeparation.exists_translate_comp_toProj_eq k f L hc hA 𝓛₀ h𝓛₀ hpos 2 n
    le_rfl hn 𝓝 e a' b' H
  obtain ⟨φ, hφ⟩ := LefschetzPointSeparation.exists_iso_fixing_sections 𝔓 hσ (L.translate (b' * a'⁻¹))
    (L.translate_over _) hT
  have hm : b' * a'⁻¹ ∈ kernelPts f L 𝓛₀ :=
    (mem_kernelPts_iff_nonempty_pullback_translate_iso k f L 𝓛₀ _).2
      (LefschetzPointSeparation.nonempty_pullback_iso hnorm h𝓛₀ θ hθ0 _ φ hφ)
  rw [kernelPts_eq_singleton_one_of_kernelTrivial f L 𝓛₀ h𝓛₀ hK, Set.mem_singleton_iff] at hm
  have hba : b' = a' := mul_inv_eq_one.mp hm
  exact hab (congrArg Subtype.val hba).symm

end AbelianMotives.ClassicalResults₂.VersalFamily
