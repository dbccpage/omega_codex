import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.JacobianExistenceOfFiniteBySections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.BaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.PreimageBasicOpen

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂.Finite
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

section Frames
variable {X : Scheme.{0}} {M : X.Modules}

abbrev res (s : Γ(M, ⊤)) (V : X.Opens) : Γ(M, V) := M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s

theorem res_smul {s t : Γ(M, ⊤)} {U V : X.Opens} (h : V ≤ U) {g : Γ(X, U)} (hg : g • res s U = res t U) :
    X.presheaf.map (homOfLE h).op g • res s V = res t V := by
  have := congrArg (M.presheaf.map (homOfLE h).op) hg
  rw [Scheme.Modules.map_smul] at this
  convert this using 2
  · change _ = (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫ M.presheaf.map (homOfLE _).op) _
    rw [← M.presheaf.map_comp]; rfl
  · change _ = (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫ M.presheaf.map (homOfLE _).op) _
    rw [← M.presheaf.map_comp]; rfl

theorem le_basicOpen {s t : Γ(M, ⊤)} {U V : X.Opens} (h : V ≤ U) {g : Γ(X, U)} (hg : g • res s U = res t U)
    (hs : Function.Bijective fun a : Γ(X, V) => a • res s V) (ht : Function.Bijective fun a : Γ(X, V) => a • res t V) :
    V ≤ X.basicOpen g := by
  obtain ⟨a, ha⟩ := ht.2 (res s V)
  have hunit : a * X.presheaf.map (homOfLE h).op g = 1 := by
    apply hs.1
    change (a * _) • _ = (1 : Γ(X, V)) • _
    rw [mul_smul, res_smul h hg]
    exact ha.trans (one_smul _ _).symm
  have hu : IsUnit (X.presheaf.map (homOfLE h).op g) := isUnit_iff_exists_inv'.mpr ⟨a, hunit⟩
  have := X.basicOpen_of_isUnit hu
  rw [Scheme.basicOpen_res] at this
  exact this.ge.trans inf_le_right

theorem bijective_of_le_basicOpen {s t : Γ(M, ⊤)} {U V : X.Opens} {g : Γ(X, U)} (h : V ≤ X.basicOpen g) (hg : g • res s U = res t U)
    (hs : Function.Bijective fun a : Γ(X, V) => a • res s V) : Function.Bijective fun a : Γ(X, V) => a • res t V := by
  have h₁ := res_smul h (res_smul (X.basicOpen_le g) hg)
  have hu : IsUnit (X.presheaf.map (homOfLE h).op (X.presheaf.map (homOfLE (X.basicOpen_le g)).op g)) :=
    (X.toRingedSpace.isUnit_res_basicOpen g).map _
  obtain ⟨u, hu⟩ := hu
  rw [← hu] at h₁
  have : (fun a : Γ(X, V) => a • res t V) = (fun a : Γ(X, V) => a • res s V) ∘ fun a => a * (u : Γ(X, V)) := by
    funext a
    simp only [Function.comp_apply, mul_smul, h₁]
  rw [this]
  exact hs.comp u.mulRight.bijective

end Frames

theorem exists_mem_chart (R : Type) [CommRing R] (N : ℕ) (y : Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)) :
    ∃ i : Fin (N + 1), y ∈ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X i) := by
  let j : Fin (N + 1) := (ProjSpace.affineOpenCover R N).openCover.idx y
  have hc : y ∈ Set.range ((ProjSpace.affineOpenCover R N).openCover.f j).base :=
    (ProjSpace.affineOpenCover R N).openCover.covers y
  refine ⟨j, ?_⟩
  have h2 : y ∈ (Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
      (MvPolynomial.X j) (ProjSpace.X_mem_one R N j) one_pos).opensRange :=
    Scheme.Hom.mem_opensRange.mpr hc
  rwa [Proj.opensRange_awayι] at h2

theorem isProper_toProj {R : Type} [CommRing R] {X : Scheme.{0}} {f : X ⟶ Spec (.of R)} [IsProper f] {M : X.Modules} {N : ℕ}
    (𝔓 : M.ProjPresentation f N) : IsProper 𝔓.toProj :=
  haveI : IsProper (𝔓.toProj ≫ ProjSpace.π R N) := by rw [𝔓.toProj_π]; infer_instance
  IsProper.of_comp 𝔓.toProj (ProjSpace.π R N)

theorem isFinite_of_isAlgClosed (k : Type) [Field k] [IsAlgClosed k] {X : Scheme.{0}} (t : X ⟶ Spec (.of k)) [IsProper t] {M : X.Modules}
    (hM : M.FiniteBySections t) {N : ℕ} (𝔓 : M.ProjPresentation t N) : IsFinite 𝔓.toProj := by
  obtain ⟨n, 𝔔, h𝔔⟩ := hM
  haveI := isProper_toProj 𝔓
  by_contra hfin
  have hnlqf : ¬ LocallyQuasiFinite 𝔓.toProj := fun h => hfin (IsFinite.of_isProper_of_locallyQuasiFinite _)
  obtain ⟨x, hxc, hx⟩ : ∃ x : X, IsClosed ({x} : Set X) ∧ ¬ 𝔓.toProj.QuasiFiniteAt x := by
    have hne : ((𝔓.toProj.quasiFiniteLocus : Set X)ᶜ).Nonempty := by
      rw [Set.nonempty_compl]
      intro htop
      apply hnlqf
      rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff]
      exact TopologicalSpace.Opens.ext (htop.trans TopologicalSpace.Opens.coe_top.symm)
    haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace t
    obtain ⟨x, hx, hxc⟩ := IsClosed.exists_closed_singleton (𝔓.toProj.quasiFiniteLocus.isOpen.isClosed_compl) hne
    exact ⟨x, hxc, fun h => hx (Scheme.Hom.mem_quasiFiniteLocus.mpr h)⟩
  obtain ⟨Z, hZc, hZi, hxZ, hZne, hZfib⟩ :=
    Scheme.Hom.exists_isClosed_irreducible_subset_fiber_of_not_quasiFiniteAt 𝔓.toProj x hx
  have hyc : IsClosed ({𝔓.toProj.base x} : Set _) := by
    have := (𝔓.toProj.isClosedMap) _ hxc
    rwa [Set.image_singleton] at this
  have hZy : Z ⊆ 𝔓.toProj.base ⁻¹' {𝔓.toProj.base x} := by rwa [hyc.closure_eq] at hZfib
  obtain ⟨i, hi⟩ := exists_mem_chart k N (𝔓.toProj.base x)
  obtain ⟨j, hj⟩ := exists_mem_chart k n (𝔔.toProj.base x)
  let U : X.Opens := 𝔓.toProj ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) (MvPolynomial.X i)
  let V : X.Opens := 𝔔.toProj ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X j)
  have hZU : Z ⊆ (U : Set X) := fun z hz => by
    change 𝔓.toProj.base z ∈ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) (MvPolynomial.X i)
    have : 𝔓.toProj.base z = 𝔓.toProj.base x := hZy hz
    rw [this]; exact hi
  obtain ⟨g, hg⟩ := (𝔓.frame i U le_rfl).2 (res (𝔔.σ j) U)
  have hxg : x ∈ X.basicOpen g :=
    le_basicOpen (V := U ⊓ V) inf_le_left hg (𝔓.frame i _ inf_le_left) (𝔔.frame j _ inf_le_right) ⟨hZU hxZ, hj⟩
  have hZg : Z ⊆ X.basicOpen g :=
    (Scheme.subset_basicOpen_or_disjoint_of_isProper_of_isIrreducible k t Z hZc hZi U hZU g).resolve_right
      fun h => Set.disjoint_left.mp h hxZ hxg
  have hZV : Z ⊆ (V : Set X) := fun z hz =>
    (𝔔.mem_preimage_basicOpen_iff j z).mpr ⟨X.basicOpen g, hZg hz, fun W hW =>
      bijective_of_le_basicOpen hW hg (𝔓.frame i W (hW.trans (X.basicOpen_le g)))⟩
  have hV : IsAffineOpen V :=
    (Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one k n j) one_pos).preimage 𝔔.toProj
  refine hZne (Set.eq_singleton_iff_unique_mem.mpr ⟨hxZ, fun z hz => ?_⟩)
  by_contra hzx
  obtain ⟨a, ha, hza⟩ := hV.exists_basicOpen_le (V := ⟨{x}ᶜ, hxc.isOpen_compl⟩) ⟨z, hzx⟩ (hZV hz)
  rcases Scheme.subset_basicOpen_or_disjoint_of_isProper_of_isIrreducible k t Z hZc hZi V hZV a with h | h
  · exact ha (h hxZ) rfl
  · exact Set.disjoint_left.mp h hz hza

theorem exists_geometric_point (R : Type) [CommRing R] (s : Spec (.of R)) :
    ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (ψ : R →+* k) (z : Spec (.of k)), (Spec.map (CommRingCat.ofHom ψ)).base z = s := by
  let p : PrimeSpectrum R := s
  refine ⟨AlgebraicClosure p.asIdeal.ResidueField, inferInstance, inferInstance,
    (algebraMap p.asIdeal.ResidueField _).comp (algebraMap R _), (⊥ : PrimeSpectrum (AlgebraicClosure p.asIdeal.ResidueField)), ?_⟩
  apply PrimeSpectrum.ext
  change RingHom.ker ((algebraMap p.asIdeal.ResidueField (AlgebraicClosure p.asIdeal.ResidueField)).comp (algebraMap R _)) = p.asIdeal
  rw [RingHom.ker_comp_of_injective _ (RingHom.injective _), Ideal.ker_algebraMap_residueField]

theorem isFinite_of_fibres {R : Type} [CommRing R] {X : Scheme.{0}} (f : X ⟶ Spec (.of R)) [IsProper f] {M : X.Modules} {N : ℕ}
    (𝔓 : M.ProjPresentation f N)
    (h : ∀ (k : Type) [Field k] [IsAlgClosed k] (ψ : R →+* k) (Y : Scheme.{0}) (f' : Y ⟶ Spec (.of k)) (c : Y ⟶ X),
      IsPullback c f' f (Spec.map (CommRingCat.ofHom ψ)) → ((Scheme.Modules.pullback c).obj M).FiniteBySections f') :
    IsFinite 𝔓.toProj := by
  haveI := isProper_toProj 𝔓
  haveI : LocallyQuasiFinite 𝔓.toProj := by
    refine LocallyQuasiFinite.of_finite_preimage_singleton _ fun y => ?_
    obtain ⟨k, _, _, ψ, z, hz⟩ := exists_geometric_point R ((ProjSpace.π R N).base y)
    letI : Algebra R k := ψ.toAlgebra
    have sq := IsPullback.of_hasPullback f (Spec.map (CommRingCat.ofHom (algebraMap R k)))
    obtain ⟨𝔓', -, -, sq'⟩ := 𝔓.exists_baseChange_of_isPullback sq
    haveI := isFinite_of_isAlgClosed k _ (h k (algebraMap R k) _ _ _ sq) 𝔓'
    obtain ⟨y', hy', -⟩ := Scheme.exists_preimage_of_isPullback (ProjSpace.isPullback_map R k N) y z hz.symm
    refine ((𝔓'.toProj.finite_preimage_singleton y').image
      (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R k)))).base).subset fun x hx => ?_
    obtain ⟨x', h₁, h₂⟩ := Scheme.exists_preimage_of_isPullback sq' x y' (Eq.trans hx hy'.symm)
    exact ⟨x', h₂, h₁⟩
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

end AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂.Finite
