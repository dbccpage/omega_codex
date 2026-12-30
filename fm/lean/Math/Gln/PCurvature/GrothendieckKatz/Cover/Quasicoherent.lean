import Gln.PCurvature.GrothendieckKatz.Cover.Defs

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Module
open scoped Matrix

namespace GrothendieckKatz

namespace Quasicoherent

variable {X Y : Scheme.{0}} {E : X.Modules} {U V W : X.Opens} {n : ℕ}

def combination (e : Fin n → Γ(E, U)) (h : V ≤ U) : (Fin n → Γ(X, V)) →ₗ[Γ(X, V)] Γ(E, V) :=
  Fintype.linearCombination _ fun i => E.presheaf.map (homOfLE h).op (e i)

theorem map_map (f : V ⟶ U) (g : W ⟶ V) (m : Γ(E, U)) :
    E.presheaf.map g.op (E.presheaf.map f.op m) = E.presheaf.map (g ≫ f).op m :=
  (E.presheaf.map_comp_apply f.op g.op m).symm

theorem map_combination (e : Fin n → Γ(E, U)) (h : V ≤ U) (g : W ⟶ V) (c : Fin n → Γ(X, V)) :
    E.presheaf.map g.op (combination e h c) =
      combination e (g.le.trans h) fun i => X.presheaf.map g.op (c i) := by
  simp only [combination, Fintype.linearCombination_apply, map_sum, Scheme.Modules.map_smul,
    map_map]
  rfl

theorem bijective_combination_iff (e : Fin n → Γ(E, U)) (h : V ≤ U) :
    Function.Bijective (combination e h) ↔
      ∃ b : Basis (Fin n) Γ(X, V) Γ(E, V), ∀ i, b i = E.presheaf.map (homOfLE h).op (e i) := by
  refine ⟨fun H => ⟨(Pi.basisFun _ _).map (.ofBijective _ H), fun i => ?_⟩, fun ⟨b, hb⟩ => ?_⟩
  · rw [Basis.map_apply, LinearEquiv.ofBijective_apply, Pi.basisFun_apply, combination,
      Fintype.linearCombination_apply_single, one_smul]
  · have : ⇑(combination e h) = b.equivFun.symm := funext fun c => by
      simp only [combination, Fintype.linearCombination_apply, Basis.equivFun_symm_apply, hb]
    exact this ▸ b.equivFun.symm.bijective

def IsLocalBasis (e : Fin n → Γ(E, U)) : Prop :=
  ∀ (V : X.Opens) (h : V ≤ U) (x : X), x ∈ V →
    ∃ (W : X.Opens) (hW : W ≤ V), x ∈ W ∧ Function.Bijective (combination e (hW.trans h))

theorem IsLocalBasis.exists_cover {e : Fin n → Γ(E, U)} (he : IsLocalBasis e) (h : V ≤ U) :
    ∃ (ι : Type) (W : ι → X.Opens) (g : ∀ a, W a ⟶ V),
      V ≤ iSup W ∧ ∀ a, Function.Bijective (combination e ((g a).le.trans h)) := by
  choose W hW hmem hbij using fun x : {x : X // x ∈ V} => he V h x.1 x.2
  exact ⟨_, W, fun a => homOfLE (hW a),
    fun x hx => TopologicalSpace.Opens.mem_iSup.2 ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩, hbij⟩

theorem IsLocalBasis.injective {e : Fin n → Γ(E, U)} (he : IsLocalBasis e) (h : V ≤ U) :
    Function.Injective (combination e h) := by
  obtain ⟨ι, W, g, hcover, hbij⟩ := he.exists_cover h
  refine fun c c' hc => funext fun i => X.sheaf.eq_of_locally_eq' W V g hcover _ _ fun a => ?_
  have := congrArg (E.presheaf.map (g a).op) hc
  rw [map_combination, map_combination] at this
  exact congrFun ((hbij a).1 this) i

theorem IsLocalBasis.surjective {e : Fin n → Γ(E, U)} (he : IsLocalBasis e) (h : V ≤ U) :
    Function.Surjective (combination e h) := by
  intro m
  obtain ⟨ι, W, g, hcover, hbij⟩ := he.exists_cover h
  choose c hc using fun a => (hbij a).2 (E.presheaf.map (g a).op m)
  have hcompat (a b : ι) {T : X.Opens} (p : T ⟶ W a) (q : T ⟶ W b) :
      (fun i => X.presheaf.map p.op (c a i)) = fun i => X.presheaf.map q.op (c b i) := by
    apply he.injective (p.le.trans ((g a).le.trans h))
    rw [← map_combination e ((g a).le.trans h) p, ← map_combination e ((g b).le.trans h) q,
      hc, hc, map_map, map_map]
    rfl
  have hglue (i : Fin n) : ∃ d : Γ(X, V), ∀ a, X.presheaf.map (g a).op d = c a i :=
    (X.sheaf.existsUnique_gluing' W V g hcover (fun a => c a i)
      fun a b => congrFun (hcompat a b _ _) i).exists
  choose d hd using hglue
  have hlocal (a : ι) :
      E.presheaf.map (g a).op (combination e h d) = E.presheaf.map (g a).op m := by
    simp only [map_combination, hd, hc]
  exact ⟨d, TopCat.Sheaf.eq_of_locally_eq' ⟨_, E.isSheaf⟩ W V g hcover _ _ hlocal⟩

theorem IsLocalBasis.isFrame {e : Fin n → Γ(E, U)} (he : IsLocalBasis e) : IsFrame e :=
  fun _ h => (bijective_combination_iff e h).1 ⟨he.injective h, he.surjective h⟩

theorem exists_basis_of_semilinear {R S M N : Type} [CommRing R] [CommRing S] [AddCommGroup M]
    [AddCommGroup N] [Module R M] [Module S N] (b : Basis (Fin n) R M) (σ : R ≃+* S) (φ : M ≃+ N)
    (h : ∀ r m, φ (r • m) = σ r • φ m) : ∃ b' : Basis (Fin n) S N, ∀ i, b' i = φ (b i) :=
  letI : Module R N := Module.compHom N σ.toRingHom
  ⟨(b.map (φ.toLinearEquiv h)).mapCoeffs σ fun _ _ => rfl, fun i => Basis.mapCoeffs_apply _ _ _ i⟩

theorem exists_basis_basicOpen {R : CommRingCat.{0}} {M : (Spec R).Modules} [M.IsQuasicoherent]
    (e : Basis (Fin n) Γ(Spec R, ⊤) Γ(M, ⊤)) {V : (Spec R).Opens} {f : R}
    (hV : PrimeSpectrum.basicOpen f = V) :
    ∃ b : Basis (Fin n) Γ(Spec R, V) Γ(M, V), ∀ i, b i = M.presheaf.map V.leTop.op (e i) := by
  let φ : Γ(M, ⊤) →ₗ[R] Γ(M, V) := ((modulesSpecToSheaf.obj M).obj.map V.leTop.op).hom
  have : IsLocalizedModule (.powers f) φ := by
    subst hV
    exact (isIso_fromTildeΓ_iff_isLocalizing M).1 inferInstance f
  have : IsLocalization.Away f Γ(Spec R, V) := by
    subst hV
    exact StructureSheaf.IsLocalization.to_basicOpen R f
  let b : Basis (Fin n) R Γ(M, ⊤) := e.mapCoeffs (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv
    fun r m => congrArg (fun s : Γ(Spec R, ⊤) => s • m) ((Scheme.ΓSpecIso R).hom_inv_id_apply r)
  refine ⟨b.ofIsLocalizedModule Γ(Spec R, V) (.powers f) φ, fun i => ?_⟩
  rw [Basis.ofIsLocalizedModule_apply]
  exact congrArg φ (e.mapCoeffs_apply _ _ i)

theorem isFrame_spec {R : CommRingCat.{0}} {M : (Spec R).Modules} [M.IsQuasicoherent]
    (e : Basis (Fin n) Γ(Spec R, ⊤) Γ(M, ⊤)) : IsFrame e := by
  refine IsLocalBasis.isFrame fun V _ x hx => ?_
  obtain ⟨W, ⟨f, hf⟩, hxW, hWV⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.1 (PrimeSpectrum.isBasis_basic_opens (R := R)) hx
  exact ⟨W, hWV, hxW, (bijective_combination_iff _ _).2 (exists_basis_basicOpen e hf)⟩

theorem isFrame_of_restrict (j : Y ⟶ X) [IsOpenImmersion j] {e : Fin n → Γ(E, j ''ᵁ ⊤)}
    (he : IsFrame fun i => (E.restrictAppIso j ⊤).inv (e i)) : IsFrame e := by
  intro V h
  obtain ⟨W, rfl⟩ : ∃ W, j ''ᵁ W = V := ⟨j ⁻¹ᵁ V, by
    rwa [j.image_preimage_eq_opensRange_inf, inf_eq_right, ← j.image_top_eq_opensRange]⟩
  obtain ⟨b, hb⟩ := he W le_top
  obtain ⟨b', hb'⟩ := exists_basis_of_semilinear b (j.appIso W).symm.commRingCatIsoToRingEquiv
    (E.restrictAppIso j W).addCommGroupIsoToAddEquiv fun _ _ => rfl
  exact ⟨b', fun i => (hb' i).trans (hb i)⟩

theorem isFrame_of_image_eq [E.IsQuasicoherent] {R : CommRingCat.{0}} (j : Spec R ⟶ X)
    [IsOpenImmersion j] (hU : j ''ᵁ ⊤ = U) (e : Basis (Fin n) Γ(X, U) Γ(E, U)) : IsFrame e := by
  subst hU
  obtain ⟨b, hb⟩ := exists_basis_of_semilinear e (j.appIso ⊤).commRingCatIsoToRingEquiv
    (E.restrictAppIso j ⊤).symm.addCommGroupIsoToAddEquiv
    fun r m => ConcreteCategory.congr_hom (Scheme.Modules.smul_restrictAppIso_inv j E ⊤ r) m
  have hframe := isFrame_spec b
  rw [funext hb] at hframe
  exact isFrame_of_restrict j hframe

theorem isQuasicoherent (M : SheafOfModules.{0} X.ringCatSheaf) (_ : M.IsLocallyFree) :
    M.IsQuasicoherent :=
  inferInstance

end Quasicoherent

theorem isFrame_of_basis {X : Scheme.{0}} {E : X.Modules} [SheafOfModules.IsLocallyFree E]
    [SheafOfModules.IsFiniteType E] {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (e : Basis (Fin n) Γ(X, U) Γ(E, U)) : IsFrame e :=
  have := Quasicoherent.isQuasicoherent E ‹_›
  Quasicoherent.isFrame_of_image_eq hU.fromSpec
    (hU.fromSpec.image_top_eq_opensRange.trans hU.opensRange_fromSpec) e

end GrothendieckKatz
