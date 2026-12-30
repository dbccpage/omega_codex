import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.AffineSpace
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.FieldExtensionLimit
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ProjectiveObjects
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.CartesianBounds
import Gln.Functoriality.SmallRank.EtaleCohomology.AffineLine.ShriekVanishing
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
import Gln.Functoriality.SmallRank.EtaleCohomology.AffineLine.ShriekCalculus
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.Main
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace AffineOpenProjectiveEmbedding

theorem finiteType_sec {O : Type} [CommRing O] {M : SmallScheme₂} (fM : M ⟶ Sp O) [LocallyOfFiniteType fM]
    (V : M.Opens) (hV : IsAffineOpen V) :
    ((Scheme.ΓSpecIso (CommRingCat.of O)).inv ≫ fM.appLE ⊤ V le_top).hom.FiniteType := by
  have h1 := HasRingHomProperty.appLE (P := @LocallyOfFiniteType) fM ‹_› ⟨⊤, isAffineOpen_top _⟩ ⟨V, hV⟩ le_top
  rw [CommRingCat.hom_comp]
  refine RingHom.FiniteType.comp h1 (RingHom.FiniteType.of_surjective _ fun y => ⟨(Scheme.ΓSpecIso _).hom y, ?_⟩)
  simp


theorem exists_proj_aff {O : Type} [CommRing O] {M : SmallScheme₂} (fM : M ⟶ Sp O) [LocallyOfFiniteType fM]
    (V : M.Opens) (hV : IsAffineOpen V) :
    ∃ (X : SmallScheme₂) (f : X ⟶ Sp O) (j : V.toScheme ⟶ X), IsProj f ∧ IsOpenImmersion j ∧ j ≫ f = V.ι ≫ fM := by
  classical
  let φ : O →+* Γ(M, V) := ((Scheme.ΓSpecIso (CommRingCat.of O)).inv ≫ fM.appLE ⊤ V le_top).hom
  letI : Algebra O Γ(M, V) := φ.toAlgebra
  haveI : Algebra.FiniteType O Γ(M, V) := finiteType_sec fM V hV
  obtain ⟨n, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 this
  let b : Fin (n + 1) → Γ(M, V) := Fin.cons 1 fun k => g (MvPolynomial.X k)
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) O) := MvPolynomial.gradedAlgebra
  obtain ⟨ψ, hψ⟩ := ProjSpace.exists_algHom_away_apply_ratio_eq O n 0 b rfl
  have hsurj : Function.Surjective ψ := by
    have e : ψ.comp (MvPolynomial.aeval fun k => ProjSpace.ratio O n 0 k.succ) = g := by
      apply MvPolynomial.algHom_ext
      intro k
      simp [hψ, b]
    intro y
    obtain ⟨p, rfl⟩ := hg y
    exact ⟨_, congrArg (fun h => h p) e⟩
  haveI : IsAffine V.toScheme := hV
  haveI : IsClosedImmersion (Spec.map (CommRingCat.ofHom ψ.toRingHom)) :=
    IsClosedImmersion.spec_of_surjective _ hsurj
  let i : V.toScheme ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) O) :=
    hV.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫
      Proj.awayι _ (MvPolynomial.X 0) (ProjSpace.X_mem_one O n 0) one_pos
  haveI : IsImmersion i := by dsimp only [i]; infer_instance
  haveI : QuasiCompact i := quasiCompact_of_compactSpace i
  refine ⟨i.image, i.imageι ≫ ProjSpace.π O n, i.toImage, ⟨n, i.imageι, inferInstance, rfl⟩, inferInstance, ?_⟩
  rw [Scheme.Hom.toImage_imageι_assoc]
  dsimp only [i]
  rw [Category.assoc, Category.assoc, ProjSpace.awayι_comp_π, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have e2 : ψ.toRingHom.comp (algebraMap O _) = φ := ψ.comp_algebraMap
  rw [e2, hV.isoSpec_hom]
  change V.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (CommRingCat.of O)).inv ≫ fM.appLE ⊤ V (le_top.trans_eq rfl)) = _
  rw [Spec.map_comp, Scheme.Opens.toSpecΓ_SpecMap_appLE_assoc]
  simp only [Scheme.Hom.resLE, Category.assoc]
  rw [Scheme.Opens.toSpecΓ_top, Category.assoc, ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp,
    Iso.inv_hom_id, Spec.map_id, Category.comp_id,
    morphismRestrict_ι, Scheme.homOfLE_ι_assoc]

end AffineOpenProjectiveEmbedding
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace SchemeClosureExistence

theorem mem_range_of_closure {A B : SmallScheme₂} (m : A ⟶ B) [IsOpenImmersion m] (Z : Set A) (hZ : IsClosed Z) (t : A)
    (ht : m t ∈ closure (m '' Z)) : t ∈ Z := by
  by_contra hne
  have hU : IsOpen (m '' Zᶜ) := m.isOpenEmbedding.isOpenMap _ hZ.isOpen_compl
  obtain ⟨y, ⟨s, hs, rfl⟩, ⟨r, hr, e⟩⟩ := mem_closure_iff.1 ht _ hU ⟨t, hne, rfl⟩
  exact hs (m.isOpenEmbedding.injective e ▸ hr)

theorem exists_closure {S X X' V V' Γ : SmallScheme₂} (f : X ⟶ S) (f' : X' ⟶ S) (j : V ⟶ X) (j' : V' ⟶ X')
    [IsOpenImmersion j] [IsOpenImmersion j'] (q₁ : Γ ⟶ V') (q₂ : Γ ⟶ V) (w : q₁ ≫ j' ≫ f' = q₂ ≫ j ≫ f)
    [IsClosedImmersion (pullback.lift q₁ q₂ w)] [CompactSpace Γ] [QuasiSeparatedSpace ↥(pullback f' f)] :
    ∃ (G : SmallScheme₂) (p₁ : G ⟶ X') (p₂ : G ⟶ X) (hp : p₁ ≫ f' = p₂ ≫ f) (jΓ : Γ ⟶ G),
      IsClosedImmersion (pullback.lift p₁ p₂ hp) ∧ IsOpenImmersion jΓ ∧ jΓ ≫ p₁ = q₁ ≫ j' ∧ jΓ ≫ p₂ = q₂ ≫ j ∧
      Set.range jΓ = p₁ ⁻¹' Set.range j' ∩ p₂ ⁻¹' Set.range j := by
  let m := pullback.map (j' ≫ f') (j ≫ f) f' f j' j (𝟙 S) (by simp) (by simp)
  haveI : IsOpenImmersion m := MorphismProperty.pullbackMap (P := @IsOpenImmersion) inferInstance inferInstance rfl rfl
  let i := pullback.lift q₁ q₂ w ≫ m
  haveI : IsImmersion i := by dsimp only [i]; infer_instance
  haveI : QuasiCompact i := quasiCompact_of_compactSpace i
  have hp : (i.imageι ≫ pullback.fst f' f) ≫ f' = (i.imageι ≫ pullback.snd f' f) ≫ f := by
    simp [pullback.condition]
  have e0 : pullback.lift _ _ hp = i.imageι := by
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact pullback.lift_snd _ _ _
  have h₁ : i.toImage ≫ i.imageι ≫ pullback.fst f' f = q₁ ≫ j' := by
    rw [Scheme.Hom.toImage_imageι_assoc]; dsimp only [i, m, pullback.map]
    rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
  have h₂ : i.toImage ≫ i.imageι ≫ pullback.snd f' f = q₂ ≫ j := by
    rw [Scheme.Hom.toImage_imageι_assoc]; dsimp only [i, m, pullback.map]
    rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
  refine ⟨i.image, i.imageι ≫ pullback.fst f' f, i.imageι ≫ pullback.snd f' f, hp, i.toImage, ?_, inferInstance,
    h₁, h₂, ?_⟩
  · rw [e0]; infer_instance
  ext z
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨⟨q₁ g, ?_⟩, ⟨q₂ g, ?_⟩⟩
    · rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, h₁]
    · rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, h₂]
  · rintro ⟨h1, h2⟩
    have hm : i.imageι z ∈ Set.range m := by
      rw [Scheme.Pullback.range_map]
      exact ⟨by simpa [Scheme.Hom.comp_apply] using h1, by simpa [Scheme.Hom.comp_apply] using h2⟩
    obtain ⟨t, ht⟩ := hm
    have hcl : i.imageι z ∈ closure (Set.range i) := by
      rw [← Scheme.Hom.support_ker]
      exact (Scheme.IdealSheafData.range_subschemeι i.ker).le ⟨z, rfl⟩
    have hrange : Set.range i = m '' Set.range (pullback.lift q₁ q₂ w) := by
      rw [← Set.range_comp]; rfl
    rw [hrange, ← ht] at hcl
    obtain ⟨g, hg⟩ := mem_range_of_closure m _ (pullback.lift q₁ q₂ w).isClosedEmbedding.isClosed_range t hcl
    refine ⟨g, i.imageι.isClosedEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, Scheme.Hom.toImage_imageι, ← ht, ← hg]
    rfl

end SchemeClosureExistence
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace CompactifiedCorrespondence

theorem exists_G (Λ : Type) [CommRing Λ] {S X X' V V' Γ : SmallScheme₂} (f : X ⟶ S) (f' : X' ⟶ S) [IsProper f] [IsProper f']
    (hf : UniversalPushforwardBaseChange Λ f) (hf' : UniversalPushforwardBaseChange Λ f') (j : V ⟶ X) (j' : V' ⟶ X') [IsOpenImmersion j] [IsOpenImmersion j']
    (q₁ : Γ ⟶ V') (q₂ : Γ ⟶ V) (w : q₁ ≫ j' ≫ f' = q₂ ≫ j ≫ f)
    [IsClosedImmersion (pullback.lift q₁ q₂ w)] [CompactSpace Γ] [QuasiSeparatedSpace ↥(pullback f' f)] :
    ∃ (G : SmallScheme₂) (p₁ : G ⟶ X') (p₂ : G ⟶ X) (_ : p₁ ≫ f' = p₂ ≫ f) (jΓ : Γ ⟶ G),
      IsProper p₁ ∧ IsProper p₂ ∧ UniversalPushforwardBaseChange Λ p₁ ∧ UniversalPushforwardBaseChange Λ p₂ ∧
      IsOpenImmersion jΓ ∧ jΓ ≫ p₁ = q₁ ≫ j' ∧ jΓ ≫ p₂ = q₂ ≫ j ∧
      Set.range jΓ = p₁ ⁻¹' Set.range j' ∩ p₂ ⁻¹' Set.range j := by
  obtain ⟨G, p₁, p₂, hp, jΓ, hc, ho, h₁, h₂, hr⟩ := SchemeClosureExistence.exists_closure f f' j j' q₁ q₂ w
  have e₁ : p₁ = pullback.lift p₁ p₂ hp ≫ pullback.fst f' f := (pullback.lift_fst _ _ _).symm
  have e₂ : p₂ = pullback.lift p₁ p₂ hp ≫ pullback.snd f' f := (pullback.lift_snd _ _ _).symm
  have b₁ : UniversalPushforwardBaseChange Λ (pullback.fst f' f) := hf.bc (IsPullback.of_hasPullback f' f).flip
  have b₂ : UniversalPushforwardBaseChange Λ (pullback.snd f' f) := hf'.bc (IsPullback.of_hasPullback f' f)
  refine ⟨G, p₁, p₂, hp, jΓ, ?_, ?_, ?_, ?_, ho, h₁, h₂, hr⟩
  · rw [e₁]; infer_instance
  · rw [e₂]; infer_instance
  · rw [e₁]; exact UniversalPushforwardBaseChange.comp (universalPushforwardBaseChange_integral _) b₁
  · rw [e₂]; exact UniversalPushforwardBaseChange.comp (universalPushforwardBaseChange_integral _) b₂

end CompactifiedCorrespondence
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace ClopenClassRepresentatives

theorem fin_pts {k : Type} [Field k] [IsAlgClosed k] {X : SmallScheme₂} (f : X ⟶ Sp k) [LocallyOfFiniteType f]
    [TopologicalSpace.NoetherianSpace X] :
    ∃ (ι : Type) (_ : Finite ι) (z : ι → (Sp k ⟶ X)), (∀ i, z i ≫ f = 𝟙 _) ∧
      ∀ y : X, ∃ i, ∀ U : Set X, IsClopen U → (y ∈ U ↔ z i (IsLocalRing.closedPoint k) ∈ U) := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have hfin : (irreducibleComponents X).Finite := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hpt : ∀ I : irreducibleComponents X, ∃ v : X, v ∈ (I : Set X) ∧ IsClosed {v} := fun I => by
    have hI : IsIrreducible (I : Set X) := I.2.1
    obtain ⟨v, hv1, hv2⟩ := nonempty_inter_closedPoints hI.nonempty
      (isClosed_of_mem_irreducibleComponents _ I.2).isLocallyClosed
    exact ⟨v, hv1, hv2⟩
  choose v hvI hvc using hpt
  refine ⟨irreducibleComponents X, hfin.to_subtype, fun I => pointOfClosedPoint f (v I) (hvc I),
    fun I => pointOfClosedPoint_comp _ _ _, fun y => ?_⟩
  obtain ⟨I, hI, hyI⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible {y} isIrreducible_singleton
  refine ⟨⟨I, hI⟩, fun U hU => ?_⟩
  show y ∈ U ↔ pointOfClosedPoint f (v ⟨I, hI⟩) (hvc _) (IsLocalRing.closedPoint k) ∈ U
  have e : pointOfClosedPoint f (v ⟨I, hI⟩) (hvc _) (IsLocalRing.closedPoint k) = v ⟨I, hI⟩ :=
    pointOfClosedPoint_apply _ _ _ _
  rw [e]
  have hc : _root_.IsPreconnected I := hI.1.isConnected.isPreconnected
  constructor
  · intro hy
    exact hc.subset_isClopen hU ⟨y, hyI rfl, hy⟩ (hvI ⟨I, hI⟩)
  · intro hv
    exact hc.subset_isClopen hU ⟨v ⟨I, hI⟩, hvI ⟨I, hI⟩, hv⟩ (hyI rfl)

end ClopenClassRepresentatives
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles.PushExtensionByZero
variable {Λ : Type} [CommRing Λ]

theorem van_push {Γ H G : SmallScheme₂} [IsQuasiCompactSeparated G] {jH : Γ ⟶ H} {h : H ⟶ G} (hp : UniversalPushforwardBaseChange Λ h) {JH : D Λ H}
    {eH : DerivedArrowOver jH 0 (done Λ Γ) JH} (heH : eH.IsExt0) [JH.IsGE 0] {L : D Λ G} {π : DerivedArrowOver h 0 JH L} (hπ : π.IsPush) :
    VanOn L (Set.range (jH ≫ h))ᶜ := by
  intro y hy
  have sqy := IsPullback.of_hasPullback h y.x
  obtain ⟨φy, hbcy⟩ := exists_isBC sqy π (DerivedArrowOver.cartesianArrow (pullback.fst h y.x) JH) (DerivedArrowOver.cartesianArrow y.x L) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hφy : φy.IsPush := hp.baseChangeAlong_of_properBaseChange y.x φy π _ _ hbcy ⟨0, inferInstance⟩ hπ
  have hz : IsZero ((derivedEtalePullback Λ (pullback.fst h y.x)).obj JH) := by
    apply isZero_of_small
    intro z _
    have hz' := heH.2 (z.map (pullback.fst h y.x)) ?_
    · exact hz'.of_iso ((derivedPullbackCompIso Λ z.x (pullback.fst h y.x) _ rfl).app JH)
    · rintro ⟨t, ht⟩
      apply hy
      refine ⟨t, ?_⟩
      have e1 := congrArg (fun f => f z.pt) (pullback.condition (f := h) (g := y.x))
      simp only [Scheme.Hom.comp_apply] at e1 ⊢
      have ht' : jH t = pullback.fst h y.x z.pt := ht
      rw [ht', e1, Subsingleton.elim (pullback.snd h y.x z.pt) (IsLocalRing.closedPoint y.Ω)]
      rfl
  exact cpt_isZero_of_push hφy hz

theorem exists_isPush_extensionByZero {Γ H G : SmallScheme₂} [IsQuasiCompactSeparated G] [IsQuasiCompactSeparated Γ] {jH : Γ ⟶ H} [IsOpenImmersion jH] {h : H ⟶ G} (hp : UniversalPushforwardBaseChange Λ h)
    [IsOpenImmersion (jH ≫ h)] (sq : IsPullback jH (𝟙 Γ) h (jH ≫ h)) {JH : D Λ H} {JG : D Λ G}
    {eH : DerivedArrowOver jH 0 (done Λ Γ) JH} {e : DerivedArrowOver (jH ≫ h) 0 (done Λ Γ) JG} (heH : eH.IsExt0) (he : e.IsExt0) :
    ∃ ψ : DerivedArrowOver h 0 JH JG, ψ.IsPush ∧ eH.comp ψ (jH ≫ h) 0 = e := by
  have : JH.IsGE 0 := isGE_of_isExt0 heH 0
  obtain ⟨L, π, -, hπ⟩ := DerivedArrowOver.exists_push h JH 0
  obtain ⟨φ', hbc⟩ := exists_isBC sq π eH (DerivedArrowOver.cartesianArrow (jH ≫ h) L) heH.1 (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hφ' : φ'.IsPush := hp.baseChangeAlong_of_properBaseChange (jH ≫ h) φ' π eH _ hbc ⟨0, inferInstance⟩ hπ
  have hφ'c : φ'.IsCartesianOfDegree := (DerivedArrowOver.isPush_iff_isCartesianOfDegree φ').1 hφ'
  have hc1 : (eH.comp π (jH ≫ h) 0).IsCartesianOfDegree := by
    rw [← hbc.w]; exact hφ'c.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _
  have hE : (eH.comp π (jH ≫ h) 0).IsExt0 := ⟨hc1, van_push hp heH hπ⟩
  obtain ⟨a, ha, -⟩ := existsUnique_cartesian_comp_eq_of_ext0 he (eH.comp π (jH ≫ h) 0) hc1 0 (DerivedArrowOver.id (done Λ Γ))
  rw [DerivedArrowOver.id_comp] at ha
  have hac : a.IsCartesianOfDegree := isCartesianOfDegree_of_isExt0_comp_eq (IsPullback.id_vert (jH ≫ h)) (ja := jH ≫ h) (by simp) (by simp) hE he
    (DerivedArrowOver.id_isCartesianOfDegree (done Λ Γ)) (by rw [ha, DerivedArrowOver.id_comp])
  refine ⟨π.comp a h 0, hπ.comp ((DerivedArrowOver.isPush_iff_isCartesianOfDegree a).2 hac) (by simp) (by simp), ?_⟩
  rw [← DerivedArrowOver.comp_assoc eH π a (ef := jH ≫ h) (fg := h) (efg := jH ≫ h) (a := 0) (b := 0) (c := 0) rfl (by simp) (by simp)
    (by simp) (by simp) (by simp), ha]

theorem exists_isPush_extensionByZero_of_eq {Γ H G : SmallScheme₂} [IsQuasiCompactSeparated G] [IsQuasiCompactSeparated Γ] {jH : Γ ⟶ H} [IsOpenImmersion jH] {h : H ⟶ G} (hp : UniversalPushforwardBaseChange Λ h)
    {j : Γ ⟶ G} [IsOpenImmersion j] (hj : jH ≫ h = j) (sq : IsPullback jH (𝟙 Γ) h j) {JH : D Λ H} {JG : D Λ G}
    {eH : DerivedArrowOver jH 0 (done Λ Γ) JH} {e : DerivedArrowOver j 0 (done Λ Γ) JG} (heH : eH.IsExt0) (he : e.IsExt0) :
    ∃ ψ : DerivedArrowOver h 0 JH JG, ψ.IsPush ∧ eH.comp ψ j 0 hj = e := by
  subst hj
  exact exists_isPush_extensionByZero hp sq heH he

end NearbyCycles.PushExtensionByZero
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles.PreimageRangeCompactification

theorem pre_range {Γ W G : SmallScheme₂} (c : Γ ⟶ W) [IsImmersion c] [QuasiCompact c] [W.IsSeparated] (f : W ⟶ G)
    (j : Γ ⟶ G) [IsOpenImmersion j] (hc : c ≫ f = j) (z : c.image) (hz : (c.imageι ≫ f) z ∈ Set.range j) :
    z ∈ Set.range c.toImage := by
  let U : W.Opens := f ⁻¹ᵁ j.opensRange
  have hcU : Set.range c ⊆ Set.range U.ι := by
    rintro _ ⟨t, rfl⟩
    rw [Scheme.Opens.range_ι]
    show f (c t) ∈ j.opensRange
    rw [← Scheme.Hom.comp_apply, hc]
    exact ⟨t, rfl⟩
  let s : Γ ⟶ U := IsOpenImmersion.lift U.ι c hcU
  have hUr : Set.range (U.ι ≫ f) ⊆ Set.range j := by
    rintro _ ⟨u, rfl⟩
    exact u.2
  let r : U.toScheme ⟶ Γ := IsOpenImmersion.lift j (U.ι ≫ f) hUr
  have hsr : s ≫ r = 𝟙 Γ := by
    rw [← cancel_mono j]
    simp [s, r, hc]
  have : IsClosedImmersion (s ≫ r) := by rw [hsr]; infer_instance
  have : IsSeparated (r ≫ j) := by rw [IsOpenImmersion.lift_fac]; infer_instance
  have : IsSeparated r := IsSeparated.of_comp r j
  have : IsClosedImmersion s := IsClosedImmersion.of_comp s r
  have hR : Set.range c.imageι = closure (Set.range c) := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.Hom.support_ker]
  have hz' : c.imageι z ∈ closure (Set.range c) := hR ▸ ⟨z, rfl⟩
  have hzU : c.imageι z ∈ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    obtain ⟨t, ht⟩ := hz
    show f (c.imageι z) ∈ j.opensRange
    rw [← Scheme.Hom.comp_apply, ← ht]
    exact ⟨t, rfl⟩
  obtain ⟨u, hu⟩ := hzU
  by_contra hn
  have hus : u ∉ Set.range s := by
    rintro ⟨t, rfl⟩
    apply hn
    refine ⟨t, c.imageι.isClosedEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, c.toImage_imageι, ← hu, ← Scheme.Hom.comp_apply, IsOpenImmersion.lift_fac]
  have hO : IsOpen (U.ι '' (Set.range s)ᶜ) :=
    U.ι.isOpenEmbedding.isOpenMap _ s.isClosedEmbedding.isClosed_range.isOpen_compl
  obtain ⟨_, ⟨v, hv, hve⟩, ⟨t, rfl⟩⟩ := mem_closure_iff.1 hz' _ hO ⟨u, hus, hu⟩
  apply hv
  refine ⟨t, U.ι.isOpenEmbedding.injective ?_⟩
  rw [hve, ← Scheme.Hom.comp_apply, IsOpenImmersion.lift_fac]

theorem preimage_eq {Γ W G : SmallScheme₂} (c : Γ ⟶ W) [IsImmersion c] [QuasiCompact c] [W.IsSeparated] (f : W ⟶ G)
    (j : Γ ⟶ G) [IsOpenImmersion j] (hc : c ≫ f = j) : (c.imageι ≫ f) ⁻¹ᵁ j.opensRange = c.toImage.opensRange := by
  ext z
  constructor
  · intro hz
    exact pre_range c f j hc z hz
  · rintro ⟨t, rfl⟩
    show (c.imageι ≫ f) (c.toImage t) ∈ Set.range j
    rw [← Scheme.Hom.comp_apply, c.toImage_imageι_assoc, hc]
    exact ⟨t, rfl⟩

theorem exists_H {Λ : Type} [CommRing Λ] {V Γ G₁ G₂ : SmallScheme₂} [IsQuasiCompactSeparated G₁] (p₁ : G₁ ⟶ V) (p₂ : G₂ ⟶ V) [IsProper p₁]
    [IsProper p₂] (hp₁ : UniversalPushforwardBaseChange Λ p₁) (hp₂ : UniversalPushforwardBaseChange Λ p₂) (j₁ : Γ ⟶ G₁) (j₂ : Γ ⟶ G₂) [IsOpenImmersion j₁]
    [IsOpenImmersion j₂] [QuasiCompact j₁] (w : j₁ ≫ p₁ = j₂ ≫ p₂) :
    ∃ (H : SmallScheme₂) (jH : Γ ⟶ H) (_ : IsOpenImmersion jH) (h₁ : H ⟶ G₁) (h₂ : H ⟶ G₂), UniversalPushforwardBaseChange Λ h₁ ∧ UniversalPushforwardBaseChange Λ h₂ ∧
      jH ≫ h₁ = j₁ ∧ jH ≫ h₂ = j₂ ∧ h₁ ≫ p₁ = h₂ ≫ p₂ ∧ IsPullback jH (𝟙 Γ) h₁ j₁ ∧ IsPullback jH (𝟙 Γ) h₂ j₂ := by
  let c : Γ ⟶ pullback p₁ p₂ := pullback.lift j₁ j₂ w
  have e1 : c ≫ pullback.fst p₁ p₂ = j₁ := pullback.lift_fst _ _ _
  have e2 : c ≫ pullback.snd p₁ p₂ = j₂ := pullback.lift_snd _ _ _
  have : IsImmersion (c ≫ pullback.fst p₁ p₂) := by rw [e1]; infer_instance
  have : IsImmersion c := IsImmersion.of_comp c (pullback.fst p₁ p₂)
  have : QuasiCompact (c ≫ pullback.fst p₁ p₂) := by rw [e1]; infer_instance
  have : QuasiCompact c := QuasiCompact.of_comp c (pullback.fst p₁ p₂)
  have : IsQuasiCompactSeparated (pullback p₁ p₂) := IsQuasiCompactSeparated.of_hom (pullback.fst p₁ p₂)
  refine ⟨c.image, c.toImage, inferInstance, c.imageι ≫ pullback.fst p₁ p₂, c.imageι ≫ pullback.snd p₁ p₂,
    UniversalPushforwardBaseChange.comp (universalPushforwardBaseChange_integral _) (hp₂.bc (IsPullback.of_hasPullback p₁ p₂).flip),
    UniversalPushforwardBaseChange.comp (universalPushforwardBaseChange_integral _) (hp₁.bc (IsPullback.of_hasPullback p₁ p₂)),
    by rw [c.toImage_imageι_assoc, e1], by rw [c.toImage_imageι_assoc, e2],
    by rw [Category.assoc, Category.assoc, pullback.condition], ?_, ?_⟩
  · exact (IsOpenImmersion.isPullback (𝟙 Γ) c.toImage j₁ _ (by rw [c.toImage_imageι_assoc, e1, Category.id_comp])
      (preimage_eq c _ j₁ e1)).flip
  · exact (IsOpenImmersion.isPullback (𝟙 Γ) c.toImage j₂ _ (by rw [c.toImage_imageι_assoc, e2, Category.id_comp])
      (preimage_eq c _ j₂ e2)).flip

end NearbyCycles.PreimageRangeCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace FiniteCoverCompactification

theorem cpt {R : Type} [CommRing R] {X V U : SmallScheme₂} (f : X ⟶ Sp R) [IsSeparated f] (j : V ⟶ X) [IsOpenImmersion j] [IsAffine V]
    [LocallyOfFiniteType (j ≫ f)] (p : U ⟶ V) [IsFinite p] :
    ∃ (Ub : SmallScheme₂) (i : U ⟶ Ub) (pb : Ub ⟶ X), IsOpenImmersion i ∧ IsProper pb ∧ i ≫ pb = p ≫ j ∧
      pb ⁻¹' Set.range j = Set.range i ∧
      ∀ (Λ : Type) [CommRing Λ] (n : ℕ) [Tor Λ n], IsUnit (n : R) → UniversalPushforwardBaseChange Λ pb := by
  have : IsAffine U := isAffine_of_isAffineHom p
  have : LocallyOfFiniteType (p ≫ j ≫ f) := inferInstance
  obtain ⟨X₁, f₁, j₁, hf₁, hj₁, hw₁⟩ := AffineOpenProjectiveEmbedding.exists_proj_aff (p ≫ j ≫ f) ⊤ (isAffineOpen_top U)
  have : IsProper f₁ := hf₁.isProper
  let k : U ⟶ X₁ := U.topIso.inv ≫ j₁
  have hk : k ≫ f₁ = p ≫ j ≫ f := by simp [k, hw₁]
  have : IsOpenImmersion k := by dsimp only [k]; infer_instance
  let ι : U ⟶ pullback f₁ f := pullback.lift k (p ≫ j) (by rw [hk, Category.assoc])
  have hιf : ι ≫ pullback.fst f₁ f = k := pullback.lift_fst _ _ _
  have hιs : ι ≫ pullback.snd f₁ f = p ≫ j := pullback.lift_snd _ _ _
  have : IsImmersion ι := by
    have : IsImmersion (ι ≫ pullback.fst f₁ f) := by rw [hιf]; infer_instance
    exact IsImmersion.of_comp ι (pullback.fst f₁ f)
  have : QuasiCompact ι := by
    have : QuasiCompact (ι ≫ pullback.fst f₁ f ≫ f₁) := quasiCompact_of_compactSpace _
    exact QuasiCompact.of_comp ι (pullback.fst f₁ f ≫ f₁)
  refine ⟨ι.image, ι.toImage, ι.imageι ≫ pullback.snd f₁ f, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · rw [Scheme.Hom.toImage_imageι_assoc, hιs]
  · apply Set.Subset.antisymm
    · rintro z ⟨v, hv⟩
      have hyc : ι.imageι z ∈ closure (Set.range ι) := by
        have : ι.imageι z ∈ Set.range ι.imageι := ⟨z, rfl⟩
        rwa [Scheme.IdealSheafData.range_subschemeι, Scheme.Hom.support_ker] at this
      let m : pullback f₁ (j ≫ f) ⟶ pullback f₁ f :=
        pullback.lift (pullback.fst f₁ (j ≫ f)) (pullback.snd f₁ (j ≫ f) ≫ j)
          (by rw [pullback.condition, Category.assoc])
      have hmf : m ≫ pullback.fst f₁ f = pullback.fst f₁ (j ≫ f) := pullback.lift_fst _ _ _
      have hms : m ≫ pullback.snd f₁ f = pullback.snd f₁ (j ≫ f) ≫ j := pullback.lift_snd _ _ _
      have sq : IsPullback m (pullback.snd f₁ (j ≫ f)) (pullback.snd f₁ f) j := by
        refine IsPullback.of_right ?_ hms (IsPullback.of_hasPullback f₁ f)
        rw [hmf]; exact IsPullback.of_hasPullback f₁ (j ≫ f)
      have : IsOpenImmersion m := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq.flip inferInstance
      let ιV : U ⟶ pullback f₁ (j ≫ f) := pullback.lift k p (by rw [hk])
      have hιV : ιV ≫ m = ι := by
        apply pullback.hom_ext
        · rw [Category.assoc, hmf, pullback.lift_fst, hιf]
        · rw [Category.assoc, hms, pullback.lift_snd_assoc, hιs]
      have : UniversallyClosed (ιV ≫ pullback.snd f₁ (j ≫ f)) := by
        rw [pullback.lift_snd]; infer_instance
      have : UniversallyClosed ιV := UniversallyClosed.of_comp_of_isSeparated ιV (pullback.snd f₁ (j ≫ f))
      have hcl : IsClosed (Set.range ιV) := ιV.isClosedMap.isClosed_range
      have hzv : pullback.snd f₁ f (ι.imageι z) = j v := by rw [hv]; rfl
      obtain ⟨w', hw'1, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := pullback.snd f₁ f) (g := j)
        (ι.imageι z) v hzv
      set w := sq.isoPullback.inv w'
      have hmw : m w = ι.imageι z := by
        rw [← hw'1]; show (sq.isoPullback.inv ≫ m) w' = _; rw [IsPullback.isoPullback_inv_fst]
      have hwc : w ∈ closure (Set.range ιV) := by
        rw [m.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image, ← Set.range_comp]
        show m w ∈ closure (Set.range (ιV ≫ m).base)
        rw [hιV, hmw]; exact hyc
      rw [hcl.closure_eq] at hwc
      obtain ⟨u, hu⟩ := hwc
      refine ⟨u, ι.imageι.isClosedEmbedding.injective ?_⟩
      show (ι.toImage ≫ ι.imageι) u = _
      rw [Scheme.Hom.toImage_imageι, ← hmw, ← hu, ← hιV]; rfl
    · rintro _ ⟨u, rfl⟩
      refine ⟨p u, ?_⟩
      show (p ≫ j) u = (ι.toImage ≫ ι.imageι ≫ pullback.snd f₁ f) u
      rw [Scheme.Hom.toImage_imageι_assoc, hιs]
  · intro Λ _ n _ hn
    exact (universalPushforwardBaseChange_integral _).comp ((properBaseChange_of_isProj (Λ := Λ) hn hf₁).bc (IsPullback.of_hasPullback f₁ f))

end FiniteCoverCompactification
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles.PushExtensionByZeroGeneral
variable {Λ : Type} [CommRing Λ]

theorem vanOn_push_compl_range {Γ H G : SmallScheme₂} [IsQuasiCompactSeparated G] {jH : Γ ⟶ H} {h : H ⟶ G} (hp : UniversalPushforwardBaseChange Λ h) {K : D Λ Γ} {JH : D Λ H}
    {eH : DerivedArrowOver jH 0 K JH} (heH : eH.IsExt0) (a : ℤ) [JH.IsGE a] {L : D Λ G} {π : DerivedArrowOver h 0 JH L} (hπ : π.IsPush) :
    VanOn L (Set.range (jH ≫ h))ᶜ := by
  intro y hy
  have sqy := IsPullback.of_hasPullback h y.x
  obtain ⟨φy, hbcy⟩ := exists_isBC sqy π (DerivedArrowOver.cartesianArrow (pullback.fst h y.x) JH) (DerivedArrowOver.cartesianArrow y.x L) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hφy : φy.IsPush := hp.baseChangeAlong_of_properBaseChange y.x φy π _ _ hbcy ⟨a, inferInstance⟩ hπ
  have hz : IsZero ((derivedEtalePullback Λ (pullback.fst h y.x)).obj JH) := by
    apply isZero_of_small
    intro z _
    have hz' := heH.2 (z.map (pullback.fst h y.x)) ?_
    · exact hz'.of_iso ((derivedPullbackCompIso Λ z.x (pullback.fst h y.x) _ rfl).app JH)
    · rintro ⟨t, ht⟩
      apply hy
      refine ⟨t, ?_⟩
      have e1 := congrArg (fun f => f z.pt) (pullback.condition (f := h) (g := y.x))
      simp only [Scheme.Hom.comp_apply] at e1 ⊢
      have ht' : jH t = pullback.fst h y.x z.pt := ht
      rw [ht', e1, Subsingleton.elim (pullback.snd h y.x z.pt) (IsLocalRing.closedPoint y.Ω)]
      rfl
  exact cpt_isZero_of_push hφy hz

theorem exists_isPush_extensionByZero_general {Γ H G : SmallScheme₂} [IsQuasiCompactSeparated G] [IsQuasiCompactSeparated Γ] {jH : Γ ⟶ H} [IsOpenImmersion jH] {h : H ⟶ G} (hp : UniversalPushforwardBaseChange Λ h)
    {j : Γ ⟶ G} [IsOpenImmersion j] (hj : jH ≫ h = j) (sq : IsPullback jH (𝟙 Γ) h j) {K : D Λ Γ} (a : ℤ)
    [K.IsGE a] {JH : D Λ H} {JG : D Λ G} {eH : DerivedArrowOver jH 0 K JH} {e : DerivedArrowOver j 0 K JG} (heH : eH.IsExt0) (he : e.IsExt0) :
    ∃ ψ : DerivedArrowOver h 0 JH JG, ψ.IsPush ∧ eH.comp ψ j 0 hj = e := by
  subst hj
  have : JH.IsGE a := isGE_of_isExt0 heH a
  obtain ⟨L, π, -, hπ⟩ := DerivedArrowOver.exists_push h JH a
  obtain ⟨φ', hbc⟩ := exists_isBC sq π eH (DerivedArrowOver.cartesianArrow (jH ≫ h) L) heH.1 (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hφ' : φ'.IsPush := hp.baseChangeAlong_of_properBaseChange (jH ≫ h) φ' π eH _ hbc ⟨a, inferInstance⟩ hπ
  have hφ'c : φ'.IsCartesianOfDegree := (DerivedArrowOver.isPush_iff_isCartesianOfDegree φ').1 hφ'
  have hc1 : (eH.comp π (jH ≫ h) 0).IsCartesianOfDegree := by
    rw [← hbc.w]; exact hφ'c.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _
  have hE : (eH.comp π (jH ≫ h) 0).IsExt0 := ⟨hc1, vanOn_push_compl_range hp heH a hπ⟩
  obtain ⟨c, hc, -⟩ := existsUnique_cartesian_comp_eq_of_ext0 he (eH.comp π (jH ≫ h) 0) hc1 0 (DerivedArrowOver.id K)
  rw [DerivedArrowOver.id_comp] at hc
  have hcc : c.IsCartesianOfDegree := isCartesianOfDegree_of_isExt0_comp_eq (IsPullback.id_vert (jH ≫ h)) (ja := jH ≫ h) (by simp) (by simp) hE he
    (DerivedArrowOver.id_isCartesianOfDegree K) (by rw [hc, DerivedArrowOver.id_comp])
  refine ⟨π.comp c h 0, hπ.comp ((DerivedArrowOver.isPush_iff_isCartesianOfDegree c).2 hcc) (by simp) (by simp), ?_⟩
  rw [← DerivedArrowOver.comp_assoc eH π c (ef := jH ≫ h) (fg := h) (efg := jH ≫ h) (a := 0) (b := 0) (c := 0) rfl (by simp) (by simp)
    (by simp) (by simp) (by simp), hc]

end NearbyCycles.PushExtensionByZeroGeneral
end
end
