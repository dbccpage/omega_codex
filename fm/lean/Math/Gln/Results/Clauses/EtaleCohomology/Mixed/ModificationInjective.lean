import Gln.Results.Clauses.EtaleCohomology.Mixed.GeometricSteps

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Function EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Mixed

namespace ModificationInjective

variable {Λ : Type} [CommRing Λ] {W X Y Z : Scheme.{0}}

theorem as₀ {e : W ⟶ X} {f : X ⟶ Y} {g : Y ⟶ Z} {J : D Λ W} {K : D Λ X} {L : D Λ Y} {M : D Λ Z} (α : DerivedArrowOver e 0 J K) (φ : DerivedArrowOver f 0 K L) (ψ : DerivedArrowOver g 0 L M)
    {ef efg} (fg) (h₁ : e ≫ f = ef) (h₃ : ef ≫ g = efg) (h₂ : f ≫ g = fg := by simp) :
    (α.comp φ ef 0 h₁ rfl).comp ψ efg 0 h₃ rfl = α.comp (φ.comp ψ fg 0 h₂ rfl) efg 0 (by rw [← h₂, ← h₃, ← h₁]; simp) rfl :=
  DerivedArrowOver.comp_assoc α φ ψ h₁ h₂ h₃ rfl rfl rfl

theorem isZero_derivedEtalePullback_of_vanOn {K : D Λ X} {T : Set X} (h : VanOn K T) (g : Y ⟶ X) (hg : ∀ y, g y ∈ T) : IsZero ((derivedEtalePullback Λ g).obj K) := by
  have : IsIso (0 : (derivedEtalePullback Λ g).obj K ⟶ (derivedEtalePullback Λ g).obj K) := isIso_of_small4j _ fun x _ => by
    have z : IsZero ((derivedEtalePullback Λ x.x).obj ((derivedEtalePullback Λ g).obj K)) :=
      (h (x.map g) (hg x.pt)).of_iso ((derivedPullbackCompIso Λ x.x g _ rfl).app K)
    rw [z.eq_of_src ((derivedEtalePullback Λ x.x).map 0) (𝟙 _)]; infer_instance
  rw [IsZero.iff_id_eq_zero, ← IsIso.hom_inv_id (0 : (derivedEtalePullback Λ g).obj K ⟶ (derivedEtalePullback Λ g).obj K), zero_comp]

theorem vanOn_push [IsQuasiCompactSeparated X] {π : Y ⟶ X} (hπ : UniversalPushforwardBaseChange Λ π) {K : D Λ Y} {L : D Λ X} {φ : DerivedArrowOver π 0 K L} (hφ : φ.IsPush) (hK : Bdd K) {T : Set X}
    (h : VanOn K (π ⁻¹' T)) : VanOn L T := fun x hx => by
  have sq := IsPullback.of_hasPullback π x.x
  obtain ⟨φ', H⟩ := exists_isBC_cart sq φ
  have : IsQuasiCompactSeparated (Sp x.Ω) := ⟨inferInstance, inferInstance⟩
  have hp := hπ π (𝟙 Y) (𝟙 X) (IsPullback.of_horiz_isIso ⟨by simp⟩) x.x _ _ _ _ H hK hφ
  have z := isZero_derivedEtalePullback_of_vanOn h (pullback.fst π x.x) fun y => by
    have e : pullback.snd π x.x y = IsLocalRing.closedPoint x.Ω := Subsingleton.elim (α := PrimeSpectrum x.Ω) _ _
    change (pullback.fst π x.x ≫ π) y ∈ T
    rw [sq.w]
    change x.x (pullback.snd π x.x y) ∈ T
    rw [e]; exact hx
  have e : DerivedArrowOver.ofD₀ (𝟙 ((derivedEtalePullback Λ x.x).obj L)) = DerivedArrowOver.ofD₀ 0 :=
    (hp 0 0 rfl _).1 (DerivedArrowOver.derivedArrowOver_ext (((shiftFunctor _ (0 : ℤ)).map_isZero z).eq_of_tgt _ _))
  rw [IsZero.iff_id_eq_zero]
  exact mk₀_inj' ((DerivedArrowOver.ofD_bijective _ _ _).1 e)

theorem vanOn_sub (S : St_Sub Λ) (U : X.Opens) (F : Sh Λ X) : VanOn ((singleTerm₂ Λ X).obj ((sub Λ U).obj F)) (U : Set X)ᶜ := fun x hx =>
  ((singleTerm₂ Λ _).map_isZero (S.outside x.x U F fun y => by
    rw [show y = IsLocalRing.closedPoint x.Ω from Subsingleton.elim (α := PrimeSpectrum x.Ω) _ _]; exact hx)).of_iso
    (((pb Λ x.x).mapDerivedCategorySingleFunctor 0).app _)

theorem exists_tri (S : St_Sub Λ) (U : X.Opens) : ∃ (Z : Scheme.{0}) (i : Z ⟶ X) (_ : IsClosedImmersion i) (K₁ K₃ : D Λ X) (_ : Tri K₁ (done Λ X) K₃)
    (c : DerivedArrowOver i 0 (done Λ Z) K₃), Set.range i = (U : Set X)ᶜ ∧ c.IsPush ∧ VanOn K₁ (U : Set X)ᶜ ∧ Bdd K₁ := by
  let i := (Scheme.IdealSheafData.vanishingIdeal U.compl).subschemeι
  have hi : Set.range i = (U : Set X)ᶜ := by simp [i]
  obtain ⟨h, hS⟩ := S.exact i U (one Λ X) hi
  have := (S.push i).1
  refine ⟨_, i, inferInstance, _, _, Tri.ofSES hS, (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map ((constantSheafPullbackIso Λ i).hom.app _))).comp
    (DerivedArrowOver.ofSh ((etalePullbackPushAdj Λ i).counit.app ((pb Λ i).obj (one Λ X)))) i 0 (by simp) rfl, hi, ?_, vanOn_sub S U _, bounded_single₂ _⟩
  exact ((DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 ((DerivedArrowOver.ofD₀_isCartesianOfDegree _).2 inferInstance)).comp (DerivedArrowOver.counit_isPush _) _ _

theorem key (U : X.Opens) {L M : D Λ X} (hv : VanOn L (U : Set X)ᶜ) {M' : D Λ U} (χ : DerivedArrowOver U.ι 0 M' M) (hχ : χ.IsCartesianOfDegree) :
    Bijective fun a : DerivedArrowOver (𝟙 X) 0 M L => χ.comp a U.ι 0 (by simp) rfl :=
  key_bij_3g U.ι L (by rwa [U.range_ι]) χ hχ 0

theorem retraction (S : St_Sub Λ) [IsQuasiCompactSeparated X] {π : Y ⟶ X} (hπ : UniversalPushforwardBaseChange Λ π) (U : X.Opens) [IsIso (π ∣_ U)]
    (hX : ∀ (Z : Scheme.{0}) (i : Z ⟶ X) [IsClosedImmersion i], Set.range i = (U : Set X)ᶜ → ∀ (L) (c : DerivedArrowOver i 0 (done Λ Z) L), c.IsPush →
      Subsingleton (DerivedArrowOver (𝟙 X) 0 (done Λ X) L))
    (hY : ∀ (Z : Scheme.{0}) (i : Z ⟶ Y) [IsClosedImmersion i], Set.range i = ((π ⁻¹ᵁ U : Y.Opens) : Set Y)ᶜ → ∀ (L) (c : DerivedArrowOver (i ≫ π) 0 (done Λ Z) L), c.IsPush →
      Subsingleton (DerivedArrowOver (𝟙 X) 1 (done Λ X) L)) :
    ∃ (P : D Λ X) (φ : DerivedArrowOver π 0 (done Λ Y) P) (η : DerivedArrowOver (𝟙 X) 0 P (done Λ X)) (r : DerivedArrowOver (𝟙 X) 0 (done Λ X) P),
      φ.IsPush ∧ φ.comp η π 0 (by simp) rfl = DerivedArrowOver.u π ∧ r.comp η (𝟙 X) 0 (by simp) rfl = DerivedArrowOver.id _ := by
  obtain ⟨Z, i, _, K₁, K₃, T, c, hi, hc, v₁, b₁⟩ := exists_tri S U
  obtain ⟨E, i', _, K₁', K₃', T', c', hi', hc', v₁', b₁'⟩ := exists_tri S (π ⁻¹ᵁ U)
  obtain ⟨L₁, P, L₃, R, φ₁, φ, φ₃, -, p₁, p, p₃⟩ := T'.exists_push π b₁' (bounded_single₂ _)
  have s₀ := hX Z i hi _ c hc
  have s₁ := hY E i' hi' _ _ (hc'.comp p₃ rfl rfl)
  have w₁ : VanOn L₁ (U : Set X)ᶜ := vanOn_push hπ p₁ b₁' v₁'
  have w₃ : VanOn L₃ (U : Set X) := vanOn_push hπ p₃ (hc'.bdd (bounded_single₂ _)) (by
    have := hc'.vanOn_closed
    rwa [hi', compl_compl] at this)
  have z₃ := isZero_derivedEtalePullback_of_vanOn w₃ U.ι fun y => y.2
  obtain ⟨η, hη⟩ := (p 0 0 rfl _).2 (DerivedArrowOver.u π)
  have hs : (inv (π ∣_ U) ≫ (π ⁻¹ᵁ U).ι) ≫ π = U.ι := by rw [Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
  let ρ : DerivedArrowOver U.ι 0 (done Λ U) P := (DerivedArrowOver.u _).comp φ U.ι 0 hs rfl
  have hρ : ρ.comp η U.ι 0 (by simp) rfl = DerivedArrowOver.u U.ι := by
    rw [as₀ _ _ _ π, show φ.comp η π 0 _ _ = _ from hη]; exact DerivedArrowOver.cst_comp _ hs
  obtain ⟨a, ha⟩ := (key U w₁ (DerivedArrowOver.u U.ι) (DerivedArrowOver.cst_isCartesianOfDegree _)).2 (ρ.comp R.a U.ι 0 (by simp) rfl)
  obtain ⟨r, hr⟩ := R.hom_pullback_exact_one (𝟙 X) 0 1 rfl _ a (Subsingleton.elim _ _)
  obtain ⟨y, hy⟩ := R.hom_pullback_exact_two U.ι 0 _ ((DerivedArrowOver.u U.ι).comp r U.ι 0 (by simp) rfl - ρ) (by
    rw [sub_comp3e, as₀ _ _ _ (𝟙 X), hr, sub_eq_zero]; exact ha)
  rw [show y = 0 from DerivedArrowOver.derivedArrowOver_ext (z₃.eq_of_src _ _), DerivedArrowOver.zero_comp, eq_comm, sub_eq_zero] at hy
  refine ⟨P, φ, η, r, p, hη, ?_⟩
  obtain ⟨y', hy'⟩ := T.hom_pullback_exact_two (𝟙 X) 0 _ (r.comp η (𝟙 X) 0 (by simp) rfl - DerivedArrowOver.id _) (by
    rw [sub_comp3e, sub_eq_zero]
    apply (key U v₁ (DerivedArrowOver.u U.ι) (DerivedArrowOver.cst_isCartesianOfDegree _)).1
    beta_reduce
    rw [← as₀ _ _ _ (𝟙 X) (Category.comp_id _) (Category.comp_id _), ← as₀ _ _ _ (𝟙 X) (Category.comp_id _) (Category.comp_id _), hy, hρ, DerivedArrowOver.id_comp])
  rwa [Subsingleton.elim y' 0, DerivedArrowOver.zero_comp, eq_comm, sub_eq_zero] at hy'

theorem act_injective [IsQuasiCompactSeparated X] {π : Y ⟶ X} (hπ : UniversalPushforwardBaseChange Λ π) {P : D Λ X} {φ : DerivedArrowOver π 0 (done Λ Y) P} {η : DerivedArrowOver (𝟙 X) 0 P (done Λ X)} {r : DerivedArrowOver (𝟙 X) 0 (done Λ X) P}
    (p : φ.IsPush) (hη : φ.comp η π 0 (by simp) rfl = DerivedArrowOver.u π) (hr : r.comp η (𝟙 X) 0 (by simp) rfl = DerivedArrowOver.id _) (V : X.Opens) {K : D Λ X} {K' : D Λ Y} [K'.IsGE 0]
    (v : VanOn K (V : Set X)ᶜ) (v' : VanOn K' (π ⁻¹' (V : Set X)ᶜ)) (ι : DerivedArrowOver (𝟙 X) 0 (done Λ X) K) (ι' : DerivedArrowOver (𝟙 Y) 0 (done Λ Y) K') (α : DerivedArrowOver π 0 K' K)
    (hι : ((DerivedArrowOver.u V.ι).comp ι V.ι 0 (by simp) rfl).IsCartesianOfDegree) (hα : ι'.comp α π 0 (by simp) rfl = (DerivedArrowOver.u π).comp ι π 0 (by simp) rfl) (n : ℤ) :
    Injective fun c : EtaleHypercohomology K n => α.act c n := by
  obtain ⟨Q, ψ, -, q⟩ := DerivedArrowOver.exists_push π K' 0
  obtain ⟨β, hβ⟩ := (q 0 0 rfl _).2 α
  obtain ⟨γ, hγ⟩ := (p 0 0 rfl _).2 (ι'.comp ψ π 0 (by simp) rfl)
  obtain ⟨s, hs⟩ := (key V (vanOn_push hπ q ⟨0, inferInstance⟩ v') _ hι).2 ((DerivedArrowOver.u V.ι).comp (r.comp γ (𝟙 X) 0 (by simp) rfl) V.ι 0 (by simp) rfl)
  beta_reduce at hβ hγ hs
  have e₁ : γ.comp β (𝟙 X) 0 (by simp) rfl = η.comp ι (𝟙 X) 0 (by simp) rfl := by
    apply (p 0 0 rfl _).1
    beta_reduce
    rw [← as₀ _ _ _ (𝟙 X) (Category.comp_id _) (Category.comp_id _), ← as₀ _ _ _ (𝟙 X) (Category.comp_id _) (Category.comp_id _), hγ, hη, as₀ _ _ _ π, hβ, hα]
  have e₂ : s.comp β (𝟙 X) 0 (by simp) rfl = DerivedArrowOver.id _ := by
    apply (key V v _ hι).1
    beta_reduce
    rw [← as₀ _ s _ (𝟙 X) (Category.comp_id _) (Category.comp_id _), hs, as₀ _ _ _ (𝟙 X), as₀ _ _ _ (𝟙 X), e₁,
      ← as₀ r _ _ (𝟙 X) (Category.comp_id _) (Category.comp_id _), hr, DerivedArrowOver.id_comp, DerivedArrowOver.comp_id]
  intro c c' h
  have h₁ : β.act c n = β.act c' n := (q.acyc n n (zero_add n)).1 (by
    beta_reduce at h ⊢
    rw [DerivedArrowOver.act_act ψ β c (Category.comp_id π) (zero_add n) (zero_add n) (zero_add 0), DerivedArrowOver.act_act ψ β c' (Category.comp_id π) (zero_add n) (zero_add n) (zero_add 0), hβ, h])
  have h₂ (c : EtaleHypercohomology K n) : s.act (β.act c n) n = c := by
    rw [DerivedArrowOver.act_act s β c (Category.comp_id _) (zero_add n) (zero_add n) (zero_add 0), e₂, DerivedArrowOver.act_id_map _ _ (zero_add n), DerivedArrowOver.id_comp]
  rw [← h₂ c, h₁, h₂]

end ModificationInjective

theorem inj : OpenClosedFunctorLaws → RelativeCohomologyLawsAllRings → SchemeBaseChangeLaws → St_Semi → St_Inj := by
  intro hS hH B semi Λ _ l n _ κ _ _ hl X Y _ f d _ π W ⟨pr, iso, sm, sm'⟩ V i
  have S := hS Λ
  have hπ := (B.pbc f π Λ hl pr).2
  obtain ⟨P, φ, η, r, p, hη, hr⟩ := ModificationInjective.retraction S hπ W
    (fun Z e _ he L c hc => semi Λ κ hl f d e (by simpa using (B.comp f (𝟙 X) e).2 (B.comp f (𝟙 X) e).1) ((B.finite f e d).2 (he ▸ sm)) L c hc 0 (by omega))
    (fun Z e _ he L c hc => semi Λ κ hl f d (e ≫ π) ((B.comp f π e).2 pr) (by rw [Category.assoc]; exact (B.finite (π ≫ f) e d).2 (he ▸ sm')) L c hc 1 le_rfl)
  obtain ⟨e, he⟩ := (hH Λ).arrow
  intro x y h
  apply (e V _ i).injective
  refine ModificationInjective.act_injective hπ p hη hr V (ModificationInjective.vanOn_sub S V _) (ModificationInjective.vanOn_sub S (π ⁻¹ᵁ V) (one Λ Y)) (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map ((subι Λ V).app (one Λ X))))
    (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ Y).map ((subι Λ (π ⁻¹ᵁ V)).app (one Λ Y)))) _ ?_ ?_ i ((he π V _ _ i x).symm.trans (h ▸ he π V _ _ i y))
  · have := S.inside V.ι V (one Λ X) fun y => y.2
    exact (ofSh_comp_ofD_single_map ((constantSheafPullbackIso Λ V.ι).hom.app _) ((subι Λ V).app (one Λ X))).symm ▸ (DerivedArrowOver.ofSh_isCartesianOfDegree _).2 (IsIso.comp_isIso' this inferInstance)
  · refine (ofD_single_map_comp_ofSh _ _).trans (Eq.trans (congrArg _ ?_) (ofSh_comp_ofD_single_map ((constantSheafPullbackIso Λ π).hom.app _) ((subι Λ V).app (one Λ X))).symm)
    rw [← S.spec π V _ _ le_rfl]
    exact (Category.assoc _ _ _).trans ((congrArg _ ((subι Λ (π ⁻¹ᵁ V)).naturality _)).trans (Category.assoc _ _ _).symm)

end MainClauses.ArithmeticGeometry.Mixed
