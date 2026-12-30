import Gln.Functoriality.SmallRank.EtaleCohomology.CupProduct.TensorProduct

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Mixed.Semi

variable {Λ : Type} [CommRing Λ]

theorem sub_iff {W X Y : Scheme.{0}} {f : X ⟶ Y} {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver f 0 K L} (h : φ.IsCartesianOfDegree) (e : W ⟶ X) (ef : W ⟶ Y)
    (w : e ≫ f = ef) (m : ℤ) (J : D Λ W) : Subsingleton (DerivedArrowOver e m J K) ↔ Subsingleton (DerivedArrowOver ef m J L) :=
  (Equiv.ofBijective _ (h.bij e ef w m m (add_zero m) J)).subsingleton_congr

theorem glue {T U V W : Scheme.{0}} {u : U ⟶ T} {v : V ⟶ T} [IsOpenImmersion u] [IsOpenImmersion v] {a : W ⟶ V} {b : W ⟶ U}
    (sq : IsPullback a b v u) (cov : ∀ z, z ∉ Set.range v → z ∈ Set.range u) (K : D Λ T) (i : ℤ)
    (hU : Subsingleton (DerivedArrowOver u i (done Λ U) K)) (hV : Subsingleton (DerivedArrowOver v i (done Λ V) K))
    (hW : Subsingleton (DerivedArrowOver (a ≫ v) (i - 1) (done Λ W) K)) : Subsingleton (DerivedArrowOver (𝟙 T) i (done Λ T) K) := by
  obtain ⟨A, φ, hφ, -⟩ := exists_isExt0 u ((derivedEtalePullback Λ u).obj K)
  obtain ⟨c, hc⟩ := (key_bij_3g u A hφ.2 (DerivedArrowOver.cartesianArrow u K) (DerivedArrowOver.cart_isCartesianOfDegree _ _) 0).2 φ
  obtain ⟨C, R, rfl⟩ := Tri.exists_cone c
  obtain ⟨R', ar⟩ := Tri.exists_pull R u φ (DerivedArrowOver.cartesianArrow u K) (DerivedArrowOver.cartesianArrow u C) hφ.1 (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have zero : IsZero ((derivedEtalePullback Λ u).obj C) := by
    refine R'.isCartesianOfDegree_a_iff.1 (DerivedArrowOver.IsCartesianOfDegree.of_comp (Category.id_comp u) (add_zero 0) ?_ hφ.1)
    rw [ar.a.trans hc]
    exact hφ.1
  have van : VanOn C (Set.range v)ᶜ := fun x hx => by
    obtain ⟨y, hy⟩ := cpt_lift_pt u x (cov _ hx)
    exact ((derivedEtalePullback Λ y).map_isZero zero).of_iso ((derivedPullbackCompIso Λ y u x.x hy).app C).symm
  have tr {Z : Scheme.{0}} (e : Z ⟶ U) (eu) (w : e ≫ u = eu) (m : ℤ) (h : Subsingleton (DerivedArrowOver eu m (done Λ Z) K)) : Subsingleton (DerivedArrowOver eu m (done Λ Z) A) :=
    (sub_iff hφ.1 e eu w m _).1 ((sub_iff (DerivedArrowOver.cart_isCartesianOfDegree u K) e eu w m _).2 h)
  have h₁ := tr _ _ (Category.id_comp u) i hU
  have h₂ := tr _ _ sq.w.symm _ hW
  have h₃ : Subsingleton (DerivedArrowOver (𝟙 T) i (done Λ T) A) := (key_bij_3g u A hφ.2 (DerivedArrowOver.u u) (DerivedArrowOver.cst_isCartesianOfDegree _) i).1.subsingleton
  have h₄ : Subsingleton (DerivedArrowOver v (i - 1) (done Λ V) A) :=
    ⟨fun x y => (hφ.bij sq (DerivedArrowOver.u a) (DerivedArrowOver.cst_isCartesianOfDegree _) (i - 1) 0).unique (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  have h₅ : Subsingleton (DerivedArrowOver v i (done Λ V) C) := ⟨fun x y => by
    obtain ⟨x, rfl⟩ := R.triangle_coexact_third v (i - 1) i (by omega) _ x (Subsingleton.elim _ _)
    obtain ⟨y, rfl⟩ := R.triangle_coexact_third v (i - 1) i (by omega) _ y (Subsingleton.elim _ _)
    rw [Subsingleton.elim x y]⟩
  have h₆ : Subsingleton (DerivedArrowOver (𝟙 T) i (done Λ T) C) := (key_bij_3g v C van (DerivedArrowOver.u v) (DerivedArrowOver.cst_isCartesianOfDegree _) i).1.subsingleton
  refine ⟨fun x y => ?_⟩
  obtain ⟨x, rfl⟩ := R.hom_pullback_exact_two (𝟙 T) i _ x (Subsingleton.elim _ _)
  obtain ⟨y, rfl⟩ := R.hom_pullback_exact_two (𝟙 T) i _ y (Subsingleton.elim _ _)
  rw [Subsingleton.elim x y]

theorem glue_opens {X : Scheme.{0}} (L : D Λ X) (U V : X.Opens) (i : ℤ) (hU : Subsingleton (DerivedArrowOver U.ι i (done Λ U) L))
    (hV : Subsingleton (DerivedArrowOver V.ι i (done Λ V) L)) (hW : Subsingleton (DerivedArrowOver (U ⊓ V).ι (i - 1) (done Λ (U ⊓ V : X.Opens)) L)) :
    Subsingleton (DerivedArrowOver (U ⊔ V).ι i (done Λ (U ⊔ V : X.Opens)) L) := by
  have c := DerivedArrowOver.cart_isCartesianOfDegree (U ⊔ V).ι L
  refine (sub_iff c _ _ (Category.id_comp _) i _).1 (glue (isPullback_opens_inf_le (U := U) (V := V) le_sup_left le_sup_right) ?_ _ i
    ((sub_iff c _ _ (Scheme.homOfLE_ι _ _) _ _).2 hV) ((sub_iff c _ _ (Scheme.homOfLE_ι _ _) _ _).2 hU) ((sub_iff c _ _ (by simp) _ _).2 hW))
  rintro ⟨z, hz⟩ h
  rcases TopologicalSpace.Opens.mem_sup.1 hz with h' | h'
  · exact (h ⟨⟨z, h'⟩, Scheme.homOfLE_apply' _ _ _⟩).elim
  · exact ⟨⟨z, h'⟩, Scheme.homOfLE_apply' _ _ _⟩

theorem of_affine {X : Scheme.{0}} [IsQuasiCompactSeparated X] (L : D Λ X) (b : ℤ)
    (h : ∀ U : X.Opens, IsAffineOpen U → ∀ i ≤ b, Subsingleton (DerivedArrowOver U.ι i (done Λ U) L)) (i : ℤ) (hi : i ≤ b) :
    Subsingleton (DerivedArrowOver (𝟙 X) i (done Λ X) L) := by
  let Q (U : X.Opens) : Prop := ∀ i ≤ b, Subsingleton (DerivedArrowOver U.ι i (done Λ U) L)
  have g (U V) (hU : Q U) (hV : Q V) (hW : Q (U ⊓ V)) : Q (U ⊔ V) := fun i hi => glue_opens L U V i (hU i hi) (hV i hi) (hW _ (by omega))
  have key : Q ⊤ ∧ ∀ A, IsAffineOpen A → Q (⊤ ⊓ A) := by
    refine compact_open_induction_on (P := fun S => Q S ∧ ∀ A, IsAffineOpen A → Q (S ⊓ A)) ⊤ isCompact_univ
      ⟨h _ (isAffineOpen_bot X), fun A hA => h _ ((isAffineOpen_bot X).inf hA)⟩ ?_
    rintro S - ⟨U, hU⟩ ⟨h₁, h₂⟩
    refine ⟨g _ _ h₁ (h U hU) (h₂ U hU), fun A hA => ?_⟩
    rw [inf_sup_right]
    refine g _ _ (h₂ A hA) (h _ (IsAffineOpen.inf hU hA)) ?_
    rw [← inf_inf_distrib_right, inf_assoc]
    exact h₂ _ (IsAffineOpen.inf hU hA)
  have := key.1 i hi
  have : IsIso (⊤ : X.Opens).ι := inferInstanceAs (IsIso X.topIso.hom)
  exact ((DerivedArrowOver.isPush_iff_isCartesianOfDegree (DerivedArrowOver.u (⊤ : X.Opens).ι)).2 (DerivedArrowOver.cst_isCartesianOfDegree _) i i (zero_add i) L).1.subsingleton

theorem good_of_isPullback {M : ℕ} {Y S Y' S' : Scheme.{0}} {p : Y ⟶ S} {p' : Y' ⟶ S'} {g' : Y' ⟶ Y} {g : S' ⟶ S} (h : Good Λ M p) (sq : IsPullback g' p' p g) :
    Good Λ M p' :=
  ⟨MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension M) sq h.sm, MorphismProperty.of_isPullback (P := @IsProper) sq h.pr, h.pbc.bc sq⟩

variable {l n : ℕ} [hΛ : Coef Λ l n] {κ : Type} [Field κ]

include hΛ

theorem push_isLE (hl : (l : κ) ≠ 0) {M : ℕ} {Y S : Scheme.{0}} [IsQuasiCompactSeparated S] (s : S ⟶ Sp κ) {p : Y ⟶ S} (hp : Good Λ M p) {G : D Λ Y} (hG : Bdd G) [G.IsLE 0]
    {B : D Λ S} {Φ : DerivedArrowOver p 0 G B} (hΦ : Φ.IsPush) : B.IsLE (2 * M) := by
  refine isLE_of_small _ _ fun x _ => (isLE_iff_hypercohomology _ _).2 fun m hm => ?_
  have hl' : (l : x.Ω) ≠ 0 := by
    let ρ : κ →+* x.Ω := (Spec.preimage (x.x ≫ s)).hom
    rw [← map_natCast ρ]
    exact (map_ne_zero ρ).2 hl
  have sq := IsPullback.of_hasPullback p x.x
  obtain ⟨Φ', bc⟩ := exists_isBC_cart sq Φ
  have := IsCartesianOfDegree.isLE bc.c₁ 0 0 (add_zero 0)
  have := subsingleton_HH_of_sheaf_vanishing (2 * M) (Good.cd hl' (good_of_isPullback hp sq)) _ (bc.c₁.bdd hG) 0 m (by omega)
  exact ((hp.pbc.baseChangeAlong_of_properBaseChange x.x _ _ _ _ bc hG hΦ).acyc m m (zero_add m)).1.subsingleton

theorem core [IsAlgClosed κ] (hl : (l : κ) ≠ 0) {d M : ℕ} {X S Y U E : Scheme.{0}} (s : S ⟶ Sp κ) [IsProper s] (hs : UniversalPushforwardBaseChange Λ s) (j : X ⟶ S) [IsOpenImmersion j]
    [SmoothOfRelativeDimension d (j ≫ s)] [IsQuasiCompactSeparated U] {p : Y ⟶ S} (hp : Good Λ M p) {j' : U ⟶ Y} {p' : U ⟶ X} (sq : IsPullback j' p' p j) (ι : E ⟶ U) [IsFinite ι]
    {L : D Λ X} {φ : DerivedArrowOver (ι ≫ p') 0 (done Λ E) L} (hφ : φ.IsPush) (i : ℤ)
    (cd : ∀ (G : D Λ Y) [G.IsGE 0] [G.IsLE 0], VanOn G (Set.range (ι ≫ j'))ᶜ → Subsingleton (EtaleHypercohomology G (2 * d - i))) :
    Subsingleton (DerivedArrowOver (𝟙 X) i (done Λ X) L) := by
  have : IsQuasiCompactSeparated S := .of_hom s
  have : IsOpenImmersion j' := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq.flip inferInstance
  obtain ⟨A, α, hα, a₁, a₂⟩ := exists_push_integral ι (done Λ E)
  obtain ⟨G, γ, hγ, g₁, g₂⟩ := exists_isExt0 j' A
  have := g₁ 0 (a₁ 0 inferInstance)
  have := g₂ 0 (a₂ 0 inferInstance)
  have hG : Bdd G := ⟨0, inferInstance⟩
  obtain ⟨B, Φ, _, hΦ⟩ := DerivedArrowOver.exists_push p G 0
  have := push_isLE hl s hp hG hΦ
  have vA : VanOn A (Set.range ι)ᶜ :=
    vanOn_push_of_properBaseChange (universalPushforwardBaseChange_integral ι) (bounded_single₂ _) hα (T := ∅) (fun _ h => h.elim) fun z hz => hz ⟨z, rfl⟩
  have vG : VanOn G (Set.range (ι ≫ j'))ᶜ := cpt_vanOn_mono (vanOn_image_union_compl_of_isExt0 hγ vA) fun y hy => by
    by_cases h : y ∈ Set.range j'
    · obtain ⟨u, rfl⟩ := h
      exact .inl ⟨u, fun ⟨e, he⟩ => hy ⟨e, by rw [← he]; simp⟩, rfl⟩
    · exact .inr h
  have vB : VanOn B (Set.range j)ᶜ := vanOn_push_of_properBaseChange hp.pbc hG hΦ hγ.2 fun z hz ⟨u, hu⟩ =>
    hz ⟨p' u, by rw [← hu, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, sq.w]⟩
  have := cd G vG
  have : Subsingleton (EtaleHypercohomology B (2 * d - i)) := (hΦ.acyc _ _ (zero_add _)).1.subsingleton
  obtain ⟨J, e, he, -⟩ := exists_isExt0 j (done Λ X)
  obtain ⟨t, ht⟩ := poincare_open (d := d) hl j s hs he
  have : Subsingleton (DerivedArrowOver (𝟙 S) i J B) := (ht B 0 (2 * M) vB (2 * d - i) i (by omega)).1.subsingleton
  have h₁ : Subsingleton (DerivedArrowOver j i (done Λ X) B) := (key_bij_3g j B vB e he.1 i).2.subsingleton
  obtain ⟨Φ', bc⟩ := exists_isBC sq Φ γ (DerivedArrowOver.cartesianArrow j B) hγ.1 (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have h₂ := hα.comp (baseChangeAlong_etale p j _ _ _ _ bc hG hΦ) rfl (add_zero 0)
  obtain ⟨c, hc⟩ := (hφ 0 0 (add_zero 0) _).2 (α.comp Φ' (ι ≫ p') 0)
  rw [← hc] at h₂
  have h₃ : c.IsCartesianOfDegree := (DerivedArrowOver.isPush_iff_isCartesianOfDegree c).1 (DerivedArrowOver.IsPush.of_comp _ _ h₂ hφ)
  exact (sub_iff (h₃.comp (DerivedArrowOver.cart_isCartesianOfDegree j B) (Category.id_comp j) (add_zero 0)) _ _ (Category.id_comp j) i _).2 h₁

end MainClauses.ArithmeticGeometry.Mixed.Semi
