import Gln.Reciprocity.RegularWeight.EtaleCohomology.MiddleDegreeVanishing.StalkCriterion
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.IntegralPoints
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.NearbyCycles
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.CartesianBounds
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ProjectiveObjects
import Gln.Reciprocity.RegularWeight.EtaleCohomology.MiddleDegreeVanishing.GlobalSectionsCriterion
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.UniversalHomeomorphism
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace PushPullArrowCalculus
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}

theorem pushforwardMap_spec (f : X ⟶ Y) {K K' : D Λ X} (a : DerivedArrowOver (𝟙 X) 0 K K') (hK : Bdd K) :
    (derivedPushArrow f K).comp (chosenDerivedPushMap f a) f 0 = a.comp (derivedPushArrow f K') f 0 := by
  obtain ⟨r, hr⟩ := ((derivedPushArrow_push f hK) 0 0 rfl (chosenDerivedPush f K')).2 (a.comp (derivedPushArrow f K') f 0)
  exact Classical.epsilon_spec (p := fun r => (derivedPushArrow f K).comp r f 0 = a.comp (derivedPushArrow f K') f 0) ⟨r, hr⟩

theorem chosenDerivedPushMap_eq (f : X ⟶ Y) {K K' : D Λ X} (a : DerivedArrowOver (𝟙 X) 0 K K') (hK : Bdd K) {r : DerivedArrowOver (𝟙 Y) 0 (chosenDerivedPush f K) (chosenDerivedPush f K')}
    (h : (derivedPushArrow f K).comp r f 0 = a.comp (derivedPushArrow f K') f 0) : chosenDerivedPushMap f a = r :=
  ((derivedPushArrow_push f hK) 0 0 rfl (chosenDerivedPush f K')).1 ((pushforwardMap_spec f a hK).trans h.symm)

theorem pullbackMap_comp_cart (f : X ⟶ Y) {K K' : D Λ Y} (a : DerivedArrowOver (𝟙 Y) 0 K K') :
    (pullbackArrow₃ f a).comp (DerivedArrowOver.cartesianArrow f K') f 0 = (DerivedArrowOver.cartesianArrow f K).comp a f 0 := by
  obtain ⟨r, hr⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree f K').bij (𝟙 X) f (Category.id_comp f) 0 0 rfl ((derivedEtalePullback Λ f).obj K)).2
    ((DerivedArrowOver.cartesianArrow f K).comp a f 0)
  exact Classical.epsilon_spec (p := fun r => r.comp (DerivedArrowOver.cartesianArrow f K') f 0 = (DerivedArrowOver.cartesianArrow f K).comp a f 0) ⟨r, hr⟩

theorem pullbackMap_eq (f : X ⟶ Y) {K K' : D Λ Y} (a : DerivedArrowOver (𝟙 Y) 0 K K') {r : DerivedArrowOver (𝟙 X) 0 ((derivedEtalePullback Λ f).obj K) ((derivedEtalePullback Λ f).obj K')}
    (h : r.comp (DerivedArrowOver.cartesianArrow f K') f 0 = (DerivedArrowOver.cartesianArrow f K).comp a f 0) : pullbackArrow₃ f a = r :=
  ((DerivedArrowOver.cart_isCartesianOfDegree f K').bij (𝟙 X) f (Category.id_comp f) 0 0 rfl ((derivedEtalePullback Λ f).obj K)).1 ((pullbackMap_comp_cart f a).trans h.symm)

theorem chosenDerivedPushMap_zero (f : X ⟶ Y) {K K' : D Λ X} (hK : Bdd K) : chosenDerivedPushMap f (0 : DerivedArrowOver (𝟙 X) 0 K K') = 0 :=
  chosenDerivedPushMap_eq f 0 hK (by rw [DerivedArrowOver.comp_zero, DerivedArrowOver.zero_comp])

theorem pullbackMap_zero (f : X ⟶ Y) {K K' : D Λ Y} : pullbackArrow₃ f (0 : DerivedArrowOver (𝟙 Y) 0 K K') = 0 :=
  pullbackMap_eq f 0 (by rw [DerivedArrowOver.comp_zero, DerivedArrowOver.zero_comp])

theorem chosenDerivedPushMap_comp (f : X ⟶ Y) {K K' K'' : D Λ X} (a : DerivedArrowOver (𝟙 X) 0 K K') (b : DerivedArrowOver (𝟙 X) 0 K' K'') (hK : Bdd K) (hK' : Bdd K') :
    chosenDerivedPushMap f (a.comp b (𝟙 X) 0) = (chosenDerivedPushMap f a).comp (chosenDerivedPushMap f b) (𝟙 Y) 0 := by
  apply chosenDerivedPushMap_eq f _ hK
  have e1 := DerivedArrowOver.comp_assoc (derivedPushArrow f K) (chosenDerivedPushMap f a) (chosenDerivedPushMap f b) (Category.comp_id f) (Category.id_comp (𝟙 Y))
    (Category.comp_id f) (add_zero 0) (add_zero 0) (add_zero 0)
  have e2 := DerivedArrowOver.comp_assoc a (derivedPushArrow f K') (chosenDerivedPushMap f b) (Category.id_comp f) (Category.comp_id f)
    (Category.comp_id f) (add_zero 0) (add_zero 0) (add_zero 0)
  have e3 := DerivedArrowOver.comp_assoc a b (derivedPushArrow f K'') (Category.id_comp (𝟙 X)) (Category.id_comp f)
    (Category.id_comp f) (add_zero 0) (add_zero 0) (add_zero 0)
  rw [← e1, pushforwardMap_spec f a hK, e2, pushforwardMap_spec f b hK', e3]

theorem pullbackMap_comp₂ (f : X ⟶ Y) {K K' K'' : D Λ Y} (a : DerivedArrowOver (𝟙 Y) 0 K K') (b : DerivedArrowOver (𝟙 Y) 0 K' K'') :
    pullbackArrow₃ f (a.comp b (𝟙 Y) 0) = (pullbackArrow₃ f a).comp (pullbackArrow₃ f b) (𝟙 X) 0 := by
  apply pullbackMap_eq f _
  have e1 := DerivedArrowOver.comp_assoc (pullbackArrow₃ f a) (pullbackArrow₃ f b) (DerivedArrowOver.cartesianArrow f K'') (Category.id_comp (𝟙 X)) (Category.id_comp f)
    (Category.id_comp f) (add_zero 0) (add_zero 0) (add_zero 0)
  have e2 := DerivedArrowOver.comp_assoc (pullbackArrow₃ f a) (DerivedArrowOver.cartesianArrow f K') b (Category.id_comp f) (Category.comp_id f)
    (Category.comp_id f) (add_zero 0) (add_zero 0) (add_zero 0)
  have e3 := DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow f K) a b (Category.comp_id f) (Category.id_comp (𝟙 Y))
    (Category.comp_id f) (add_zero 0) (add_zero 0) (add_zero 0)
  rw [e1, pullbackMap_comp_cart f b, ← e2, pullbackMap_comp_cart f a, e3]

theorem chosenDerivedPushMap_add (f : X ⟶ Y) {K K' : D Λ X} (a b : DerivedArrowOver (𝟙 X) 0 K K') (hK : Bdd K) :
    chosenDerivedPushMap f (a + b) = chosenDerivedPushMap f a + chosenDerivedPushMap f b :=
  chosenDerivedPushMap_eq f _ hK (by rw [DerivedArrowOver.comp_add, DerivedArrowOver.add_comp, pushforwardMap_spec f a hK, pushforwardMap_spec f b hK])

theorem pullbackMap_add (f : X ⟶ Y) {K K' : D Λ Y} (a b : DerivedArrowOver (𝟙 Y) 0 K K') : pullbackArrow₃ f (a + b) = pullbackArrow₃ f a + pullbackArrow₃ f b :=
  pullbackMap_eq f _ (by rw [DerivedArrowOver.comp_add, DerivedArrowOver.add_comp, pullbackMap_comp_cart f a, pullbackMap_comp_cart f b])

end PushPullArrowCalculus
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace ArrowVanishingAtPoints
variable {Λ : Type} [CommRing Λ] {Y : SmallScheme₂}

theorem exists_inverse_of_isCartesian_zero {F F₀ : D Λ Y} (e : DerivedArrowOver (𝟙 Y) 0 F F₀) (he : e.IsCartesianOfDegree) :
    ∃ δ : DerivedArrowOver (𝟙 Y) 0 F₀ F, δ.comp e (𝟙 Y) 0 = DerivedArrowOver.id F₀ ∧ e.comp δ (𝟙 Y) 0 = DerivedArrowOver.id F := by
  obtain ⟨δ, hδ⟩ := (he.bij (𝟙 Y) (𝟙 Y) (Category.id_comp _) 0 0 rfl F₀).2 (DerivedArrowOver.id F₀)
  simp only at hδ
  refine ⟨δ, hδ, ?_⟩
  apply (he.bij (𝟙 Y) (𝟙 Y) (Category.id_comp _) 0 0 rfl F).1
  simp only
  rw [DerivedArrowOver.comp_assoc e δ e (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (add_zero 0) (add_zero 0)
    (add_zero 0), hδ, DerivedArrowOver.comp_id, DerivedArrowOver.id_comp]

theorem ofSh_zero {X Y' : SmallScheme₂} {f : X ⟶ Y'} {F : Sh Λ X} {G : Sh Λ Y'} :
    DerivedArrowOver.ofSh (f := f) (0 : (pb Λ f).obj G ⟶ F) = 0 := by
  have := DerivedArrowOver.ofSh_smul (f := f) (0 : Λ) (0 : (pb Λ f).obj G ⟶ F)
  rwa [zero_smul, zero_smul] at this

theorem exists_sh {G F : D Λ Y} [G.IsGE 0] [G.IsLE 0] [F.IsGE 0] [F.IsLE 0] (a : DerivedArrowOver (𝟙 Y) 0 F G) :
    ∃ (G₀ F₀ : Sh Λ Y) (s : (pb Λ (𝟙 Y)).obj G₀ ⟶ F₀), (s = 0 → a = 0) ∧
      ∀ {T : SmallScheme₂} (x : T ⟶ Y), (DerivedArrowOver.cartesianArrow x F).comp a x 0 = 0 → (pb Λ x).map s = 0 := by
  obtain ⟨G₀, eG, hG⟩ := exists_single_isCartesianOfDegree G 0
  obtain ⟨F₀, eF, hF⟩ := exists_single_isCartesianOfDegree F 0
  obtain ⟨δ, -, hδ2⟩ := exists_inverse_of_isCartesian_zero eF hF
  obtain ⟨s, hs⟩ := DerivedArrowOver.ofSh_bij.2 (δ.comp (a.comp eG (𝟙 Y) 0) (𝟙 Y) 0)
  refine ⟨G₀, F₀, s, fun h0 => ?_, fun {T} x hx => ?_⟩
  · have hb0 : δ.comp (a.comp eG (𝟙 Y) 0) (𝟙 Y) 0 = 0 := by rw [← hs, h0, ofSh_zero]
    have h1 : a.comp eG (𝟙 Y) 0 = 0 := by
      have e1 : eF.comp (δ.comp (a.comp eG (𝟙 Y) 0) (𝟙 Y) 0) (𝟙 Y) 0 = a.comp eG (𝟙 Y) 0 := by
        rw [← DerivedArrowOver.comp_assoc eF δ _ (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (add_zero 0)
          (add_zero 0) (add_zero 0), hδ2, DerivedArrowOver.id_comp]
      rw [← e1, hb0, DerivedArrowOver.comp_zero]
    exact (hG.bij (𝟙 Y) (𝟙 Y) (Category.id_comp _) 0 0 rfl F).1 (by simp only; rw [h1, DerivedArrowOver.zero_comp])
  · have hb : (DerivedArrowOver.cartesianArrow x ((singleTerm₂ Λ Y).obj F₀)).comp (δ.comp (a.comp eG (𝟙 Y) 0) (𝟙 Y) 0) x 0 = 0 := by
      rw [← DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow x _) δ _ (Category.comp_id x) (Category.id_comp _) (Category.comp_id x)
        (add_zero 0) (add_zero 0) (add_zero 0), ← PushPullArrowCalculus.pullbackMap_comp_cart x δ,
        DerivedArrowOver.comp_assoc (pullbackArrow₃ x δ) (DerivedArrowOver.cartesianArrow x F) _ (Category.id_comp x) (Category.comp_id x) (Category.comp_id x)
          (add_zero 0) (add_zero 0) (add_zero 0),
        ← DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow x F) a eG (Category.comp_id x) (Category.id_comp _) (Category.comp_id x)
          (add_zero 0) (add_zero 0) (add_zero 0), hx, DerivedArrowOver.zero_comp, DerivedArrowOver.comp_zero]
    obtain ⟨θ, hθ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree x ((singleTerm₂ Λ Y).obj F₀)).bij (𝟙 T) x (Category.id_comp x) 0 0 rfl
      ((singleTerm₂ Λ T).obj ((pb Λ x).obj F₀))).2 (DerivedArrowOver.ofSh (𝟙 ((pb Λ x).obj F₀)))
    simp only at hθ
    have h2 : (DerivedArrowOver.ofSh (𝟙 ((pb Λ x).obj F₀))).comp (DerivedArrowOver.ofSh s) x 0 = 0 := by
      rw [← hθ, hs, DerivedArrowOver.comp_assoc θ (DerivedArrowOver.cartesianArrow x _) _ (Category.id_comp x) (Category.comp_id x) (Category.comp_id x)
        (add_zero 0) (add_zero 0) (add_zero 0), hb, DerivedArrowOver.comp_zero]
    rw [DerivedArrowOver.ofSh_comp (𝟙 ((pb Λ x).obj F₀)) s (Category.comp_id x), ← ofSh_zero] at h2
    have h3 := DerivedArrowOver.ofSh_bij.1 h2
    rw [Category.comp_id] at h3
    have h4 := congrArg (fun k => (pbComp Λ x (𝟙 Y) x (Category.comp_id x)).hom.app G₀ ≫ k) h3
    simpa using h4

theorem eq_zero_of_small {G F : D Λ Y} [G.IsGE 0] [G.IsLE 0] [F.IsGE 0] [F.IsLE 0] (a : DerivedArrowOver (𝟙 Y) 0 F G)
    (h : ∀ x : GPt Y, x.Small → (DerivedArrowOver.cartesianArrow x.x F).comp a x.x 0 = 0) : a = 0 := by
  obtain ⟨G₀, F₀, s, h1, h2⟩ := exists_sh a
  exact h1 (sh_ext_small s 0 fun x hx => by rw [h2 x.x (h x hx), Functor.map_zero])

theorem eq_zero_of_closed {k : Type} [Field k] [IsAlgClosed k] (g : Y ⟶ Sp k) [LocallyOfFiniteType g]
    {G F : D Λ Y} [G.IsGE 0] [G.IsLE 0] [F.IsGE 0] [F.IsLE 0] (a : DerivedArrowOver (𝟙 Y) 0 F G)
    (h : ∀ x : Sp k ⟶ Y, x ≫ g = 𝟙 _ → (DerivedArrowOver.cartesianArrow x F).comp a x 0 = 0) : a = 0 := by
  obtain ⟨G₀, F₀, s, h1, h2⟩ := exists_sh a
  exact h1 (sh_ext_closed g s 0 fun x hx => by rw [h2 x (h x hx), Functor.map_zero])

end ArrowVanishingAtPoints
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace DegreeBoundOfVanishing
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}

theorem zero_of_isZero {f : X ⟶ Y} {n : ℤ} {K : D Λ X} {L : D Λ Y} (hK : IsZero K) (φ : DerivedArrowOver f n K L) : φ = 0 :=
  ((shiftFunctor (D Λ X) n).map_isZero hK).eq_of_tgt _ _

theorem isZero_of_isCartesianOfDegree {f : X ⟶ Y} {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver f 0 K L} (h : φ.IsCartesianOfDegree)
    (hL : IsZero ((derivedEtalePullback Λ f).obj L)) : IsZero K := by
  have : IsIso (φ.hom : (derivedEtalePullback Λ f).obj L ⟶ K⟦(0 : ℤ)⟧) := h
  have h1 : IsZero (K⟦(0 : ℤ)⟧) := hL.of_iso (asIso (φ.hom : (derivedEtalePullback Λ f).obj L ⟶ K⟦(0 : ℤ)⟧)).symm
  exact h1.of_iso ((shiftFunctorZero (D Λ X) ℤ).app K).symm

theorem exists_cartesian_factorisation {f : X ⟶ Y} {K K' : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver f 0 K L} {φ' : DerivedArrowOver f 0 K' L}
    (h : φ.IsCartesianOfDegree) (h' : φ'.IsCartesianOfDegree) : ∃ γ : DerivedArrowOver (𝟙 X) 0 K K', γ.IsCartesianOfDegree ∧ γ.comp φ' f 0 = φ := by
  obtain ⟨γ, hγ⟩ := (h'.bij (𝟙 X) f (Category.id_comp f) 0 0 rfl K).2 φ
  simp only at hγ
  have hc : (γ.comp φ' f 0).IsCartesianOfDegree := by rw [hγ]; exact h
  exact ⟨γ, DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ hc h', hγ⟩

theorem isLE_of_cartesian_pair {f : X ⟶ Y} {K K' : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver f 0 K L} {φ' : DerivedArrowOver f 0 K' L}
    (h : φ.IsCartesianOfDegree) (h' : φ'.IsCartesianOfDegree) (b : ℤ) [K'.IsLE b] : K.IsLE b := by
  obtain ⟨γ, hγ, -⟩ := exists_cartesian_factorisation h h'
  exact IsCartesianOfDegree.isLE hγ b b (add_zero b)

theorem isLE_of_isZero {Ω : Type} [Field Ω] [IsSepClosed Ω] {K : D Λ (Sp Ω)} (hK : IsZero K) (b : ℤ) : K.IsLE b :=
  (isLE_iff_hypercohomology K b).2 fun _ _ => ⟨fun c₁ c₂ => (zero_of_isZero hK c₁).trans (zero_of_isZero hK c₂).symm⟩

theorem isLE_of_closed {k : Type} [Field k] [IsAlgClosed k] (g : X ⟶ Sp k) [LocallyOfFiniteType g] (K : D Λ X)
    (b : ℤ) (h : ∀ x : Sp k ⟶ X, x ≫ g = 𝟙 _ → ((derivedEtalePullback Λ x).obj K).IsLE b) : K.IsLE b := by
  obtain ⟨K₁, K₃, T, h1, h3, -, -⟩ := exists_trunc K b
  have hz : IsZero K₃ := by
    refine isZero_of_closed g K₃ fun x hx => ?_
    obtain ⟨T', -⟩ := Tri.exists_pull (T' := T) x (DerivedArrowOver.cartesianArrow x K₁) (DerivedArrowOver.cartesianArrow x K) (DerivedArrowOver.cartesianArrow x K₃) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
      (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    have hK := h x hx
    rw [isZero_iff_hypercohomology]
    intro n
    by_cases hn : b < n
    · refine ⟨fun c₁ c₂ => ?_⟩
      have hs : ∀ c : EtaleHypercohomology ((derivedEtalePullback Λ x).obj K₃) n, c = 0 := by
        intro c
        have hc : T'.c.comp c (𝟙 _) (1 + n) = 0 :=
          @Subsingleton.elim _ ((isLE_iff_hypercohomology _ b).1 inferInstance (1 + n) (by omega)) _ _
        obtain ⟨y, hy⟩ := T'.ex₃ n (1 + n) rfl _ c hc
        have hy0 : y = 0 := @Subsingleton.elim _ ((isLE_iff_hypercohomology _ b).1 hK n hn) _ _
        rw [← hy, hy0, DerivedArrowOver.comp_zero]
      rw [hs c₁, hs c₂]
    · exact (isGE_iff_hypercohomology _ (b + 1)).1 inferInstance n (by omega)
  exact IsCartesianOfDegree.isLE ((T.isCartesianOfDegree_a_iff).2 hz) b b (add_zero b)

end DegreeBoundOfVanishing
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace ZeroOfClosedPoints
variable {Λ : Type} [CommRing Λ]

theorem zero_of_closed {k : Type} [Field k] [IsAlgClosed k] {Z Y X : SmallScheme₂} (i : Z ⟶ Y) [IsClosedImmersion i]
    (g : Z ⟶ Sp k) [LocallyOfFiniteType g] (ι : Y ⟶ X) {J : D Λ Y} {P : D Λ X} [J.IsGE 0] [P.IsGE 0]
    (hv : VanOn J (Set.range i)ᶜ)
    (hJ : ∀ x : Sp k ⟶ Z, x ≫ g = 𝟙 _ → ((derivedEtalePullback Λ (x ≫ i)).obj J).IsLE 0)
    (hP : ∀ x : Sp k ⟶ Z, x ≫ g = 𝟙 _ → ((derivedEtalePullback Λ (x ≫ i ≫ ι)).obj P).IsLE 0)
    (a : DerivedArrowOver ι 0 J P) (ha : ∀ x : Sp k ⟶ Z, x ≫ g = 𝟙 _ → (DerivedArrowOver.cartesianArrow (x ≫ i) J).comp a (x ≫ i ≫ ι) 0 = 0) :
    a = 0 := by
  obtain ⟨c, hc⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (i ≫ ι) P).bij (𝟙 Z) (i ≫ ι) (Category.id_comp _) 0 0 rfl
    ((derivedEtalePullback Λ i).obj J)).2 ((DerivedArrowOver.cartesianArrow i J).comp a (i ≫ ι) 0)
  simp only at hc
  have : ((derivedEtalePullback Λ i).obj J).IsLE 0 := DegreeBoundOfVanishing.isLE_of_closed g _ 0 fun x hx => by
    have := hJ x hx
    exact DegreeBoundOfVanishing.isLE_of_cartesian_pair (DerivedArrowOver.IsCartesianOfDegree.comp (fg := x ≫ i) (k := 0) (DerivedArrowOver.cart_isCartesianOfDegree x _) (DerivedArrowOver.cart_isCartesianOfDegree i J) rfl rfl)
      (DerivedArrowOver.cart_isCartesianOfDegree (x ≫ i) J) 0
  have : ((derivedEtalePullback Λ (i ≫ ι)).obj P).IsLE 0 := DegreeBoundOfVanishing.isLE_of_closed g _ 0 fun x hx => by
    have := hP x hx
    exact DegreeBoundOfVanishing.isLE_of_cartesian_pair (DerivedArrowOver.IsCartesianOfDegree.comp (fg := x ≫ i ≫ ι) (k := 0) (DerivedArrowOver.cart_isCartesianOfDegree x _)
      (DerivedArrowOver.cart_isCartesianOfDegree (i ≫ ι) P) rfl rfl) (DerivedArrowOver.cart_isCartesianOfDegree (x ≫ i ≫ ι) P) 0
  have hc0 : c = 0 := by
    refine ArrowVanishingAtPoints.eq_zero_of_closed g c fun x hx => ?_
    apply ((DerivedArrowOver.cart_isCartesianOfDegree (i ≫ ι) P).bij x (x ≫ i ≫ ι) rfl 0 0 rfl _).1
    simp only
    obtain ⟨γ, -, hγ⟩ := DegreeBoundOfVanishing.exists_cartesian_factorisation (DerivedArrowOver.IsCartesianOfDegree.comp (fg := x ≫ i) (k := 0) (DerivedArrowOver.cart_isCartesianOfDegree x _)
      (DerivedArrowOver.cart_isCartesianOfDegree i J) rfl rfl) (DerivedArrowOver.cart_isCartesianOfDegree (x ≫ i) J)
    rw [DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow x _) c (DerivedArrowOver.cartesianArrow (i ≫ ι) P) (Category.comp_id x) (Category.id_comp _) rfl
      (add_zero 0) (add_zero 0) (add_zero 0), hc,
      ← DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow x _) (DerivedArrowOver.cartesianArrow i J) a rfl rfl (Category.assoc _ _ _) (add_zero 0) (add_zero 0) (add_zero 0), ← hγ,
      DerivedArrowOver.comp_assoc γ (DerivedArrowOver.cartesianArrow (x ≫ i) J) a (Category.id_comp _) (Category.assoc _ _ _) (Category.assoc _ _ _)
      (add_zero 0) (add_zero 0) (add_zero 0), ha x hx, DerivedArrowOver.comp_zero, DerivedArrowOver.zero_comp]
  have h0 : (DerivedArrowOver.cartesianArrow i J).comp a (i ≫ ι) 0 = 0 := by rw [← hc, hc0, DerivedArrowOver.zero_comp]
  have hpush : (DerivedArrowOver.cartesianArrow i J).IsPush := DerivedArrowOver.IsCartesianOfDegree.isPush_closed (DerivedArrowOver.cart_isCartesianOfDegree i J) hv
  apply (hpush.bij ι (i ≫ ι) rfl 0 0 rfl P).1
  simp only
  rw [h0, DerivedArrowOver.comp_zero]

end ZeroOfClosedPoints
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂
namespace PieceInnerVanishing
variable {Λ : Type} [CommRing Λ]
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

omit [Trait O K] in
theorem mem_Y {A : IntegralModel₂ O K} (s : TruncationPiece A.M) {Ω : Type} [Field Ω] (w : Sp Ω ⟶ s.Y) :
    (w ≫ s.Y.ι) (closedPoint _) ∈ (s.Y : Set A.M) := by
  have h1 : (w ≫ s.Y.ι) (closedPoint _) ∈ Set.range s.Y.ι := ⟨_, (Scheme.Hom.comp_apply _ _ _).symm⟩
  rwa [s.Y.range_ι] at h1

theorem isZero_stalk_inn_of_notMem (hP : PieceCalculus Λ) {A : IntegralModel₂ O K} (s : TruncationPiece A.M)
    (hF : ∀ x : GPt A.M, x.pt ∈ (s.Y : Set A.M) → x.pt ∉ s.L → IsZero ((derivedEtalePullback Λ x.x).obj (s.ob (A.Ψ Λ))))
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (w : Sp Ω ⟶ s.Y) (hw : (w ≫ s.Y.ι) (closedPoint _) ∉ s.L) :
    IsZero ((derivedEtalePullback Λ w).obj (s.inn (A.Ψ Λ))) := by
  have hres : (s.res (A.Ψ Λ)).IsCartesianOfDegree := hP.res s ⟨0, ModelGenericFibre.geZero A⟩
  have hY : (w ≫ s.Y.ι) (closedPoint _) ∈ (s.Y : Set A.M) := by
    exact mem_Y s w
  exact DegreeBoundOfVanishing.isZero_of_isCartesianOfDegree (DerivedArrowOver.IsCartesianOfDegree.comp (fg := w ≫ s.Y.ι) (k := 0) (DerivedArrowOver.cart_isCartesianOfDegree w _) hres rfl rfl)
    (hF ⟨Ω, w ≫ s.Y.ι⟩ hY hw)

theorem mem_range {A : IntegralModel₂ O K} (s : TruncationPiece A.M) (hT : s.t.T ⊆ A.sp) (y : s.Y.toScheme) (hy : s.Y.ι y ∈ s.L) :
    y ∈ Set.range (pullback.fst (s.Y.ι ≫ A.f) (specMapOfRingHom₂ (residue O))) := by
  have hsp : s.Y.ι y ∈ A.sp := hT hy.2.1
  have hc : s.Y.ι y ∈ Set.range A.g ∪ Set.range (pullback.fst A.f (specMapOfRingHom₂ (residue O))) := by
    rw [ModelNoetherianSpace.cover A]; exact Set.mem_univ _
  obtain ⟨p, hp⟩ : s.Y.ι y ∈ Set.range (pullback.fst A.f (specMapOfRingHom₂ (residue O))) := by
    rcases hc with h | h
    · exact (hsp h).elim
    · exact h
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := s.Y.ι ≫ A.f) (g := specMapOfRingHom₂ (residue O)) y
    (pullback.snd A.f (specMapOfRingHom₂ (residue O)) p) (by
      rw [Scheme.Hom.comp_apply, ← hp, ← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply])
  exact ⟨z, hz⟩

end PieceInnerVanishing

variable (Λ : Type) [CommRing Λ] (l : ℕ) in
theorem pointwiseVanishingCriterion_of (hP : PieceCalculus Λ) (hF : LimitPieceFrameCartesian Λ l) (hS : PushforwardFibreFunctions Λ l) : PointwiseVanishingCriterion Λ l := by
  intro O K _ _ _ _ _ hl hL A' A s' s κ h₁ h₂ hz
  have hk : IsAlgClosed (ResidueField O) := (inferInstance : Trait O K).cl'
  have hF₀ := (hF O K hl hL A s h₂).1
  have hF₁ := (hF O K hl hL A s h₂).2
  have hres : (s.res (A.Ψ Λ)).IsCartesianOfDegree := hP.res s ⟨0, ModelGenericFibre.geZero A⟩
  have hJ0 : (s.inn (A.Ψ Λ)).IsGE 0 := (hP.bdd s 0 (ModelGenericFibre.geZero A)).2.1
  have hob' : (s'.ob (A'.Ψ Λ)).IsGE 0 := (hP.bdd s' 0 (ModelGenericFibre.geZero A')).1
  have hP0 : κ.P.IsGE 0 := push_isGE κ.hφ 0
  have hcl : IsClosedImmersion (pullback.fst (s.Y.ι ≫ A.f) (specMapOfRingHom₂ (residue O))) := by
    have : IsClosedImmersion (specMapOfRingHom₂ (residue O)) :=
      IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (residue O)) residue_surjective
    exact MorphismProperty.of_isPullback (P := @IsClosedImmersion) (IsPullback.of_hasPullback _ _).flip inferInstance
  have hft : LocallyOfFiniteType (pullback.snd (s.Y.ι ≫ A.f) (specMapOfRingHom₂ (residue O))) :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) (IsPullback.of_hasPullback _ _) inferInstance
  have hq : ∀ x : Sp (ResidueField O) ⟶ pullback (s.Y.ι ≫ A.f) (specMapOfRingHom₂ (residue O)), x ≫ pullback.snd _ _ = 𝟙 _ →
      (x ≫ pullback.fst _ _ ≫ s.Y.ι ≫ 𝟙 A.M) ≫ A.f = specMapOfRingHom₂ (residue O) := by
    intro x hx
    rw [Category.comp_id]
    simp only [Category.assoc]
    rw [pullback.condition, ← Category.assoc, hx, Category.id_comp]
  have hoff : ∀ x : Sp (ResidueField O) ⟶ pullback (s.Y.ι ≫ A.f) (specMapOfRingHom₂ (residue O)),
      (x ≫ pullback.fst _ _ ≫ s.Y.ι ≫ 𝟙 A.M) (closedPoint _) ∉ s.L →
      IsZero ((derivedEtalePullback Λ (x ≫ pullback.fst _ _)).obj (s.inn (A.Ψ Λ))) := by
    intro x hx
    refine PieceInnerVanishing.isZero_stalk_inn_of_notMem hP s hF₀ _ ?_
    have e : (x ≫ pullback.fst (s.Y.ι ≫ A.f) (specMapOfRingHom₂ (residue O))) ≫ s.Y.ι =
        x ≫ pullback.fst _ _ ≫ s.Y.ι ≫ 𝟙 A.M := by simp
    rw [e]
    exact hx
  refine ZeroOfClosedPoints.zero_of_closed (k := ResidueField O) (pullback.fst (s.Y.ι ≫ A.f) (specMapOfRingHom₂ (residue O)))
    (pullback.snd (s.Y.ι ≫ A.f) (specMapOfRingHom₂ (residue O))) (s.Y.ι ≫ 𝟙 A.M) ?_ ?_ ?_ _ ?_
  · intro y hy
    refine PieceInnerVanishing.isZero_stalk_inn_of_notMem hP s hF₀ y.x fun hL' => hy ?_
    have e : (y.x ≫ s.Y.ι) (closedPoint _) = s.Y.ι y.pt := Scheme.Hom.comp_apply _ _ _
    rw [e] at hL'
    exact PieceInnerVanishing.mem_range s h₂.2.2.1 y.pt hL'
  · intro x hx
    by_cases hqL : (x ≫ pullback.fst _ _ ≫ s.Y.ι ≫ 𝟙 A.M) (closedPoint _) ∈ s.L
    · obtain ⟨-, hfr⟩ := hF₁ ⟨ResidueField O, x ≫ pullback.fst _ _ ≫ s.Y.ι ≫ 𝟙 A.M⟩ hqL
      exact DegreeBoundOfVanishing.isLE_of_cartesian_pair (DerivedArrowOver.IsCartesianOfDegree.comp (fg := x ≫ pullback.fst _ _ ≫ s.Y.ι ≫ 𝟙 A.M) (k := 0)
        (DerivedArrowOver.cart_isCartesianOfDegree (x ≫ pullback.fst _ _) _) hres (by simp) rfl) hfr 0
    · exact DegreeBoundOfVanishing.isLE_of_isZero (hoff x hqL) 0
  · intro x hx
    have hqY : (x ≫ pullback.fst _ _ ≫ s.Y.ι ≫ 𝟙 A.M) (closedPoint _) ∈ (s.Y : Set A.M) := by
      have e : x ≫ pullback.fst (s.Y.ι ≫ A.f) (specMapOfRingHom₂ (residue O)) ≫ s.Y.ι ≫ 𝟙 A.M =
          (x ≫ pullback.fst _ _) ≫ s.Y.ι := by simp
      rw [e]
      exact PieceInnerVanishing.mem_Y s _
    have sq := IsPullback.of_hasPullback κ.c₂ (x ≫ pullback.fst _ _ ≫ s.Y.ι ≫ 𝟙 A.M)
    obtain ⟨φ', hbc⟩ := exists_isBC sq κ.φ (DerivedArrowOver.cartesianArrow (pullback.fst κ.c₂ _) _)
      (DerivedArrowOver.cartesianArrow (x ≫ pullback.fst _ _ ≫ s.Y.ι ≫ 𝟙 A.M) κ.P) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    exact (hS O K hl hL A' A s' s κ h₁ h₂ ⟨_, hq x hx⟩ hqY φ' _ _ hbc).2.2.1
  · intro x hx
    by_cases hqL : (x ≫ pullback.fst _ _ ≫ s.Y.ι ≫ 𝟙 A.M) (closedPoint _) ∈ s.L
    · obtain ⟨-, hfr⟩ := hF₁ ⟨ResidueField O, x ≫ pullback.fst _ _ ≫ s.Y.ι ≫ 𝟙 A.M⟩ hqL
      obtain ⟨γ, -, hγ⟩ := DegreeBoundOfVanishing.exists_cartesian_factorisation (DerivedArrowOver.IsCartesianOfDegree.comp (fg := x ≫ pullback.fst _ _ ≫ s.Y.ι ≫ 𝟙 A.M) (k := 0)
        (DerivedArrowOver.cart_isCartesianOfDegree (x ≫ pullback.fst _ _) _) hres (by simp) rfl) hfr
      have hz' := hz ⟨_, hq x hx⟩ hqL
      dsimp only at hz' hγ
      rw [← DerivedArrowOver.comp_assoc (ef := x ≫ pullback.fst _ _ ≫ s.Y.ι ≫ 𝟙 A.M) (DerivedArrowOver.cartesianArrow (x ≫ pullback.fst _ _) _)
        (s.res (A.Ψ Λ)) κ.u (by simp) rfl (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0), ← hγ,
        DerivedArrowOver.comp_assoc γ (s.fr Λ _) κ.u (Category.id_comp _) (Category.comp_id _) (Category.comp_id _)
        (add_zero 0) (add_zero 0) (add_zero 0), hz', DerivedArrowOver.comp_zero]
    · exact DegreeBoundOfVanishing.zero_of_isZero (hoff x hqL) _

variable {Λ : Type} [CommRing Λ] {l : ℕ} in
theorem zeroWeightRestrictionVanishing_of_ptMod (hP : PieceCalculus Λ) (hF : LimitPieceFrameCartesian Λ l) (hS : PushforwardFibreFunctions Λ l) (hMod : PtMod Λ) : ZeroWeightRestrictionVanishing Λ l :=
  zeroWeightRestrictionVanishing_of_pointwise hS hMod (pointwiseVanishingCriterion_of Λ l hP hF hS)

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace NearbyCyclesPullbackDegreeBound
variable {Λ : Type} [CommRing Λ]
theorem done_le {Ω : Type} [Field Ω] : (done Λ (Sp Ω)).IsLE 0 := inferInstance
theorem le_of_zero {X : SmallScheme₂} {K : D Λ X} (h : IsZero K) : K.IsLE 0 :=
  (DerivedCategory.TStructure.t).isLE_of_isZero h 0
theorem pullback_isLE_zero_of_cartesian {W X : SmallScheme₂} {x : W ⟶ X} {J : D Λ X} (φ : DerivedArrowOver x 0 (done Λ W) J) (h : φ.IsCartesianOfDegree) :
    ((derivedEtalePullback Λ x).obj J).IsLE 0 := by
  have : IsIso (φ.hom : (derivedEtalePullback Λ x).obj J ⟶ (done Λ W)⟦(0 : ℤ)⟧) := h
  have : DerivedCategory.TStructure.t.IsLE ((𝟭 (D Λ W)).obj (done Λ W)) 0 := (inferInstance : (done Λ W).IsLE 0)
  exact (DerivedCategory.TStructure.t).isLE_of_iso (asIso φ.hom ≪≫ (shiftFunctorZero (D Λ W) ℤ).app _).symm 0
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {A' A : IntegralModel₂ O K} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M} (κ : CutCohomologicalCorrespondence Λ A' A s' s)
theorem frC_isCartesianOfDegree (hfr : ∀ x : GPt A'.M, x.pt ∈ s'.L → (s'.fr Λ x.x).IsCartesianOfDegree) (z : GPt κ.C) (hz : κ.c₁ z.pt ∈ s'.L) :
    (κ.frC z.x).IsCartesianOfDegree := by
  obtain ⟨r, hr⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree κ.c₁ (s'.ob (A'.Ψ Λ))).bij z.x (z.x ≫ κ.c₁) rfl 0 0 (by omega)
    (done Λ _)).2 (s'.fr Λ (z.x ≫ κ.c₁))
  have hs : (κ.frC z.x).comp (DerivedArrowOver.cartesianArrow κ.c₁ (s'.ob (A'.Ψ Λ))) (z.x ≫ κ.c₁) 0 = s'.fr Λ (z.x ≫ κ.c₁) :=
    Classical.epsilon_spec (p := fun r : DerivedArrowOver z.x 0 (done Λ _) ((derivedEtalePullback Λ κ.c₁).obj (s'.ob (A'.Ψ Λ))) =>
      r.comp (DerivedArrowOver.cartesianArrow κ.c₁ (s'.ob (A'.Ψ Λ))) (z.x ≫ κ.c₁) 0 = s'.fr Λ (z.x ≫ κ.c₁)) ⟨r, hr⟩
  have h2 : (s'.fr Λ (z.x ≫ κ.c₁)).IsCartesianOfDegree := hfr (z.map κ.c₁) hz
  rw [← hs] at h2
  exact DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ h2 (DerivedArrowOver.cart_isCartesianOfDegree _ _)
theorem zero_at (hvan : ∀ x : GPt A'.M, x.pt ∈ (s'.Y : Set A'.M) → x.pt ∉ s'.L → IsZero ((derivedEtalePullback Λ x.x).obj (s'.ob (A'.Ψ Λ))))
    (hF : VanOn (s'.ob (A'.Ψ Λ)) s'.F) (z : GPt κ.C) (hY : κ.c₂ z.pt ∈ (s.Y : Set A.M)) (hL : κ.c₁ z.pt ∉ s'.L) :
    IsZero ((derivedEtalePullback Λ z.x).obj ((derivedEtalePullback Λ κ.c₁).obj (s'.ob (A'.Ψ Λ)))) := by
  refine IsZero.of_iso ?_ ((derivedPullbackCompIso Λ z.x κ.c₁ _ rfl).app (s'.ob (A'.Ψ Λ)))
  by_cases h : κ.c₁ z.pt ∈ s'.F
  · exact hF (z.map κ.c₁) h
  · exact hvan (z.map κ.c₁) (κ.adY z.pt hY h).2.1 hL
theorem le_at (hfr : ∀ x : GPt A'.M, x.pt ∈ s'.L → (s'.fr Λ x.x).IsCartesianOfDegree)
    (hvan : ∀ x : GPt A'.M, x.pt ∈ (s'.Y : Set A'.M) → x.pt ∉ s'.L → IsZero ((derivedEtalePullback Λ x.x).obj (s'.ob (A'.Ψ Λ))))
    (hF : VanOn (s'.ob (A'.Ψ Λ)) s'.F) (z : GPt κ.C) (hY : κ.c₂ z.pt ∈ (s.Y : Set A.M)) :
    ((derivedEtalePullback Λ z.x).obj ((derivedEtalePullback Λ κ.c₁).obj (s'.ob (A'.Ψ Λ)))).IsLE 0 := by
  by_cases hL : κ.c₁ z.pt ∈ s'.L
  · have : DerivedCategory.TStructure.t.IsLE ((derivedEtalePullback Λ (z.x ≫ κ.c₁)).obj (s'.ob (A'.Ψ Λ))) 0 :=
      pullback_isLE_zero_of_cartesian _ (hfr (z.map κ.c₁) hL)
    exact (DerivedCategory.TStructure.t).isLE_of_iso ((derivedPullbackCompIso Λ z.x κ.c₁ _ rfl).app (s'.ob (A'.Ψ Λ))).symm 0
  · exact le_of_zero (zero_at κ hvan hF z hY hL)
end NearbyCyclesPullbackDegreeBound
variable {Λ : Type} [CommRing Λ] {l : ℕ}
theorem rlShf (hP : PieceCalculus Λ) (hM : ModelProperties Λ l) : PulledBackPieceSheaf Λ l := by
  intro O K _ _ _ _ _ hl hL A' A s' s κ h₁ h₂
  have hfr := (limitPieceFrameCartesian_of_modelProperties hP hM O K hl hL A' s' h₁)
  have hΨ : (A'.Ψ Λ).IsGE 0 := ((hM O K hl hL).1 A').2.2.1
  have hF : VanOn (s'.ob (A'.Ψ Λ)) s'.F := (hP.out s' (A'.Ψ Λ)).1
  have : (s'.ob (A'.Ψ Λ)).IsGE 0 := (hP.bdd s' 0 hΨ).1
  refine ⟨inferInstance, ?_, fun z hY hL' => NearbyCyclesPullbackDegreeBound.zero_at κ hfr.1 hF z hY hL',
    fun z hz => NearbyCyclesPullbackDegreeBound.frC_isCartesianOfDegree κ (fun x hx => (hfr.2 x hx).2) z hz⟩
  refine isLE_of_small _ 0 fun z _ => ?_
  have hz : (κ.c₂ ⁻¹ᵁ s.Y).ι z.pt ∈ κ.c₂ ⁻¹ᵁ s.Y := by
    rw [← SetLike.mem_coe, ← Scheme.Opens.range_ι]
    exact ⟨_, rfl⟩
  have : DerivedCategory.TStructure.t.IsLE
      ((derivedEtalePullback Λ (z.x ≫ (κ.c₂ ⁻¹ᵁ s.Y).ι)).obj ((derivedEtalePullback Λ κ.c₁).obj (s'.ob (A'.Ψ Λ)))) 0 := NearbyCyclesPullbackDegreeBound.le_at κ (fun x hx => (hfr.2 x hx).2) hfr.1 hF (z.map (κ.c₂ ⁻¹ᵁ s.Y).ι) hz
  exact (DerivedCategory.TStructure.t).isLE_of_iso
    ((derivedPullbackCompIso Λ z.x (κ.c₂ ⁻¹ᵁ s.Y).ι _ rfl).app ((derivedEtalePullback Λ κ.c₁).obj (s'.ob (A'.Ψ Λ)))).symm 0
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace UnionSchemeImage
open ModelSeparatedProperDense
variable {X' X S : SmallScheme₂} (f' : X' ⟶ S) (f : X ⟶ S) {C₁ C₂ : SmallScheme₂} (a₁ : C₁ ⟶ X') (b₁ : C₁ ⟶ X)
  (o₁ : a₁ ≫ f' = b₁ ≫ f) (a₂ : C₂ ⟶ X') (b₂ : C₂ ⟶ X) (o₂ : a₂ ≫ f' = b₂ ≫ f)
  [IsClosedImmersion (pullback.lift a₁ b₁ o₁)] [IsClosedImmersion (pullback.lift a₂ b₂ o₂)]
abbrev hUni : C₁ ⨿ C₂ ⟶ pullback f' f := coprod.desc (pullback.lift a₁ b₁ o₁) (pullback.lift a₂ b₂ o₂)
instance hU_int : IsIntegralHom (hUni f' f a₁ b₁ o₁ a₂ b₂ o₂) := inferInstance
instance universalMap_quasiCompact : QuasiCompact (hUni f' f a₁ b₁ o₁ a₂ b₂ o₂) := inferInstance
abbrev CorrespondenceUnionImage : SmallScheme₂ := (hUni f' f a₁ b₁ o₁ a₂ b₂ o₂).image
abbrev zIncl : CorrespondenceUnionImage f' f a₁ b₁ o₁ a₂ b₂ o₂ ⟶ pullback f' f := (hUni f' f a₁ b₁ o₁ a₂ b₂ o₂).imageι
def zLeft : CorrespondenceUnionImage f' f a₁ b₁ o₁ a₂ b₂ o₂ ⟶ X' := zIncl f' f a₁ b₁ o₁ a₂ b₂ o₂ ≫ pullback.fst f' f
def zRight : CorrespondenceUnionImage f' f a₁ b₁ o₁ a₂ b₂ o₂ ⟶ X := zIncl f' f a₁ b₁ o₁ a₂ b₂ o₂ ≫ pullback.snd f' f
theorem zComm : zLeft f' f a₁ b₁ o₁ a₂ b₂ o₂ ≫ f' = zRight f' f a₁ b₁ o₁ a₂ b₂ o₂ ≫ f := by
  simp only [zLeft, zRight, Category.assoc, pullback.condition]
theorem zLift : pullback.lift _ _ (zComm f' f a₁ b₁ o₁ a₂ b₂ o₂) = zIncl f' f a₁ b₁ o₁ a₂ b₂ o₂ :=
  pullback.hom_ext (by rw [pullback.lift_fst]; rfl) (by rw [pullback.lift_snd]; rfl)
instance zClosed : IsClosedImmersion (pullback.lift _ _ (zComm f' f a₁ b₁ o₁ a₂ b₂ o₂)) := by
  rw [zLift]; infer_instance
def eOne : C₁ ⟶ CorrespondenceUnionImage f' f a₁ b₁ o₁ a₂ b₂ o₂ := coprod.inl ≫ (hUni f' f a₁ b₁ o₁ a₂ b₂ o₂).toImage
def eTwo : C₂ ⟶ CorrespondenceUnionImage f' f a₁ b₁ o₁ a₂ b₂ o₂ := coprod.inr ≫ (hUni f' f a₁ b₁ o₁ a₂ b₂ o₂).toImage
@[reassoc] theorem e₁_ι : eOne f' f a₁ b₁ o₁ a₂ b₂ o₂ ≫ zIncl f' f a₁ b₁ o₁ a₂ b₂ o₂ = pullback.lift a₁ b₁ o₁ := by
  rw [eOne, Category.assoc, Scheme.Hom.toImage_imageι, coprod.inl_desc]
@[reassoc] theorem e₂_ι : eTwo f' f a₁ b₁ o₁ a₂ b₂ o₂ ≫ zIncl f' f a₁ b₁ o₁ a₂ b₂ o₂ = pullback.lift a₂ b₂ o₂ := by
  rw [eTwo, Category.assoc, Scheme.Hom.toImage_imageι, coprod.inr_desc]
@[reassoc] theorem e₁_A : eOne f' f a₁ b₁ o₁ a₂ b₂ o₂ ≫ zLeft f' f a₁ b₁ o₁ a₂ b₂ o₂ = a₁ := by
  rw [zLeft, e₁_ι_assoc, pullback.lift_fst]
@[reassoc] theorem e₁_B : eOne f' f a₁ b₁ o₁ a₂ b₂ o₂ ≫ zRight f' f a₁ b₁ o₁ a₂ b₂ o₂ = b₁ := by
  rw [zRight, e₁_ι_assoc, pullback.lift_snd]
@[reassoc] theorem e₂_A : eTwo f' f a₁ b₁ o₁ a₂ b₂ o₂ ≫ zLeft f' f a₁ b₁ o₁ a₂ b₂ o₂ = a₂ := by
  rw [zLeft, e₂_ι_assoc, pullback.lift_fst]
@[reassoc] theorem e₂_B : eTwo f' f a₁ b₁ o₁ a₂ b₂ o₂ ≫ zRight f' f a₁ b₁ o₁ a₂ b₂ o₂ = b₂ := by
  rw [zRight, e₂_ι_assoc, pullback.lift_snd]
instance e₁_cl : IsClosedImmersion (eOne f' f a₁ b₁ o₁ a₂ b₂ o₂) := by
  have : IsClosedImmersion (eOne f' f a₁ b₁ o₁ a₂ b₂ o₂ ≫ zIncl f' f a₁ b₁ o₁ a₂ b₂ o₂) := by
    rw [e₁_ι]; infer_instance
  exact IsClosedImmersion.of_comp _ (zIncl f' f a₁ b₁ o₁ a₂ b₂ o₂)
instance e₂_cl : IsClosedImmersion (eTwo f' f a₁ b₁ o₁ a₂ b₂ o₂) := by
  have : IsClosedImmersion (eTwo f' f a₁ b₁ o₁ a₂ b₂ o₂ ≫ zIncl f' f a₁ b₁ o₁ a₂ b₂ o₂) := by
    rw [e₂_ι]; infer_instance
  exact IsClosedImmersion.of_comp _ (zIncl f' f a₁ b₁ o₁ a₂ b₂ o₂)
theorem hUni_toImage_surjective : Surjective (hUni f' f a₁ b₁ o₁ a₂ b₂ o₂).toImage := by
  have : UniversallyClosed ((hUni f' f a₁ b₁ o₁ a₂ b₂ o₂).toImage ≫ (hUni f' f a₁ b₁ o₁ a₂ b₂ o₂).imageι) := by
    rw [Scheme.Hom.toImage_imageι]; infer_instance
  have : UniversallyClosed (hUni f' f a₁ b₁ o₁ a₂ b₂ o₂).toImage :=
    UniversallyClosed.of_comp_of_isSeparated _ (hUni f' f a₁ b₁ o₁ a₂ b₂ o₂).imageι
  infer_instance
theorem cover (z : CorrespondenceUnionImage f' f a₁ b₁ o₁ a₂ b₂ o₂) :
    (∃ c, eOne f' f a₁ b₁ o₁ a₂ b₂ o₂ c = z) ∨ ∃ c, eTwo f' f a₁ b₁ o₁ a₂ b₂ o₂ c = z := by
  obtain ⟨y, rfl⟩ := (hUni_toImage_surjective f' f a₁ b₁ o₁ a₂ b₂ o₂).surj z
  have hy : y ∈ Set.range (coprod.inl : C₁ ⟶ C₁ ⨿ C₂) ∪ Set.range (coprod.inr : C₂ ⟶ C₁ ⨿ C₂) := by
    have h := (isCompl_range_inl_inr C₁ C₂).sup_eq_top
    have hy := Set.mem_univ y
    rw [← Set.top_eq_univ, ← h] at hy; exact hy
  rcases hy with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · exact Or.inl ⟨c, by rw [eOne, Scheme.Hom.comp_apply]⟩
  · exact Or.inr ⟨c, by rw [eTwo, Scheme.Hom.comp_apply]⟩
end UnionSchemeImage
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace UnionPointLift
open ModelSeparatedProperDense UnionSchemeImage
variable {X' X S : SmallScheme₂} (f' : X' ⟶ S) (f : X ⟶ S) {C₁ C₂ : SmallScheme₂} (a₁ : C₁ ⟶ X') (b₁ : C₁ ⟶ X)
  (o₁ : a₁ ≫ f' = b₁ ≫ f) (a₂ : C₂ ⟶ X') (b₂ : C₂ ⟶ X) (o₂ : a₂ ≫ f' = b₂ ≫ f)
  [IsClosedImmersion (pullback.lift a₁ b₁ o₁)] [IsClosedImmersion (pullback.lift a₂ b₂ o₂)]
theorem universallyClosed_unionMap_snd [UniversallyClosed b₁] [UniversallyClosed b₂] :
    UniversallyClosed (hUni f' f a₁ b₁ o₁ a₂ b₂ o₂ ≫ pullback.snd f' f) := by
  have e : hUni f' f a₁ b₁ o₁ a₂ b₂ o₂ ≫ pullback.snd f' f = coprod.map b₁ b₂ ≫ coprod.desc (𝟙 X) (𝟙 X) := by
    rw [coprod.desc_comp, pullback.lift_snd, pullback.lift_snd, coprod.map_desc, Category.comp_id, Category.comp_id]
  rw [e]
  have : UniversallyClosed (coprod.map b₁ b₂) :=
    IsZariskiLocalAtTarget.coprodMap (P := @UniversallyClosed) b₁ b₂ inferInstance inferInstance
  infer_instance
theorem isProper_zRight [IsProper b₁] [IsProper b₂] [IsSeparated (pullback.snd f' f)]
    [LocallyOfFiniteType (pullback.snd f' f)] : IsProper (zRight f' f a₁ b₁ o₁ a₂ b₂ o₂) := by
  have := universallyClosed_unionMap_snd f' f a₁ b₁ o₁ a₂ b₂ o₂
  have hr := rangeSub (hUni f' f a₁ b₁ o₁ a₂ b₂ o₂) (𝟙 _) (hUni f' f a₁ b₁ o₁ a₂ b₂ o₂) (Category.id_comp _)
    (hUni f' f a₁ b₁ o₁ a₂ b₂ o₂).isClosedMap.isClosed_range
  exact properOf (zIncl f' f a₁ b₁ o₁ a₂ b₂ o₂) (pullback.snd f' f) (hUni f' f a₁ b₁ o₁ a₂ b₂ o₂) hr
theorem zQS [IsQuasiCompactSeparated C₁] [IsQuasiCompactSeparated C₂] [IsQuasiCompactSeparated X] [IsSeparated (zRight f' f a₁ b₁ o₁ a₂ b₂ o₂)] :
    IsQuasiCompactSeparated (CorrespondenceUnionImage f' f a₁ b₁ o₁ a₂ b₂ o₂) := by
  refine ⟨⟨?_⟩, sepOf (zRight f' f a₁ b₁ o₁ a₂ b₂ o₂)⟩
  have h₁ : IsCompact (Set.range (eOne f' f a₁ b₁ o₁ a₂ b₂ o₂)) := isCompact_range (eOne f' f a₁ b₁ o₁ a₂ b₂ o₂).continuous
  have h₂ : IsCompact (Set.range (eTwo f' f a₁ b₁ o₁ a₂ b₂ o₂)) := isCompact_range (eTwo f' f a₁ b₁ o₁ a₂ b₂ o₂).continuous
  refine (h₁.union h₂).of_isClosed_subset isClosed_univ fun z _ => ?_
  rcases cover f' f a₁ b₁ o₁ a₂ b₂ o₂ z with ⟨c, hc⟩ | ⟨c, hc⟩
  · exact Or.inl ⟨c, hc⟩
  · exact Or.inr ⟨c, hc⟩
theorem liftPt {Z C : SmallScheme₂} (e : C ⟶ Z) [IsClosedImmersion e] {Ω : Type} [Field Ω] (a : Sp Ω ⟶ Z) (c : C)
    (hc : e c = a (default : Sp Ω)) : ∃ b : Sp Ω ⟶ C, b ≫ e = a := by
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (default : Sp Ω) c hc.symm
  have : Surjective (pullback.fst a e) := ⟨fun y => ⟨z, Subsingleton.elim _ _⟩⟩
  have : IsIso (pullback.fst a e) := isIso_of_isClosedImmersion_of_surjective _
  refine ⟨inv (pullback.fst a e) ≫ pullback.snd a e, ?_⟩
  rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]
theorem kLift {Ω : Type} [Field Ω] (a : Sp Ω ⟶ CorrespondenceUnionImage f' f a₁ b₁ o₁ a₂ b₂ o₂) :
    (∃ b, b ≫ eOne f' f a₁ b₁ o₁ a₂ b₂ o₂ = a) ∨ ∃ b, b ≫ eTwo f' f a₁ b₁ o₁ a₂ b₂ o₂ = a := by
  rcases cover f' f a₁ b₁ o₁ a₂ b₂ o₂ (a (default : Sp Ω)) with ⟨c, hc⟩ | ⟨c, hc⟩
  · exact Or.inl (liftPt _ a c hc)
  · exact Or.inr (liftPt _ a c hc)
end UnionPointLift
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace PieceRestrictionBaseChange
open IntegralModel₂ MiddleDegreeVanishing PushRestrictionToPiece
variable {Λ : Type} [CommRing Λ]
theorem compAssoc {V W X Y : SmallScheme₂} {e : V ⟶ W} {f : W ⟶ X} {g : X ⟶ Y} {J : D Λ V} {K' : D Λ W} {L : D Λ X} {M : D Λ Y}
    (α : DerivedArrowOver e 0 J K') (φ : DerivedArrowOver f 0 K' L) (ψ : DerivedArrowOver g 0 L M) {ef : V ⟶ X} {fg : W ⟶ Y} {efg : V ⟶ Y}
    (h₁ : e ≫ f = ef) (h₂ : f ≫ g = fg) (h₃ : ef ≫ g = efg) :
    (α.comp φ ef 0 h₁).comp ψ efg 0 h₃ = α.comp (φ.comp ψ fg 0 h₂) efg 0 (by rw [← h₂, ← h₃, ← h₁]; simp) :=
  DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) α φ ψ h₁ h₂ h₃ (by simp) (by simp) (by simp)
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
  {A' A : IntegralModel₂ O K} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M} (κ : CutCohomologicalCorrespondence Λ A' A s' s) {Z : SmallScheme₂} (z₁ : Z ⟶ A'.M) (z₂ : Z ⟶ A.M)
  (ι : κ.C ⟶ Z) (h₁ : ι ≫ z₁ = κ.c₁) (h₂ : ι ≫ z₂ = κ.c₂)
  {P : D Λ A.M} (φ : DerivedArrowOver z₂ 0 ((derivedEtalePullback Λ z₁).obj (s'.ob (A'.Ψ Λ))) P) (x : A.SpecialFibrePoints₂)
  {G' : SmallScheme₂} {g' : G' ⟶ Z} {p' : G' ⟶ Sp (ResidueField O)} {J' : D Λ G'} {P' : D Λ (Sp (ResidueField O))}
  {φ' : DerivedArrowOver p' 0 J' P'} {ψ : DerivedArrowOver g' 0 J' ((derivedEtalePullback Λ z₁).obj (s'.ob (A'.Ψ Λ)))} {χ : DerivedArrowOver x.1 0 P' P}
  (hbc : IsBC φ' φ ψ χ)
include h₂ hbc in
theorem sqPiece : IsPullback (pullback.snd g' ι) (pullback.fst g' ι ≫ p') κ.c₂ x.1 := by
  have := IsPullback.paste_vert (IsPullback.of_hasPullback g' ι).flip hbc.sq
  rwa [h₂] at this
theorem ψI_ex : ∃ q : DerivedArrowOver (pullback.snd g' ι) 0 ((derivedEtalePullback Λ (pullback.fst g' ι)).obj J') ((derivedEtalePullback Λ κ.c₁).obj (s'.ob (A'.Ψ Λ))),
    q.comp (ePiece κ z₁ ι h₁) (pullback.fst g' ι ≫ g') 0 pullback.condition.symm =
      (DerivedArrowOver.cartesianArrow (pullback.fst g' ι) J').comp ψ (pullback.fst g' ι ≫ g') 0 rfl :=
  (DerivedArrowOver.IsCartesianOfDegree.bij (ePiece_isCartesianOfDegree κ z₁ ι h₁) (pullback.snd g' ι) (pullback.fst g' ι ≫ g') pullback.condition.symm 0 0
    (by simp) _).2 _
def ψPiece : DerivedArrowOver (pullback.snd g' ι) 0 ((derivedEtalePullback Λ (pullback.fst g' ι)).obj J') ((derivedEtalePullback Λ κ.c₁).obj (s'.ob (A'.Ψ Λ))) :=
  Classical.choose (ψI_ex κ z₁ ι h₁ (ψ := ψ))
theorem ψI_spec : (ψPiece κ z₁ ι h₁ (ψ := ψ)).comp (ePiece κ z₁ ι h₁) (pullback.fst g' ι ≫ g') 0 pullback.condition.symm =
    (DerivedArrowOver.cartesianArrow (pullback.fst g' ι) J').comp ψ (pullback.fst g' ι ≫ g') 0 rfl :=
  Classical.choose_spec (ψI_ex κ z₁ ι h₁ (ψ := ψ))
include hbc in
theorem psiPiece_isCartesianOfDegree : (ψPiece κ z₁ ι h₁ (ψ := ψ)).IsCartesianOfDegree := by
  have hc : ((ψPiece κ z₁ ι h₁ (ψ := ψ)).comp (ePiece κ z₁ ι h₁) (pullback.fst g' ι ≫ g') 0
      pullback.condition.symm).IsCartesianOfDegree := by
    rw [ψI_spec]; exact DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) hbc.c₁ rfl (by simp)
  exact DerivedArrowOver.IsCartesianOfDegree.of_comp pullback.condition.symm (by simp) hc (ePiece_isCartesianOfDegree κ z₁ ι h₁)
include h₂ hbc in
theorem φI_ex : ∃ q : DerivedArrowOver (pullback.fst g' ι ≫ p') 0 ((derivedEtalePullback Λ (pullback.fst g' ι)).obj J') ((derivedEtalePullback Λ x.1).obj κ.P),
    IsBC q κ.φ (ψPiece κ z₁ ι h₁ (ψ := ψ)) (DerivedArrowOver.cartesianArrow x.1 κ.P) :=
  exists_isBC (sqPiece κ z₁ z₂ ι h₂ φ x hbc) κ.φ _ _ (psiPiece_isCartesianOfDegree κ z₁ z₂ ι h₁ φ x hbc) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
def φPiece : DerivedArrowOver (pullback.fst g' ι ≫ p') 0 ((derivedEtalePullback Λ (pullback.fst g' ι)).obj J') ((derivedEtalePullback Λ x.1).obj κ.P) :=
  Classical.choose (φI_ex κ z₁ z₂ ι h₁ h₂ φ x hbc)
theorem isBaseChange_piece : IsBC (φPiece κ z₁ z₂ ι h₁ h₂ φ x hbc) κ.φ (ψPiece κ z₁ ι h₁ (ψ := ψ)) (DerivedArrowOver.cartesianArrow x.1 κ.P) :=
  Classical.choose_spec (φI_ex κ z₁ z₂ ι h₁ h₂ φ x hbc)
include hbc in
theorem r'I_ex : ∃ r : DerivedArrowOver (𝟙 _) 0 ((derivedEtalePullback Λ x.1).obj κ.P) P',
    r.comp χ x.1 0 (Category.id_comp _) = (DerivedArrowOver.cartesianArrow x.1 κ.P).comp (rPiece κ z₁ z₂ ι h₁ h₂ φ) x.1 0 (Category.comp_id _) :=
  (DerivedArrowOver.IsCartesianOfDegree.bij hbc.c₂ (𝟙 _) x.1 (Category.id_comp _) 0 0 (by simp) _).2 _
def rBase : DerivedArrowOver (𝟙 _) 0 ((derivedEtalePullback Λ x.1).obj κ.P) P' := Classical.choose (r'I_ex κ z₁ z₂ ι h₁ h₂ φ x hbc)
theorem r'I_spec : (rBase κ z₁ z₂ ι h₁ h₂ φ x hbc).comp χ x.1 0 (Category.id_comp _) =
    (DerivedArrowOver.cartesianArrow x.1 κ.P).comp (rPiece κ z₁ z₂ ι h₁ h₂ φ) x.1 0 (Category.comp_id _) :=
  Classical.choose_spec (r'I_ex κ z₁ z₂ ι h₁ h₂ φ x hbc)
end PieceRestrictionBaseChange
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace RestrictionBaseChangeCompat
open IntegralModel₂ MiddleDegreeVanishing PushRestrictionToPiece PieceRestrictionBaseChange
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
  {A' A : IntegralModel₂ O K} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M} (κ : CutCohomologicalCorrespondence Λ A' A s' s) {Z : SmallScheme₂} (z₁ : Z ⟶ A'.M) (z₂ : Z ⟶ A.M)
  (ι : κ.C ⟶ Z) (h₁ : ι ≫ z₁ = κ.c₁) (h₂ : ι ≫ z₂ = κ.c₂)
  {P : D Λ A.M} (φ : DerivedArrowOver z₂ 0 ((derivedEtalePullback Λ z₁).obj (s'.ob (A'.Ψ Λ))) P) (x : A.SpecialFibrePoints₂)
  {G' : SmallScheme₂} {g' : G' ⟶ Z} {p' : G' ⟶ Sp (ResidueField O)} {J' : D Λ G'} {P' : D Λ (Sp (ResidueField O))}
  {φ' : DerivedArrowOver p' 0 J' P'} {ψ : DerivedArrowOver g' 0 J' ((derivedEtalePullback Λ z₁).obj (s'.ob (A'.Ψ Λ)))} {χ : DerivedArrowOver x.1 0 P' P}
  (hbc : IsBC φ' φ ψ χ)
theorem restriction_baseChange_comp_eq : (φPiece κ z₁ z₂ ι h₁ h₂ φ x hbc).comp (rBase κ z₁ z₂ ι h₁ h₂ φ x hbc) (pullback.fst g' ι ≫ p') 0
    (Category.comp_id _) = (DerivedArrowOver.cartesianArrow (pullback.fst g' ι) J').comp φ' (pullback.fst g' ι ≫ p') 0 rfl := by
  have hE : (pullback.fst g' ι ≫ p') ≫ x.1 = pullback.snd g' ι ≫ κ.c₂ := (sqPiece κ z₁ z₂ ι h₂ φ x hbc).w.symm
  have hF : (pullback.fst g' ι ≫ g') ≫ z₂ = pullback.snd g' ι ≫ κ.c₂ := by
    rw [pullback.condition, Category.assoc, h₂]
  apply (DerivedArrowOver.IsCartesianOfDegree.bij hbc.c₂ (pullback.fst g' ι ≫ p') (pullback.snd g' ι ≫ κ.c₂) hE 0 0 (by simp) _).1
  dsimp only
  rw [compAssoc _ _ _ (Category.comp_id _) (Category.id_comp _) hE, r'I_spec,
    ← compAssoc _ _ _ hE (Category.comp_id _) (Category.comp_id _), (isBaseChange_piece κ z₁ z₂ ι h₁ h₂ φ x hbc).w,
    compAssoc _ _ _ rfl (Category.comp_id _) (Category.comp_id _), comp_rPiece,
    ← compAssoc _ _ _ pullback.condition.symm h₂ hF, ψI_spec, compAssoc _ _ _ rfl rfl hF, ← hbc.w,
    ← compAssoc _ _ _ rfl hbc.sq.w.symm hE]
end RestrictionBaseChangeCompat
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace FibreMapFrames
open IntegralModel₂ MiddleDegreeVanishing PushRestrictionToPiece PieceRestrictionBaseChange
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
  {A' A : IntegralModel₂ O K} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M}
theorem correspondenceFrame_comp_cart_eq (κ : CutCohomologicalCorrespondence Λ A' A s' s) {Ω : Type} [Field Ω] (a : Sp Ω ⟶ κ.C) :
    (κ.frC a).comp (DerivedArrowOver.cartesianArrow κ.c₁ _) (a ≫ κ.c₁) 0 rfl = s'.fr Λ (a ≫ κ.c₁) :=
  Classical.epsilon_spec (p := fun r : DerivedArrowOver a 0 (done Λ (Sp Ω)) ((derivedEtalePullback Λ κ.c₁).obj (s'.ob (A'.Ψ Λ))) => r.comp (DerivedArrowOver.cartesianArrow κ.c₁ (s'.ob (A'.Ψ Λ))) (a ≫ κ.c₁) 0 rfl = s'.fr Λ (a ≫ κ.c₁))
    ((DerivedArrowOver.IsCartesianOfDegree.bij (DerivedArrowOver.cart_isCartesianOfDegree κ.c₁ _) a (a ≫ κ.c₁) rfl 0 0 (by simp) _).2 _)
theorem correspondenceFrame_comp_cart_at (κ : CutCohomologicalCorrespondence Λ A' A s' s) {Ω : Type} [Field Ω] (a : Sp Ω ⟶ κ.C) (m : Sp Ω ⟶ A'.M) (hm : a ≫ κ.c₁ = m) :
    (κ.frC a).comp (DerivedArrowOver.cartesianArrow κ.c₁ _) m 0 hm = s'.fr Λ m := by
  subst hm; exact correspondenceFrame_comp_cart_eq κ a
theorem correspondenceFrame_unique (κ : CutCohomologicalCorrespondence Λ A' A s' s) {Ω : Type} [Field Ω] (a : Sp Ω ⟶ κ.C)
    (r : DerivedArrowOver a 0 (done Λ (Sp Ω)) ((derivedEtalePullback Λ κ.c₁).obj (s'.ob (A'.Ψ Λ))))
    (hr : r.comp (DerivedArrowOver.cartesianArrow κ.c₁ _) (a ≫ κ.c₁) 0 rfl = s'.fr Λ (a ≫ κ.c₁)) : κ.frC a = r :=
  (DerivedArrowOver.IsCartesianOfDegree.bij (DerivedArrowOver.cart_isCartesianOfDegree κ.c₁ _) a (a ≫ κ.c₁) rfl 0 0 (by simp) _).1 (by
    dsimp only; rw [correspondenceFrame_comp_cart_eq, hr])
theorem fibreFrame_comp_eq (κ : CutCohomologicalCorrespondence Λ A' A s' s) {x : A.SpecialFibrePoints₂} {G' : SmallScheme₂} {g' : G' ⟶ κ.C} {p' : G' ⟶ Sp (ResidueField O)}
    {J' : D Λ G'} {ψ : DerivedArrowOver g' 0 J' ((derivedEtalePullback Λ κ.c₁).obj (s'.ob (A'.Ψ Λ)))} (hψ : ψ.IsCartesianOfDegree) (a : κ.LiftableFibrePoints x g' p') :
    (κ.frB ψ a).comp ψ a.1 0 a.up_spec.2 = κ.frC a.1 :=
  Classical.epsilon_spec (p := fun r : DerivedArrowOver a.up 0 (done Λ (Sp (ResidueField O))) J' => r.comp ψ a.1 0 a.up_spec.2 = κ.frC a.1)
    ((DerivedArrowOver.IsCartesianOfDegree.bij hψ a.up a.1 a.up_spec.2 0 0 (by simp) _).2 _)
theorem act_eq {G' E' : SmallScheme₂} {J' : D Λ G'} {M : D Λ E'} {g' : G' ⟶ E'} {ψ : DerivedArrowOver g' 0 J' M} (hψ : ψ.IsCartesianOfDegree)
    {Ω : Type} [Field Ω] {u₁ u₂ : Sp Ω ⟶ G'} (e : u₁ = u₂) (m : Sp Ω ⟶ E') (h1 : u₁ ≫ g' = m) (h2 : u₂ ≫ g' = m)
    (r₁ : DerivedArrowOver u₁ 0 (done Λ (Sp Ω)) J') (r₂ : DerivedArrowOver u₂ 0 (done Λ (Sp Ω)) J') (hr : r₁.comp ψ m 0 h1 = r₂.comp ψ m 0 h2)
    (v : EtaleHypercohomology J' 0) : r₁.act v 0 = r₂.act v 0 := by
  subst e
  rw [(DerivedArrowOver.IsCartesianOfDegree.bij hψ u₁ m h1 0 0 (by simp) _).1 hr]
variable (κ κZ : CutCohomologicalCorrespondence Λ A' A s' s) (ι : κ.C ⟶ κZ.C) (h₁ : ι ≫ κZ.c₁ = κ.c₁) (h₂ : ι ≫ κZ.c₂ = κ.c₂) (x : A.SpecialFibrePoints₂)
  {G' : SmallScheme₂} {g' : G' ⟶ κZ.C} {p' : G' ⟶ Sp (ResidueField O)} {J' : D Λ G'} {P' : D Λ (Sp (ResidueField O))}
  {φ' : DerivedArrowOver p' 0 J' P'} {ψ : DerivedArrowOver g' 0 J' ((derivedEtalePullback Λ κZ.c₁).obj (s'.ob (A'.Ψ Λ)))} {χ : DerivedArrowOver x.1 0 P' κZ.P}
  (hbc : IsBC φ' κZ.φ ψ χ)
include h₁ in
theorem ptEq {Ω : Type} [Field Ω] (b : Sp Ω ⟶ κ.C) (q : ↥(Sp Ω)) : κZ.c₁ ((b ≫ ι) q) = κ.c₁ (b q) := by
  rw [← Scheme.Hom.comp_apply, Category.assoc, h₁, Scheme.Hom.comp_apply]
include h₁ in
theorem comp_incl_closedPoint_mem {b : Sp (ResidueField O) ⟶ κ.C} (hb : κ.c₁ (b (closedPoint _)) ∈ s'.L) :
    κZ.c₁ ((b ≫ ι) (closedPoint _)) ∈ s'.L :=
  Eq.mpr (congrArg (· ∈ s'.L) (ptEq κ κZ ι h₁ b _)) hb
include h₁ h₂ in
def fibMap (b : κ.LiftableFibrePoints x (pullback.snd g' ι) (pullback.fst g' ι ≫ p')) : κZ.LiftableFibrePoints x g' p' :=
  ⟨b.1 ≫ ι, by rw [Category.assoc, h₂]; exact Classical.choose b.2, comp_incl_closedPoint_mem κ κZ ι h₁ (Classical.choose_spec b.2).1,
    b.up ≫ pullback.fst g' ι, by rw [Category.assoc]; exact b.up_spec.1, by
    rw [Category.assoc, pullback.condition, ← Category.assoc, b.up_spec.2]⟩
theorem fibMap_val (b : κ.LiftableFibrePoints x (pullback.snd g' ι) (pullback.fst g' ι ≫ p')) : (fibMap κ κZ ι h₁ h₂ x b).1 = b.1 ≫ ι := rfl
include hbc in
theorem fibMap_up (b : κ.LiftableFibrePoints x (pullback.snd g' ι) (pullback.fst g' ι ≫ p')) :
    (fibMap κ κZ ι h₁ h₂ x b).up = b.up ≫ pullback.fst g' ι := by
  have s₁ := (fibMap κ κZ ι h₁ h₂ x b).up_spec
  have s₂ := b.up_spec
  refine hbc.sq.hom_ext ?_ ?_
  · rw [s₁.2, Category.assoc, pullback.condition, ← Category.assoc, s₂.2]; rfl
  · rw [s₁.1, Category.assoc, s₂.1]
theorem fibMap_tg (b : κ.LiftableFibrePoints x (pullback.snd g' ι) (pullback.fst g' ι ≫ p')) : (fibMap κ κZ ι h₁ h₂ x b).tg = b.tg :=
  Subtype.ext (by
    show (b.1 ≫ ι) ≫ κZ.c₁ = b.1 ≫ κ.c₁
    rw [Category.assoc, h₁])
end FibreMapFrames
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace FibreFrameCompat
open IntegralModel₂ MiddleDegreeVanishing PushRestrictionToPiece PieceRestrictionBaseChange RestrictionBaseChangeCompat FibreMapFrames
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
  {A' A : IntegralModel₂ O K} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M}
  (κ κZ : CutCohomologicalCorrespondence Λ A' A s' s) (ι : κ.C ⟶ κZ.C) (h₁ : ι ≫ κZ.c₁ = κ.c₁) (h₂ : ι ≫ κZ.c₂ = κ.c₂) (x : A.SpecialFibrePoints₂)
  {G' : SmallScheme₂} {g' : G' ⟶ κZ.C} {p' : G' ⟶ Sp (ResidueField O)} {J' : D Λ G'} {P' : D Λ (Sp (ResidueField O))}
  {φ' : DerivedArrowOver p' 0 J' P'} {ψ : DerivedArrowOver g' 0 J' ((derivedEtalePullback Λ κZ.c₁).obj (s'.ob (A'.Ψ Λ)))} {χ : DerivedArrowOver x.1 0 P' κZ.P}
  (hbc : IsBC φ' κZ.φ ψ χ)
include hbc in
theorem frame_fibreMap_act_eq (b : κ.LiftableFibrePoints x (pullback.snd g' ι) (pullback.fst g' ι ≫ p')) (v : EtaleHypercohomology J' 0) :
    (κZ.frB ψ (fibMap κ κZ ι h₁ h₂ x b)).act v 0 =
      (κ.frB (ψPiece κ κZ.c₁ ι h₁ (ψ := ψ)) b).act ((DerivedArrowOver.cartesianArrow (pullback.fst g' ι) J').act v 0) 0 := by
  rw [actAct (κ.frB (ψPiece κ κZ.c₁ ι h₁ (ψ := ψ)) b) (DerivedArrowOver.cartesianArrow (pullback.fst g' ι) J') v rfl]
  have h2 : (b.up ≫ pullback.fst g' ι) ≫ g' = (fibMap κ κZ ι h₁ h₂ x b).1 := by
    rw [fibMap_val, Category.assoc, pullback.condition, ← Category.assoc, b.up_spec.2]
  refine act_eq hbc.c₁ (fibMap_up κ κZ ι h₁ h₂ x hbc b) _ (fibMap κ κZ ι h₁ h₂ x b).up_spec.2 h2 _ _ ?_ v
  rw [fibreFrame_comp_eq κZ hbc.c₁, compAssoc _ _ _ rfl rfl h2, ← ψI_spec,
    ← compAssoc _ _ _ b.up_spec.2 pullback.condition.symm (fibMap_val κ κZ ι h₁ h₂ x b).symm,
    fibreFrame_comp_eq κ (psiPiece_isCartesianOfDegree κ κZ.c₁ κZ.c₂ ι h₁ κZ.φ x hbc) b]
  apply correspondenceFrame_unique
  rw [compAssoc _ _ _ (fibMap_val κ κZ ι h₁ h₂ x b).symm h₁ rfl, ePiece_comp_cart, correspondenceFrame_comp_cart_at]
  exact h₁
end FibreFrameCompat
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace FibreMapRange
open IntegralModel₂ MiddleDegreeVanishing PushRestrictionToPiece PieceRestrictionBaseChange RestrictionBaseChangeCompat FibreMapFrames FibreFrameCompat
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
  {A' A : IntegralModel₂ O K} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M}
  (κ κZ : CutCohomologicalCorrespondence Λ A' A s' s) (ι : κ.C ⟶ κZ.C) (h₁ : ι ≫ κZ.c₁ = κ.c₁) (h₂ : ι ≫ κZ.c₂ = κ.c₂) (x : A.SpecialFibrePoints₂)
  {G' : SmallScheme₂} {g' : G' ⟶ κZ.C} {p' : G' ⟶ Sp (ResidueField O)} {J' : D Λ G'} {P' : D Λ (Sp (ResidueField O))}
  {φ' : DerivedArrowOver p' 0 J' P'} {ψ : DerivedArrowOver g' 0 J' ((derivedEtalePullback Λ κZ.c₁).obj (s'.ob (A'.Ψ Λ)))} {χ : DerivedArrowOver x.1 0 P' κZ.P}
  (hbc : IsBC φ' κZ.φ ψ χ)
theorem fibMap_injective [Mono ι] : Function.Injective (fibMap κ κZ ι h₁ h₂ x (g' := g') (p' := p')) := by
  intro b b' e
  have e' : b.1 ≫ ι = b'.1 ≫ ι := congrArg Subtype.val e
  exact Subtype.ext ((cancel_mono ι).1 e')
theorem target_pt_mem_piece (a : κZ.LiftableFibrePoints x g' p') : a.tg.pt ∈ s'.L :=
  Eq.mpr (congrArg (· ∈ s'.L) (Scheme.Hom.comp_apply a.1 κZ.c₁ _)) (Classical.choose_spec a.2).1
include h₁ h₂ in
theorem offRange (a : κZ.LiftableFibrePoints x g' p') (c : Sp (ResidueField O) ⟶ κ.C) (hc₂ : c ≫ κ.c₂ = x.1) (hc₁ : c ≫ κ.c₁ = a.tg.1) :
    c ≫ ι = a.1 := by
  apply (cancel_mono (pullback.lift κZ.c₁ κZ.c₂ κZ.o)).1
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst]
    rw [h₁, hc₁]; rfl
  · simp only [Category.assoc, pullback.lift_snd]
    rw [h₂, hc₂]
    exact (Classical.choose a.2).symm
include h₁ h₂ in
theorem rangeOf (a : κZ.LiftableFibrePoints x g' p') (c : Sp (ResidueField O) ⟶ κ.C) (hc₂ : c ≫ κ.c₂ = x.1)
    (hc₁ : c ≫ κ.c₁ = a.tg.1) : a ∈ Set.range (fibMap κ κZ ι h₁ h₂ x) := by
  have hca := offRange κ κZ ι h₁ h₂ x a c hc₂ hc₁
  have hm : κ.c₁ (c (closedPoint _)) ∈ s'.L := by
    have h0 := (Classical.choose_spec a.2).1
    have e : κZ.c₁ (a.1 (closedPoint _)) = κ.c₁ (c (closedPoint _)) := by
      rw [← hca]; exact ptEq κ κZ ι h₁ c _
    exact Eq.mpr (congrArg (· ∈ s'.L) e.symm) h0
  refine ⟨⟨c, hc₂, hm, pullback.lift a.up c (by rw [a.up_spec.2, hca]), ?_, pullback.lift_snd _ _ _⟩,
    Subtype.ext hca⟩
  rw [← Category.assoc, pullback.lift_fst, a.up_spec.1]
end FibreMapRange
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace PieceSumDecomposition
open IntegralModel₂ MiddleDegreeVanishing PushRestrictionToPiece PieceRestrictionBaseChange RestrictionBaseChangeCompat FibreMapFrames FibreFrameCompat FibreMapRange
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
  {A' A : IntegralModel₂ O K} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M}
  (κ κZ : CutCohomologicalCorrespondence Λ A' A s' s) (ι : κ.C ⟶ κZ.C) (h₁ : ι ≫ κZ.c₁ = κ.c₁) (h₂ : ι ≫ κZ.c₂ = κ.c₂) (x : A.SpecialFibrePoints₂)
  {G' : SmallScheme₂} {g' : G' ⟶ κZ.C} {p' : G' ⟶ Sp (ResidueField O)} {J' : D Λ G'} {P' : D Λ (Sp (ResidueField O))}
  {φ' : DerivedArrowOver p' 0 J' P'} {ψ : DerivedArrowOver g' 0 J' ((derivedEtalePullback Λ κZ.c₁).obj (s'.ob (A'.Ψ Λ)))} {χ : DerivedArrowOver x.1 0 P' κZ.P}
  (hbc : IsBC φ' κZ.φ ψ χ)
theorem pieceSum [Mono ι] (hx : x.pt ∈ s.L) (ρ : A.SpecialFibrePoints₂ → A'.SpecialFibrePoints₂ →₀ ℤ) (hw : κ.IsWt ρ)
    (τ : DerivedArrowOver (𝟙 _) 0 (done Λ _) ((derivedEtalePullback Λ x.1).obj κ.P))
    (hτ : τ.comp (DerivedArrowOver.cartesianArrow x.1 κ.P) x.1 0 = (s.fr Λ x.1).comp κ.u x.1 0) (w : EtaleHypercohomology P' 0) :
    τ.act ((rBase κ κZ.c₁ κZ.c₂ ι h₁ h₂ κZ.φ x hbc).act w 0) 0 =
      ∑ᶠ a : κZ.LiftableFibrePoints x g' p', ((ρ x a.tg : ℤ) : Λ) • (κZ.frB ψ a).act (φ'.act w 0) 0 := by
  rw [hw.2 x hx (φPiece κ κZ.c₁ κZ.c₂ ι h₁ h₂ κZ.φ x hbc) (ψPiece κ κZ.c₁ ι h₁ (ψ := ψ)) (DerivedArrowOver.cartesianArrow x.1 κ.P)
    (isBaseChange_piece κ κZ.c₁ κZ.c₂ ι h₁ h₂ κZ.φ x hbc) τ hτ]
  set G : κZ.LiftableFibrePoints x g' p' → EtaleHypercohomology (done Λ (Sp (ResidueField O))) 0 := fun a => ((ρ x a.tg : ℤ) : Λ) • (κZ.frB ψ a).act (φ'.act w 0) 0 with hG
  have key : ∀ b : κ.LiftableFibrePoints x (pullback.snd g' ι) (pullback.fst g' ι ≫ p'),
      ((ρ x b.tg : ℤ) : Λ) • (κ.frB (ψPiece κ κZ.c₁ ι h₁ (ψ := ψ)) b).act
        ((φPiece κ κZ.c₁ κZ.c₂ ι h₁ h₂ κZ.φ x hbc).act ((rBase κ κZ.c₁ κZ.c₂ ι h₁ h₂ κZ.φ x hbc).act w 0) 0) 0 =
      G (fibMap κ κZ ι h₁ h₂ x b) := by
    intro b
    rw [hG]; dsimp only
    rw [fibMap_tg, actAct _ _ w (Category.comp_id _), restriction_baseChange_comp_eq, ← actAct _ φ' w rfl, frame_fibreMap_act_eq κ κZ ι h₁ h₂ x hbc]
  refine (finsum_congr key).trans ?_
  refine ((finsum_mem_range (f := G) (fibMap_injective κ κZ ι h₁ h₂ x)).symm).trans ?_
  refine (finsum_mem_inter_support_eq' G _ _ fun a ha => ⟨fun _ => trivial, fun _ => ?_⟩).trans (finsum_mem_univ G)
  by_contra hn
  apply ha
  have h0 : ρ x a.tg = 0 := hw.1 x hx a.tg (target_pt_mem_piece κZ x a) fun ⟨c, hc₂, hc₁⟩ => hn (rangeOf κ κZ ι h₁ h₂ x a c hc₂ hc₁)
  rw [hG]; dsimp only
  rw [h0, Int.cast_zero, zero_smul]
end PieceSumDecomposition
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CutCorrespondenceUnion
open IntegralModel₂ MiddleDegreeVanishing UnionSchemeImage UnionPointLift PushRestrictionToPiece PieceRestrictionBaseChange FibreMapFrames PieceSumDecomposition
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
  {A' A : IntegralModel₂ O K} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M} (κ₁ κ₂ : CutCohomologicalCorrespondence Λ A' A s' s)
abbrev CorrespondenceUnion : SmallScheme₂ := CorrespondenceUnionImage A'.f A.f κ₁.c₁ κ₁.c₂ κ₁.o κ₂.c₁ κ₂.c₂ κ₂.o
abbrev unionLeft : CorrespondenceUnion κ₁ κ₂ ⟶ A'.M := zLeft A'.f A.f κ₁.c₁ κ₁.c₂ κ₁.o κ₂.c₁ κ₂.c₂ κ₂.o
abbrev unionRight : CorrespondenceUnion κ₁ κ₂ ⟶ A.M := zRight A'.f A.f κ₁.c₁ κ₁.c₂ κ₁.o κ₂.c₁ κ₂.c₂ κ₂.o
abbrev unionInl : κ₁.C ⟶ CorrespondenceUnion κ₁ κ₂ := eOne A'.f A.f κ₁.c₁ κ₁.c₂ κ₁.o κ₂.c₁ κ₂.c₂ κ₂.o
abbrev unionInr : κ₂.C ⟶ CorrespondenceUnion κ₁ κ₂ := eTwo A'.f A.f κ₁.c₁ κ₁.c₂ κ₁.o κ₂.c₁ κ₂.c₂ κ₂.o
theorem isProper_unionRight : IsProper (unionRight κ₁ κ₂) := isProper_zRight _ _ _ _ _ _ _ _
instance quasiSeparated_union : IsQuasiCompactSeparated (CorrespondenceUnion κ₁ κ₂) := by
  have := isProper_unionRight κ₁ κ₂
  exact zQS _ _ _ _ _ _ _ _
abbrev unionPullbackPiece : D Λ (CorrespondenceUnion κ₁ κ₂) := (derivedEtalePullback Λ (unionLeft κ₁ κ₂)).obj (s'.ob (A'.Ψ Λ))
theorem unionPiece_bounded (hB : Bdd (s'.ob (A'.Ψ Λ))) : Bdd (unionPullbackPiece κ₁ κ₂) := by
  obtain ⟨a, ha⟩ := hB
  exact ⟨a, IsCartesianOfDegree.isGE (DerivedArrowOver.cart_isCartesianOfDegree (unionLeft κ₁ κ₂) (s'.ob (A'.Ψ Λ))) a a (by simp)⟩
abbrev restrictPushInl : DerivedArrowOver (𝟙 A.M) 0 κ₁.P (chosenDerivedPush (unionRight κ₁ κ₂) (unionPullbackPiece κ₁ κ₂)) :=
  rPiece κ₁ (unionLeft κ₁ κ₂) (unionRight κ₁ κ₂) (unionInl κ₁ κ₂) (e₁_A _ _ _ _ _ _ _ _) (e₁_B _ _ _ _ _ _ _ _) (derivedPushArrow _ _)
abbrev restrictPushInr : DerivedArrowOver (𝟙 A.M) 0 κ₂.P (chosenDerivedPush (unionRight κ₁ κ₂) (unionPullbackPiece κ₁ κ₂)) :=
  rPiece κ₂ (unionLeft κ₁ κ₂) (unionRight κ₁ κ₂) (unionInr κ₁ κ₂) (e₂_A _ _ _ _ _ _ _ _) (e₂_B _ _ _ _ _ _ _ _) (derivedPushArrow _ _)
theorem ptOneA (c : κ₁.C) : unionLeft κ₁ κ₂ (unionInl κ₁ κ₂ c) = κ₁.c₁ c := by rw [← Scheme.Hom.comp_apply, e₁_A]
theorem ptOneB (c : κ₁.C) : unionRight κ₁ κ₂ (unionInl κ₁ κ₂ c) = κ₁.c₂ c := by rw [← Scheme.Hom.comp_apply, e₁_B]
theorem ptTwoA (c : κ₂.C) : unionLeft κ₁ κ₂ (unionInr κ₁ κ₂ c) = κ₂.c₁ c := by rw [← Scheme.Hom.comp_apply, e₂_A]
theorem ptTwoB (c : κ₂.C) : unionRight κ₁ κ₂ (unionInr κ₁ κ₂ c) = κ₂.c₂ c := by rw [← Scheme.Hom.comp_apply, e₂_B]
theorem unionLeft_comp_inl_apply {Ω : Type} [Field Ω] (b : Sp Ω ⟶ κ₁.C) (q : ↥(Sp Ω)) : unionLeft κ₁ κ₂ ((b ≫ unionInl κ₁ κ₂) q) = κ₁.c₁ (b q) := by
  rw [← Scheme.Hom.comp_apply, Category.assoc, e₁_A, Scheme.Hom.comp_apply]
theorem unionLeft_comp_inr_apply {Ω : Type} [Field Ω] (b : Sp Ω ⟶ κ₂.C) (q : ↥(Sp Ω)) : unionLeft κ₁ κ₂ ((b ≫ unionInr κ₁ κ₂) q) = κ₂.c₁ (b q) := by
  rw [← Scheme.Hom.comp_apply, Category.assoc, e₂_A, Scheme.Hom.comp_apply]
def finMap (x : A.SpecialFibrePoints₂) : {a : Sp (ResidueField O) ⟶ κ₁.C // a ≫ κ₁.c₂ = x.1 ∧ κ₁.c₁ (a (closedPoint _)) ∈ s'.L} ⊕
    {a : Sp (ResidueField O) ⟶ κ₂.C // a ≫ κ₂.c₂ = x.1 ∧ κ₂.c₁ (a (closedPoint _)) ∈ s'.L} →
    {a : Sp (ResidueField O) ⟶ CorrespondenceUnion κ₁ κ₂ // a ≫ unionRight κ₁ κ₂ = x.1 ∧ unionLeft κ₁ κ₂ (a (closedPoint _)) ∈ s'.L} :=
  Sum.elim (fun b => ⟨b.1 ≫ unionInl κ₁ κ₂, by rw [Category.assoc, e₁_B]; exact b.2.1,
      Eq.mpr (congrArg (· ∈ s'.L) (unionLeft_comp_inl_apply κ₁ κ₂ b.1 _)) b.2.2⟩)
    (fun b => ⟨b.1 ≫ unionInr κ₁ κ₂, by rw [Category.assoc, e₂_B]; exact b.2.1,
      Eq.mpr (congrArg (· ∈ s'.L) (unionLeft_comp_inr_apply κ₁ κ₂ b.1 _)) b.2.2⟩)
theorem finMap_surjective (x : A.SpecialFibrePoints₂) : Function.Surjective (finMap κ₁ κ₂ x) := by
  rintro ⟨a, ha₁, ha₂⟩
  rcases kLift _ _ _ _ _ _ _ _ a with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · refine ⟨.inl ⟨b, by rw [← e₁_B A'.f A.f κ₁.c₁ κ₁.c₂ κ₁.o κ₂.c₁ κ₂.c₂ κ₂.o, ← Category.assoc]; exact ha₁,
      Eq.mpr (congrArg (· ∈ s'.L) (unionLeft_comp_inl_apply κ₁ κ₂ b _).symm) ha₂⟩, rfl⟩
  · refine ⟨.inr ⟨b, by rw [← e₂_B A'.f A.f κ₁.c₁ κ₁.c₂ κ₁.o κ₂.c₁ κ₂.c₂ κ₂.o, ← Category.assoc]; exact ha₁,
      Eq.mpr (congrArg (· ∈ s'.L) (unionLeft_comp_inr_apply κ₁ κ₂ b _).symm) ha₂⟩, rfl⟩
def unionCutCorrespondence (hPB : A'.HasProperBaseChange Λ) (hB : Bdd (s'.ob (A'.Ψ Λ))) (a₁ a₂ : ℤ) : CutCohomologicalCorrespondence Λ A' A s' s where
  C := CorrespondenceUnion κ₁ κ₂
  c₁ := unionLeft κ₁ κ₂
  c₂ := unionRight κ₁ κ₂
  o := zComm _ _ _ _ _ _ _ _
  cl := zClosed _ _ _ _ _ _ _ _
  pr := isProper_unionRight κ₁ κ₂
  pbc := hPB A.f _ _ (zComm _ _ _ _ _ _ _ _) (zClosed _ _ _ _ _ _ _ _) (isProper_unionRight κ₁ κ₂)
  P := chosenDerivedPush (unionRight κ₁ κ₂) (unionPullbackPiece κ₁ κ₂)
  φ := derivedPushArrow _ _
  hφ := derivedPushArrow_push _ (unionPiece_bounded κ₁ κ₂ hB)
  u := (a₁ : Λ) • κ₁.u.comp (restrictPushInl κ₁ κ₂) (𝟙 A.M) 0 + (a₂ : Λ) • κ₂.u.comp (restrictPushInr κ₁ κ₂) (𝟙 A.M) 0
  adF z hz := by
    rcases cover _ _ _ _ _ _ _ _ z with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · rw [ptOneA]; rw [ptOneB] at hz; exact κ₁.adF c hz
    · rw [ptTwoA]; rw [ptTwoB] at hz; exact κ₂.adF c hz
  adY z hz hz' := by
    rcases cover _ _ _ _ _ _ _ _ z with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · rw [ptOneB] at hz; rw [ptOneA] at hz'; rw [ptOneA, ptOneB]; exact κ₁.adY c hz hz'
    · rw [ptTwoB] at hz; rw [ptTwoA] at hz'; rw [ptTwoA, ptTwoB]; exact κ₂.adY c hz hz'
  fin x hx := by
    have := κ₁.fin x hx
    have := κ₂.fin x hx
    exact Finite.of_surjective _ (finMap_surjective κ₁ κ₂ x)
end CutCorrespondenceUnion
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace UnionOperator
open IntegralModel₂ MiddleDegreeVanishing UnionSchemeImage UnionPointLift PushRestrictionToPiece PieceRestrictionBaseChange FibreMapFrames PieceSumDecomposition CutCorrespondenceUnion
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
  {A' A : IntegralModel₂ O K} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M}
theorem piece (κ κZ : CutCohomologicalCorrespondence Λ A' A s' s) (ι : κ.C ⟶ κZ.C) (h₁ : ι ≫ κZ.c₁ = κ.c₁) (h₂ : ι ≫ κZ.c₂ = κ.c₂) (x : A.SpecialFibrePoints₂)
    {G' : SmallScheme₂} {g' : G' ⟶ κZ.C} {p' : G' ⟶ Sp (ResidueField O)} {J' : D Λ G'} {P' : D Λ (Sp (ResidueField O))}
    {φ' : DerivedArrowOver p' 0 J' P'} {ψ : DerivedArrowOver g' 0 J' ((derivedEtalePullback Λ κZ.c₁).obj (s'.ob (A'.Ψ Λ)))} {χ : DerivedArrowOver x.1 0 P' κZ.P}
    (hbc : IsBC φ' κZ.φ ψ χ) (τ : DerivedArrowOver (𝟙 _) 0 (done Λ _) ((derivedEtalePullback Λ x.1).obj κ.P))
    (hτ : τ.comp (DerivedArrowOver.cartesianArrow x.1 κ.P) x.1 0 = (s.fr Λ x.1).comp κ.u x.1 0) :
    (τ.comp (rBase κ κZ.c₁ κZ.c₂ ι h₁ h₂ κZ.φ x hbc) (𝟙 _) 0).comp χ x.1 0 =
      (s.fr Λ x.1).comp (κ.u.comp (rPiece κ κZ.c₁ κZ.c₂ ι h₁ h₂ κZ.φ) (𝟙 _) 0) x.1 0 := by
  rw [compAssoc _ _ _ (Category.comp_id _) (Category.id_comp _) (Category.id_comp _), r'I_spec,
    ← compAssoc _ _ _ (Category.id_comp _) (Category.comp_id _) (Category.comp_id _), hτ,
    compAssoc _ _ _ (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)]
variable (κ₁ κ₂ : CutCohomologicalCorrespondence Λ A' A s' s) (hPB : A'.HasProperBaseChange Λ) (hB : Bdd (s'.ob (A'.Ψ Λ))) (a₁ a₂ : ℤ)
theorem uni_op (T₁ T₂ : ∀ b, HS Λ A' s' b →ₗ[Λ] HS Λ A s b) (h₁ : ∀ b y, κ₁.IsOp b y (T₁ b y))
    (h₂ : ∀ b y, κ₂.IsOp b y (T₂ b y)) (b : ℤ) (y : HS Λ A' s' b) :
    (unionCutCorrespondence κ₁ κ₂ hPB hB a₁ a₂).IsOp b y ((a₁ • T₁ b + a₂ • T₂ b) y) := by
  obtain ⟨w, hw⟩ : ∃ w : EtaleHypercohomology (chosenDerivedPush (unionRight κ₁ κ₂) (unionPullbackPiece κ₁ κ₂)) b,
      (derivedPushArrow (unionRight κ₁ κ₂) (unionPullbackPiece κ₁ κ₂)).act w b = (DerivedArrowOver.cartesianArrow (unionLeft κ₁ κ₂) _).act y b :=
    ((unionCutCorrespondence κ₁ κ₂ hPB hB a₁ a₂).hφ.acyc b b (by simp)).2 ((DerivedArrowOver.cartesianArrow (unionLeft κ₁ κ₂) _).act y b)
  refine ⟨w, hw, ?_⟩
  change ((a₁ : Λ) • κ₁.u.comp (restrictPushInl κ₁ κ₂) (𝟙 A.M) 0 + (a₂ : Λ) • κ₂.u.comp (restrictPushInr κ₁ κ₂) (𝟙 A.M) 0).act w b = _
  rw [DerivedArrowOver.add_act _ _ w (zero_add b), DerivedArrowOver.smul_act _ _ w (zero_add b), DerivedArrowOver.smul_act _ _ w (zero_add b),
    ← actAct _ _ w (Category.comp_id _), ← actAct _ _ w (Category.comp_id _),
    u_act_rPiece_act_of_isOp κ₁ (unionLeft κ₁ κ₂) (unionRight κ₁ κ₂) (unionInl κ₁ κ₂) (e₁_A _ _ _ _ _ _ _ _) (e₁_B _ _ _ _ _ _ _ _) (derivedPushArrow _ _) b y _ (h₁ b y) w hw,
    u_act_rPiece_act_of_isOp κ₂ (unionLeft κ₁ κ₂) (unionRight κ₁ κ₂) (unionInr κ₁ κ₂) (e₂_A _ _ _ _ _ _ _ _) (e₂_B _ _ _ _ _ _ _ _) (derivedPushArrow _ _) b y _ (h₂ b y) w hw,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
end UnionOperator
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace UnionWeights
open IntegralModel₂ MiddleDegreeVanishing UnionSchemeImage UnionPointLift PushRestrictionToPiece PieceRestrictionBaseChange FibreMapFrames PieceSumDecomposition CutCorrespondenceUnion UnionOperator
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
  {A' A : IntegralModel₂ O K} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M}
  (κ₁ κ₂ : CutCohomologicalCorrespondence Λ A' A s' s) (hPB : A'.HasProperBaseChange Λ) (hB : Bdd (s'.ob (A'.Ψ Λ))) (a₁ a₂ : ℤ)
theorem finite_correspondence_fibre (x : A.SpecialFibrePoints₂) (hx : x.pt ∈ (s.Y : Set A.M)) (κ : CutCohomologicalCorrespondence Λ A' A s' s) {G' : SmallScheme₂} (g' : G' ⟶ κ.C)
    (p' : G' ⟶ Sp (ResidueField O)) : Finite (κ.LiftableFibrePoints x g' p') := by
  have := κ.fin x hx
  refine Finite.of_injective (β := {a : Sp (ResidueField O) ⟶ κ.C // a ≫ κ.c₂ = x.1 ∧ κ.c₁ (a (closedPoint _)) ∈ s'.L})
    (fun a => ⟨a.1, Classical.choose a.2, (Classical.choose_spec a.2).1⟩) fun a b e => Subtype.ext ?_
  have e' := congrArg Subtype.val e
  exact e'
theorem mono_unionInl : Mono (unionInl κ₁ κ₂) := by
  have : Mono (unionInl κ₁ κ₂ ≫ zIncl A'.f A.f κ₁.c₁ κ₁.c₂ κ₁.o κ₂.c₁ κ₂.c₂ κ₂.o) := by rw [e₁_ι]; infer_instance
  exact mono_of_mono _ (zIncl A'.f A.f κ₁.c₁ κ₁.c₂ κ₁.o κ₂.c₁ κ₂.c₂ κ₂.o)
theorem monoB : Mono (unionInr κ₁ κ₂) := by
  have : Mono (unionInr κ₁ κ₂ ≫ zIncl A'.f A.f κ₁.c₁ κ₁.c₂ κ₁.o κ₂.c₁ κ₂.c₂ κ₂.o) := by rw [e₂_ι]; infer_instance
  exact mono_of_mono _ (zIncl A'.f A.f κ₁.c₁ κ₁.c₂ κ₁.o κ₂.c₁ κ₂.c₂ κ₂.o)
theorem uni_wt (ρ₁ ρ₂ : A.SpecialFibrePoints₂ → A'.SpecialFibrePoints₂ →₀ ℤ) (hw₁ : κ₁.IsWt ρ₁) (hw₂ : κ₂.IsWt ρ₂) :
    (unionCutCorrespondence κ₁ κ₂ hPB hB a₁ a₂).IsWt fun x => a₁ • ρ₁ x + a₂ • ρ₂ x := by
  refine ⟨fun x hx x' hx' hn => ?_, fun x hx G' g' p' J' P' φ' ψ χ hbc τ' hτ' w => ?_⟩
  · have e₁' : ρ₁ x x' = 0 := hw₁.1 x hx x' hx' fun ⟨c, hc₂, hc₁⟩ => hn ⟨c ≫ unionInl κ₁ κ₂,
      by show (c ≫ unionInl κ₁ κ₂) ≫ unionRight κ₁ κ₂ = x.1; rw [Category.assoc, e₁_B]; exact hc₂,
      by show (c ≫ unionInl κ₁ κ₂) ≫ unionLeft κ₁ κ₂ = x'.1; rw [Category.assoc, e₁_A]; exact hc₁⟩
    have e₂' : ρ₂ x x' = 0 := hw₂.1 x hx x' hx' fun ⟨c, hc₂, hc₁⟩ => hn ⟨c ≫ unionInr κ₁ κ₂,
      by show (c ≫ unionInr κ₁ κ₂) ≫ unionRight κ₁ κ₂ = x.1; rw [Category.assoc, e₂_B]; exact hc₂,
      by show (c ≫ unionInr κ₁ κ₂) ≫ unionLeft κ₁ κ₂ = x'.1; rw [Category.assoc, e₂_A]; exact hc₁⟩
    rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, e₁', e₂', smul_zero, smul_zero, add_zero]
  · obtain ⟨τ₁, hτ₁⟩ := (DerivedArrowOver.IsCartesianOfDegree.bij (DerivedArrowOver.cart_isCartesianOfDegree x.1 κ₁.P) (𝟙 _) x.1 (Category.id_comp _) 0 0 (by simp) _).2
      ((s.fr Λ x.1).comp κ₁.u x.1 0)
    obtain ⟨τ₂, hτ₂⟩ := (DerivedArrowOver.IsCartesianOfDegree.bij (DerivedArrowOver.cart_isCartesianOfDegree x.1 κ₂.P) (𝟙 _) x.1 (Category.id_comp _) 0 0 (by simp) _).2
      ((s.fr Λ x.1).comp κ₂.u x.1 0)
    have mA : Mono (X := κ₁.C) (Y := (unionCutCorrespondence κ₁ κ₂ hPB hB a₁ a₂).C) (unionInl κ₁ κ₂) := mono_unionInl κ₁ κ₂
    have mB : Mono (X := κ₂.C) (Y := (unionCutCorrespondence κ₁ κ₂ hPB hB a₁ a₂).C) (unionInr κ₁ κ₂) := monoB κ₁ κ₂
    have hτ : τ' = (a₁ : Λ) • τ₁.comp (rBase κ₁ (unionCutCorrespondence κ₁ κ₂ hPB hB a₁ a₂).c₁ (unionCutCorrespondence κ₁ κ₂ hPB hB a₁ a₂).c₂ (unionInl κ₁ κ₂)
        (e₁_A _ _ _ _ _ _ _ _) (e₁_B _ _ _ _ _ _ _ _) (unionCutCorrespondence κ₁ κ₂ hPB hB a₁ a₂).φ x hbc) (𝟙 _) 0 +
        (a₂ : Λ) • τ₂.comp (rBase κ₂ (unionCutCorrespondence κ₁ κ₂ hPB hB a₁ a₂).c₁ (unionCutCorrespondence κ₁ κ₂ hPB hB a₁ a₂).c₂ (unionInr κ₁ κ₂)
        (e₂_A _ _ _ _ _ _ _ _) (e₂_B _ _ _ _ _ _ _ _) (unionCutCorrespondence κ₁ κ₂ hPB hB a₁ a₂).φ x hbc) (𝟙 _) 0 := by
      apply (DerivedArrowOver.IsCartesianOfDegree.bij hbc.c₂ (𝟙 _) x.1 (Category.id_comp _) 0 0 (by simp) _).1
      dsimp only
      rw [hτ']
      change (s.fr Λ x.1).comp ((a₁ : Λ) • κ₁.u.comp (restrictPushInl κ₁ κ₂) (𝟙 A.M) 0 +
        (a₂ : Λ) • κ₂.u.comp (restrictPushInr κ₁ κ₂) (𝟙 A.M) 0) x.1 0 = _
      rw [DerivedArrowOver.comp_add, DerivedArrowOver.comp_smul, DerivedArrowOver.comp_smul, DerivedArrowOver.add_comp, DerivedArrowOver.smul_comp, DerivedArrowOver.smul_comp,
        piece κ₁ (unionCutCorrespondence κ₁ κ₂ hPB hB a₁ a₂) (unionInl κ₁ κ₂) (e₁_A _ _ _ _ _ _ _ _) (e₁_B _ _ _ _ _ _ _ _) x hbc τ₁ hτ₁,
        piece κ₂ (unionCutCorrespondence κ₁ κ₂ hPB hB a₁ a₂) (unionInr κ₁ κ₂) (e₂_A _ _ _ _ _ _ _ _) (e₂_B _ _ _ _ _ _ _ _) x hbc τ₂ hτ₂]
      try rfl
    have := finite_correspondence_fibre x hx.1 (unionCutCorrespondence κ₁ κ₂ hPB hB a₁ a₂) g' p'
    rw [hτ, DerivedArrowOver.add_act _ _ w (zero_add 0), DerivedArrowOver.smul_act _ _ w (zero_add 0), DerivedArrowOver.smul_act _ _ w (zero_add 0),
      ← actAct _ _ w (Category.comp_id _), ← actAct _ _ w (Category.comp_id _),
      pieceSum κ₁ (unionCutCorrespondence κ₁ κ₂ hPB hB a₁ a₂) (unionInl κ₁ κ₂) (e₁_A _ _ _ _ _ _ _ _) (e₁_B _ _ _ _ _ _ _ _) x hbc hx ρ₁ hw₁ τ₁ hτ₁ w,
      pieceSum κ₂ (unionCutCorrespondence κ₁ κ₂ hPB hB a₁ a₂) (unionInr κ₁ κ₂) (e₂_A _ _ _ _ _ _ _ _) (e₂_B _ _ _ _ _ _ _ _) x hbc hx ρ₂ hw₂ τ₂ hτ₂ w,
      smul_finsum' _ (Set.toFinite _), smul_finsum' _ (Set.toFinite _),
      ← finsum_add_distrib (Set.toFinite _) (Set.toFinite _)]
    refine finsum_congr fun a => ?_
    rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, Int.cast_add,
      Int.cast_mul, Int.cast_mul, add_smul, mul_smul, mul_smul]
end UnionWeights
theorem rlLin (Λ : Type) [CommRing Λ] (l : ℕ) (hM : ModelProperties Λ l) (hP : PieceCalculus Λ) : RealizesLinearCombination Λ l := by
  intro O K _ _ _ _ _ hl hL A' A s' s T₁ T₂ ρ₁ ρ₂ a₁ a₂ hPB h₁ h₂
  obtain ⟨hs', hs, κ₁, hop₁, hw₁⟩ := h₁
  obtain ⟨-, -, κ₂, hop₂, hw₂⟩ := h₂
  have hB : Bdd (s'.ob (A'.Ψ Λ)) := ⟨0, (hP.bdd s' 0 ((hM O K hl hL).1 A').2.2.1).1⟩
  exact ⟨hs', hs, CutCorrespondenceUnion.unionCutCorrespondence κ₁ κ₂ hPB hB a₁ a₂, fun b y => UnionOperator.uni_op κ₁ κ₂ hPB hB a₁ a₂ T₁ T₂ hop₁ hop₂ b y,
    UnionWeights.uni_wt κ₁ κ₂ hPB hB a₁ a₂ ρ₁ ρ₂ hw₁ hw₂⟩
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace CartesianOfRationalPoints
variable {Λ : Type} [CommRing Λ]
theorem cartesian_of_rational_points {k : Type} [Field k] [IsAlgClosed k] {Z Y : SmallScheme₂} (i : Z ⟶ Y) (g : Z ⟶ Sp k)
    [LocallyOfFiniteType g] (hlift : ∀ x : GPt Y, x.pt ∈ Set.range i → ∃ y : Sp x.Ω ⟶ Z, y ≫ i = x.x)
    {K L : D Λ Y} (θ : DerivedArrowOver (𝟙 Y) 0 K L) (hK : VanOn K (Set.range i)ᶜ) (hL : VanOn L (Set.range i)ᶜ)
    (h : ∀ x : Sp k ⟶ Z, x ≫ g = 𝟙 _ → ((DerivedArrowOver.cartesianArrow (x ≫ i) K).comp θ (x ≫ i) 0).IsCartesianOfDegree) : θ.IsCartesianOfDegree := by
  have h1 : ((DerivedArrowOver.cartesianArrow i K).comp θ (i ≫ 𝟙 Y) 0).IsCartesianOfDegree := by
    refine DerivedArrowOver.isCartesianOfDegree_of_closed g _ fun x hx => ?_
    obtain ⟨γ, hγc, hγ⟩ := DegreeBoundOfVanishing.exists_cartesian_factorisation
      (DerivedArrowOver.IsCartesianOfDegree.comp (fg := x ≫ i) (k := 0) (DerivedArrowOver.cart_isCartesianOfDegree x ((derivedEtalePullback Λ i).obj K)) (DerivedArrowOver.cart_isCartesianOfDegree i K) rfl rfl)
      (DerivedArrowOver.cart_isCartesianOfDegree (x ≫ i) K)
    have e1 := DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow x ((derivedEtalePullback Λ i).obj K)) (DerivedArrowOver.cartesianArrow i K) θ (ef := x ≫ i) (fg := i ≫ 𝟙 Y)
      (efg := x ≫ i ≫ 𝟙 Y) (a := 0) (b := 0) (c := 0) rfl rfl (by simp) (by omega) (by omega) (by omega)
    have e2 := DerivedArrowOver.comp_assoc γ (DerivedArrowOver.cartesianArrow (x ≫ i) K) θ (ef := x ≫ i) (fg := x ≫ i) (efg := x ≫ i ≫ 𝟙 Y)
      (a := 0) (b := 0) (c := 0) (by simp) (by simp) (by simp) (by omega) (by omega) (by omega)
    rw [← e1, ← hγ, e2]
    exact DerivedArrowOver.IsCartesianOfDegree.comp hγc (h x hx) _ _
  exact isCartesianOfDegree_of_geomPoint_lift_of_vanOn θ i hlift (DerivedArrowOver.cartesianArrow i K) (DerivedArrowOver.cart_isCartesianOfDegree i K) h1 hK hL (fun x hx => by simpa using hx)
end CartesianOfRationalPoints
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CartesianOfResidueFieldPoints
theorem exists_lift_specialFibre {O : Type} [CommRing O] [IsLocalRing O] {X : SmallScheme₂} (f : X ⟶ Sp O) {Ω : Type} [Field Ω]
    (x : Sp Ω ⟶ X) (hx : x (closedPoint Ω) ∈ Set.range (pullback.fst f (specMapOfRingHom₂ (residue O)))) :
    ∃ y : Sp Ω ⟶ pullback f (specMapOfRingHom₂ (residue O)), y ≫ pullback.fst f (specMapOfRingHom₂ (residue O)) = x := by
  obtain ⟨w, hw⟩ := hx
  set φ : O →+* Ω := (Spec.preimage (x ≫ f)).hom with hφdef
  have hφ : specMapOfRingHom₂ φ = x ≫ f := by
    rw [hφdef]
    exact Spec.map_preimage _
  have hpt : (x ≫ f) (closedPoint Ω) = closedPoint O := by
    have e1 : (x ≫ f) (closedPoint Ω) = f (x (closedPoint Ω)) := Scheme.Hom.comp_apply _ _ _
    rw [e1, ← hw, ← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
    exact IsLocalRing.PrimeSpectrum.comap_residue _ _
  have hker : ∀ a ∈ maximalIdeal O, φ a = 0 := by
    intro a ha
    have h2 : (specMapOfRingHom₂ φ) (closedPoint Ω) = closedPoint O := by rw [hφ]; exact hpt
    have h3 : a ∈ ((specMapOfRingHom₂ φ) (closedPoint Ω)).asIdeal := by rw [h2]; exact ha
    have h4 : ((specMapOfRingHom₂ φ) (closedPoint Ω)).asIdeal = (closedPoint Ω).asIdeal.comap φ := rfl
    rw [h4] at h3
    have h5 : φ a ∈ maximalIdeal Ω := h3
    rwa [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot] at h5
  let ψ : ResidueField O →+* Ω := Ideal.Quotient.lift (maximalIdeal O) φ hker
  have hψ : ψ.comp (residue O) = φ := by
    ext a
    rfl
  refine ⟨pullback.lift x (specMapOfRingHom₂ ψ) ?_, pullback.lift_fst _ _ _⟩
  rw [← hφ, ← hψ]
  simp only [specMapOfRingHom₂, CommRingCat.ofHom_comp, Spec.map_comp]
variable {Λ : Type} [CommRing Λ]
theorem cartesian_of_residue_field_points {O : Type} [CommRing O] [IsLocalRing O] [IsAlgClosed (ResidueField O)] {Y : SmallScheme₂} (f : Y ⟶ Sp O)
    [LocallyOfFiniteType f] {K L : D Λ Y} (θ : DerivedArrowOver (𝟙 Y) 0 K L)
    (hK : VanOn K (Set.range (pullback.fst f (specMapOfRingHom₂ (residue O))))ᶜ)
    (hL : VanOn L (Set.range (pullback.fst f (specMapOfRingHom₂ (residue O))))ᶜ)
    (h : ∀ x : Sp (ResidueField O) ⟶ pullback f (specMapOfRingHom₂ (residue O)), x ≫ pullback.snd f (specMapOfRingHom₂ (residue O)) = 𝟙 _ →
      ((DerivedArrowOver.cartesianArrow (x ≫ pullback.fst f (specMapOfRingHom₂ (residue O))) K).comp θ (x ≫ pullback.fst f (specMapOfRingHom₂ (residue O))) 0).IsCartesianOfDegree) :
    θ.IsCartesianOfDegree := by
  have : LocallyOfFiniteType (pullback.snd f (specMapOfRingHom₂ (residue O))) :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) (IsPullback.of_hasPullback _ _) inferInstance
  exact CartesianOfRationalPoints.cartesian_of_rational_points (pullback.fst f (specMapOfRingHom₂ (residue O))) (pullback.snd f (specMapOfRingHom₂ (residue O)))
    (fun x hx => exists_lift_specialFibre f x.x hx) θ hK hL h
end CartesianOfResidueFieldPoints
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace BaseChangeArrow
variable {Λ : Type} [CommRing Λ] {X S X' S' : SmallScheme₂} {p : X ⟶ S} {p' : X' ⟶ S'} {g' : X' ⟶ X} {g : S' ⟶ S}

def derivedBaseChangeArrow (sq : IsPullback g' p' p g) (K : D Λ X) : DerivedArrowOver g 0 (chosenDerivedPush p' ((derivedEtalePullback Λ g').obj K)) (chosenDerivedPush p K) :=
  Classical.epsilon fun χ => (derivedPushArrow p' ((derivedEtalePullback Λ g').obj K)).comp χ (g' ≫ p) 0 sq.w.symm (add_zero 0) =
    (DerivedArrowOver.cartesianArrow g' K).comp (derivedPushArrow p K) (g' ≫ p) 0 rfl (add_zero 0)

theorem bdd_pull (f : X' ⟶ X) {K : D Λ X} (hK : Bdd K) : Bdd ((derivedEtalePullback Λ f).obj K) :=
  (DerivedArrowOver.cart_isCartesianOfDegree f K).bdd hK

theorem baseChangeMap_spec (sq : IsPullback g' p' p g) {K : D Λ X} (hK : Bdd K) :
    (derivedPushArrow p' ((derivedEtalePullback Λ g').obj K)).comp (derivedBaseChangeArrow sq K) (g' ≫ p) 0 sq.w.symm (add_zero 0) =
      (DerivedArrowOver.cartesianArrow g' K).comp (derivedPushArrow p K) (g' ≫ p) 0 rfl (add_zero 0) := by
  obtain ⟨r, hr⟩ := ((derivedPushArrow_push p' (bdd_pull g' hK)).bij g (g' ≫ p) sq.w.symm 0 0 (add_zero 0) (chosenDerivedPush p K)).2
    ((DerivedArrowOver.cartesianArrow g' K).comp (derivedPushArrow p K) (g' ≫ p) 0 rfl (add_zero 0))
  exact Classical.epsilon_spec (p := fun χ => (derivedPushArrow p' ((derivedEtalePullback Λ g').obj K)).comp χ (g' ≫ p) 0 sq.w.symm (add_zero 0) =
    (DerivedArrowOver.cartesianArrow g' K).comp (derivedPushArrow p K) (g' ≫ p) 0 rfl (add_zero 0)) ⟨r, hr⟩

theorem baseChangeMap_eq (sq : IsPullback g' p' p g) {K : D Λ X} (hK : Bdd K) {r : DerivedArrowOver g 0 (chosenDerivedPush p' ((derivedEtalePullback Λ g').obj K)) (chosenDerivedPush p K)}
    (h : (derivedPushArrow p' ((derivedEtalePullback Λ g').obj K)).comp r (g' ≫ p) 0 sq.w.symm (add_zero 0) =
      (DerivedArrowOver.cartesianArrow g' K).comp (derivedPushArrow p K) (g' ≫ p) 0 rfl (add_zero 0)) : derivedBaseChangeArrow sq K = r :=
  ((derivedPushArrow_push p' (bdd_pull g' hK)).bij g (g' ≫ p) sq.w.symm 0 0 (add_zero 0) (chosenDerivedPush p K)).1
    ((baseChangeMap_spec sq hK).trans h.symm)

theorem rpm_comp_baseChange (sq : IsPullback g' p' p g) {K K' : D Λ X} (a : DerivedArrowOver (𝟙 X) 0 K K') (hK : Bdd K) (hK' : Bdd K') :
    (derivedBaseChangeArrow sq K).comp (chosenDerivedPushMap p a) g 0 = (chosenDerivedPushMap p' (pullbackArrow₃ g' a)).comp (derivedBaseChangeArrow sq K') g 0 := by
  have hK1 := bdd_pull g' hK
  apply ((derivedPushArrow_push p' hK1).bij g (g' ≫ p) sq.w.symm 0 0 (add_zero 0) (chosenDerivedPush p K')).1
  simp only
  rw [← DerivedArrowOver.comp_assoc (derivedPushArrow p' _) (derivedBaseChangeArrow sq K) (chosenDerivedPushMap p a) sq.w.symm (Category.comp_id g) (Category.comp_id _)
      (add_zero 0) (add_zero 0) (add_zero 0), baseChangeMap_spec sq hK,
    DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow g' K) (derivedPushArrow p K) (chosenDerivedPushMap p a) rfl (Category.comp_id p) (Category.comp_id _)
      (add_zero 0) (add_zero 0) (add_zero 0), PushPullArrowCalculus.pushforwardMap_spec p a hK,
    ← DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow g' K) a (derivedPushArrow p K') (Category.comp_id g') (Category.id_comp p) rfl
      (add_zero 0) (add_zero 0) (add_zero 0), ← PushPullArrowCalculus.pullbackMap_comp_cart g' a,
    DerivedArrowOver.comp_assoc (pullbackArrow₃ g' a) (DerivedArrowOver.cartesianArrow g' K') (derivedPushArrow p K') (Category.id_comp g') rfl rfl
      (add_zero 0) (add_zero 0) (add_zero 0), ← baseChangeMap_spec sq hK',
    ← DerivedArrowOver.comp_assoc (pullbackArrow₃ g' a) (derivedPushArrow p' _) (derivedBaseChangeArrow sq K') (Category.id_comp p') sq.w.symm sq.w.symm
      (add_zero 0) (add_zero 0) (add_zero 0), ← PushPullArrowCalculus.pushforwardMap_spec p' (pullbackArrow₃ g' a) hK1,
    DerivedArrowOver.comp_assoc (derivedPushArrow p' _) (chosenDerivedPushMap p' (pullbackArrow₃ g' a)) (derivedBaseChangeArrow sq K') (Category.comp_id p') (Category.id_comp g) sq.w.symm
      (add_zero 0) (add_zero 0) (add_zero 0)]

theorem baseChangeMap_isCartesianOfDegree (sq : IsPullback g' p' p g) (hbc : BCAlong Λ p g) {K : D Λ X} (hK : Bdd K) :
    (derivedBaseChangeArrow sq K).IsCartesianOfDegree := by
  have hK1 := bdd_pull g' hK
  obtain ⟨φ', hφ'⟩ := exists_isBC sq (derivedPushArrow p K) (DerivedArrowOver.cartesianArrow g' K) (DerivedArrowOver.cartesianArrow g (chosenDerivedPush p K)) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hp' : φ'.IsPush := hbc φ' (derivedPushArrow p K) _ _ hφ' hK (derivedPushArrow_push p hK)
  have hp1 := derivedPushArrow_push p' hK1
  obtain ⟨κ, hκ⟩ := (hp1 0 0 (add_zero 0) ((derivedEtalePullback Λ g).obj (chosenDerivedPush p K))).2 φ'
  obtain ⟨κ', hκ'⟩ := (hp' 0 0 (add_zero 0) (chosenDerivedPush p' ((derivedEtalePullback Λ g').obj K))).2 (derivedPushArrow p' ((derivedEtalePullback Λ g').obj K))
  simp only at hκ hκ'
  have h1 : κ.comp κ' (𝟙 S') 0 = DerivedArrowOver.id _ := by
    apply (hp1 0 0 (add_zero 0) _).1
    simp only
    rw [← DerivedArrowOver.comp_assoc (derivedPushArrow p' _) κ κ' (Category.comp_id p') (Category.id_comp _) (Category.comp_id p')
      (add_zero 0) (add_zero 0) (add_zero 0), hκ, hκ', DerivedArrowOver.comp_id]
  have h2 : κ'.comp κ (𝟙 S') 0 = DerivedArrowOver.id _ := by
    apply (hp' 0 0 (add_zero 0) _).1
    simp only
    rw [← DerivedArrowOver.comp_assoc φ' κ' κ (Category.comp_id p') (Category.id_comp _) (Category.comp_id p')
      (add_zero 0) (add_zero 0) (add_zero 0), hκ', hκ, DerivedArrowOver.comp_id]
  have hc : κ.IsCartesianOfDegree := CartesianArrowBijective.isCartesianOfDegree_of_inv (add_zero 0) κ κ' h1 h2
  have e : derivedBaseChangeArrow sq K = κ.comp (DerivedArrowOver.cartesianArrow g (chosenDerivedPush p K)) g 0 := by
    apply baseChangeMap_eq sq hK
    rw [← DerivedArrowOver.comp_assoc (derivedPushArrow p' _) κ (DerivedArrowOver.cartesianArrow g (chosenDerivedPush p K)) (Category.comp_id p') (Category.id_comp g) sq.w.symm
      (add_zero 0) (add_zero 0) (add_zero 0), hκ]
    exact hφ'.w
  rw [e]
  exact DerivedArrowOver.IsCartesianOfDegree.comp hc (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _

end BaseChangeArrow
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace FactorizationTriangle
variable {Λ : Type} [CommRing Λ]

theorem phi_nat {A B C : SmallScheme₂} (c₁ : C ⟶ A) (c₂ : C ⟶ B) {V : D Λ B} {W M M' : D Λ A}
    (o : DerivedArrowOver (𝟙 B) 0 V (chosenDerivedPush c₂ ((derivedEtalePullback Λ c₁).obj W))) (β : DerivedArrowOver (𝟙 A) 0 W M) (m : DerivedArrowOver (𝟙 A) 0 M M')
    (hW : Bdd W) (hM : Bdd M) :
    o.comp (chosenDerivedPushMap c₂ (pullbackArrow₃ c₁ (β.comp m (𝟙 A) 0))) (𝟙 B) 0 =
      (o.comp (chosenDerivedPushMap c₂ (pullbackArrow₃ c₁ β)) (𝟙 B) 0).comp (chosenDerivedPushMap c₂ (pullbackArrow₃ c₁ m)) (𝟙 B) 0 := by
  rw [PushPullArrowCalculus.pullbackMap_comp₂, PushPullArrowCalculus.chosenDerivedPushMap_comp _ _ _ (BaseChangeArrow.bdd_pull c₁ hW) (BaseChangeArrow.bdd_pull c₁ hM),
    DerivedArrowOver.comp_assoc o (chosenDerivedPushMap c₂ (pullbackArrow₃ c₁ β)) (chosenDerivedPushMap c₂ (pullbackArrow₃ c₁ m)) (Category.id_comp _) (Category.id_comp _)
      (Category.id_comp _) (add_zero 0) (add_zero 0) (add_zero 0)]

theorem res_zero_of_factor {A B C U : SmallScheme₂} (c₁ : C ⟶ A) (c₂ : C ⟶ B) (v : U ⟶ B) {V : D Λ B} {W M M' : D Λ A}
    (o : DerivedArrowOver (𝟙 B) 0 V (chosenDerivedPush c₂ ((derivedEtalePullback Λ c₁).obj W))) (β : DerivedArrowOver (𝟙 A) 0 W M) (m : DerivedArrowOver (𝟙 A) 0 M M')
    (hW : Bdd W) (hM : Bdd M) (h : (DerivedArrowOver.cartesianArrow v V).comp (o.comp (chosenDerivedPushMap c₂ (pullbackArrow₃ c₁ β)) (𝟙 B) 0) v 0 = 0) :
    (DerivedArrowOver.cartesianArrow v V).comp (o.comp (chosenDerivedPushMap c₂ (pullbackArrow₃ c₁ (β.comp m (𝟙 A) 0))) (𝟙 B) 0) v 0 = 0 := by
  rw [phi_nat c₁ c₂ o β m hW hM, ← DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow v V) _ (chosenDerivedPushMap c₂ (pullbackArrow₃ c₁ m)) (Category.comp_id v)
    (Category.id_comp _) (Category.comp_id v) (add_zero 0) (add_zero 0) (add_zero 0), h, DerivedArrowOver.zero_comp]

theorem factor_tri {Y U : SmallScheme₂} (j : U ⟶ Y) [IsOpenImmersion j] {N K R : D Λ Y} (T : Tri N K R) {K' : D Λ U}
    (φ : DerivedArrowOver j 0 K' R) (hφ : φ.IsPush) {M : D Λ Y} (hM : VanOn M (Set.range j)) (β : DerivedArrowOver (𝟙 Y) 0 K M) :
    ∃ y : DerivedArrowOver (𝟙 Y) 0 N M, T.a.comp y (𝟙 Y) 0 = β := by
  have hb : T.b.comp β (𝟙 Y) 0 = 0 := by
    apply (hφ 0 0 (add_zero 0) M).1
    simp only
    rw [DerivedArrowOver.comp_zero]
    exact DerivedArrowOver.eq_zero_of_van _ isClosed_univ (fun x hx => absurd hx (by simp)) hM (fun x _ => ⟨x, rfl⟩)
  exact T.ex₂ 0 M β hb

end FactorizationTriangle
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace UniversalSupportedArrow
variable {Λ : Type} [CommRing Λ]

theorem exists_univ {X : SmallScheme₂} (Y : X.Opens) (Z : Set X) (hZ : IsClosed Z) {W : D Λ X} (hW : Bdd W) :
    ∃ (N : D Λ X) (ι : DerivedArrowOver (𝟙 X) 0 W N), Bdd N ∧ VanOn N (Z ∩ (Y : Set X))ᶜ ∧
      ∀ ⦃M : D Λ X⦄, VanOn M (Z ∩ (Y : Set X))ᶜ → ∀ β : DerivedArrowOver (𝟙 X) 0 W M,
        ∃! m : DerivedArrowOver (𝟙 X) 0 N M, ι.comp m (𝟙 X) 0 = β := by
  obtain ⟨a, ha⟩ := hW
  let Uo : Y.toScheme.Opens := ⟨(Y.ι.base ⁻¹' Z)ᶜ, (hZ.preimage Y.ι.base.hom.continuous).isOpen_compl⟩
  let j := Uo.ι
  have : ((derivedEtalePullback Λ Y.ι).obj W).IsGE a := inferInstance
  have : ((derivedEtalePullback Λ j).obj ((derivedEtalePullback Λ Y.ι).obj W)).IsGE a := inferInstance
  obtain ⟨R, φ, hRa, hφ⟩ := DerivedArrowOver.exists_push j ((derivedEtalePullback Λ j).obj ((derivedEtalePullback Λ Y.ι).obj W)) a
  obtain ⟨b₀, hb₀⟩ := (hφ 0 0 (add_zero 0) ((derivedEtalePullback Λ Y.ι).obj W)).2 (DerivedArrowOver.cartesianArrow j ((derivedEtalePullback Λ Y.ι).obj W))
  simp only at hb₀
  obtain ⟨NY, T, hT⟩ := Tri.exists_fiber b₀
  have hNYb : Bdd NY := T.bdd₁ ⟨a, inferInstance⟩ ⟨a, hRa⟩
  have hφc : φ.IsCartesianOfDegree := hφ.isCartesianOfDegree_open ⟨a, inferInstance⟩
  obtain ⟨ψ, hψ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree j R).bij (𝟙 _) j (Category.id_comp j) 0 0 (add_zero 0)
    ((derivedEtalePullback Λ j).obj ((derivedEtalePullback Λ Y.ι).obj W))).2 φ
  simp only at hψ
  have hψc : ψ.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hψ ▸ hφc) (DerivedArrowOver.cart_isCartesianOfDegree j R)
  have hcb : ((DerivedArrowOver.cartesianArrow j R).comp b₀ j 0).IsCartesianOfDegree := by
    apply hψc.of_comp_left
    rw [← DerivedArrowOver.comp_assoc ψ (DerivedArrowOver.cartesianArrow j R) b₀ (Category.id_comp j) (Category.comp_id j) (Category.comp_id j)
      (add_zero 0) (add_zero 0) (add_zero 0), hψ, hb₀]
    exact DerivedArrowOver.cart_isCartesianOfDegree _ _
  obtain ⟨TU, hA⟩ := Tri.exists_pull (T' := T) j (DerivedArrowOver.cartesianArrow j NY) (DerivedArrowOver.cartesianArrow j ((derivedEtalePullback Λ Y.ι).obj W)) (DerivedArrowOver.cartesianArrow j R)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hbU : TU.b.IsCartesianOfDegree := by
    have h1 : (TU.b.comp (DerivedArrowOver.cartesianArrow j ((derivedEtalePullback Λ Y.ι).obj W)) j 0).IsCartesianOfDegree := by rw [hA.b, hT]; exact hcb
    exact DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ h1 (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hvan := vanOn_of_open (TU.isCartesianOfDegree_b_iff.1 hbU)
  obtain ⟨N, e, he, hNa, -⟩ := exists_isExt0 Y.ι NY
  have sq : IsPullback Y.ι (𝟙 Y.toScheme) (𝟙 X) Y.ι := IsPullback.of_vert_isIso ⟨by simp⟩
  obtain ⟨ι, hι⟩ := (he.bijective_cartesian_comp_of_ext0 sq (DerivedArrowOver.cartesianArrow Y.ι W) (DerivedArrowOver.cart_isCartesianOfDegree _ _) 0 Y.ι (Category.comp_id _)).2
    (T.a.comp e Y.ι 0)
  simp only at hι
  have hvN : VanOn N (Z ∩ (Y : Set X))ᶜ := by
    intro x hx
    by_cases hxY : x.pt ∈ Set.range Y.ι
    · obtain ⟨y, hy⟩ := exists_geometricPoint_lift_openImmersion x hxY
      have hy' : (GPt.mk x.Ω y).pt ∈ Set.range j := by
        have e0 := congrArg (fun f : Sp x.Ω ⟶ X => f (IsLocalRing.closedPoint x.Ω)) hy
        rw [Scheme.Opens.range_ι] at hxY ⊢
        intro hz
        have hz' : x.x (IsLocalRing.closedPoint x.Ω) ∈ Z := by rw [← e0]; exact hz
        exact hx ⟨hz', hxY⟩
      have hz : IsZero ((derivedEtalePullback Λ y).obj NY) := hvan (GPt.mk x.Ω y) hy'
      have hc : ((DerivedArrowOver.cartesianArrow y NY).comp e x.x 0 hy (add_zero 0)).IsCartesianOfDegree :=
        DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree y NY) he.1 hy (add_zero 0)
      exact res_isZero_tgt hc hz
    · exact he.2 x hxY
  obtain ⟨c, hc⟩ := hNYb
  refine ⟨N, ι, ⟨c, hNa c hc⟩, hvN, fun M hM β => ?_⟩
  have hMY : VanOn ((derivedEtalePullback Λ Y.ι).obj M) (Set.range j) := by
    have h1 := VanOn.pull (DerivedArrowOver.cart_isCartesianOfDegree Y.ι M) hM
    intro x hx
    apply h1 x
    rw [Scheme.Opens.range_ι] at hx
    exact fun h => hx h.1
  obtain ⟨y, hy⟩ := FactorizationTriangle.factor_tri j T φ hφ hMY (pullbackArrow₃ Y.ι β)
  have hext : (DerivedArrowOver.cartesianArrow Y.ι M).IsExt0 :=
    ⟨DerivedArrowOver.cart_isCartesianOfDegree _ _, fun x hx => hM x (fun h => hx (by rw [Scheme.Opens.range_ι]; exact h.2))⟩
  obtain ⟨m, hm⟩ := (hext.bijective_cartesian_comp_of_ext0 sq e he.1 0 Y.ι (Category.comp_id _)).2 (y.comp (DerivedArrowOver.cartesianArrow Y.ι M) Y.ι 0)
  simp only at hm
  have hmβ : ι.comp m (𝟙 X) 0 = β := by
    apply (hext.bijective_cartesian_comp_of_ext0 sq (DerivedArrowOver.cartesianArrow Y.ι W) (DerivedArrowOver.cart_isCartesianOfDegree _ _) 0 Y.ι (Category.comp_id _)).1
    simp only
    rw [← DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow Y.ι W) ι m (Category.comp_id _) (Category.id_comp _) (Category.comp_id _)
        (add_zero 0) (add_zero 0) (add_zero 0), hι,
      DerivedArrowOver.comp_assoc T.a e m (Category.id_comp _) (Category.comp_id _) (Category.comp_id _)
        (add_zero 0) (add_zero 0) (add_zero 0), hm,
      ← DerivedArrowOver.comp_assoc T.a y (DerivedArrowOver.cartesianArrow Y.ι M) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
        (add_zero 0) (add_zero 0) (add_zero 0), hy, PushPullArrowCalculus.pullbackMap_comp_cart]
  refine ⟨m, hmβ, fun m' hm' => ?_⟩
  obtain ⟨y', hy'⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree Y.ι M).bij (𝟙 _) Y.ι (Category.id_comp _) 0 0 (add_zero 0) NY).2
    (e.comp m' Y.ι 0)
  simp only at hy'
  have hTa : T.a.comp y' (𝟙 _) 0 = T.a.comp y (𝟙 _) 0 := by
    apply ((DerivedArrowOver.cart_isCartesianOfDegree Y.ι M).bij (𝟙 _) Y.ι (Category.id_comp _) 0 0 (add_zero 0) _).1
    simp only
    rw [DerivedArrowOver.comp_assoc T.a y' (DerivedArrowOver.cartesianArrow Y.ι M) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
        (add_zero 0) (add_zero 0) (add_zero 0), hy',
      DerivedArrowOver.comp_assoc T.a y (DerivedArrowOver.cartesianArrow Y.ι M) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
        (add_zero 0) (add_zero 0) (add_zero 0), ← hm,
      ← DerivedArrowOver.comp_assoc T.a e m' (Category.id_comp _) (Category.comp_id _) (Category.comp_id _)
        (add_zero 0) (add_zero 0) (add_zero 0),
      ← DerivedArrowOver.comp_assoc T.a e m (Category.id_comp _) (Category.comp_id _) (Category.comp_id _)
        (add_zero 0) (add_zero 0) (add_zero 0), ← hι,
      DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow Y.ι W) ι m' (Category.comp_id _) (Category.id_comp _) (Category.comp_id _)
        (add_zero 0) (add_zero 0) (add_zero 0),
      DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow Y.ι W) ι m (Category.comp_id _) (Category.id_comp _) (Category.comp_id _)
        (add_zero 0) (add_zero 0) (add_zero 0), hm', hmβ]
  have hd : T.a.comp (y' - y) (𝟙 _) 0 = 0 := by rw [res_comp_sub, hTa, sub_self]
  obtain ⟨z, hz⟩ := T.ex₁ (-1) 0 (by omega) _ (y' - y) hd
  have hz0 : z = 0 := by
    apply (hφ (-1) (-1) (by omega) _).1
    simp only
    rw [DerivedArrowOver.comp_zero]
    exact DerivedArrowOver.eq_zero_of_van _ isClosed_univ (fun x hx => absurd hx (by simp)) hMY (fun x _ => ⟨x, rfl⟩)
  rw [hz0, DerivedArrowOver.comp_zero] at hz
  have hyy : y' = y := sub_eq_zero.1 hz.symm
  apply (hext.bijective_cartesian_comp_of_ext0 sq e he.1 0 Y.ι (Category.comp_id _)).1
  simp only
  rw [← hy', hyy, ← hm]

end UniversalSupportedArrow
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)

def UniversalArrowCondition : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K) (γ : WeightedCorrespondence A A) (n : ℕ) (s : TruncationPiece A.M) (Z : Set A.M)
  [SmoothOfRelativeDimension n (s.Y.ι ≫ A.f)], A.HasProperBaseChange Λ → IsClosed Z → Z ⊆ A.sp → DivLoc A s.Y Z → s.F ⊆ A.sp →
  A.spᶜ ⊆ s.Y → s.t = spP A → γ.Adm s s → γ.HasFiniteTargets s.Y s.Y → γ.flip.HasFiniteTargets s.Y s.Y →
  (∀ y' y, γ.Rel y' y → y'.red.pt ∈ s.Y → y.red.pt ∈ s.Y → (y'.red.pt ∈ Z ↔ y.red.pt ∈ Z)) →
  (∀ y' : A.Pt, y'.red.pt ∈ s.Y → y'.red.pt ∈ Z → ∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.Y →
    (γ.kh (Finsupp.single y' 1)).mapDomain Pt.red x = 0) →
  ∀ ⦃N : D Λ A.M⦄ (ι : DerivedArrowOver (𝟙 A.M) 0 (s.ob (A.Ψ Λ)) N), Bdd N → VanOn N (Z ∩ s.Y)ᶜ →
    (∀ ⦃M : D Λ A.M⦄, VanOn M (Z ∩ s.Y)ᶜ → ∀ β : DerivedArrowOver (𝟙 A.M) 0 (s.ob (A.Ψ Λ)) M,
      ∃! m : DerivedArrowOver (𝟙 A.M) 0 N M, ι.comp m (𝟙 A.M) 0 = β) →
    (DerivedArrowOver.cartesianArrow s.Y.ι (s.ob (A.Ψ Λ))).comp ((γ.opA Λ s).comp (chosenDerivedPushMap γ.c₂ (pullbackArrow₃ γ.c₁ ι)) (𝟙 A.M) 0) s.Y.ι 0 = 0

variable {Λ l}

theorem shY_of_universalArrowSheafOnOpen (hU : UniversalArrowCondition Λ l) (hP : PieceCalculus Λ) (hM : ModelProperties Λ l) : ShY Λ l := by
  intro O K _ _ _ _ _ hl hLP A γ n s Z _ hPB hZ hZs hDiv hF hY ht hAdm hQ hQ' hRel hkh M β hMb hMv
  have hΨ : (A.Ψ Λ).IsGE 0 := ((hM O K hl hLP).1 A).2.2.1
  have hWb : Bdd (s.ob (A.Ψ Λ)) := ⟨0, (hP.bdd s 0 hΨ).1⟩
  obtain ⟨N, ι, hNb, hNv, huniv⟩ := UniversalSupportedArrow.exists_univ s.Y Z hZ hWb
  obtain ⟨m, hm, -⟩ := huniv hMv β
  have h0 := hU O K hl hLP A γ n s Z hPB hZ hZs hDiv hF hY ht hAdm hQ hQ' hRel hkh ι hNb hNv huniv
  rw [← hm]
  exact FactorizationTriangle.res_zero_of_factor γ.c₁ γ.c₂ s.Y.ι (γ.opA Λ s) ι m hWb hNb h0

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)

structure PieceStandingHypotheses {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] (A : IntegralModel₂ O K) (γ : WeightedCorrespondence A A)
    (s : TruncationPiece A.M) (Z : Set A.M) : Prop where
  pb : A.HasProperBaseChange Λ
  cl : IsClosed Z
  zs : Z ⊆ A.sp
  dv : DivLoc A s.Y Z
  fs : s.F ⊆ A.sp
  ys : A.spᶜ ⊆ s.Y
  ts : s.t = spP A
  adm : γ.Adm s s
  qf : γ.HasFiniteTargets s.Y s.Y
  qf' : γ.flip.HasFiniteTargets s.Y s.Y
  rel : ∀ y' y, γ.Rel y' y → y'.red.pt ∈ s.Y → y.red.pt ∈ s.Y → (y'.red.pt ∈ Z ↔ y.red.pt ∈ Z)
  kh : ∀ y' : A.Pt, y'.red.pt ∈ s.Y → y'.red.pt ∈ Z → ∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.Y →
    (γ.kh (Finsupp.single y' 1)).mapDomain Pt.red x = 0

def IsUnivY {X : SmallScheme₂} (Y : X.Opens) (Z : Set X) {W N : D Λ X} (ι : DerivedArrowOver (𝟙 X) 0 W N) : Prop :=
  Bdd N ∧ VanOn N (Z ∩ (Y : Set X))ᶜ ∧ ∀ ⦃M : D Λ X⦄, VanOn M (Z ∩ (Y : Set X))ᶜ → ∀ β : DerivedArrowOver (𝟙 X) 0 W M,
    ∃! m : DerivedArrowOver (𝟙 X) 0 N M, ι.comp m (𝟙 X) 0 = β

def ConcentratedInDegreeTwo : Prop := ∀ (k : ℕ) [Coef Λ l k], ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K) (γ : WeightedCorrespondence A A) (n : ℕ) (s : TruncationPiece A.M) (Z : Set A.M)
  [SmoothOfRelativeDimension n (s.Y.ι ≫ A.f)], PieceStandingHypotheses Λ A γ s Z → ∀ ⦃N : D Λ A.M⦄ (ι : DerivedArrowOver (𝟙 A.M) 0 (s.ob (A.Ψ Λ)) N),
  IsUnivY Λ s.Y Z ι → ((derivedEtalePullback Λ s.Y.ι).obj N).IsGE 2 ∧ ((derivedEtalePullback Λ s.Y.ι).obj N).IsLE 2

def SheafG : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K) (γ : WeightedCorrespondence A A) (n : ℕ) (s : TruncationPiece A.M) (Z : Set A.M)
  [SmoothOfRelativeDimension n (s.Y.ι ≫ A.f)], PieceStandingHypotheses Λ A γ s Z → ∀ ⦃N : D Λ A.M⦄ (ι : DerivedArrowOver (𝟙 A.M) 0 (s.ob (A.Ψ Λ)) N),
  IsUnivY Λ s.Y Z ι → ((derivedEtalePullback Λ s.Y.ι).obj (chosenDerivedPush γ.c₂ ((derivedEtalePullback Λ γ.c₁).obj N))).IsGE 2 ∧
    ((derivedEtalePullback Λ s.Y.ι).obj (chosenDerivedPush γ.c₂ ((derivedEtalePullback Λ γ.c₁).obj N))).IsLE 2 ∧
    VanOn ((derivedEtalePullback Λ s.Y.ι).obj (chosenDerivedPush γ.c₂ ((derivedEtalePullback Λ γ.c₁).obj N))) (s.Y.ι.base ⁻¹' Z)ᶜ

def StalkA : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K) (γ : WeightedCorrespondence A A) (n : ℕ) (s : TruncationPiece A.M) (Z : Set A.M)
  [SmoothOfRelativeDimension n (s.Y.ι ≫ A.f)], PieceStandingHypotheses Λ A γ s Z → ∀ ⦃N : D Λ A.M⦄ (ι : DerivedArrowOver (𝟙 A.M) 0 (s.ob (A.Ψ Λ)) N),
  IsUnivY Λ s.Y Z ι → ∀ (a : DerivedArrowOver (𝟙 s.Y.toScheme) 0 ((derivedEtalePullback Λ s.Y.ι).obj N)
    ((derivedEtalePullback Λ s.Y.ι).obj (chosenDerivedPush γ.c₂ ((derivedEtalePullback Λ γ.c₁).obj N)))),
  (pullbackArrow₃ s.Y.ι ι).comp a (𝟙 _) 0 = pullbackArrow₃ s.Y.ι ((γ.opA Λ s).comp (chosenDerivedPushMap γ.c₂ (pullbackArrow₃ γ.c₁ ι)) (𝟙 A.M) 0) →
  ∀ x : GPt s.Y.toScheme, s.Y.ι x.pt ∈ Z → (DerivedArrowOver.cartesianArrow x.x ((derivedEtalePullback Λ s.Y.ι).obj N)).comp a x.x 0 = 0

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)

def SpecialFibreStalkCondition : Prop := ∀ (k : ℕ) [Coef Λ l k], ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K) (γ : WeightedCorrespondence A A) (n : ℕ) (s : TruncationPiece A.M) (Z : Set A.M)
  [SmoothOfRelativeDimension n (s.Y.ι ≫ A.f)], PieceStandingHypotheses Λ A γ s Z → ∀ ⦃N : D Λ A.M⦄ (ι : DerivedArrowOver (𝟙 A.M) 0 (s.ob (A.Ψ Λ)) N),
  IsUnivY Λ s.Y Z ι → ∀ (a : DerivedArrowOver (𝟙 s.Y.toScheme) 0 ((derivedEtalePullback Λ s.Y.ι).obj N)
    ((derivedEtalePullback Λ s.Y.ι).obj (chosenDerivedPush γ.c₂ ((derivedEtalePullback Λ γ.c₁).obj N)))),
  (pullbackArrow₃ s.Y.ι ι).comp a (𝟙 _) 0 = pullbackArrow₃ s.Y.ι ((γ.opA Λ s).comp (chosenDerivedPushMap γ.c₂ (pullbackArrow₃ γ.c₁ ι)) (𝟙 A.M) 0) →
  ∀ x : Sp (ResidueField O) ⟶ s.Y.toScheme, x ≫ s.Y.ι ≫ A.f = specMapOfRingHom₂ (residue O) → s.Y.ι (x (closedPoint _)) ∈ Z →
    (DerivedArrowOver.cartesianArrow x ((derivedEtalePullback Λ s.Y.ι).obj N)).comp a x 0 = 0

end NearbyCycles
end
end
