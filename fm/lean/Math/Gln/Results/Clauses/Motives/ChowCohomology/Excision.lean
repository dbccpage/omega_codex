import Gln.Results.Clauses.Motives.Correspondences.CohomologicalSteps
import Gln.Reciprocity.AllWeights.EtaleCohomology.KisinLocalConstancy.IntegralCohomologyFunctor
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.ClopenPoints

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Chow

namespace GraphClass

variable {Λ : Type} [CommRing Λ] {X U F : Scheme.{0}} {j : U ⟶ X} [IsOpenImmersion j] {J : D Λ X} {e : DerivedArrowOver j 0 (done Λ U) J}

theorem exists_counit (he : e.IsExt0) : ∃ ι : DerivedArrowOver (𝟙 X) 0 (done Λ X) J, (DerivedArrowOver.u j).comp ι j 0 = e := by
  obtain ⟨ι, h, -⟩ := existsUnique_cartesian_comp_eq_of_ext0 he (DerivedArrowOver.u j) (Loc.isCart_unit j) 0 (DerivedArrowOver.id _)
  exact ⟨ι, h.trans (DerivedArrowOver.id_comp _)⟩

theorem exists_compact (he : e.IsExt0) {ι : DerivedArrowOver (𝟙 X) 0 (done Λ X) J} (hι : (DerivedArrowOver.u j).comp ι j 0 = e) (i : F ⟶ X) [IsClosedImmersion i]
    (cover : ∀ x, x ∉ Set.range i → x ∈ Set.range j) {a : ℤ} (R : EtaleHypercohomology (done Λ X) a) (hR : puL Λ i a R = 0) : ∃ w : EtaleHypercohomology J a, ι.act w a = R := by
  obtain ⟨C, T, rfl⟩ := Tri.exists_cone ι
  obtain ⟨T', A⟩ := Tri.exists_pull T j e (DerivedArrowOver.u j) (DerivedArrowOver.cartesianArrow j C) he.1 (Loc.isCart_unit j) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have zero : IsZero ((derivedEtalePullback Λ j).obj C) := T'.isCartesianOfDegree_a_iff.1 (DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (by rw [A.a, hι]; exact he.1) he.1)
  have van : VanOn C (Set.range i)ᶜ := fun x hx => by
    obtain ⟨y, hy⟩ := lift3e j x.x (cover _ hx)
    exact Loc.isZero_pullback_comp j y _ hy zero
  have push := (DerivedArrowOver.cart_isCartesianOfDegree i C).isPush_closed van
  obtain ⟨b, hb⟩ := DerivedArrowOver.exists_sq T.b (DerivedArrowOver.cartesianArrow i C) (DerivedArrowOver.u i) (Loc.isCart_unit i)
  have key : T.b.act R a = 0 := by
    apply (push.acyc a a (zero_add a)).1
    change (DerivedArrowOver.cartesianArrow i C).act (T.b.act R a) a = (DerivedArrowOver.cartesianArrow i C).actLinearMap a a (zero_add a) 0
    rw [map_zero, Loc.aa _ _ _ (Category.comp_id i), ← hb, ← Loc.aa _ _ _ (Category.id_comp i)]
    change b.actLinearMap a a (zero_add a) (puL Λ i a R) = 0
    rw [hR, map_zero]
  rw [DerivedArrowOver.act_id_map _ _ (zero_add a)] at key
  obtain ⟨w, hw⟩ := T.ex₂ a _ R key
  exact ⟨w, (DerivedArrowOver.act_id_map _ _ (zero_add a)).trans hw⟩

theorem lift {Y B S : Scheme.{0}} [IsQuasiCompactSeparated Y] (β : B ⟶ Y) (hβ : UniversalPushforwardBaseChange Λ β) (γ : S ⟶ Y) [IsClosedImmersion γ] (j : U ⟶ Y) [IsOpenImmersion j] (s : U ⟶ B)
    (hj : Set.range j = (Set.range γ)ᶜ) (sq : IsPullback s (𝟙 U) β j) (a : ℤ) (R : EtaleHypercohomology (done Λ B) a) (hR : puL Λ (pullback.fst β γ) a R = 0) :
    ∃ δ : EtaleHypercohomology (done Λ Y) a, puL Λ β a δ = R ∧ puL Λ γ a δ = 0 := by
  have : IsOpenImmersion s := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq.flip inferInstance
  have hs : s ≫ β = j := sq.w.trans (Category.id_comp j)
  obtain ⟨J, ε, hε, -⟩ := exists_isExt0 j (done Λ U)
  obtain ⟨J', e, he, ge, -⟩ := exists_isExt0 s (done Λ U)
  have := ge 0 inferInstance
  obtain ⟨π, push, hπ⟩ := exists_isPush_comp_eq_of_isExt0 hβ sq 0 hε he
  obtain ⟨ι, hι⟩ := exists_counit hε
  obtain ⟨ι', hι'⟩ := exists_counit he
  obtain ⟨w, rfl⟩ := exists_compact he hι' (pullback.fst β γ) (fun x hx => by
    rw [Scheme.Pullback.range_fst] at hx
    obtain ⟨u, hu⟩ : β x ∈ Set.range j := by rw [hj]; exact hx
    obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback sq x u hu.symm
    exact ⟨z, hz⟩) R hR
  obtain ⟨v, rfl⟩ := (push.acyc a a (zero_add a)).2 w
  have square : (DerivedArrowOver.u β).comp ι β 0 = ι'.comp π β 0 := by
    apply (hε.bijective_cartesian_comp_of_ext0 sq (DerivedArrowOver.u s) (Loc.isCart_unit s) 0 j hs).1
    change (DerivedArrowOver.u s).comp _ j 0 = (DerivedArrowOver.u s).comp _ j 0
    rw [← Loc.asc _ _ _ hs (Category.comp_id β) (Category.comp_id j) hs, Loc.unitArrow_comp _ _ hs, hι,
      ← Loc.asc _ _ _ (Category.comp_id s) (Category.id_comp β) hs hs, hι', hπ]
  refine ⟨ι.act v a, ?_, ?_⟩
  · change (DerivedArrowOver.u β).act (ι.act v a) a = ι'.act (π.act v a) a
    rw [Loc.aa _ _ _ (Category.comp_id β), Loc.aa _ _ _ (Category.id_comp β), square]
  · change (DerivedArrowOver.u γ).act (ι.act v a) a = 0
    rw [Loc.aa _ _ _ (Category.comp_id γ), Loc.sub_zero_src (Loc.isZero_of_van hε.2 γ fun x => by rw [hj]; simp) (DerivedArrowOver.comp _ _ _ _ _ _),
      ← zero_smul Λ (0 : DerivedArrowOver γ 0 (done Λ S) J), DerivedArrowOver.smul_act _ _ _ (zero_add a), zero_smul]

end GraphClass

theorem st_lift : All Lift := by
  intro Λ _ l k _ κ _ _ hl Y B S U y _ n c _ γ _ j _ s hj sq a R hR
  have : IsQuasiCompactSeparated Y := IsQuasiCompactSeparated.of_hom y
  have space : UniversalPushforwardBaseChange Λ (Space.π κ n) := by
    have := properBaseChange_projSpace (Λ := Λ) (R := κ) (n := l ^ k) (by rw [Nat.cast_pow]; exact (pow_ne_zero k hl).isUnit) n
    rwa [Functor.π_eq] at this
  have : IsProper (Space.π κ n) := by
    rw [Space.π, ← Functor.π_eq]; infer_instance
  exact GraphClass.lift _ ((universalPushforwardBaseChange_integral c).comp (space.bc (IsPullback.of_hasPullback y (Space.π κ n)).flip)) γ j s hj sq a R hR

end MainClauses.ArithmeticGeometry.Chow
