import Gln.Results.AllFields.WeightFiltration.GeometricStatements
import Gln.Results.AllFields.ExtGroups.KoszulCocone

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Mixed

namespace Koszul

variable {Λ : Type} [CommRing Λ] {X Y : Scheme.{0}}

def pullbackPointEquiv (e : X ≅ Y) : Sh Λ Y ≌ Sh Λ X :=
  CategoryTheory.Equivalence.mk (pb Λ e.hom) (pb Λ e.inv) (pbComp Λ _ _ _ e.inv_hom_id ≪≫ etalePullbackIdIso Λ Y).symm (pbComp Λ _ _ _ e.hom_inv_id ≪≫ etalePullbackIdIso Λ X)

theorem adj_congr {A B B' : Type 1} [Category.{1} A] [Category.{1} B] [Category.{1} B'] {P : A ⥤ B} {P' : A ⥤ B'} {L : B ⥤ A} {L' : B' ⥤ A}
    (a : L ⊣ P) (a' : L' ⊣ P') (E : B' ≌ B) (e : P' ⋙ E.functor ≅ P) : Nonempty (P' ⋙ L' ≅ P ⋙ L) :=
  have u : E.inverse ⋙ L' ≅ L := ((E.symm.toAdjunction.comp a').ofNatIsoRight e).leftAdjointUniq a
  ⟨Functor.isoWhiskerLeft P' (E.funInvIdAssoc L').symm ≪≫ (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e _ ≪≫ Functor.isoWhiskerLeft P u⟩

theorem sub_inf (H : St_Sub Λ) (U V W : Y.Opens) (h : (W : Set Y) = (U : Set Y) ∩ V) : Nonempty (sub Λ W ≅ sub Λ U ⋙ sub Λ V) := by
  obtain ⟨e, -⟩ := H.iso V.ι U
  have hr : Set.range ((V.ι ⁻¹ᵁ U).ι ≫ V.ι) = Set.range W.ι := by
    rw [Scheme.Opens.range_ι, h, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι]
    exact Set.image_preimage_eq_inter_range.trans (by rw [Scheme.Opens.range_ι]; rfl)
  obtain ⟨u⟩ := adj_congr ((shriekPullbackAdj (V.ι ⁻¹ᵁ U).ι Λ).comp (shriekPullbackAdj V.ι Λ)) (shriekPullbackAdj W.ι Λ) (pullbackPointEquiv (IsOpenImmersion.isoOfRangeEq _ _ hr))
    (pbComp Λ _ _ _ (IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hr) ≪≫ (pbComp Λ _ _ _ rfl).symm)
  exact ⟨u ≪≫ (Functor.isoWhiskerRight e (etaleLowerShriek V.ι Λ)).symm⟩

variable {Q : ∀ Z : Scheme.{0}, (Z ⟶ Y) → Prop}

theorem sum_res (H : St_Sub Λ) (hQ : IsFamily Q) {Z : Scheme.{0}} {i : Z ⟶ Y} (hi : Q Z i) {P : Sh Λ Y ⥤ Sh Λ Y} (hP : IsSum Q Λ P) : IsSum Q Λ (P ⋙ res Λ i) := by
  let W := (Functor.whiskeringRight (Sh Λ Y) _ _).obj (res Λ i)
  have : W.Additive := ⟨fun {_ _ f g} => by ext X : 2; exact (res Λ i).map_add⟩
  induction hP with
  | res Z' i' hi' =>
    obtain ⟨Z'', i'', h, hr⟩ := hQ.inter _ _ _ _ hi' hi
    have := hQ.closed _ _ hi
    have := hQ.closed _ _ hi'
    have := hQ.closed _ _ h
    have hs := Scheme.Pullback.range_snd i' i
    obtain ⟨u⟩ := H.restrictPullback₂ i' (pullback.snd i' i) i hs
    obtain ⟨v⟩ := H.res_congr i'' (pullback.snd i' i ≫ i) (by
      rw [hr, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, hs, Set.image_preimage_eq_inter_range])
    refine .iso _ _ (v ≪≫ ?_ ≪≫ (Functor.isoWhiskerRight u (push Λ i)).symm) (.res _ _ h)
    exact Functor.isoWhiskerRight (pbComp Λ _ _ _ rfl).symm _ ≪≫ Functor.isoWhiskerLeft _ (pushComp Λ _ _ _ rfl).symm
  | zero P h => exact .zero _ (W.map_isZero h)
  | add P P' _ _ h h' =>
    have := preservesBinaryBiproducts_of_preservesBiproducts W
    exact .iso _ _ (W.mapBiprod P P').symm (.add _ _ h h')
  | iso P P' e _ h => exact .iso _ _ (W.mapIso e) h

theorem eq_inter {α : Type} {n : ℕ} {T : Fin (n + 1) → Set α} {U : Set α} (h : Uᶜ = ⋃ a, T a) : U = (⋃ a : Fin n, T a.succ)ᶜ ∩ (T 0)ᶜ := by
  rw [← compl_compl U, h]
  ext y
  simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_inter_iff, Fin.exists_fin_succ, not_or]
  exact and_comm

theorem main (H : St_Sub Λ) (hQ : IsFamily Q) (n : ℕ) : ∀ (U : Y.Opens) (Z : Fin n → Scheme.{0}) (i : ∀ a, Z a ⟶ Y), (∀ a, Q _ (i a)) → (U : Set Y)ᶜ = ⋃ a, Set.range (i a) →
    ∃ (K : CochainComplex (Sh Λ Y ⥤ Sh Λ Y) ℤ) (ε : sub Λ U ⟶ K.X 0), IsResolution ε n ∧ ∀ q, IsSum Q Λ (K.X q) := by
  induction n with
  | zero =>
    intro U Z i _ hU
    have hy (y : Y) : y ∈ U := by
      by_contra h
      have : y ∈ (U : Set Y)ᶜ := h
      simp [hU] at this
    have (F : Sh Λ Y) : IsIso ((subι Λ U).app F) :=
      (NatIso.isIso_map_iff (etalePullbackIdIso Λ Y) _).1 (H.inside (𝟙 Y) U F fun y => hy _)
    have := NatIso.isIso_of_isIso_app (subι Λ U)
    obtain ⟨K, ε, h, ⟨u⟩, hz⟩ := single_res (asIso (subι Λ U))
    refine ⟨K, ε, h, fun q => ?_⟩
    by_cases hq : q = 0
    · subst hq
      exact .iso _ _ (Functor.isoWhiskerLeft _ (pushId Λ Y) ≪≫ Functor.rightUnitor _ ≪≫ etalePullbackIdIso Λ Y ≪≫ u) (.res _ _ hQ.top)
    · exact .zero _ (hz q hq)
  | succ n ih =>
    intro U Z i hi hU
    have hc (a) : IsClosed (Set.range (i a)) := have := hQ.closed _ _ (hi a); (i a).isClosedEmbedding.isClosed_range
    have := hQ.closed _ _ (hi 0)
    let U' : Y.Opens := ⟨(⋃ a : Fin n, Set.range (i a.succ))ᶜ, (isClosed_iUnion_of_finite fun a => hc _).isOpen_compl⟩
    let V : Y.Opens := ⟨(Set.range (i 0))ᶜ, (hc 0).isOpen_compl⟩
    obtain ⟨K, ε, h, hs⟩ := ih U' _ (fun a => i a.succ) (fun a => hi _) (compl_compl _)
    obtain ⟨e⟩ := sub_inf H U' V U (eq_inter (T := fun a => Set.range (i a)) hU)
    have := (H.push (i 0)).1
    have : PreservesFiniteLimits (push Λ (i 0)) := inferInstance
    have : PreservesFiniteLimits (res Λ (i 0)) := comp_preservesFiniteLimits _ _
    have : PreservesFiniteColimits (res Λ (i 0)) := comp_preservesFiniteColimits _ _
    obtain ⟨K', ε', h', hx⟩ := step (R := res Λ (i 0)) (subι Λ V) (etalePullbackPushAdj Λ (i 0)).unit (fun F => H.exact (i 0) V F (compl_compl _).symm) e h
    exact ⟨K', ε', h', fun q => hx q ▸ .add _ _ (hs q) (sum_res H hQ (hi 0) (hs _))⟩

end Koszul

theorem koszul : OpenClosedFunctorLaws → St_Koszul := by
  rintro H Λ _ Y Q hQ U ⟨n, Z, i, hi, hU⟩
  obtain ⟨K, ε, h, hs⟩ := Koszul.main (H Λ) hQ n U Z i hi hU
  exact ⟨K.asFunctor, ε, n, fun F => Koszul.map_res ((evaluation _ _).obj F) h, hs⟩

end MainClauses.ArithmeticGeometry.Mixed
