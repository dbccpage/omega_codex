import Gln.Results.AllFields.WeightFiltration.GeometricStatements
import Gln.Results.Clauses.EtaleCohomology.Mixed.RelativeCohomologyTowers

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Abelian Opposite Function EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Mixed

namespace Adj

open Tr Mixed.Rel

section

variable {Λ : Type} [CommRing Λ] {X Y X' Y' : Scheme.{0}}

theorem pullbackComp_assoc {f : X ⟶ Y} {g : Y ⟶ X'} {k : X' ⟶ Y'} {fg gk fgk} (h₁ : g ≫ k = gk) (h₂ : f ≫ gk = fgk) (h₃ : f ≫ g = fg) (h₄ : fg ≫ k = fgk)
    (F : Sh Λ Y') : (pb Λ f).map (pullbackCompIsoApp h₁ F).hom ≫ (pullbackCompIsoApp h₂ F).hom = (pullbackCompIsoApp h₃ _).hom ≫ (pullbackCompIsoApp h₄ F).hom := pbComp_assoc_app Λ f g k fg gk fgk h₁ h₂ h₃ h₄ F

variable {b' : Y' ⟶ X'} {p : X' ⟶ X} {p' : Y' ⟶ Y} {b : Y ⟶ X} (h : b' ≫ p = p' ≫ b)

def pullbackSquareIso₂ (F : Sh Λ X) : (pb Λ b').obj ((pb Λ p).obj F) ≅ (pb Λ p').obj ((pb Λ b).obj F) := pullbackCompIsoApp h F ≪≫ (pullbackCompIsoApp rfl F).symm

theorem pullbackSquareIso_naturality {F F' : Sh Λ X} (a : F ⟶ F') : (pullbackSquareIso₂ h F).hom ≫ (pb Λ p').map ((pb Λ b).map a) = (pb Λ b').map ((pb Λ p).map a) ≫ (pullbackSquareIso₂ h F').hom :=
  ((pbComp Λ b' p _ h ≪≫ (pbComp Λ p' b _ rfl).symm).hom.naturality a).symm

theorem pullbackSquareIso_equivariant {g : X' ⟶ X'} {g' : Y' ⟶ Y'} (hg : g ≫ p = p) (hg' : g' ≫ p' = p') (w : g' ≫ b' = b' ≫ g) (F : Sh Λ X) :
    (pullbackCompIsoApp (rfl : b' ≫ g = b' ≫ g) _).inv ≫ (pb Λ b').map (pullbackCompIsoApp hg F).hom ≫ (pullbackSquareIso₂ h F).hom = (pullbackCompIsoApp w _).inv ≫ (pb Λ g').map (pullbackSquareIso₂ h F).hom ≫ (pullbackCompIsoApp hg' _).hom := by
  have ht : (b' ≫ g) ≫ p = p' ≫ b := by rw [Category.assoc, hg, h]
  have hs : g' ≫ p' ≫ b = p' ≫ b := by rw [← Category.assoc, hg']
  rw [pullbackSquareIso₂, Iso.trans_hom, Iso.symm_hom, ← Iso.cancel_iso_hom_right _ _ (pullbackCompIsoApp (rfl : p' ≫ b = p' ≫ b) F)]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Functor.map_comp]
  rw [pullbackComp_assoc hg h rfl ht F, ← pullbackComp_assoc rfl hs hg' rfl F, Iso.inv_hom_id_assoc, Iso.map_inv_hom_id_assoc, pullbackComp_assoc h hs w ht F, Iso.inv_hom_id_assoc]

theorem bij_iso (e : Y ≅ X) (A B : Sh Λ X) (m : ℕ) : Bijective fun x : Ext.{0} A B m => x.mapExactFunctor (pb Λ e.hom) :=
  let q : Sh Λ X ≌ Sh Λ Y := CategoryTheory.Equivalence.mk (pb Λ e.hom) (pb Λ e.inv) (pbComp Λ e.inv e.hom _ e.inv_hom_id ≪≫ etalePullbackIdIso Λ X).symm
    (pbComp Λ e.hom e.inv _ e.hom_inv_id ≪≫ etalePullbackIdIso Λ Y)
  let a : pb Λ e.hom ⊣ pb Λ e.inv := q.toAdjunction
  have : IsIso (a.unit.app B) := (q.unitIso.app B).isIso_hom
  bij_left a A B

variable (S : St_Sub Λ)
include S

theorem bij_closed [IsClosedImmersion b] [IsClosedImmersion b'] (r : Set.range b' = p ⁻¹' Set.range b) (A : Sh Λ X') (B : Sh Λ Y) (m : ℕ) :
    Bijective fun x : Ext.{0} A ((pb Λ p).obj ((push Λ b).obj B)) m => x.mapExactFunctor (pb Λ b') := by
  obtain ⟨e⟩ := S.restrictPullback₂ b b' p r
  obtain ⟨-, h₁⟩ := S.push b
  obtain ⟨h₂, h₃⟩ := S.push b'
  have := (etalePullbackPushAdj Λ b').fullyFaithfulROfIsIsoCounit.full
  have := (etalePullbackPushAdj Λ b').fullyFaithfulROfIsIsoCounit.faithful
  have : IsIso ((etalePullbackPushAdj Λ b').unit.app ((pb Λ p).obj ((push Λ b).obj B))) := (etalePullbackPushAdj Λ b').isIso_unit_app_of_iso
    ((pb Λ p).mapIso ((push Λ b).mapIso ((asIso (etalePullbackPushAdj Λ b).counit).app B)).symm ≪≫ e.app ((push Λ b).obj B))
  exact bij_left (etalePullbackPushAdj Λ b') _ _

theorem ι_sub (U : X.Opens) (F : Sh Λ X) : IsIso (ι U ((sub Λ U).obj F)) := by
  have : Mono (ι U F) := S.mono U F
  have : IsIso ((pb Λ U.ι).map (ι U F)) := S.inside U.ι U F fun y => y.2
  rw [← (cancel_mono (ι U F)).1 (ι_nat U (ι U F))]
  exact inferInstanceAs (IsIso ((etaleLowerShriek U.ι Λ).map ((pb Λ U.ι).map (ι U F))))

theorem bij_open [IsOpenImmersion b'] (U : X.Opens) (r : Set.range b' = p ⁻¹' U) (A : Sh Λ X) (B : Sh Λ X') (m : ℕ) :
    Bijective fun x : Ext.{0} ((pb Λ p).obj ((sub Λ U).obj A)) B m => x.mapExactFunctor (pb Λ b') := by
  obtain ⟨e, -⟩ := S.iso p U
  have r' : Set.range b' = Set.range (p ⁻¹ᵁ U).ι := r.trans (Scheme.Opens.range_ι (p ⁻¹ᵁ U)).symm
  have : IsIso ((shriekPullbackAdj (p ⁻¹ᵁ U).ι Λ).counit.app ((pb Λ p).obj ((sub Λ U).obj A))) :=
    (NatTrans.isIso_app_iff_of_iso (shriekPullbackAdj (p ⁻¹ᵁ U).ι Λ).counit (e.app A)).2 (ι_sub S (p ⁻¹ᵁ U) ((pb Λ p).obj A))
  exact bij_comp (pbComp Λ _ _ _ (IsOpenImmersion.isoOfRangeEq_hom_fac b' _ r')) (bij_right (shriekPullbackAdj (p ⁻¹ᵁ U).ι Λ) _ _) (bij_iso _ _ _ m)

end

variable {k : CharactersWithLocalConditions.Fld} {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{0}}

attribute [local instance] ExactFunctorData.add ExactFunctorData.lex ExactFunctorData.auxiliaryDatum Act.lin in
theorem ext_iso {C₀ C D₀ D : Type 1} [Category.{1} C₀] [Category.{1} C] [Category.{1} D₀] [Category.{1} D] [Abelian C₀] [Abelian C] [Abelian D₀] [Abelian D]
    [Linear ℤ_[ℓ] C] [Linear ℤ_[ℓ] D] [HasExt.{0} C] [HasExt.{0} D] {G : Type} (α : Act ℓ C₀ C G) (β : Act ℓ D₀ D G)
    (P : C ⥤ D) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P] [P.Linear ℤ_[ℓ]]
    (Q : G → C ⥤ D) [∀ g, (Q g).Additive] [∀ g, PreservesFiniteLimits (Q g)] [∀ g, PreservesFiniteColimits (Q g)]
    (e : ∀ g, (α.σ g).F ⋙ P ≅ Q g) (e' : ∀ g, P ⋙ (β.σ g).F ≅ Q g) (T : C₀ ⥤ D₀) (s : ∀ F, P.obj (α.p.F.obj F) ≅ β.p.F.obj (T.obj F))
    (nat : ∀ {F F'} (a : F ⟶ F'), (s F).hom ≫ β.p.F.map (T.map a) = P.map (α.p.F.map a) ≫ (s F').hom)
    (act : ∀ g F, (e g).inv.app (α.p.F.obj F) ≫ P.map ((α.e g).hom.app F) ≫ (s F).hom =
      (e' g).inv.app (α.p.F.obj F) ≫ (β.σ g).F.map (s F).hom ≫ (β.e g).hom.app (T.obj F))
    (A : C₀) (B : ℕᵒᵖ ⥤ C₀) (m : ℕ) (l : (α.ext A B m).Lawful) (l' : (β.ext (T.obj A) (B ⋙ T) m).Lawful)
    (hb : ∀ n, Bijective fun x : Ext.{0} (α.p.F.obj A) (α.p.F.obj (B.obj n)) m => x.mapExactFunctor P) :
    (α.ext A B m).Iso (β.ext (T.obj A) (B ⋙ T) m) := by
  refine ⟨fun n => extConjLinear ℤ_[ℓ] (s A).inv (s (B.obj (op n))).hom m ∘ₗ P.mapExtLinearMap ℤ_[ℓ] _ _ m, ⟨l, l', fun r x => ?_, fun g n x => ?_⟩, fun n => ?_⟩
  · exact cj_mapExactFunctor_comp_mk_eq (s A).inv (nat (B.map (homOfLE r).op)) x
  · exact comm (e g) (e' g) ((α.e g).app A) (s A) (s A) ((β.e g).app (T.obj A)) (act g A) (act g (B.obj (op n))) x
  · exact (cj_bijective (s A).inv (s (B.obj (op n))).hom).comp (hb (op n))

theorem trans {G : Type} {A B C : Tower G ℓ} : A.Iso B → B.Iso C → A.Iso C := fun ⟨u, hu, bu⟩ ⟨v, hv, bv⟩ =>
  ⟨fun n => v n ∘ₗ u n, ⟨hu.left, hv.right, fun h x => by simp only [LinearMap.comp_apply, hv.red, hu.red],
    fun g n x => by simp only [LinearMap.comp_apply, hu.act, hv.act]⟩, fun n => (bv n).comp (bu n)⟩

theorem pull (E : St_Ext) (f : X ⟶ Spec (.of k)) (b : Y ⟶ X) (m : ℕ) (A : Sh ℤ_[ℓ] X) (B : ℕᵒᵖ ⥤ Sh ℤ_[ℓ] X)
    (hb : ∀ n, Bijective fun x : Ext.{0} ((pb _ (pullback.fst f _ : fibre f ⟶ X)).obj A) ((pb _ (pullback.fst f _ : fibre f ⟶ X)).obj (B.obj n)) m =>
      x.mapExactFunctor (pb _ (UnitarySimilitudeShimura.bcMap (algebraMap k CharactersWithLocalConditions.Qb) b (rfl : b ≫ f = b ≫ f)))) :
    ((galAct f ℓ).ext A B m).Iso ((galAct (b ≫ f) ℓ).ext ((pb _ b).obj A) (B ⋙ pb _ b) m) :=
  have h := bcMap_fst₂ b (rfl : b ≫ f = b ≫ f)
  ext_iso (galAct f ℓ) (galAct (b ≫ f) ℓ) (pb _ (UnitarySimilitudeShimura.bcMap (algebraMap k CharactersWithLocalConditions.Qb) b (rfl : b ≫ f = b ≫ f)))
    (fun g => pb _ (UnitarySimilitudeShimura.bcMap (algebraMap k CharactersWithLocalConditions.Qb) b (rfl : b ≫ f = b ≫ f) ≫ gal f g)) (fun _ => pbComp _ _ _ _ rfl) (fun g => pbComp _ _ _ _ (gal_comp_bcMap b rfl g))
    (pb _ b) (pullbackSquareIso₂ h) (pullbackSquareIso_naturality h) (fun g => pullbackSquareIso_equivariant h (gal_fst f g) (gal_fst (b ≫ f) g) (gal_comp_bcMap b rfl g)) A B m
    ((E (galAct f ℓ)).lawful _ _ _) ((E (galAct (b ≫ f) ℓ)).lawful _ _ _) hb

end Adj

open Tr in
theorem adj : OpenClosedFunctorLaws → St_Ext → St_Adj := fun S E k ℓ _ X Y f b m => by
  refine ⟨fun hb A B => ?_, fun B => ?_⟩
  · have : IsClosedImmersion (UnitarySimilitudeShimura.bcMap (algebraMap k CharactersWithLocalConditions.Qb) b (rfl : b ≫ f = b ≫ f)) := MorphismProperty.of_isPullback (isPullback_bcMap₂ b rfl) hb
    have := ((S ℤ_[ℓ]).push b).2
    exact Adj.trans (Adj.pull E f b m A (B ⋙ push _ b) fun n => Adj.bij_closed (S _) (range_bcMap₂ b rfl) _ (B.obj n) m)
      ((E (galAct (b ≫ f) ℓ)).iso m (Iso.refl _) (Functor.isoWhiskerLeft B (asIso (etalePullbackPushAdj _ b).counit)))
  · have : IsOpenImmersion (UnitarySimilitudeShimura.bcMap (algebraMap k CharactersWithLocalConditions.Qb) b (rfl : b ≫ f = b ≫ f)) :=
      MorphismProperty.of_isPullback (P := @IsOpenImmersion) (isPullback_bcMap₂ b rfl) ‹_›
    have : IsIso ((pb ℤ_[ℓ] b).map (Rel.ι b.opensRange (one _ X))) := (S _).inside b _ _ fun y => ⟨y, rfl⟩
    exact Adj.trans (Adj.pull E f b m _ B fun n => Adj.bij_open (S _) b.opensRange (range_bcMap₂ b rfl) _ _ m)
      ((E (galAct (b ≫ f) ℓ)).iso m (asIso ((pb ℤ_[ℓ] b).map (Rel.ι b.opensRange (one _ X))) ≪≫ Rel.cp b _) (Iso.refl _))

end MainClauses.ArithmeticGeometry.Mixed
