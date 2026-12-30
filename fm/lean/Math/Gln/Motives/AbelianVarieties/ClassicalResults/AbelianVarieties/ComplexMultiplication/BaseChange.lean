import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.Defs
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.LieAlgebra
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.CotangentSpace

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.ComplexMultiplication
open CategoryTheory AlgebraicGeometry MonObj Matrix
open MainClauses.AbelianCuspForms (AbelianScheme IsBaseChange LieData specAlongRingHom specAlong)
open VersalFamily (Fibre sp)

theorem exists_isBaseChange_fibre {R k k' : Type} [CommRing R] [Field k] [Field k'] {𝒳 : AbelianScheme R} {φ : R →+* k} (τ : k →+* k')
    (F : Fibre 𝒳 φ) (F' : Fibre 𝒳 (τ.comp φ)) : ∃ q : F'.B.X.left ⟶ F.B.X.left, q ≫ F.pr = F'.pr ∧ IsBaseChange τ F.B.X F'.B.X q := by
  have hs : sp (τ.comp φ) = sp τ ≫ sp φ := Spec.map_comp (CommRingCat.ofHom φ) (CommRingCat.ofHom τ)
  have hP : IsPullback F'.pr F'.B.X.hom 𝒳.X.hom (sp τ ≫ sp φ) := hs ▸ F'.isBase.isPullback
  obtain ⟨q, h1, h2⟩ := F.isBase.isPullback.exists_lift F'.pr (F'.B.X.hom ≫ sp τ) (hP.w.trans (Category.assoc _ _ _).symm)
  refine ⟨q, h1, IsPullback.of_right (h1 ▸ hP) h2 F.isBase.isPullback, fun T x y x' y' hx hy => F.isBase.isPullback.hom_ext ?_ ?_⟩
  · have e1 := F'.isBase.mul T x y (F'.isBase.down x) (F'.isBase.down y) rfl rfl
    have e2 := F.isBase.mul_left (Over.mk (T.hom ≫ sp τ)) (Over.mk (T.hom ≫ sp (τ.comp φ))) (𝟙 T.left)
      (by change 𝟙 _ ≫ T.hom ≫ _ = (T.hom ≫ _) ≫ _; rw [Category.id_comp, hs, Category.assoc]) x' y' (F'.isBase.down x) (F'.isBase.down y)
      (by change 𝟙 _ ≫ x.left ≫ _ = _; rw [hx, Category.id_comp, ← h1]; exact (Category.assoc _ _ _).symm)
      (by change 𝟙 _ ≫ y.left ≫ _ = _; rw [hy, Category.id_comp, ← h1]; exact (Category.assoc _ _ _).symm)
    refine (e2.symm.trans ((Category.id_comp _).trans e1)).trans ?_
    rw [← h1]
    exact (Category.assoc _ _ _).symm
  · refine (Over.w _).trans ?_
    change T.hom ≫ _ = ((x * y).left ≫ q) ≫ _
    rw [Category.assoc, h2, Over.w_assoc]

theorem lConjHom : LConjHom := by
  intro g R k k' _ _ _ 𝒳 φ φ' τ F F' hφ hg
  subst hφ
  obtain ⟨q, hq, hb⟩ := exists_isBaseChange_fibre τ F F'
  obtain ⟨h1, h2, h3⟩ := MainClauses.AbelianCuspForms.base_hom k k' τ _ _ _ _ q q hb hb
  obtain ⟨e, he⟩ := h1 k' (algebraMap k' k')
  obtain ⟨𝔇⟩ := MainClauses.AbelianCuspForms.lie_free k F.B.X g hg
  obtain ⟨𝔇', h4⟩ := MainClauses.AbelianCuspForms.lie_base k k' τ _ _ q g 𝔇 hb
  let w : specAlongRingHom ((algebraMap k' k').comp τ) ⟶ specAlongRingHom (algebraMap k k) := MainClauses.AbelianCuspForms.GroupSchemeLieAlgebra.specHom τ rfl
  let m : F.B.Pt →* F'.B.Pt := e.symm.toMonoidHom.comp (MonoidHom.mk' (fun y => w ≫ y) fun x y => MonObj.comp_mul w x y)
  have hm : ∀ y, (m y).left ≫ q = sp τ ≫ y.left := fun y => (he _).symm.trans (congrArg (·.left) (e.apply_symm_apply (w ≫ y)))
  have : Epi (sp τ) := by
    let := τ.toAlgebra
    exact Flat.epi_of_flat_of_surjective (Spec.map (CommRingCat.ofHom (algebraMap k k')))
  refine ⟨m, 𝔇, 𝔇', fun x y h => Over.OverMorphism.ext ((cancel_epi (sp τ)).1 ?_), fun y => ?_, fun Φ hΦ => ?_⟩
  · exact (hm x).symm.trans (h ▸ hm y)
  · change (m y).left ≫ F'.pr = sp τ ≫ y.left ≫ F.pr
    rw [← hq, ← Category.assoc, hm]
    exact Category.assoc _ _ _
  · obtain ⟨Φ', hΦ', -⟩ := h2 Φ
    obtain ⟨d, hd, -⟩ := (MainClauses.AbelianCuspForms.lie_add k _ _ 𝔇).2 Φ hΦ
    have hd' : 𝔇.Induces Φ (toLin' (LinearMap.toMatrix' d)) := by rwa [toLin'_toMatrix']
    refine ⟨Φ', _, (h3 Φ Φ' hΦ').1 hΦ, fun y => hb.hom_ext ?_, hd', h4 Φ Φ' _ hΦ' hd'⟩
    change _ = ((m y).left ≫ Φ'.left) ≫ q
    rw [hm, Category.assoc, hΦ', ← Category.assoc, hm]
    exact (Category.assoc _ _ _).symm

end AbelianMotives.ClassicalResults₂.ComplexMultiplication
