import Gln.Results.AllFields.WeightFiltration.GeometricStatements

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Mixed

theorem master : OpenClosedFunctorLaws → TowerLimitLaws → St_Ext → ExtFilteredByTermsStatement → ExtQuotientOfResolutionsStatement → St_Koszul → St_Class → St_Pure → St_Adj → St_Rels → St_Master := by
  intro hS hT hE h1 h2 hK hC hP hA hR k ℓ _ Y O g Q j _ W hQ hj hW i
  obtain ⟨A, ε, N, hε, sA⟩ := hK ℤ_[ℓ] Q hQ.1 _ hj
  obtain ⟨B, η, N', hη, sB⟩ := hK ℤ_[ℓ] Q hQ.1 _ hW
  have T := hT Gal(CharactersWithLocalConditions.Qb/k) ℓ
  have c := (hC k ℓ).1
  have m1 := h1 (galAct g ℓ) _ c (A.obj (one _ Y)) (constantZModSheaves ℓ Y ⋙ B) N (hε _).1 (fun q p m => hP k ℓ g Q hQ _ _ (sA q) (sB p) m) (i + N) (-N : ℤ)
  obtain ⟨u, hu, su⟩ := h2 (galAct g ℓ) _ (constantZModSheaves ℓ Y ⋙ sub _ W) (A.obj (one _ Y)) (constantZModSheaves ℓ Y ⋙ B) (ε.app _) (Functor.whiskerLeft (constantZModSheaves ℓ Y) η) N N' (hε _)
    (fun n => hη _) i
  have m2 := T.mixed_surj c hu su m1
  obtain ⟨e, -⟩ := (hS ℤ_[ℓ]).iso j W
  have e' : (constantZModSheaves ℓ Y ⋙ sub _ W) ⋙ pb _ j ≅ constantZModSheaves ℓ O ⋙ sub _ (j ⁻¹ᵁ W) :=
    Functor.isoWhiskerLeft (constantZModSheaves ℓ Y) e ≪≫ Functor.isoWhiskerLeft (zmodPowSystem ℓ) (Functor.isoWhiskerRight (constantSheafPullbackIso ℤ_[ℓ] j) (sub _ (j ⁻¹ᵁ W)))
  obtain ⟨v, hv, bv⟩ := T.trans ((hA k ℓ g j i).2 (constantZModSheaves ℓ Y ⋙ sub _ W))
    (T.trans ((hE (galAct (j ≫ g) ℓ)).iso i (Iso.refl _) e') ((hR k ℓ).ext (j ≫ g) (j ⁻¹ᵁ W) i).1)
  exact ⟨_, T.mixed_surj c hv (fun n => (bv n).2) m2⟩

end MainClauses.ArithmeticGeometry.Mixed
