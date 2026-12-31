import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Rosati.WeilPairingDefs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.BaseChange

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Rosati
open CategoryTheory AlgebraicGeometry MainClauses.AbelianCuspForms

theorem finiteBySections_of_isPullback {R S : Type} [CommRing R] [CommRing S] (g : R →+* S) {X X' : Scheme.{0}}
    {f : X ⟶ Spec (.of R)} {f' : X' ⟶ Spec (.of S)} {p : X' ⟶ X} (sq : IsPullback p f' f (spec g)) {M : X.Modules}
    (h : M.FiniteBySections f) : ((Scheme.Modules.pullback p).obj M).FiniteBySections f' := by
  obtain ⟨N, 𝔓, h𝔓⟩ := h
  let _ := g.toAlgebra
  obtain ⟨𝔓', -, -, h⟩ := Scheme.Modules.ProjPresentation.exists_baseChange_of_isPullback (R := R) (A := S) sq 𝔓
  exact ⟨N, 𝔓', MorphismProperty.of_isPullback (P := @IsFinite) h h𝔓⟩

theorem ampleConj : StAmpleConj := by
  intro k _ τ A s 𝓛 _ hs h
  have : IsIso (CommRingCat.ofHom (τ : k →+* k)) := τ.toCommRingCatIso.isIso_hom
  exact ⟨h.1.pullback _, finiteBySections_of_isPullback _ (IsPullback.of_horiz_isIso ⟨hs⟩) h.2⟩

end AbelianMotives.ClassicalResults₂.Rosati
