import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.GroupLaws
import Gln.Results.Clauses.AbelianVarieties.WeilPairing.SystemOfPairings
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.LevelPairingUnique
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.LevelPairingBilinear
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.LevelPairingLevelChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.LevelPairingSkewSymmetric
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.LevelPairingRootOfUnity

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory AlgebraicGeometry MonObj NeronModelInfra GoodReductionJacobian

theorem WeilPairingSystem.isPairing (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k)) (L : RelativeGroupLaw k f) (hc : L.IsCommutative)
    (hA : AbelianSchemePropertyBundle k f) (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) :
    WeilPairingSystem.IsPairing fun (N : ℕ) (P Q : L.AlgPoints hc k) (c : k) =>
      RiemannForm.IsLevelPairingValue f L 𝓛 N (RelativeGroupLaw.AlgPoints.toPoint P) (RelativeGroupLaw.AlgPoints.toPoint Q) c where
  existsUnique N P Q hN hP hQ := RiemannForm.existsUnique_isLevelPairingValue k f L hc hA 𝓛 h𝓛 N hN P Q hP hQ
  add_left N P P' Q c c' hN hP hP' hQ h h' := (RiemannForm.isLevelPairingValue_add_left_and_add_right k f L hc hA 𝓛 h𝓛 N hN P P' Q Q hP hP' hQ hQ c c' c h).1 h'
  add_right N P Q Q' c c' hN hP hQ hQ' h h' := (RiemannForm.isLevelPairingValue_add_left_and_add_right k f L hc hA 𝓛 h𝓛 N hN P P Q Q' hP hP hQ hQ' c c c' h).2 h'
  level N N' P Q c hN hP hQ h := RiemannForm.isLevelPairingValue_mul_of_isLevelPairingValue_nsmul k f L hc hA 𝓛 h𝓛 N N' hN P Q hP hQ c h
  swap N P Q c c' hN hP hQ h h' := RiemannForm.mul_eq_one_of_isLevelPairingValue_of_isLevelPairingValue_swap k f L hc hA 𝓛 h𝓛 N hN P Q hP hQ c c' h h'
  pow N P Q c hN hP hQ h := RiemannForm.pow_eq_one_of_isLevelPairingValue k f L hc hA 𝓛 h𝓛 N hN P Q hP hQ c h

theorem form : St_form := by
  intro k _ _ ℓ _ hℓ
  refine ⟨WeilPairingSystem.exists_roots hℓ, fun A n S 𝓛 ζ h𝓛 hζ => ?_⟩
  obtain ⟨hA, hc, -, -⟩ := to_bundle.1 k A
  let p : (Fin n → ℚ_[ℓ]) →+ (law A.X).AlgPoints hc k := AddMonoidHom.mk' (fun x => RelativeGroupLaw.AlgPoints.ofPoint (homAsPoint (S.p (.ofAdd x)))) fun x y =>
    congrArg (fun z : A.Pt => (RelativeGroupLaw.AlgPoints.ofPoint (homAsPoint z) : (law A.X).AlgPoints hc k)) (map_mul S.p (.ofAdd x) (.ofAdd y))
  have hp : ∀ x, (∀ i, ‖x i‖ ≤ 1) → p x = 0 := fun x hx =>
    congrArg (fun z : A.Pt => (RelativeGroupLaw.AlgPoints.ofPoint (homAsPoint z) : (law A.X).AlgPoints hc k)) ((S.ker x).2 hx)
  exact (WeilPairingSystem.isPairing k A.X.hom (law A.X) hc hA 𝓛 h𝓛).matrix hℓ hζ p hp

end MainClauses.AbelianCuspForms
