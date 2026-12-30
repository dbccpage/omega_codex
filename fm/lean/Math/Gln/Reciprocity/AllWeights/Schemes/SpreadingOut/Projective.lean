import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.Defs
import Gln.Reciprocity.AllWeights.Schemes.SpreadingOut.ClosedSubscheme
import Gln.Reciprocity.AllWeights.Schemes.SpreadingOut.Smoothness
import Gln.Reciprocity.AllWeights.Schemes.SpreadingOut.RelativeDimension

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Spread

attribute [local instance] MvPolynomial.gradedAlgebra

def proj (R : Type) [CommRing R] (n : ℕ) : Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) ⟶ Spec (.of R) :=
  Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom (algebraMap R _))

def BaseChange : Prop := ∀ (R R' : Type) [CommRing R] [CommRing R'] [Algebra R R'] (n : ℕ),
  ∃ m, IsPullback m (proj R' n) (proj R n) (Spec.map (CommRingCat.ofHom (algebraMap R R')))

def IsProjective {R : Type} [CommRing R] {X : Scheme.{0}} (f : X ⟶ Spec (.of R)) : Prop :=
  ∃ (n : ℕ) (e : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)), IsClosedImmersion e ∧ e ≫ proj R n = f

theorem isVariety_iff {d : ℕ} {R : Type} [CommRing R] {X : Scheme.{0}} {f : X ⟶ Spec (.of R)} :
    IsVariety d f ↔ SmoothOfRelativeDimension d f ∧ IsProjective f := Iff.rfl

theorem IsProjective.of_isPullback (bc : BaseChange) {R R' : Type} [CommRing R] [CommRing R'] {φ : R →+* R'}
    {X Y : Scheme.{0}} {g : X ⟶ Y} {f : X ⟶ Spec (.of R')} {f₀ : Y ⟶ Spec (.of R)} (h : IsProjective f₀)
    (square : IsPullback g f f₀ (Spec.map (CommRingCat.ofHom φ))) : IsProjective f := by
  obtain ⟨n, e, closed, rfl⟩ := h
  letI := φ.toAlgebra
  obtain ⟨m, hm⟩ := bc R R' n
  replace hm : IsPullback m (proj R' n) (proj R n) (Spec.map (CommRingCat.ofHom φ)) := hm
  have w : (g ≫ e) ≫ proj R n = f ≫ Spec.map (CommRingCat.ofHom φ) := (Category.assoc _ _ _).trans square.w
  refine ⟨n, hm.lift _ _ w, ?_, hm.lift_snd _ _ _⟩
  rw [← hm.lift_snd _ _ w] at square
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion) (square.of_bot (hm.lift_fst _ _ w).symm hm) closed

theorem of_isPullback (bc : BaseChange) {R R' : Type} [CommRing R] [CommRing R'] {φ : R →+* R'} {X Y : Scheme.{0}} {g : X ⟶ Y}
    {f : X ⟶ Spec (.of R')} {f₀ : Y ⟶ Spec (.of R)} {d : ℕ} (h : IsVariety d f₀)
    (square : IsPullback g f f₀ (Spec.map (CommRingCat.ofHom φ))) : IsVariety d f :=
  isVariety_iff.2 ⟨(smoothOfRelativeDimension_isStableUnderBaseChange d).of_isPullback square h.1,
    (isVariety_iff.1 h).2.of_isPullback bc square⟩

theorem IsProjective.exists_model (bc : BaseChange) (proper : ∀ n, IsProper (proj ℚ n)) {F : Type} [Field F] [CharZero F]
    {X : Scheme.{0}} {f : X ⟶ Spec (.of F)} (h : IsProjective f) :
    ∃ (A : Subalgebra ℚ F) (_ : A.FG) (Y : Scheme.{0}) (f₀ : Y ⟶ Spec (.of A)) (g : X ⟶ Y), IsProjective f₀ ∧ IsProper f₀ ∧
      IsPullback g f f₀ (Spec.map (CommRingCat.ofHom (algebraMap A F))) := by
  obtain ⟨n, e, closed, rfl⟩ := h
  have := proper n
  obtain ⟨m, hm⟩ := bc ℚ F n
  obtain ⟨A, fg, Y, e₀, g, closed₀, square⟩ := exists_closed_model (proj ℚ n) (e ≫ hm.isoPullback.hom)
  obtain ⟨m₀, hm₀⟩ := bc ℚ A n
  rw [Category.assoc, hm.isoPullback_hom_snd] at square
  refine ⟨A, fg, Y, _, g, ⟨n, e₀ ≫ hm₀.isoPullback.inv, inferInstance, ?_⟩, inferInstance, square⟩
  rw [Category.assoc, hm₀.isoPullback_inv_snd]

theorem exists_model (bc : BaseChange) (proper : ∀ n, IsProper (proj ℚ n)) {F : Type} [Field F] [CharZero F]
    {X : Scheme.{0}} {f : X ⟶ Spec (.of F)} {d : ℕ} (h : IsVariety d f) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℚ A) (_ : Algebra.FiniteType ℚ A) (a : A →+* F) (Y : Scheme.{0}) (f₀ : Y ⟶ Spec (.of A))
      (g : X ⟶ Y), IsVariety d f₀ ∧ IsPullback g f f₀ (Spec.map (CommRingCat.ofHom a)) := by
  obtain ⟨smooth, projective⟩ := isVariety_iff.1 h
  obtain ⟨A, fg, Y, f₀, g, projective₀, proper₀, square⟩ := projective.exists_model bc proper
  have finite : Algebra.FiniteType ℚ A := A.fg_iff_finiteType.1 fg
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℚ A
  have : Smooth f := SmoothOfRelativeDimension.smooth d f
  have inj : Function.Injective (algebraMap A F) := Subtype.val_injective
  obtain ⟨s, hs, smooth₁⟩ := exists_smooth_away inj square
  have unit : IsUnit (algebraMap A F s) := (map_ne_zero_iff _ inj).2 hs |>.isUnit
  obtain ⟨a, ha⟩ : ∃ a : Localization.Away s →+* F, a.comp (algebraMap A _) = algebraMap A F :=
    ⟨IsLocalization.Away.lift s unit, IsLocalization.Away.lift_comp s unit⟩
  have ha' : ∀ x : A, a (algebraMap A _ x) = algebraMap A F x := fun x => RingHom.congr_fun ha x
  have inja : Function.Injective a := by
    rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers s)]
    refine fun x y => ⟨congrArg a, fun hxy => ?_⟩
    rw [ha', ha'] at hxy
    rw [inj hxy]
  have hb : Spec.map (CommRingCat.ofHom a) ≫ Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away s))) =
      Spec.map (CommRingCat.ofHom (algebraMap A F)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ha]
  have t := IsPullback.of_hasPullback f₀ (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away s))))
  have w : g ≫ f₀ = (f ≫ Spec.map (CommRingCat.ofHom a)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away s))) := by
    rw [Category.assoc, hb, square.w]
  have square₁ : IsPullback (t.lift _ _ w) f (pullback.snd _ _) (Spec.map (CommRingCat.ofHom a)) := by
    refine IsPullback.of_right ?_ (t.lift_snd _ _ w) t
    rw [t.lift_fst, hb]
    exact square
  have : Algebra.FinitePresentation A (Localization.Away s) := IsLocalization.Away.finitePresentation s
  exact ⟨Localization.Away s, inferInstance, inferInstance, finite.trans inferInstance, a, _, _, _,
    isVariety_iff.2 ⟨smoothOfRelativeDimension_of_generic inja square₁, projective₀.of_isPullback bc t⟩, square₁⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Spread
