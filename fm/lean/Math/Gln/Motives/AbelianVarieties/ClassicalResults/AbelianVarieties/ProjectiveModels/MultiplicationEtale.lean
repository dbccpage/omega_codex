import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ProjectiveModels.Defs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Etale.EtaleOfLocalizations
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MultiplicationMap.JacobianMultipleAsComposition
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MultiplicationMap.JacobianEtaleOfUnit
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.TorsionSubschemes.JacobianFiniteFlatAbelianScheme
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MultiplicationMap.JacobianBaseChange02
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianKrullRelativeDimensionOfFibreDimension

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open VersalFamily (Framed sp PP)

variable {g N n k : ℕ} {R : Type} [CommRing R] {X : Framed g N R} {j : X.A ⟶ PP R n} {G : Fin k → MvPolynomial (Fin (n + 1)) R}

namespace WDiv

theorem specMap_inj₅ {R S : Type} [CommRing R] [CommRing S] {α β : R →+* S} (h : sp α = sp β) : α = β :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

def mor {S : Type} [CommRing S] {φ : R →+* S} (P : (pre X j G).Pt φ) : Spec (.of S) ⟶ X.A := P.1

theorem mor_f {S : Type} [CommRing S] {φ : R →+* S} (P : (pre X j G).Pt φ) : mor P ≫ X.f = sp φ := P.2

variable (j G) in
def mk {S : Type} [CommRing S] {φ : R →+* S} (y : Spec (.of S) ⟶ X.A) (h : y ≫ X.f = sp φ) : (pre X j G).Pt φ :=
  (⟨y, h⟩ : SchemeHomOver (sp φ) X.f)

theorem maps_iff {S T : Type} [CommRing S] [CommRing T] (α : S →+* T) {φ : R →+* S} {χ : R →+* T} (P : (pre X j G).Pt φ)
    (P' : (pre X j G).Pt χ) : (pre X j G).Maps α P P' ↔ sp α ≫ mor P = mor P' :=
  ⟨fun ⟨_, h⟩ => congrArg mor h, fun h => ⟨specMap_inj₅ (by rw [← sp_comp, ← mor_f P, ← Category.assoc, h, mor_f]), Subtype.ext h⟩⟩

theorem mor_nsmul {S : Type} [CommRing S] {φ : R →+* S} (P : (pre X j G).Pt φ) (m : ℕ) :
    mor (m • P) = mor P ≫ X.L.schemeNsmul m := by
  have h : m • P = X.L.nsmul (sp φ) m P := by
    induction m with
    | zero => rw [zero_nsmul]; rfl
    | succ m ih => rw [succ_nsmul, ih]; rfl
  rw [h]
  exact X.L.coe_nsmul_eq_comp_schemeNsmul (sp φ) m P

theorem etale_local {S : Type} [CommRing S] [IsLocalRing S] (y : Spec (.of S) ⟶ X.A) (m : ℕ) (hm : IsUnit (m : S)) {Y : Scheme.{0}}
    {a : Y ⟶ X.A} {s : Y ⟶ Spec (.of S)} (h : IsPullback a s (X.L.schemeNsmul m) y) : Etale s := by
  have := X.bundle.smooth
  have : SmoothOfRelativeDimension g (RelativeGroupLaw.baseChangeStr (y ≫ X.f) X.f) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange g).of_isPullback (.of_hasPullback X.f (y ≫ X.f))
      (X.L.smoothOfRelativeDimension_of_forall_topologicalKrullDim_eq g X.dim_fibre)
  have he := (X.L.baseChange (y ≫ X.f)).etale_schemeNsmul_of_isUnit_of_smoothOfRelativeDimension
    (RelativeGroupLaw.IsCommutative.baseChange (y ≫ X.f) X.comm) g m hm
  have hb := (X.L.isPullback_schemeNsmul_baseChange_and_of_isStableUnderBaseChange (y ≫ X.f) m).1
  have hy : pullback.lift y (𝟙 _) (Category.id_comp _).symm ≫ pullback.fst X.f (y ≫ X.f) = y := pullback.lift_fst _ _ _
  have h' := IsPullback.of_right' (h.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp)
    (by rw [hy]; simp) : IsPullback a s _ (pullback.lift y (𝟙 _) (Category.id_comp _).symm ≫ pullback.fst X.f (y ≫ X.f))) hb
  exact MorphismProperty.of_isPullback (P := @Etale) h' he

theorem fibre [IsNoetherianRing R] {S : Type} [CommRing S] (y : Spec (.of S) ⟶ X.A) (m : ℕ) (hm : IsUnit (m : S)) {Y : Scheme.{0}}
    {a : Y ⟶ X.A} {s : Y ⟶ Spec (.of S)} (h : IsPullback a s (X.L.schemeNsmul m) y) : IsFinite s ∧ Etale s ∧ Surjective s := by
  rcases eq_or_ne m 0 with rfl | h0
  · have : Subsingleton S := subsingleton_of_zero_eq_one (isUnit_zero_iff.1 (by simpa only [Nat.cast_zero] using hm))
    have : IsEmpty (Spec (.of S)) := inferInstanceAs (IsEmpty (PrimeSpectrum S))
    have : IsIso s := isIso_of_isEmpty s
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  have := X.bundle.smooth
  have := X.L.smoothOfRelativeDimension_of_forall_topologicalKrullDim_eq g X.dim_fibre
  obtain ⟨-, -, -, -, h1, -, h2, h3⟩ :=
    X.L.isFinite_flat_schemeKerStr_and_schemeNsmul_of_abelianSchemePropertyBundle X.comm X.bundle g m h0
  have : LocallyOfFinitePresentation s := MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) h h2
  refine ⟨MorphismProperty.of_isPullback (P := @IsFinite) h h1, Etale.of_forall_pullback_snd_localization_atPrime s fun p _ => ?_,
    MorphismProperty.of_isPullback (P := @Surjective) h h3⟩
  exact etale_local _ m (by simpa only [map_natCast] using hm.map (algebraMap S (Localization.AtPrime p)))
    ((IsPullback.of_hasPullback s _).paste_horiz h)

theorem exists_ring [IsNoetherianRing R] {S : Type} [CommRing S] (y : Spec (.of S) ⟶ X.A) (m : ℕ) (hm : IsUnit (m : S)) :
    ∃ (B : Type) (_ : CommRing B) (b : S →+* B) (a : Spec (.of B) ⟶ X.A), IsPullback a (sp b) (X.L.schemeNsmul m) y := by
  have h := IsPullback.of_hasPullback (X.L.schemeNsmul m) y
  have := (fibre y m hm h).1
  have : IsAffine (pullback (X.L.schemeNsmul m) y) := isAffine_of_isAffineHom (pullback.snd _ y)
  let e := (pullback (X.L.schemeNsmul m) y).isoSpec
  obtain ⟨b, hb⟩ := Spec.map_surjective (e.inv ≫ pullback.snd _ y)
  refine ⟨_, _, b.hom, e.inv ≫ pullback.fst _ y, ?_⟩
  have hb' : sp b.hom = e.inv ≫ pullback.snd _ y := hb
  rw [hb']
  exact h.of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp) (by simp)

end WDiv
open WDiv

variable (X j G) in
theorem pre_div [IsNoetherianRing R] {S : Type} [CommRing S] {φ : R →+* S} (P : (pre X j G).Pt φ) (m : ℕ) (hm : IsUnit (m : S)) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra S B) (Q : (pre X j G).Pt ((algebraMap S B).comp φ)), Module.Finite S B ∧
      Algebra.Etale S B ∧ Module.FaithfullyFlat S B ∧ (pre X j G).Maps (algebraMap S B) P (m • Q) ∧
      ∀ (T : Type) [CommRing T] (ψ : S →+* T) (χ : R →+* T) (Q' : (pre X j G).Pt χ), (pre X j G).Maps ψ P (m • Q') →
        ∃! α : B →+* T, α.comp (algebraMap S B) = ψ ∧ (pre X j G).Maps α Q Q' := by
  obtain ⟨B, _, b, a, h⟩ := exists_ring (mor P) m hm
  obtain ⟨h1, h2, h3⟩ := fibre (mor P) m hm h
  have ha : a ≫ X.f = sp (b.comp φ) := by
    rw [← X.L.schemeNsmul_over m, ← Category.assoc, h.w, Category.assoc, mor_f, sp_comp]
  refine ⟨B, inferInstance, b.toAlgebra, mk j G a ha, (IsFinite.SpecMap_iff _).1 h1,
    ((HasRingHomProperty.Spec_iff (P := @Etale)).1 h2).toAlgebra, (flat_and_surjective_SpecMap_iff _).1 ⟨inferInstance, h3⟩,
    (maps_iff _ _ _).2 ?_, fun T _ ψ χ Q' hQ => ?_⟩
  · rw [mor_nsmul]
    exact h.w.symm
  · rw [maps_iff, mor_nsmul] at hQ
    obtain ⟨α, hα⟩ := Spec.map_surjective (h.lift (mor Q') (sp ψ) hQ.symm)
    have hα : sp α.hom = h.lift (mor Q') (sp ψ) hQ.symm := hα
    refine ⟨α.hom, ⟨specMap_inj₅ ?_, (maps_iff _ _ _).2 ?_⟩, fun β hβ => specMap_inj₅ (h.hom_ext ?_ ?_)⟩
    · change sp (α.hom.comp b) = _
      rw [← sp_comp, hα, h.lift_snd]
    · change _ ≫ a = _
      rw [hα, h.lift_fst]
    · rw [hα, h.lift_fst]
      exact (maps_iff _ _ _).1 hβ.2
    · rw [hα, h.lift_snd, sp_comp]
      exact congrArg sp hβ.1

end AbelianMotives.ClassicalResults₂.Cv
