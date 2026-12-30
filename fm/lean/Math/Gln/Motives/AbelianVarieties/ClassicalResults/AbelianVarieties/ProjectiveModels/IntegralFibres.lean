import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ProjectiveModels.Defs
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Stalk

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open VersalFamily (Framed sp PP)

variable {g N n k : ℕ} {R : Type} [CommRing R] {X : Framed g N R} {j : X.A ⟶ PP R n} {G : Fin k → MvPolynomial (Fin (n + 1)) R}

namespace WIntegral

theorem eq_of_specMap_eq₆ {R S : Type} [CommRing R] [CommRing S] {α β : R →+* S} (h : sp α = sp β) : α = β :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

def mor {S : Type} [CommRing S] {φ : R →+* S} (P : (pre X j G).Pt φ) : Spec (.of S) ⟶ X.A := P.1

theorem mor_f {S : Type} [CommRing S] {φ : R →+* S} (P : (pre X j G).Pt φ) : mor P ≫ X.f = sp φ := P.2

variable (j G) in
def mk {S : Type} [CommRing S] {φ : R →+* S} (y : Spec (.of S) ⟶ X.A) (h : y ≫ X.f = sp φ) : (pre X j G).Pt φ :=
  (⟨y, h⟩ : SchemeHomOver (sp φ) X.f)

theorem maps_iff {S T : Type} [CommRing S] [CommRing T] (α : S →+* T) {φ : R →+* S} {χ : R →+* T} (P : (pre X j G).Pt φ)
    (P' : (pre X j G).Pt χ) : (pre X j G).Maps α P P' ↔ sp α ≫ mor P = mor P' :=
  ⟨fun ⟨_, h⟩ => congrArg mor h, fun h => ⟨eq_of_specMap_eq₆ (by rw [← sp_comp, ← mor_f P, ← Category.assoc, h, mor_f]), Subtype.ext h⟩⟩

theorem noZeroDivisors {Z : Scheme.{0}} [IsIntegral Z] {B : Type} [CommRing B] (q : Spec (.of B) ⟶ Z)
    (mono : ∀ (T : Type) [CommRing T] (α β : B →+* T), sp α ≫ q = sp β ≫ q → α = β)
    (lift : ∀ (T F : Type) [CommRing T] [IsLocalRing T] [Field F] (ρ : T →+* F) [IsLocalHom ρ] (y : Spec (.of T) ⟶ Z)
      (β : B →+* F), sp β ≫ q = sp ρ ≫ y → ∃ α : B →+* T, sp α ≫ q = y) : NoZeroDivisors B := by
  have key : ∀ a : B, a ≠ 0 → ∃ η : B →+* Z.functionField, sp η ≫ q = Z.fromSpecStalk (genericPoint Z) ∧ η a ≠ 0 := by
    intro a ha
    obtain ⟨J, hJ, haJ⟩ : ∃ (J : Ideal B) (_ : J.IsMaximal), algebraMap B (Localization.AtPrime J) a ≠ 0 := by
      by_contra! h
      exact ha (eq_zero_of_localization a h)
    let L := Localization.AtPrime J
    let m : Spec (.of L) ⟶ Z := sp (algebraMap B L) ≫ q
    let x : Z := m (IsLocalRing.closedPoint L)
    let γ : Z.presheaf.stalk x →+* L := (Scheme.stalkClosedPointTo m).hom
    have hγ : sp γ ≫ Z.fromSpecStalk x = m := Scheme.Spec_stalkClosedPointTo_fromSpecStalk m
    have : IsLocalHom γ := Scheme.isLocalHom_stalkClosedPointTo' m
    obtain ⟨α, hα⟩ := lift (Z.presheaf.stalk x) (IsLocalRing.ResidueField L) ((IsLocalRing.residue L).comp γ) (Z.fromSpecStalk x)
      ((IsLocalRing.residue L).comp (algebraMap B L)) (by
        rw [← sp_comp _ γ, ← sp_comp _ (algebraMap B L), Category.assoc, Category.assoc, hγ])
    have h1 : γ.comp α = algebraMap B L := mono L _ _ (by rw [← sp_comp, Category.assoc, hα, hγ])
    refine ⟨(algebraMap (Z.presheaf.stalk x) Z.functionField).comp α, ?_, fun h => haJ ?_⟩
    · rw [← sp_comp, Category.assoc, hα]
      exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk ((genericPoint_spec Z).specializes trivial)
    · have h2 : α a = 0 := IsFractionRing.injective (Z.presheaf.stalk x) Z.functionField (h.trans (map_zero _).symm)
      rw [← h1, RingHom.comp_apply, h2, map_zero]
  refine ⟨fun {a b} hab => ?_⟩
  by_contra! h
  obtain ⟨η, hη, ha⟩ := key a h.1
  obtain ⟨η', hη', hb⟩ := key b h.2
  obtain rfl : η = η' := mono _ _ _ (hη.trans hη'.symm)
  exact mul_ne_zero ha hb (by rw [← map_mul, hab, map_zero])

end WIntegral
open WIntegral

variable (X j G) in
theorem pre_integral {K : Type} [Field K] (φ : R →+* K) {B : Type} [CommRing B] (ι : K →+* B) (Q : (pre X j G).Pt (ι.comp φ))
    (mono : ∀ (T : Type) [CommRing T] (α β : B →+* T) (χ : R →+* T) (P : (pre X j G).Pt χ), α.comp ι = β.comp ι →
      (pre X j G).Maps α Q P → (pre X j G).Maps β Q P → α = β)
    (lift : ∀ (T F : Type) [CommRing T] [IsLocalRing T] [Field F] (ψ : K →+* T) (ρ : T →+* F) [IsLocalHom ρ]
      (P : (pre X j G).Pt (ψ.comp φ)) (β : B →+* F) (χ : R →+* F) (P' : (pre X j G).Pt χ), β.comp ι = ρ.comp ψ →
      (pre X j G).Maps β Q P' → (pre X j G).Maps ρ P P' → ∃ α : B →+* T, α.comp ι = ψ ∧ (pre X j G).Maps α Q P) :
    NoZeroDivisors B := by
  have := X.bundle.geometricallyIntegral_of_commRing
  have : IsIntegral (pullback X.f (sp φ)) := GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback _ _)
  obtain ⟨q, q1, q2⟩ : ∃ q : Spec (.of B) ⟶ pullback X.f (sp φ), q ≫ pullback.fst _ _ = mor Q ∧ q ≫ pullback.snd _ _ = sp ι :=
    ⟨pullback.lift (mor Q) (sp ι) (by rw [mor_f, sp_comp]), pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  refine noZeroDivisors q (fun T _ α β h => ?_) fun T F _ _ _ ρ _ y β h => ?_
  · refine mono T α β _ ((pre X j G).map α rfl Q) (eq_of_specMap_eq₆ ?_) ⟨rfl, rfl⟩ ((maps_iff _ _ _).2 ?_)
    · rw [← sp_comp, ← sp_comp, ← q2, ← Category.assoc, h, Category.assoc]
    · change _ = sp α ≫ mor Q
      rw [← q1, ← Category.assoc, ← h, Category.assoc]
  · obtain ⟨ψ', hψ⟩ := Spec.map_surjective (y ≫ pullback.snd X.f (sp φ))
    have hψ : sp ψ'.hom = y ≫ pullback.snd X.f (sp φ) := hψ
    obtain ⟨α, h1, h2⟩ := lift T F ψ'.hom ρ (mk j G (y ≫ pullback.fst _ _) (by
      rw [← sp_comp, hψ, Category.assoc, Category.assoc, pullback.condition])) β _ ((pre X j G).map β rfl Q)
      (eq_of_specMap_eq₆ (by rw [← sp_comp, ← sp_comp, ← q2, hψ, ← Category.assoc, h, Category.assoc])) ⟨rfl, rfl⟩ ((maps_iff _ _ _).2 (by
        change sp ρ ≫ y ≫ pullback.fst _ _ = sp β ≫ mor Q
        rw [← q1, ← Category.assoc, ← h, Category.assoc]))
    refine ⟨α, pullback.hom_ext ?_ ?_⟩
    · rw [Category.assoc, q1]
      exact (maps_iff _ _ _).1 h2
    · rw [Category.assoc, q2, sp_comp, h1, hψ]

end AbelianMotives.ClassicalResults₂.Cv
