import Gln.Results.Clauses.Motives.CorrespondenceRing.CompositionSteps
import Gln.Results.Clauses.Motives.HomologicalMotives.Defs

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂)

namespace MainClauses.ArithmeticGeometry.Chow

def St_push : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (h : Hyper ℓ CharactersWithLocalConditions.Qb),
  (∀ (d : ℕ) (Z : Scheme.{0}) (z : Z ⟶ Spec (.of CharactersWithLocalConditions.Qb)) x, trace ℓ d z x = integral h d z x • prod d fun _ => h.h d) ∧
  ∀ (d : ℕ) (Y Z : Scheme.{0}) (y : Y ⟶ Spec (.of CharactersWithLocalConditions.Qb)) (b : Z ⟶ Y), IsVariety d y → (∀ i, push h d d y b i i = gysin ℓ d y b i) ∧
    ∀ (e i i' : ℕ), i + 2 * d = i' + 2 * e → ∀ G : H ℓ Z i →ₗ[ℚ_[ℓ]] H ℓ Y i', IsPush h e d y b G ↔ G = push h e d y b i i'

def St_twist : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (h : Hyper ℓ CharactersWithLocalConditions.Qb), (∀ h' : Hyper ℓ CharactersWithLocalConditions.Qb, ∃ c : ℚ_[ℓ], ∀ n, h'.h n = c • h.h n) ∧
  ∀ (σ : CharactersWithLocalConditions.Qb ≃+* CharactersWithLocalConditions.Qb) (d : ℕ) (Z Z' : Scheme.{0}) (z : Z ⟶ Sp CharactersWithLocalConditions.Qb) (z' : Z' ⟶ Sp CharactersWithLocalConditions.Qb) (γ : Z' ⟶ Z) [IsIso γ], IsPure d z → IsPure d z' →
    γ ≫ z = z' ≫ spectrumMap₂ σ.toRingHom → ∀ x, integral h d z' (pull γ _ x) = (((cyclotomicCharacter CharactersWithLocalConditions.Qb ℓ σ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) : ℚ_[ℓ])⁻¹ ^ d * integral h d z x

def IsAlgebraicOf (r : ℤ) (d : ℕ) {X Y : Scheme.{0}} (f : X ⟶ Sp CharactersWithLocalConditions.Qb) (y : Y ⟶ Sp CharactersWithLocalConditions.Qb)
    (u : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Hyper ℓ CharactersWithLocalConditions.Qb → Total ℓ X →ₗ[ℚ_[ℓ]] Total ℓ Y) : Prop :=
  ∃ (e : ℕ) (C : Cycle e y) (a : ∀ j, C.Z j ⟶ X) (q : C.I → ℚ), (∀ j, a j ≫ f = C.ι j ≫ y) ∧ (Nonempty C.I → e + r = d) ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime] (h), letI := C.fin
    u ℓ h = ∑ j, (q j : ℚ_[ℓ]) • totalPushPull h e d y (a j) (C.ι j)

def GradedCorrespondenceComposition : Prop := ∀ (X Y : Scheme.{0}) (f : X ⟶ Sp CharactersWithLocalConditions.Qb) (y : Y ⟶ Sp CharactersWithLocalConditions.Qb) (d : ℕ) (r : ℤ), IsVariety d y →
  (∀ (e : ℕ) (Z : Scheme.{0}) (a : Z ⟶ X) (b : Z ⟶ Y), a ≫ f = b ≫ y → IsPure e (b ≫ y) → e + r = d → IsAlgebraicOf r d f y fun _ _ h => totalPushPull h e d y a b) ∧
  ∀ (W : Scheme.{0}) (w : W ⟶ Sp CharactersWithLocalConditions.Qb) (d' : ℕ) (s : ℤ), IsVariety d' w → ∀ u u', IsAlgebraicOf r d f y @u → IsAlgebraicOf s d' y w @u' →
    IsAlgebraicOf (r + s) d' f w fun ℓ _ h => u' ℓ h ∘ₗ u ℓ h

def GradedCorrespondenceOrbit : Prop := ∀ (k : CharactersWithLocalConditions.Fld) (X Y : Variety k) (r : ℤ) (e : ℕ) (T : Scheme.{0}) (a : T ⟶ X.bar) (b : T ⟶ Y.bar), e + r = Y.d →
  a ≫ pullback.snd _ _ = b ≫ pullback.snd _ _ → IsPrime e (b ≫ pullback.snd _ _) → ∃ (c : Roof X Y r) (ι : T ⟶ UnitarySimilitudeShimura.bc c.g (algebraMap k CharactersWithLocalConditions.Qb)),
    IsClosedImmersion ι ∧ ι ≫ UnitarySimilitudeShimura.bcMap _ c.a c.ha = a ∧ ι ≫ UnitarySimilitudeShimura.bcMap _ c.b c.hb = b ∧ Set.range ι ∈ irreducibleComponents _ ∧
    ∀ C ∈ irreducibleComponents (UnitarySimilitudeShimura.bc c.g (algebraMap k CharactersWithLocalConditions.Qb)), ∃ g : Gal(CharactersWithLocalConditions.Qb/k),
      UnitarySimilitudeShimura.galMap c.g (algebraMap k CharactersWithLocalConditions.Qb) (g : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb) ⁻¹' C = Set.range ι

def IsEquivariant {k : CharactersWithLocalConditions.Fld} (X Y : Variety k) (r : ℤ) (u : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Hyper ℓ CharactersWithLocalConditions.Qb → Total ℓ X.bar →ₗ[ℚ_[ℓ]] Total ℓ Y.bar) : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (h : Hyper ℓ CharactersWithLocalConditions.Qb) (g : Gal(CharactersWithLocalConditions.Qb/k)), Y.galois ℓ g ∘ₗ u ℓ h =
    (((cyclotomicCharacter CharactersWithLocalConditions.Qb ℓ g.toRingEquiv : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) : ℚ_[ℓ])⁻¹ ^ r • (u ℓ h ∘ₗ X.galois ℓ g)

def GradedCorrespondenceDescent : Prop := ∀ (k : CharactersWithLocalConditions.Fld) (X Y : Variety k) (r : ℤ), (∀ c : Roof X Y r, IsEquivariant X Y r fun _ _ h => c.act h) ∧
  ∀ u : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Hyper ℓ CharactersWithLocalConditions.Qb → Total ℓ X.bar →ₗ[ℚ_[ℓ]] Total ℓ Y.bar,
    IsAlgebraicOf (X := X.bar) (Y := Y.bar) r Y.d (pullback.snd X.f (spectrumMap₂ (algebraMap k CharactersWithLocalConditions.Qb))) (pullback.snd Y.f (spectrumMap₂ (algebraMap k CharactersWithLocalConditions.Qb))) @u → IsEquivariant X Y r @u →
    ∃ p : Roof X Y r →₀ ℚ, ∀ (ℓ : ℕ) [Fact ℓ.Prime] (h), u ℓ h = p.sum fun c q => (q : ℚ_[ℓ]) • c.act h

end MainClauses.ArithmeticGeometry.Chow
