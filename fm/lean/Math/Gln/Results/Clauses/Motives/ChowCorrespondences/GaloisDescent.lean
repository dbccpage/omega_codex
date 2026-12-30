import Gln.Results.Clauses.Motives.ChowCorrespondences.GaloisDescentLemmas

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂ galMap bcMap bc)

namespace MainClauses.ArithmeticGeometry.Chow

namespace Descent

variable {k : CharactersWithLocalConditions.Fld} {X : Scheme.{0}} {d : ℕ} {f : X ⟶ Sp k}

theorem fibre (cup : Cup) (sheets : SheetsOfFiniteMap) (prime : St_prime) (natural : St_natural) (duality : St_duality) (orbit : St_orbit) (hf : IsVariety d f)
    (act : Correspondence d f → ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ), Module.End ℚ_[ℓ] (H ℓ (bc f (algebraMap k CharactersWithLocalConditions.Qb)) i))
    (hact : ∀ c (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ), act c ℓ i =
      gysin (X := bc f (algebraMap k CharactersWithLocalConditions.Qb)) ℓ d (pullback.snd f _) (bcMap (algebraMap k CharactersWithLocalConditions.Qb) c.b c.hb) i ∘ₗ pull (bcMap (algebraMap k CharactersWithLocalConditions.Qb) c.a c.ha) i)
    (ρ : Gal(CharactersWithLocalConditions.Qb/k) → ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ), Module.End ℚ_[ℓ] (H ℓ (bc f (algebraMap k CharactersWithLocalConditions.Qb)) i))
    (hρ : ∀ g (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ), ρ g ℓ i = pull (gal f g) i)
    (u : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ), Module.End ℚ_[ℓ] (H ℓ (bc f (algebraMap k CharactersWithLocalConditions.Qb)) i))
    (alg : IsAlgebraic (X := bc f (algebraMap k CharactersWithLocalConditions.Qb)) d (pullback.snd f _) @u) (comm : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) g, Commute (u ℓ i) (ρ g ℓ i)) :
    ∃ p : Correspondence d f →₀ ℚ, ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ), u ℓ i = p.sum fun c q => (q : ℚ_[ℓ]) • act c ℓ i :=
  core (X := bc f (algebraMap k CharactersWithLocalConditions.Qb)) cup sheets prime natural duality (variety hf) (P := Correspondence d f) (fun g : Gal(CharactersWithLocalConditions.Qb/k) => g.toRingEquiv) (gal f)
    (Descent.isIso f) gal_base (fun c => bc c.g (algebraMap k CharactersWithLocalConditions.Qb)) (fun c => bcMap _ c.a c.ha) (fun c => bcMap _ c.b c.hb) (isPure_bcMap sheets) (fun c => gal c.g)
    (fun c => Descent.isIso c.g) (fun c => gal_one c.g) (fun c => gal_mul c.g) (fun c g => gal_map (fix g) c.ha) (fun c g => gal_map (fix g) c.hb)
    (orbit k X f d hf) act hact ρ hρ u alg comm

theorem act_eq' (c : Correspondence d f) (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) : c.act ℓ i =
    gysin (X := bc f (algebraMap k CharactersWithLocalConditions.Qb)) ℓ d (pullback.snd f _) (bcMap (algebraMap k CharactersWithLocalConditions.Qb) c.b c.hb) i ∘ₗ pull (bcMap (algebraMap k CharactersWithLocalConditions.Qb) c.a c.ha) i := rfl

attribute [local irreducible] EtaleCohomologyTheory.W gysin Correspondence.act Projector.galois galMap bcMap

set_option maxHeartbeats 800000 in
theorem fibre' (cup : Cup) (sheets : SheetsOfFiniteMap) (prime : St_prime) (natural : St_natural) (duality : St_duality) (orbit : St_orbit) (hf : IsVariety d f)
    (u : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ), Module.End ℚ_[ℓ] (H ℓ (bc f (algebraMap k CharactersWithLocalConditions.Qb)) i))
    (alg : IsAlgebraic (X := bc f (algebraMap k CharactersWithLocalConditions.Qb)) d (pullback.snd f _) @u)
    (comm : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) g, Commute (u ℓ i) (Projector.galois f ℓ i g)) :
    ∃ p : Correspondence d f →₀ ℚ, ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ), u ℓ i = p.sum fun c q => (q : ℚ_[ℓ]) • c.act ℓ i := by
  have key := fibre cup sheets prime natural duality orbit hf (fun c ℓ _ i => by with_reducible exact c.act ℓ i) (fun c ℓ _ i => by with_reducible exact act_eq' c ℓ i)
    (fun g ℓ _ i => by with_reducible exact Projector.galois f ℓ i g) (fun g _ _ i => by with_reducible exact galois_eq i g) u alg
  with_reducible exact key comm

end Descent

set_option maxHeartbeats 800000 in
theorem st_descent (cup : Cup) (sheets : SheetsOfFiniteMap) (prime : St_prime) (natural : St_natural) (duality : St_duality) (orbit : St_orbit) : St_descent := by
  intro k X f d hf
  have key := Descent.fibre' cup sheets prime natural duality orbit hf
  first | with_reducible exact key | with_reducible_and_instances exact key | exact key

end MainClauses.ArithmeticGeometry.Chow
