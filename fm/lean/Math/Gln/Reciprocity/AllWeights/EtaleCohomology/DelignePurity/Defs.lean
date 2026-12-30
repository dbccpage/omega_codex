import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.Defs

noncomputable section

open NumberField AlgebraicGeometry CategoryTheory Limits Filter

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

local notation "Qb" => AlgebraicClosure ℚ


section

variable {R K : Type} [CommRing R] [Field K] {X : Scheme.{0}}

def Points (f : X ⟶ Spec (.of R)) (φ : R →+* K) : Type := {x : Spec (.of K) ⟶ X // x ≫ f = Spec.map (CommRingCat.ofHom φ)}

def alternating (d : ℕ) (E : ℕ → Multiset ℂ) (n : ℕ) : ℂ := ∑ i ∈ Finset.range (2 * d + 1), (-1) ^ i * ((E i).map (· ^ n)).sum

def Counts (d : ℕ) (f : X ⟶ Spec (.of R)) (res : R →+* K) (E : ℕ → Multiset ℂ) (n : ℕ) : Prop :=
  ∀ (K' : Type) [Field K'] (e : K →+* K'), Nat.card K' = Nat.card K ^ n → (Nat.card (Points f (e.comp res)) : ℂ) = alternating d E n

structure AreWeilNumbers (d : ℕ) (f : X ⟶ Spec (.of R)) (res : R →+* K) (A : ℕ → Multiset ℂ) : Prop where
  norm : ∀ i, ∀ a ∈ A i, ‖a‖ = √(Nat.card K) ^ i
  integral : ∀ i, ∀ a ∈ A i, IsIntegral ℤ a
  above : ∀ i, 2 * d < i → A i = 0
  counts : ∀ n, Counts d f res A n

structure IsDatumAt (ℓ : ℕ) (φ : R →+* Qb) (res : R →+* K) (g : Gal(Qb/ℚ)) (P : Ideal (𝓞 Qb)) (j : K →+* 𝓞 Qb ⧸ P) : Prop where
  finite : Finite K
  max : P.IsMaximal
  away : (ℓ : 𝓞 Qb) ∉ P
  number : ∃ k : IntermediateField ℚ Qb, FiniteDimensional ℚ k ∧ ∀ r, φ r ∈ k
  reduces : ∀ r, ∃ a b : 𝓞 Qb, b ∉ P ∧ φ r * b = a ∧ j (res r) * Ideal.Quotient.mk P b = Ideal.Quotient.mk P a
  fixes : ∀ r, g (φ r) = φ r
  frobenius : ∀ x : 𝓞 Qb, g • x - x ^ Nat.card K ∈ P

def IsDatum (ℓ : ℕ) (φ : R →+* Qb) (res : R →+* K) (g : Gal(Qb/ℚ)) : Prop := ∃ P j, IsDatumAt ℓ φ res g P j

def IsAmpleSection {Y : Scheme.{0}} (c : Y ⟶ X) : Prop :=
  IsClosedImmersion c ∧ ∃ U : X.Opens, IsAffineOpen U ∧ (U : Set X) = (Set.range c)ᶜ

end

def ZetaRiemann : Prop := ∀ (K : Type) [Field K] [Finite K] (X : Scheme.{0}) (f : X ⟶ Spec (.of K)) (d : ℕ) [IsProper f]
  [SmoothOfRelativeDimension d f], ∃ A, AreWeilNumbers d f (RingHom.id K) A

structure Theory (ℓ : ℕ) where
  E : ∀ {R : Type} [CommRing R] {X : Scheme.{0}}, (X ⟶ Spec (.of R)) → (R →+* Qb) → Gal(Qb/ℚ) → ℕ → Multiset ℂ
  card_eq : ∀ {R : Type} [CommRing R] {X : Scheme.{0}} (f : X ⟶ Spec (.of R)) (φ : R →+* Qb) (g g' : Gal(Qb/ℚ)) (i : ℕ),
    (E f φ g i).card = (E f φ g' i).card
  zero_notMem : ∀ {R : Type} [CommRing R] {X : Scheme.{0}} (f : X ⟶ Spec (.of R)) (φ : R →+* Qb) (g : Gal(Qb/ℚ)) (i : ℕ), 0 ∉ E f φ g i
  pow : ∀ {R : Type} [CommRing R] {X : Scheme.{0}} (f : X ⟶ Spec (.of R)) {φ : R →+* Qb} {g : Gal(Qb/ℚ)}, (∀ r, g (φ r) = φ r) →
    ∀ n i : ℕ, E f φ (g ^ n) i = (E f φ g i).map (· ^ n)
  base : ∀ {R R' : Type} [CommRing R] [CommRing R'] {X X' : Scheme.{0}} {f : X ⟶ Spec (.of R)} {f' : X' ⟶ Spec (.of R')} {p : X' ⟶ X}
    {ψ : R →+* R'}, IsPullback p f' f (Spec.map (CommRingCat.ofHom ψ)) → ∀ {φ' : R' →+* Qb} {g : Gal(Qb/ℚ)}, (∀ r, g (φ' r) = φ' r) →
    ∀ i, E f' φ' g i = E f (φ'.comp ψ) g i
  above : ∀ {R : Type} [CommRing R] {X : Scheme.{0}} {f : X ⟶ Spec (.of R)} {d : ℕ}, IsVariety d f → ∀ φ g i, 2 * d < i → E f φ g i = 0
  trace : ∀ {R K : Type} [CommRing R] [Field K] {X : Scheme.{0}} {f : X ⟶ Spec (.of R)} {d : ℕ}, IsVariety d f →
    ∀ {φ} {res : R →+* K} {g}, IsDatum ℓ φ res g → ∀ᶠ n in atTop, Counts d f res (E f φ g) n
  dual : ∀ {R K : Type} [CommRing R] [Field K] {X : Scheme.{0}} {f : X ⟶ Spec (.of R)} {d : ℕ}, IsVariety d f →
    ∀ {φ} {res : R →+* K} {g}, IsDatum ℓ φ res g → ∀ i j, i + j = 2 * d → E f φ g j = (E f φ g i).map ((Nat.card K : ℂ) ^ d / ·)
  lefschetz : ∀ {R : Type} [CommRing R] {X Y : Scheme.{0}} {f : X ⟶ Spec (.of R)} {c : Y ⟶ X} {d : ℕ}, IsVariety (d + 1) f →
    IsVariety d (c ≫ f) → IsAmpleSection c → ∀ {φ : R →+* Qb} {g : Gal(Qb/ℚ)}, (∀ r, g (φ r) = φ r) →
    (∀ i < d, E f φ g i = E (c ≫ f) φ g i) ∧ E f φ g d ≤ E (c ≫ f) φ g d
  kunneth : ∀ {R : Type} [CommRing R] {X : Scheme.{0}} {f : X ⟶ Spec (.of R)} {d : ℕ}, IsVariety d f →
    IsVariety (2 * d) (pullback.fst f f ≫ f) → ∀ {φ : R →+* Qb} {g : Gal(Qb/ℚ)}, (∀ r, g (φ r) = φ r) →
    ∀ i, ∀ α ∈ E f φ g i, α ^ 2 ∈ E (pullback.fst f f ≫ f) φ g (2 * i)

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
