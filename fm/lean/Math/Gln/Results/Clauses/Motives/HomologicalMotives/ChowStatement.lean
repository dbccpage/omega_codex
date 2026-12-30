import Gln.Results.Clauses.Motives.HomologicalMotives.Defs
import Gln.Results.Clauses.Motives.CorrespondenceRing.ChowStatement

set_option autoImplicit false

noncomputable section

open NumberField AlgebraicGeometry CategoryTheory TensorProduct DirectSum ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Chow

attribute [local instance] Place.prime

def Pushforward : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime], (∀ X i h (x : H ℓ X i), adicCupProduct i h (one ℓ X) x = x) ∧ Nonempty (Hyper ℓ CharactersWithLocalConditions.Qb) ∧ ∀ h : Hyper ℓ CharactersWithLocalConditions.Qb,
  (∀ h' : Hyper ℓ CharactersWithLocalConditions.Qb, ∃ c : ℚ_[ℓ], ∀ n, h'.h n = c • h.h n) ∧
  (∀ (d : ℕ) (Z : Scheme.{0}) (z : Z ⟶ Spec (.of CharactersWithLocalConditions.Qb)) x, trace ℓ d z x = integral h d z x • prod d fun _ => h.h d) ∧
  ∀ (d : ℕ) (Y Z : Scheme.{0}) (y : Y ⟶ Spec (.of CharactersWithLocalConditions.Qb)) (b : Z ⟶ Y), IsVariety d y → (∀ i, push h d d y b i i = gysin ℓ d y b i) ∧
    ∀ (e i i' : ℕ), i + 2 * d = i' + 2 * e → ∀ G : H ℓ Z i →ₗ[ℚ_[ℓ]] H ℓ Y i', IsPush h e d y b G ↔ G = push h e d y b i i'

def Roofs : Prop := ∀ (k : CharactersWithLocalConditions.Fld) (X Y : Variety k) (r : ℤ) (c : Roof X Y r),
  (∀ (ℓ : ℕ) [Fact ℓ.Prime] (h : Hyper ℓ CharactersWithLocalConditions.Qb) (g : Gal(CharactersWithLocalConditions.Qb/k)), Y.galois ℓ g ∘ₗ c.act h =
    (((cyclotomicCharacter CharactersWithLocalConditions.Qb ℓ g.toRingEquiv : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) : ℚ_[ℓ])⁻¹ ^ r • (c.act h ∘ₗ X.galois ℓ g)) ∧
  ∀ (W : Variety k) (s : ℤ) (c' : Roof Y W s), ∃ p : Roof X W (r + s) →₀ ℚ, ∀ (ℓ : ℕ) [Fact ℓ.Prime] (h : Hyper ℓ CharactersWithLocalConditions.Qb),
    c'.act h ∘ₗ c.act h = p.sum fun z q => (q : ℚ_[ℓ]) • z.act h

def HomologicalMotiveRealisations : Prop := ∀ (k : CharactersWithLocalConditions.Fld) (E : Type) [Field E] [CharZero E],
  (∀ (X Y : Variety k) (a : Y.X ⟶ X.X) (ha : a ≫ X.f = Y.f),
    Family.IsAlgebraic (E := E) (X := X) (Y := Y) 0 fun v => (pullTotal (X := X.bar) (Z := Y.bar) v.ℓ (UnitarySimilitudeShimura.bcMap (algebraMap k CharactersWithLocalConditions.Qb) a ha)).baseChange (PadicAlgCl v.ℓ)) ∧
  ∃ (_ : Category.{0} (Motive k E)) (_ : Preadditive (Motive k E)) (_ : Linear E (Motive k E)) (φ : ∀ M N : Motive k E, (M ⟶ N) ≃ M.Hom N),
    IsIdempotentComplete (Motive k E) ∧ (∀ M, (φ M M (𝟙 M)).1 = M.p) ∧
    (∀ (M N P : Motive k E) (u : M ⟶ N) (w : N ⟶ P) v, (φ M P (u ≫ w)).1 v = (φ N P w).1 v ∘ₗ (φ M N u).1 v) ∧
    (∀ (M N : Motive k E) (u u' : M ⟶ N) (a : E) v, (φ M N (a • u + u')).1 v = v.j a • (φ M N u).1 v + (φ M N u').1 v) ∧
    ∀ v : Place E, ∃ (F : Motive k E ⥤ Rep.{0} (PadicAlgCl v.ℓ) Gal(CharactersWithLocalConditions.Qb/k)) (ι : ∀ M, (F.obj M).V →ₗ[PadicAlgCl v.ℓ] M.X.V v),
      (∀ M, Module.Finite (PadicAlgCl v.ℓ) (F.obj M).V ∧ Function.Injective (ι M) ∧ (ι M).range = LinearMap.range (M.p v) ∧
        ∀ g x, ι M ((F.obj M).ρ g x) = M.galois v g (ι M x)) ∧
      ∀ (M N : Motive k E) (u : M ⟶ N) x, ι N ((F.map u).hom x) = (φ M N u).1 v (ι M x)

def Variety.incl {k : CharactersWithLocalConditions.Fld} {E : Type} [Field E] (X : Variety k) (v : Place E) (i : ℕ) : PadicAlgCl v.ℓ ⊗[ℚ_[v.ℓ]] Projector.Cohomology X.f v.ℓ i →ₗ[PadicAlgCl v.ℓ] X.V v :=
  (lof ℚ_[v.ℓ] ℕ (H v.ℓ X.bar) i).baseChange (PadicAlgCl v.ℓ)

def Automorphy : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (E : Type) [Field E] [NumberField E] (M : Motive k E) (i : ℕ),
  ∃ u : ∀ (ℓ : ℕ) [Fact ℓ.Prime], (E →+* PadicAlgCl ℓ) → Projector.Operator M.X.f ℓ i, (∀ (ℓ : ℕ) [Fact ℓ.Prime] (j), IsIdempotentElem (u ℓ j)) ∧
    (∀ (v : Place E) x, M.p v (M.X.incl v i x) = M.X.incl v i (u v.ℓ v.j x)) ∧
    ∃ n P, Projector.IsAutomorphicMotive @u M.m n P

def Laws : Prop := (∀ (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{0}),
    (∀ i j k a b c (ha : i + j = a) (hb : j + k = b) (hc : a + k = c) hc' (x : H ℓ X i) (y : H ℓ X j) (z : H ℓ X k), adicCupProduct c hc (adicCupProduct a ha x y) z = adicCupProduct c hc' x (adicCupProduct b hb y z)) ∧
    (∀ i j k (h : i + j = k) h' (x : H ℓ X i) (y : H ℓ X j), adicCupProduct k h x y = (-1 : ℚ_[ℓ]) ^ (i * j) • adicCupProduct k h' y x) ∧
    ∀ (Y : Scheme.{0}) (f : X ⟶ Y), pull f 0 (one ℓ Y) = one ℓ X ∧
      ∀ i j k (h : i + j = k) (x : H ℓ Y i) (y : H ℓ Y j), pull f k (adicCupProduct k h x y) = adicCupProduct k h (pull f i x) (pull f j y)) ∧
  ∀ (k : CharactersWithLocalConditions.Fld) (X Y : Variety k) (Z : Scheme.{0}) (ι : Z ⟶ Limits.pullback X.f Y.f) (e : ℕ), IsClosedImmersion ι → IsIntegral Z → topologicalKrullDim Z = e →
    IsPure e (ι ≫ Limits.pullback.fst X.f Y.f ≫ X.f)

def MotiveResult : Prop := RingResult ∧ Laws ∧ Pushforward ∧ Roofs ∧ HomologicalMotiveRealisations ∧ Automorphy

end MainClauses.ArithmeticGeometry.Chow
