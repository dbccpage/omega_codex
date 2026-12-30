import Gln.Results.AllFields.ProperCorrespondences.Defs
import Gln.Results.AllFields.ProperMotives.Statement
import Gln.Results.Clauses.Motives.HomologicalMotives.ChowStatement

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Filter ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.ProperChow

open Chow (H adicCupProduct Hyper prod)
open Proper (IsSmoothProper)
open Projector (combination IsAutomorphicMotive galois pullBack)

def Duality : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (d : ℕ) (X : Scheme.{0}) (f : X ⟶ Spec (.of CharactersWithLocalConditions.Qb)),
  (IsPure d f → ∀ t, IsTrace f t ↔ t = trace ℓ d f) ∧ (Chow.IsPure d f → trace ℓ d f = Chow.trace ℓ d f) ∧
  (∀ (h : Hyper ℓ CharactersWithLocalConditions.Qb) x, trace ℓ d f x = integral h d f x • prod d fun _ => h.h d) ∧
  (IsSmoothProper d f → (∀ i j (h : i + j = 2 * d) (x : H ℓ X i), (∀ y, trace ℓ d f (adicCupProduct _ h x y) = 0) → x = 0) ∧ ∀ (Z : Scheme.{0}) (b : Z ⟶ X),
    (∀ i (G : H ℓ Z i →ₗ[ℚ_[ℓ]] H ℓ X i), IsGysin d f b G ↔ G = gysin ℓ d f b i) ∧ ∀ h : Hyper ℓ CharactersWithLocalConditions.Qb, (∀ i, push h d d f b i i = gysin ℓ d f b i) ∧
      ∀ (e i i' : ℕ), i + 2 * d = i' + 2 * e → ∀ G : H ℓ Z i →ₗ[ℚ_[ℓ]] H ℓ X i', IsPush h e d f b G ↔ G = push h e d f b i i')

def Examples : Prop := ∀ (k : CharactersWithLocalConditions.Fld) (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ),
  (IsPure d f → IsPure d (Limits.pullback.snd f (UnitarySimilitudeShimura.spectrumMap₂ (algebraMap k CharactersWithLocalConditions.Qb)))) ∧ (IsProper f → IsIntegral X → topologicalKrullDim X = d → IsPure d f) ∧
  (IsSmoothProper d f → IsSmoothProper d (Limits.pullback.snd f (UnitarySimilitudeShimura.spectrumMap₂ (algebraMap k CharactersWithLocalConditions.Qb))) ∧ ∃ h : IsPure d f, ∀ (e : End (Over.mk f)) (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ),
    Correspondence.act ℓ i ⟨X, f, e.left, 𝟙 X, Over.w e, Category.id_comp f, h⟩ = pullBack ℓ i e) ∧
  (IsVariety d f → ∀ c : Chow.Correspondence d f, ∃ h : IsPure d c.g, ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ), Correspondence.act ℓ i ⟨c.Z, c.g, c.a, c.b, c.ha, c.hb, h⟩ = c.act ℓ i)

def Motive : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X : Variety k), Nonempty (Chart X) ∧ ∀ C : Chart X,
  (∀ (ℓ : ℕ) [Fact ℓ.Prime] (h : Hyper ℓ CharactersWithLocalConditions.Qb), C.down h ∘ₗ C.up ℓ = .id ∧ ∀ g, C.up ℓ ∘ₗ X.galois ℓ g = C.Y.galois ℓ g ∘ₗ C.up ℓ) ∧
  IsAlgebraic C.Y C.Y 0 (fun ℓ _ h => C.up ℓ ∘ₗ C.down h) ∧
  ∀ (X' : Variety k) (C' : Chart X') (r : ℤ) (c : Roof X X' r), IsAlgebraic C.Y C'.Y r fun ℓ _ h => C'.up ℓ ∘ₗ c.act h ∘ₗ C.down h

def Roofs : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X Y : Variety k) (r : ℤ) (c : Roof X Y r),
  (∀ (ℓ : ℕ) [Fact ℓ.Prime] (h : Hyper ℓ CharactersWithLocalConditions.Qb) (g : Gal(CharactersWithLocalConditions.Qb/k)), Y.galois ℓ g ∘ₗ c.act h =
    (((cyclotomicCharacter CharactersWithLocalConditions.Qb ℓ g.toRingEquiv : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) : ℚ_[ℓ])⁻¹ ^ r • (c.act h ∘ₗ X.galois ℓ g)) ∧
  ∀ (W : Variety k) (s : ℤ) (c' : Roof Y W s), ∃ p : Roof X W (r + s) →₀ ℚ, ∀ (ℓ : ℕ) [Fact ℓ.Prime] (h : Hyper ℓ CharactersWithLocalConditions.Qb),
    c'.act h ∘ₗ c.act h = p.sum fun z q => (q : ℚ_[ℓ]) • z.act h

def Traces : Prop :=
  ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ), IsSmoothProper d f → ∀ (c : Correspondence d f) (i : ℕ),
    (∃ a : ℚ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], Module.Finite ℚ_[ℓ] (Projector.Cohomology f ℓ i) ∧ (∀ g, Commute (c.act ℓ i) (galois f ℓ i g)) ∧
      LinearMap.trace ℚ_[ℓ] _ (c.act ℓ i) = a) ∧
    ∀ᶠ v : HeightOneSpectrum (𝓞 k) in cofinite, ∀ 𝔓 : Ideal (𝓞 CharactersWithLocalConditions.Qb), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal →
      ∀ g : Gal(CharactersWithLocalConditions.Qb/k), (∀ x : 𝓞 CharactersWithLocalConditions.Qb, g • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔓) → ∀ r : ℕ, ∃ a : ℚ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : 𝓞 k) ∉ v.asIdeal →
        LinearMap.trace ℚ_[ℓ] _ (c.act ℓ i * galois f ℓ i g⁻¹ ^ r) = a

def Motives : Prop :=
  ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ), IsSmoothProper d f → ∀ (E : Type) [Field E] [NumberField E]
    (p : Correspondence d f →₀ E) (i : ℕ) (m : ℤ),
    (∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (j : E →+* PadicAlgCl ℓ), IsIdempotentElem (combination (Correspondence.act ℓ i) p j)) →
    ∃ n P, IsAutomorphicMotive (fun ℓ _ => combination (Correspondence.act ℓ i) p) m n P

def Endomorphisms : Prop :=
  ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ), IsSmoothProper d f → ∀ (E : Type) [Field E] [NumberField E]
    (p : MonoidAlgebra E (End (Over.mk f))), IsIdempotentElem p → ∀ (i : ℕ) (m : ℤ),
    (∀ (ℓ : ℕ) [Fact ℓ.Prime] (j), IsIdempotentElem (combination (pullBack ℓ i) p.coeff j)) ∧
    ∃ n P, IsAutomorphicMotive (fun ℓ _ => combination (pullBack ℓ i) p.coeff) m n P

def EndomorphismsOver (ε : LocalCorrespondence.EpsilonFactorFunction) (rec : LocalCorrespondence.Rec) (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (d : ℕ), IsSmoothProper d f → ∀ (E : Type) [Field E] [NumberField E]
    (p : MonoidAlgebra E (End (Over.mk f))), IsIdempotentElem p → ∀ (i : ℕ) (m : ℤ),
    (∀ (ℓ : ℕ) [Fact ℓ.Prime] (j), IsIdempotentElem (Rest.Proj.combination (Rest.Proj.pullBack ℓ i) p.coeff j)) ∧
    ∃ n P, Rest.Proj.IsAutomorphicMotive ε rec (fun ℓ _ => Rest.Proj.combination (Rest.Proj.pullBack ℓ i) p.coeff) m n P

def Result : Prop := Duality ∧ Examples ∧ Motive ∧ Roofs ∧ Traces ∧ Motives ∧ Endomorphisms ∧
  ∀ (F : Type) [Field F] [NumberField F], Rest.Proj.Traces F ∧ Complete.Duality F ∧ ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → EndomorphismsOver ε rec F ∧
    Complete.Motives ε rec F ∧ Complete.Twists ε rec F ∧ Complete.TateTwistSubquotients ε rec F ∧ Complete.GoodReduction ε rec F

end MainClauses.ArithmeticGeometry.ProperChow
