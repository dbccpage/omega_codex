import Gln.Results.Clauses.Motives.Chow.Defs
import Gln.Results.Clauses.Motives.Projectors.Statement
import Gln.Results.Clauses.Statements.Definitions.ChosenObjects

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Filter ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Chow

open Projector (combination IsAutomorphicMotive galois pullBack)

def TraceMap : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : κ) ≠ 0 → ∀ d : ℕ, Module.finrank ℚ_[ℓ] (H ℓ (Space κ d) (2 * d)) = 1 ∧
  ∀ (Z : Scheme.{0}) (z : Z ⟶ Spec (.of κ)), IsPure d z → Finite (irreducibleComponents Z) ∧
    (∀ C : irreducibleComponents Z, IsIntegral (Arrow.mk (component C)).left ∧ IsPure d (component C ≫ z)) ∧
    (IsIntegral Z → (∀ t, IsTrace z t ↔ t = primeTrace ℓ d z) ∧ Function.Bijective (primeTrace ℓ d z))

def Duality : Prop := (∀ (ℓ : ℕ) [Fact ℓ.Prime] (d : ℕ) (X : Scheme.{0}) (f : X ⟶ Spec (.of CharactersWithLocalConditions.Qb)), IsVariety d f →
    (∀ i j (h : i + j = 2 * d) (x : H ℓ X i), (∀ y, trace ℓ d f (adicCupProduct _ h x y) = 0) → x = 0) ∧
    ∀ (Z : Scheme.{0}) (b : Z ⟶ X) (i : ℕ) (G : H ℓ Z i →ₗ[ℚ_[ℓ]] H ℓ X i), IsGysin d f b G ↔ G = gysin ℓ d f b i) ∧
  ∀ (k : CharactersWithLocalConditions.Fld) (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ), (IsPure d f → IsPure d (Limits.pullback.snd f (UnitarySimilitudeShimura.spectrumMap₂ (algebraMap k CharactersWithLocalConditions.Qb)))) ∧
    (IsVariety d f → ∀ e : End (Over.mk f), ∃ h : IsPure d f, ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ),
      Correspondence.act ℓ i ⟨X, f, e.left, 𝟙 X, Over.w e, Category.id_comp f, h⟩ = pullBack ℓ i e)

def Traces : Prop :=
  ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ), IsVariety d f → ∀ (c : Correspondence d f) (i : ℕ),
    (∃ a : ℚ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], Module.Finite ℚ_[ℓ] (Projector.Cohomology f ℓ i) ∧ (∀ g, Commute (c.act ℓ i) (galois f ℓ i g)) ∧
      LinearMap.trace ℚ_[ℓ] _ (c.act ℓ i) = a) ∧
    ∀ᶠ v : HeightOneSpectrum (𝓞 k) in cofinite, ∀ 𝔓 : Ideal (𝓞 CharactersWithLocalConditions.Qb), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal →
      ∀ g : Gal(CharactersWithLocalConditions.Qb/k), (∀ x : 𝓞 CharactersWithLocalConditions.Qb, g • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔓) → ∀ r : ℕ, ∃ a : ℚ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : 𝓞 k) ∉ v.asIdeal →
        LinearMap.trace ℚ_[ℓ] _ (c.act ℓ i * galois f ℓ i g⁻¹ ^ r) = a

def Motives : Prop :=
  ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ), IsVariety d f → ∀ (E : Type) [Field E] [NumberField E]
    (p : Correspondence d f →₀ E) (i : ℕ) (m : ℤ),
    (∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (j : E →+* PadicAlgCl ℓ), IsIdempotentElem (combination (Correspondence.act ℓ i) p j)) →
    ∃ n P, IsAutomorphicMotive (fun ℓ _ => combination (Correspondence.act ℓ i) p) m n P

def Result : Prop := Words ∧ (∀ (ℓ : ℕ) [Fact ℓ.Prime], UnitarySimilitudeShimura.WeilCoh (EtaleCohomologyTheory.W ℓ)) ∧ TraceMap ∧ Duality ∧ Traces ∧ Motives

def Examples : Prop := ∀ (k : CharactersWithLocalConditions.Fld) (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ), IsVariety d f →
  (∀ (Z : Scheme.{0}) (e : Z ⟶ Limits.pullback f f), IsClosedImmersion e → IsIntegral Z → topologicalKrullDim Z = d → IsPure d (e ≫ Limits.pullback.fst f f ≫ f)) ∧
  ∀ c : Projector.Correspondence d f, ∃ h : IsPure d c.g, ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ), Correspondence.act ℓ i ⟨c.C, c.g, c.c₁, c.c₂, c.h₁, c.h₂, h⟩ = c.act ℓ i

end MainClauses.ArithmeticGeometry.Chow
