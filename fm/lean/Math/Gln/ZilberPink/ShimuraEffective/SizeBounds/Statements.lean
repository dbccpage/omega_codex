import Gln.ZilberPink.ShimuraEffective.SizeBounds.Defs

set_option autoImplicit false
noncomputable section
namespace ShimuraEffective.K
open MvPolynomial Matrix Filter

def ForAllBoundedCoordTypes (K : Type) [Field K] (P : ∀ (α β : Type) [FiniteCoordinates₂ K α] [FiniteCoordinates₂ K β], ℕ → Prop) : Prop :=
  ∀ (α β : Type) [FiniteCoordinates₂ K α] [FiniteCoordinates₂ K β] (R : ℕ), Big R → cd K α ≤ R → cd K β ≤ R → P α β R

def LiouvilleInequality : Prop := ∀ R (z : ℂ), IsSmallAlgebraicNumber R z → ‖z‖ ≤ R + 1 ∧ (z ≠ 0 → 1 ≤ (R + 1) * ‖z‖) ∧ IsSmallAlgebraicNumber R z⁻¹ ∧ (∀ σ : ℂ ≃+* ℂ, IsSmallAlgebraicNumber R (σ z)) ∧
  IsIntegral ℤ (R.factorial * z) ∧ (HoldsAtPlacesAbove R fun _ V => z ∈ V) ∧ ∀ q : ℚ, z = q → q.den ≤ R ∧ |q.num| ≤ R
def SmallRootsBound : Prop := (ForAllBoundedCoordTypes ℂ fun α β _ _ R => ∀ (a : α) (b : β), Als ℂ R a → IsRootOfSmallPolynomials ℂ R a b → Als ℂ (A 1 R) b) ∧
  (ForAllBoundedCoordTypes ℝ fun α β _ _ R => ∀ (a : α) (b : β), Als ℝ R a → IsRootOfSmallPolynomials ℝ R a b → Als ℝ (A 1 R) b) ∧
  ∀ R (z : ℂ), Big R → (IsSmallAlgebraicNumber R z → Als ℝ (A 1 R) z) ∧ (Als ℝ R z → IsSmallAlgebraicNumber (A 1 R) z)
def SmallPrimitiveElement : Prop := ∀ R (S : Set ℂ), Big R → (∀ z ∈ S, IsSmallAlgebraicNumber R z) → S.Finite ∧ S.ncard ≤ A 1 R ∧ ∃ ζ, IsSmallAlgebraicNumber (A 1 R) ζ ∧ IsIntegral ℤ ζ ∧
  IntermediateField.adjoin ℚ {ζ} = IntermediateField.adjoin ℚ S ∧
  (∀ z ∈ S, ∃ q : Polynomial ℚ, q.natDegree ≤ A 1 R ∧ (∀ i, IsSmallAlgebraicNumber (A 1 R) (q.coeff i)) ∧ Polynomial.aeval ζ q = z) ∧
  ∀ [NumberField (IntermediateField.adjoin ℚ S)], Module.finrank ℚ (IntermediateField.adjoin ℚ S) ≤ A 1 R ∧
    |NumberField.discr (IntermediateField.adjoin ℚ S)| ≤ A 1 R
def RootHeightBound : Prop := ∀ (σ τ : Type) [Fintype σ] [Fintype τ] R (x : σ → ℂ) (z : τ → ℂ) k η, Big R → Fintype.card σ ≤ R →
  Fintype.card τ ≤ R → InFieldWithHouseBound k η x → IsRootOfSmallPolynomials ℂ R x z → ∃ k', k ≤ k' ∧ Module.finrank ℚ k' ≤ A 1 R * Module.finrank ℚ k ∧
    InFieldWithHouseBound k' (A 1 R * (η + 1)) z
def SubspaceSmallIntegralGenerators : Prop := ∀ (σ : Type) [Fintype σ] R (𝓛 : Set (σ → ℂ)), Big R → Fintype.card σ ≤ R → (∀ l ∈ 𝓛, Als ℂ R l) →
  let U := {x : σ → ℚ | ∀ l ∈ 𝓛, l ⬝ᵥ (fun i => (x i : ℂ)) = 0}
  let S := {x ∈ U | ∀ i, (x i).den = 1 ∧ |x i| ≤ A 1 R}
  (∀ x ∈ U, (∀ i, (x i).den = 1) → x ∈ AddSubgroup.closure S) ∧ ∀ P : MvPolynomial σ ℂ, P.totalDegree ≤ R →
    (∃ x ∈ U, eval (fun i => (x i : ℂ)) P ≠ 0) → ∃ x ∈ S, eval (fun i => (x i : ℂ)) P ≠ 0

def BackAndForth₂ {K : Type} [Field K] (T : FieldRelationFamily K) : Prop := ForAllBoundedCoordTypes K fun α β _ _ R => ∀ w (a : α) w' a', Eqv T (A 1 R) w a w' a' →
  ∀ b : β, ∃ b', Eqv T R w (a, b) w' (a', b')
def BackAndForthComplex : Prop := BackAndForth₂ thC
def BackAndForthReal : Prop := BackAndForth₂ thR
def BackAndForthValued : Prop := BackAndForth₂ complexValuationTheory
def PolynomialMapSizeClosure (K : Type) [Field K] : Prop := ForAllBoundedCoordTypes K fun α β _ _ R => Pol K R (id : α → α) ∧ Pol K R (Prod.fst : α × β → α) ∧
  Pol K R (Prod.snd : α × β → β) ∧ (∀ b : β, Als K R b → Pol K R fun _ : α => b) ∧
  (∀ (γ : Type) [FiniteCoordinates₂ K γ] (f : α → β) (g : β → γ), Pol K R f → Pol K R g → Pol K (A 1 R) (g ∘ f)) ∧
  (∀ (ι : Type) (s : Finset ι) (f : ι → α → K), s.card ≤ R → (∀ i ∈ s, Pol K R (f i)) →
    Pol K (A 1 R) (fun a => ∑ i ∈ s, f i a) ∧ Pol K (A 1 R) fun a => ∏ i ∈ s, f i a) ∧
  ∀ (T : FieldRelationFamily K) (f : α → β) S, Pol K R f → Dfn T R S → Dfn T (A 1 R) fun w a => S w (f a)
def DefinabilityTransfer : Prop := ∀ (σ : Type) [Fintype σ] R (S : (σ → ℂ) → Prop), Big R → Fintype.card σ ≤ R → DefinableComplex R S →
  DefinableReal (A 1 R) S ∧ (DefinableValued (A 1 R) fun _ => S) ∧ ∀ τ : ℂ ≃+* ℂ, (∀ z, IsSmallAlgebraicNumber R z → τ z = z) → ∀ x, S x → S (τ ∘ x)
def SmallWitnessOverTheory {K : Type} [Field K] (T : FieldRelationFamily K) : Prop := ForAllBoundedCoordTypes K fun α β _ _ R => ∀ S : T.W → α × β → Prop, Dfn T R S → ∀ w a b, S w (a, b) →
  (∃ b', S w (a, b') ∧ IsRootOfSmallPolynomials K (A 2 R) a b') ∧ ({b' | S w (a, b')}.Countable → IsRootOfSmallPolynomials K (A 2 R) a b ∧ {b' | S w (a, b')}.ncard ≤ A 2 R)
def SmallWitnessComplex : Prop := SmallWitnessOverTheory thC
def SmallWitnessReal : Prop := SmallWitnessOverTheory thR
def DefinableRayBound : Prop := ∀ R, Big R → (∀ S : ℝ → Prop, DefinableReal R S → (∃ᶠ u in atTop, S u) → ∀ u ≥ (A 1 R : ℝ), S u) ∧
  ∀ S : ℝ × ℝ → Prop, DefinableReal R S → ∀ t ≥ (A 1 R : ℝ), (∃ᶠ u in atTop, S (t, u)) → ∀ u ≥ t ^ A 1 R, S (t, u)
def DefinableNonemptyInterior : Prop := ∀ (σ : Type) [Fintype σ] R (S : (σ → ℝ) → Prop), Big R → Fintype.card σ ≤ R → DefinableReal R S →
  (interior {x | S x}).Nonempty → ∃ q : σ → ℚ, (∀ i, IsSmallAlgebraicNumber (A 5 R) (q i)) ∧
    ∀ x, dist x (fun i => (q i : ℝ)) ≤ 1 / A 5 R → S x
def V1 : Prop := ∀ R (S : ValuationSubring ℂ → Unit → Prop), Big R → DefinableValued R S →
  (∀ b, ∃ p : ℕ, p.Prime ∧ b < p ∧ ∃ V : ValuationSubring ℂ, V.valuation p < 1 ∧ S V ()) → HoldsAtPlacesAbove R fun _ V => S V ()
def V2 : Prop := ∀ R (S : ValuationSubring ℂ → ℂ × ℂ → Prop) (V : ValuationSubring ℂ) (c : ℕ), Big R → DefinableValued R S →
  (∀ x y u u', V.valuation u = 1 → V.valuation u' = 1 → S V (x, y) → S V (u * x, u' * y)) →
  (∀ x ∈ V, ∀ y, S V (x, y) → (c.factorial * x) ^ c * y ∈ V) →
  ∀ x ∈ V, ∀ y, S V (x, y) → ((A 1 R).factorial * x) ^ A 1 R * y ∈ V
def DefinableSubspaceSmallBasis : Prop := ∀ (σ : Type) [Fintype σ] R (U : Submodule ℂ (σ → ℂ)), Big R → Fintype.card σ ≤ R → DefinableComplex R (· ∈ U) →
  U = Submodule.span ℂ {x ∈ U | Als ℂ (A 5 R) x}

def HermannBound : Prop := ∀ (k σ μ ν : Type) [Field k] [Fintype σ] [Fintype ν] R (M : Matrix μ ν (MvPolynomial σ k)), Big R →
  Fintype.card σ ≤ R → Fintype.card ν ≤ R → (∀ i j, (M i j).totalDegree ≤ R) →
  (∀ x, M *ᵥ x = 0 → x ∈ Submodule.span (MvPolynomial σ k) {y | M *ᵥ y = 0 ∧ ∀ j, (y j).totalDegree ≤ A 1 R}) ∧
  ∀ x d, (∀ i, ((M *ᵥ x) i).totalDegree ≤ d) → ∃ y, M *ᵥ y = M *ᵥ x ∧ ∀ j, (y j).totalDegree ≤ A 1 R * (d + 1)
def IntegralSystemSolution : Prop := ∀ (σ μ ν : Type) [Fintype σ] [Fintype ν] R (M : Matrix μ ν (MvPolynomial σ ℂ)), Big R →
  Fintype.card σ ≤ R → Fintype.card ν ≤ R → (∀ i j, IsSmallPolynomial R (M i j)) → HoldsAtPlacesAbove (A 3 R) fun _ V => ∀ x,
    (∀ i m, ((M *ᵥ x) i).coeff m ∈ V) → ∃ y, M *ᵥ y = M *ᵥ x ∧ ∀ j m, (y j).coeff m ∈ V
def FibreIdealsAndComponents : Prop := ∀ (α σ : Type) [FiniteCoordinates₂ ℂ α] [Fintype σ] R (S : α × (σ → ℂ) → Prop) a, Big R → cd ℂ α ≤ R → Fintype.card σ ≤ R →
  DefinableComplex R S → let I := vanishingIdeal ℂ {x | S (a, x)}
  I.minimalPrimes.ncard ≤ A 4 R ∧ ∀ q ∈ insert I I.minimalPrimes, q = Ideal.span {f ∈ q | f.totalDegree ≤ A 4 R} ∧
    (Als ℂ R a → q = Ideal.span {f ∈ q | IsSmallPolynomial (A 9 R) f})
def IntegralClosureGenerators : Prop := ∀ (σ L : Type) [Fintype σ] [Field L] [Algebra (MvPolynomial σ ℂ) L] R (η : L)
  (q : Polynomial (MvPolynomial σ ℂ)), Big R → Fintype.card σ ≤ R → Function.Injective (algebraMap (MvPolynomial σ ℂ) L) →
  q.Monic → Irreducible q → q.natDegree ≤ R → (∀ i, (q.coeff i).totalDegree ≤ R) → Polynomial.aeval η q = 0 →
  let N := {g : Fin q.natDegree → MvPolynomial σ ℂ |
    IsIntegral (MvPolynomial σ ℂ) ((∑ i, g i • η ^ (i : ℕ)) / Polynomial.aeval η q.derivative)}
  ∀ g ∈ N, g ∈ Submodule.span (MvPolynomial σ ℂ) {g' ∈ N | ∀ i, (g' i).totalDegree ≤ A 9 R}

end ShimuraEffective.K
