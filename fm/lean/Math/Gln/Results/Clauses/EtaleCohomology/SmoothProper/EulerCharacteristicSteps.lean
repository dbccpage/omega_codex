import Gln.Results.Clauses.EtaleCohomology.Mixed.DevissageStatement
import Gln.Results.Clauses.EtaleCohomology.Mixed.ExcisionStatement

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry Function Filter MainClauses.ArithmeticGeometry.Mixed

namespace MainClauses.ArithmeticGeometry.Proper

def euler {G K : Type} [Field K] (A : ℕ → OperatorSpace G K) (n : ℕ) (g : G) : K := ∑ i ∈ Finset.range n, (-1) ^ i * LinearMap.trace K (A i).V ((A i).act g)

def St_Additive : Prop := ∀ (G K : Type) [Field K] (A B C : ℕ → OperatorSpace G K) [∀ m, Module.Finite K (A m).V] [∀ m, Module.Finite K (B m).V] [∀ m, Module.Finite K (C m).V]
  (a : ∀ m, (A m).V →ₗ[K] (B m).V) (b : ∀ m, (B m).V →ₗ[K] (C m).V) (δ : ∀ m, (C m).V →ₗ[K] (A (m + 1)).V), Injective (a 0) →
  (∀ m, OperatorSpace.IsMap _ _ (a m) ∧ OperatorSpace.IsMap _ _ (b m) ∧ OperatorSpace.IsMap _ _ (δ m) ∧ Exact (a m) (b m) ∧ Exact (b m) (δ m) ∧ Exact (δ m) (a (m + 1))) →
  ∀ n, Subsingleton (A n).V → ∀ g, euler B n g = euler A n g + euler C n g

def St_Euler : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] {X : Scheme.{0}} (f : X ⟶ Spec (.of k)), IsProper f → ∃ L : List (Variety k × ℤ),
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∀ᶠ n in atTop, ∀ g, euler (cohomology f ℓ) n g = (L.map fun t => (t.2 : ℚ_[ℓ]) * euler (cohomology t.1.g ℓ) n g).sum

def St_Separate : Prop := ∀ (q : ℝ) (n : ℕ) (A B : ℕ → Multiset ℂ), 1 < q → (∀ i < n, ∀ α ∈ A i + B i, ‖α‖ ^ 2 = q ^ i) →
  (∀ e : ℕ, ∑ i ∈ Finset.range n, (-1) ^ i * ((A i).map (· ^ e)).sum = ∑ i ∈ Finset.range n, (-1) ^ i * ((B i).map (· ^ e)).sum) → ∀ i < n, A i = B i

end MainClauses.ArithmeticGeometry.Proper
