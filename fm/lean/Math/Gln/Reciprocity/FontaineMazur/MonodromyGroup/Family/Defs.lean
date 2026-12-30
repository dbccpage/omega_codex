import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Contact
import Gln.Reciprocity.FontaineMazur.Ground.Copies
import Gln.Reciprocity.FontaineMazur.Primes.Density

noncomputable section

open Filter Real Set MetricLattice

namespace FontaineMazurTheory.Monodromy

variable {Λ : DepthSpace} {E : Bundle Λ} (P : PrimeDepths Λ) {ι : Type*}

def relAt (p : ℕ) (t : ℝ) (S T : E.Sub) : ℝ := lengthMod (t • P p) S T / (t * log p)

def distAt (p : ℕ) (t : ℝ) (S T : E.Sub) : ℝ := relAt P p t S T + relAt P p t T S

def NearHeight (S : E.Sub) (ε h : ℝ) : Prop := ∃ T : E.Sub, dist T S ≤ ε ∧ T.DegGE (-h)

class IsRange (l : Filter ℝ) : Prop where
  eq : l = ⊤ ∨ l = atTop

instance : IsRange ⊤ := ⟨.inl rfl⟩

instance : IsRange atTop := ⟨.inr rfl⟩

def HasShare (Q : Set ℕ) (s : ℝ) : Prop :=
  ∀ w > (0 : ℝ), ∀ᶠ x in atTop, s * w ≤ ∑ p ∈ Primes.between (exp x) (exp (x + w)), log p / p * Q.indicator 1 p

class IsThick (𝓠 : Filter ℕ) : Prop where
  exists_share : ∀ Q ∈ 𝓠, ∃ s > (0 : ℝ), HasShare Q s

structure InvariantAt (Q : Set ℕ) (ε θ : ℝ) (A : ℝ → E.Sub) (u : ℝ) : Prop where
  dist_le : ∀ v ∈ Icc u (u + θ), dist (A u) (A v) ≤ ε
  height : NearHeight (A u) ε (exp u / θ)
  distAt_le : ∀ p ∈ Q, θ⁻¹ ≤ p → distAt P p (θ * exp u) (A u) (A (u + log p)) ≤ ε

def Invariant (l : Filter ℝ) (Q : Set ℕ) (ε : ℝ) (A : ℝ → E.Sub) : Prop :=
  ∃ θ > (0 : ℝ), ∀ᶠ u in l, InvariantAt P Q ε θ A u

def Fine (l : Filter ℝ) (𝓠 : Filter ℕ) (F : Filter ι) (A : ι → ℝ → E.Sub) : Prop :=
  ∀ ε > (0 : ℝ), ∃ Q ∈ 𝓠, ∀ᶠ i in F, Invariant P l Q ε (A i)

def Algebraic (l : Filter ℝ) (𝓠 : Filter ℕ) (A : ℝ → E.Sub) : Prop := ∀ ε > (0 : ℝ), ∃ Q ∈ 𝓠, Invariant P l Q ε A

abbrev Rational (l : Filter ℝ) (A : ℝ → E.Sub) : Prop := Algebraic P l ⊤ A

abbrev Tame (l : Filter ℝ) (A : ℝ → E.Sub) : Prop := Algebraic P l ⊥ A

def primeMean (x a L : ℝ) (f : ℕ → ℝ → ℝ) : ℝ :=
  (∑ p ∈ Primes.between (exp (x - (a + L))) (exp (x - a)), log p / p * f p (x - log p)) / L

end FontaineMazurTheory.Monodromy
