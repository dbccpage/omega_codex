import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Statements
import Gln.Results.Clauses.AbelianVarieties.Statements.AlgebraicSteps

namespace AbelianMotives.ClassicalResults₂
open Polynomial
open ShtukaTheory.Abelian (HomologyBasisIndex Qbar IsPrimeOver)

variable {ℓ : ℕ} [Fact ℓ.Prime] {d : ℕ}

def MasserWustholz (W : VersalFamily.Witness ℓ d) : Prop := ∀ g, 0 < g → ∃ C : ℕ,
  ∀ (K : IntermediateField ℚ Qbar) [FiniteDimensional ℚ K] (x), (W.family g).IsPointOfBase x → (∀ i, x i ∈ K) →
    ∃ b : ℕ, 0 < b ∧ b ≤ C * (Module.finrank ℚ K * ShtukaTheory.Abelian.height x) ^ C ∧ ∀ (j : ℕ) (u : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]),
      (∀ σ ∈ K.fixingSubgroup, ∃ w, (W.family g).gal σ x * u - u * (W.family g).gal σ x = ℓ ^ j • w) →
      ∃ w, ∀ σ ∈ K.fixingSubgroup, Commute ((W.family g).gal σ x) (b • u + ℓ ^ j • w)

def CanonicalLifts (W : VersalFamily.Witness ℓ d) : Prop := ∃ bound : ℕ → ℕ → ℝ,
  (∀ (g : ℕ) {ε : ℝ}, 0 < ε → ∀ᶠ p : ℕ in Filter.atTop, bound g p ≤ (p : ℝ) ^ ε) ∧
    ∀ {p v P} (e : Qbar →+* ℂ), IsPrimeOver p v → ShtukaTheory.Abelian.Ordinary p P →
      ∃ j : ℝ[X], P.map (Int.castRingHom ℝ) ∣ j ^ 2 + 1 ∧ ∀ g, 0 < g → (W.family g).p₀ ≤ p →
        ∀ D : ShtukaTheory.Abelian.DeligneModule g p P j, ∃ x f, (W.family g).IsLift D v e x f ∧ ShtukaTheory.Abelian.height x ≤ bound g p

theorem VersalFamily.Left.masserWustholz' {W : VersalFamily.Witness ℓ d} (h : VersalFamily.Left W) : MasserWustholz W := h.masserWustholz

theorem VersalFamily.Left.canonicalLifts {W : VersalFamily.Witness ℓ d} (h : VersalFamily.Left W) : CanonicalLifts W := h.lifts

structure Known₂ : Prop where
  faltings : MainClauses.AbelianCuspForms.Faltings
  masserWustholz (W : VersalFamily.Witness 2 3) : MasserWustholz W
  lifts (W : VersalFamily.Witness 2 3) : CanonicalLifts W

structure Known₂' : Prop where
  faltings : MainClauses.AbelianCuspForms.Faltings
  witness : ∃ W : VersalFamily.Witness 2 3, MasserWustholz W ∧ CanonicalLifts W

theorem Known₂.one (K : Known₂) (h : Nonempty (VersalFamily.Witness 2 3)) : Known₂' :=
  ⟨K.faltings, h.some, K.masserWustholz _, K.lifts _⟩

end AbelianMotives.ClassicalResults₂
