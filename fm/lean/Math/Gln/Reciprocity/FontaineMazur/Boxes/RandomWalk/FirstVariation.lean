import Gln.Reciprocity.FontaineMazur.Boxes.FrobeniusModel

noncomputable section

open Real MeasureTheory FontaineMazurTheory.Traces
open scoped BigOperators

namespace FontaineMazurTheory.Boxes

variable {Γ : Type} [Group Γ] {Ω : Type} [Finite Ω] [Nonempty Ω] {W : FrobeniusSetting Γ}

def HasMeanGain (f : ℕ → ℝ → ℝ) (X ε G : ℝ) : Prop :=
  ∃ g : ℕ → ℝ → ℝ, (∀ p, IntegrableOn (g p) (Set.Ico 0 1)) ∧ (∀ p, ∫ u in Set.Ico 0 1, g p u = G) ∧
    ∀ y, X ≤ exp y → ∑ p ∈ window 1 (exp y), log p / p * |f p y - g p (log p - y)| ≤ ε

def FrobModel.localTerm (S : FrobModel Γ) (sheets : Finset Γ) (z : ℝ → Γ → S.Point Ω) (b X : ℝ) (p : ℕ)
    (x : Γ → S.Point Ω) : ℝ :=
  𝔼 γ ∈ sheets, 𝔼 v : S.Place p, (S.atDepth v (b * X / p)).pair (S.centre z b X γ) (x (γ⁻¹ * S.frob v))

def FrobModel.primeGain (S : FrobModel Γ) (sheets : Finset Γ) (z z' : ℝ → Γ → S.Point Ω) (b : ℝ) (p : ℕ)
    (y : ℝ) : ℝ :=
  S.localTerm sheets z b (exp y) p (z' (log p - y)) - S.localTerm sheets z b (exp y) p (z (log p - y))

def FrobeniusSetting.Stage.HasVariation (S : W.Stage) : Prop :=
  ∃ sheets : Finset Γ, sheets.Nonempty ∧
    ∀ {Ω : Type} [Finite Ω] [Nonempty Ω] {z z' : ℝ → Γ → S.Point Ω} {Λ b : ℝ},
    IsMarking S.toPoints S.level Λ Λ z → IsMarking S.toPoints S.level Λ Λ z' → 0 < b →
    ∃ G, HasMeanGain (S.primeGain sheets z z' b) (Λ ^ W.exponent) Λ⁻¹ G

end FontaineMazurTheory.Boxes
