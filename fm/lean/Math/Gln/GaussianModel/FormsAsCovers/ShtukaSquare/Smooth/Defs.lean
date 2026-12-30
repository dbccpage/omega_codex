import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.LowerBound
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Filtration
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Ranks
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.FiniteRank

noncomputable section
namespace FormsAsCovers.Blur.Diagonal
open Grand GaussianFoundations GaussianFoundations.Laurent Filter Image
open Grand.Variety (ev od)
open scoped ENNReal

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] (S : Square L n)

def _root_.FormsAsCovers.Blur.Image.Gens.at {R : Type} (D : ℝ × ℝ) (F : Set R) : Gens R := Prod.mk D '' F

namespace Square

abbrev space₂ : Space₂ S.sec := ⟨S.Λ, S.G, S.Amb, S.Γ, S.smul_mem, S.finite⟩

def rels (A : Set (Label n)) : Gens S.R := {p | p.2 ∈ S.eqns A 1 p.1}

def colength (A : Set (Label n)) (D : ℝ × ℝ) : ℝ≥0∞ := S.space₂.excess {(0, 1)} (S.rels A) D

def IsPure : Prop := ∀ ⦃E σ⦄, S.IsDenom E σ → ∀ A D, S.space₂.excess {(E, σ)} (S.rels A) (E + D) = S.colength A D

variable (K : Space₂ S.sec)

def IsLeast : Prop := ∀ ⦃𝔞 𝔟 : Gens S.R⦄ ⦃D : ℝ × ℝ⦄ ⦃b : ℝ⦄, 𝔞 ⊆ .all S.sec → 𝔟 ⊆ .all S.sec → 0 < b → (∀ p ∈ 𝔞, p.1.2 + b ≤ D.2) →
  .ofReal (b ^ S.d) * K.excess 𝔞 𝔟 D ≤ S.space₂.excess 𝔞 𝔟 D

def HasThinLayers (A : Set (Label n)) : Prop := ∀ ε > (0 : ℝ), ∃ D₀ ≥ (0 : ℝ × ℝ), ∀ N : ℕ, ∃ ε' > 0, ∀ δ > (0 : ℝ), ∀ θ ≥ (0 : ℝ), θ + δ ≤ 1 →
  ∀ (D : ℝ × ℝ) (X : Fin N → Set S.R), (∀ i, X i ⊆ S.sec D ∧ X i ⊆ .range od ∧ S.IsSlight A δ ε' (X i)) → ∀ᶠ T in atTop,
    K.excess ((Gens.at (θ • D₀) (ev '' S.eqns A θ (θ • D₀))).mul (.at D (⋃ i, X i)))
      (Gens.at ((θ + δ) • D₀) (ev '' S.eqns A (θ + δ) ((θ + δ) • D₀)) ∪ S.rels A) T ≤ .ofReal (ε * δ)

end Square
end FormsAsCovers.Blur.Diagonal
