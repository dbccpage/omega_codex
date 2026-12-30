import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.Defs

noncomputable section
namespace ShtukaTheory.Abelian.Vectors
open Matrix Polynomial Filter

variable {ℓ : ℕ} [Fact ℓ.Prime]

def Scalar {ι : Type} [Fintype ι] [DecidableEq ι] (Ψ : Matrix ι ι ℤ) (s : Matrix ι ι ℤ_[ℓ]) : Prop :=
  ∃ (c : ℤ_[ℓ]) (q : ℤ_[ℓ][X]), c ≠ 0 ∧ c • s = aeval (intMat ℤ_[ℓ] Ψ) q

def Factors {h : ℕ} {c₀ : ℝ} (H : Order.Frames h c₀) (X : Family ℓ (8 * h)) : Prop :=
  ∀ (I : Index) (w : I → Weil h c₀) (v : I → AbsoluteValue Qbar ℝ) (e : Qbar →+* ℂ) (x : I → Fin X.m → Qbar)
    (f : I → Matrix (HomologyBasisIndex (8 * h)) (HomologyBasisIndex (8 * h)) ℤ), I.Moderate (fun i => (w i).p) →
    (∀ i, X.IsLift (H.D (w i)) (v i) e (x i) (f i)) →
    (∃ c, I.Moderate c ∧ ∀ᶠ i in I.𝒰, ∀ a, ‖a‖ ≤ c i * ‖X.period (e ∘ x i) (intMat ℝ (f i) *ᵥ a)‖ ∧
      ‖X.period (e ∘ x i) (intMat ℝ (f i) *ᵥ a)‖ ≤ c i * ‖a‖) ∧
    ∀ σ : I → GalQ, (∀ᶠ i in I.𝒰, ∀ a : Qbar, aeval a (w i).P = 0 → σ i a = a) →
    ∃ (J : ℕ) (s s' u u' : Fin J → I → Matrix (HomologyBasisIndex (8 * h)) (HomologyBasisIndex (8 * h)) ℤ_[ℓ]) (c : I → ℝ), I.Moderate c ∧ ∀ᶠ i in I.𝒰,
      let B := X.betti (x i) e * intMat ℤ_[ℓ] (f i)
      ∑ j, s j i * s' j i = 1 ∧ ∀ j, Scalar (H.D (w i)).F (s j i) ∧ Scalar (H.D (w i)).F (s' j i) ∧
        X.IsHomAt X (σ i ∘ x i) (x i) e (c i) (u j i) ∧ u j i * X.gal (σ i) (x i) * B = B * s j i ∧
        X.IsHomAt X (x i) (σ i ∘ x i) e (c i) (u' j i) ∧ u' j i * B = X.gal (σ i) (x i) * B * s' j i

end ShtukaTheory.Abelian.Vectors
