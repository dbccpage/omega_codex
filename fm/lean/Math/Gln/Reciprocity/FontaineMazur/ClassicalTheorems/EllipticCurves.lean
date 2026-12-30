import Mathlib

noncomputable section

open WeierstrassCurve NumberField Matrix
open scoped Classical

namespace FontaineMazurTheory.Inputs

abbrev Points (W : WeierstrassCurve ℤ) (L : Type) [Field L] [CharZero L] : Type :=
  Affine.Point ((W.map (Int.castRingHom ℚ)).toAffine.baseChange L)

def mapPoints (W : WeierstrassCurve ℤ) {L L' : Type} [Field L] [CharZero L] [Field L'] [CharZero L']
    (f : L →+* L') : Points W L →+ Points W L' := Affine.Point.map f.toRatAlgHom

structure IsTateBasis {ℓ : ℕ} [Fact ℓ.Prime] {M : Type} [AddCommGroup M] (b : ℕ → (Fin 2 → ℤ_[ℓ]) →+ M) : Prop where
  succ : ∀ n v, ℓ • b (n + 1) v = b n v
  eq_zero : ∀ n v, b n v = 0 ↔ ∀ i, (v i).toZModPow n = 0

def GoodReduction (Ω : Type) [Field Ω] [CharZero Ω] : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (ℓ : ℕ) [Fact ℓ.Prime] (b : ℕ → (Fin 2 → ℤ_[ℓ]) →+ Points W Ω), IsTateBasis b →
    ∀ (σ : Gal(Ω/ℚ)) (A : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]),
    (∀ n v, mapPoints W (σ : Ω →+* Ω) (b n v) = b n (A *ᵥ v)) →
    ∀ p : ℕ, p.Prime → p ≠ ℓ → ¬(p : ℤ) ∣ W.Δ → ∀ 𝔓 : Ideal (𝓞 Ω), 𝔓.IsMaximal → (p : 𝓞 Ω) ∈ 𝔓 →
      ((∀ x : 𝓞 Ω, σ • x - x ∈ 𝔓) → A = 1) ∧
      ((∀ x : 𝓞 Ω, σ • x - x ^ p ∈ 𝔓) →
        A.trace = p + 1 - Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point ∧ A.det = p)

class EllipticCurves : Prop where
  card_torsion : ∀ (W : WeierstrassCurve ℤ) (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (n : ℕ),
    W.Δ ≠ 0 → n ≠ 0 → Nat.card {P : Points W L // n • P = 0} = n ^ 2
  goodReduction : GoodReduction (AlgebraicClosure ℚ)
  uniformisation : ∀ (W : WeierstrassCurve ℤ) (q : ℕ) [Fact q.Prime], W.Δ ≠ 0 → (q : ℤ) ∣ W.Δ → ¬(q : ℤ) ∣ W.c₄ →
    IsSquare (-(W.c₄ * W.c₆) : ℚ_[q]) →
    ∃ (a : ℚ_[q]) (φ : PadicAlgCl q → Points W (PadicAlgCl q)), a ≠ 0 ∧ ‖a‖ < 1 ∧
      (∀ u ≠ 0, ∀ v ≠ 0, φ (u * v) = φ u + φ v) ∧
      (∀ u ≠ 0, φ u = 0 ↔ ∃ m : ℤ, u = algebraMap _ _ a ^ m) ∧
      ∀ g : Gal(PadicAlgCl q/ℚ_[q]), ∀ u ≠ 0, mapPoints W (g : PadicAlgCl q →+* PadicAlgCl q) (φ u) = φ (g u)

end FontaineMazurTheory.Inputs
