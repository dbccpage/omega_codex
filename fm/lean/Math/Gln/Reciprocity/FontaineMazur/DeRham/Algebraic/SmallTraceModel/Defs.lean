import Gln.Reciprocity.FontaineMazur.Traces.Size.TraceField

noncomputable section

open MvPolynomial FontaineMazurTheory.Traces FontaineMazurTheory.Traces.Size

namespace FontaineMazurTheory.DeRham.Algebraic

abbrev Poly (d : ℕ) := MvPolynomial (Fin (d + 1)) ℤ

structure FreeOrder (ℓ d : ℕ) [Fact ℓ.Prime] where
  ι : Type
  [fintype : Fintype ι]
  [decidableEq : DecidableEq ι]
  one : ι
  θ : Poly d →+* ℤ_[ℓ]
  e : ι → ℤ_[ℓ]
  e_one : e one = 1
  independent : ∀ v : ι → Poly d, ∑ i, θ (v i) * e i = 0 → v = 0
  exists_mul : ∀ i j, ∃ v : ι → Poly d, ∑ k, θ (v k) * e k = e i * e j

namespace FreeOrder

attribute [instance] fintype decidableEq

variable {ℓ d : ℕ} [Fact ℓ.Prime] (O : FreeOrder ℓ d)

instance : Nonempty O.ι := ⟨O.one⟩

abbrev order : Size.Order ℤ_[ℓ] := ⟨Fin (d + 1), O.ι, O.θ, O.e, O.independent, O.exists_mul⟩

def IsFraction (a : ℤ_[ℓ]) (H : ℕ) : Prop := ∃ y : Poly d, y ≠ 0 ∧ Bounded y H H ∧ O.order.Holds (O.θ y * a) H H

def IsNearFraction (a : ℤ_[ℓ]) (k H : ℕ) : Prop := ∃ b, O.IsFraction b H ∧ (ℓ : ℤ_[ℓ]) ^ k ∣ a - b

end FreeOrder

structure Stage (R : Rep) (d ω : ℕ) extends FreeOrder R.ℓ d where
  S : ℕ
  L : ℕ
  large : ω + 2 ≤ S
  pow_le : S ^ ω ≤ L
  le_pow : L ^ ω ≤ 2 ^ S
  card_le : Fintype.card ι ≤ S
  holds_mul : ∀ i j, toFreeOrder.order.Holds (e i * e j) S S
  free : ∀ {x}, toFreeOrder.order.Holds x (S ^ ω) (S ^ ω) → (R.ℓ : ℤ_[R.ℓ]) ^ L ∣ x → x = 0
  frob : ℕ → Matrix (Fin R.r) (Fin R.r) ℤ_[R.ℓ]
  isFraction : ∀ {q j}, R.Good q → q ≤ L ^ ω → 1 ≤ j → toFreeOrder.IsFraction (frob q ^ j).trace (S * j)
  near : ∀ {q j}, R.Good q → q ≤ L ^ ω → 1 ≤ j → (R.ℓ : ℤ_[R.ℓ]) ^ L ^ ω ∣ R.trace q j - (frob q ^ j).trace
  inverse : ∀ {q}, R.Good q → q ≤ L ^ ω → toFreeOrder.IsNearFraction (R.ρ (R.frob q)⁻¹).trace (L ^ ω) S

end FontaineMazurTheory.DeRham.Algebraic
