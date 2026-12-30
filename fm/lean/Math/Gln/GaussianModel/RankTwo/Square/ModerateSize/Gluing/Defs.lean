import Gln.GaussianModel.RankTwo.Square.ModerateSize.Defs

namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Filter Set Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings]

class Gluing : Prop where
  glue {I ι : Type} [Finite ι] {P l} {t d : I → ℝ} {A : I → Posn → L.Sub ι} : Θ.field ≤ P → Q.Rational P l t A →
    (∀ ε > 0, ∀ᶠ i in l, d i ≤ exp (ε * t i)) → ∃ B, Q.Rational P l t B ∧ (∀ i, Q.IsFn P (B i) ∧ ∀ σ, P (B i σ)) ∧
      ∀ ε > 0, ∀ᶠ i in l, ∀ s ≥ t i, window Θ.primes 1 s {x | ∃ σ : Posn, σ.1 - log x.1 ∈ Icc 0 2 ∧
        ε < Q.reductionRankModulo x (d i) (B i σ) (A i x.1.frob) + Q.reductionRankModulo x (d i) (A i x.1.frob) (B i σ)} ≤ .ofReal ε
  shift {I ι : Type} [Finite ι] {P l} {t : I → ℝ} {ξ : I → Posn} {A : I → Posn → L.Sub ι} {c} : Q.Rational P l t A → (∀ᶠ i in l, (ξ i).1 ∈ Icc 0 c) →
    Q.Rational P l t fun i σ => A i (σ + ξ i)
  diagonal {I ι : Type} [Finite ι] {P l} {t : I → ℝ} {A : ℕ → I → Posn → L.Sub ι} {p : ℕ → I → Prop} : (∀ k, Q.Rational P l t (A k)) →
    (∀ k, ∀ᶠ i in l, p k i) → ∃ k, Tendsto k l atTop ∧ (∀ᶠ i in l, p (k i) i) ∧ Q.Rational P l t fun i => A (k i) i

end RankTwoForms.Square
