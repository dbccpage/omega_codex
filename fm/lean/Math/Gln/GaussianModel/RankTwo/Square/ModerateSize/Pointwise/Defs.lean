import Gln.GaussianModel.RankTwo.Square.ModerateSize.RegularPlaces

namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Integers Lin.Sub Filter MeasureTheory Set Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings]

class Pointwise where
  Spanned {ι : Type} [Finite ι] (H ε : ℝ) (A : Posn → L.Sub ι) : Prop
  most {ι : Type} [Finite ι] {A : Posn → L.Sub ι} {H : ℝ} : Q.IsFn₂ A → BoundedAtBothEndsCost Θ.field H H A → Nat.card ι + 2 ≤ H →
    volume {σ : Posn | σ.1 ∈ Icc 0 1 ∧ ¬Spanned H H⁻¹ (scale Θ (-σ) 0 A)} ≤ .ofReal H⁻¹
  const {ι : Type} [Finite ι] (X : L.Sub ι) {ε} : 0 < ε → ∀ᶠ H in atTop, Spanned H ε fun _ => X
  fixed {ι : Type} [Finite ι] {A : Posn → L.Sub ι} {ε} : Q.IsFn₂ A → 0 < ε → ∀ᶠ H in atTop, Spanned H ε A
  isFn {ι : Type} [Finite ι] {A : Posn → L.Sub ι} {H ε} : Spanned H ε A → Q.IsFn ⊤ A
  mono {ι : Type} [Finite ι] {A : Posn → L.Sub ι} {H ε η} : Spanned H ε A → ε ≤ η → Spanned H η A
  prod {ι κ : Type} [Finite ι] [Finite κ] {A : Posn → L.Sub ι} {B : Posn → L.Sub κ} {H ε η} :
    Spanned H ε A → Spanned H η B → Spanned H (ε + η) fun t => (A t).prod (B t)
  reindex {ι κ : Type} [Finite ι] [Finite κ] {A : Posn → L.Sub ι} {H ε} (e : ι ≃ κ) : Spanned H ε A → Spanned H ε fun t => (A t).reindex e
  copy {ι : Type} [Finite ι] {A : Posn → L.Sub ι} {H ε} (g) : Spanned H ε A → Spanned H ε fun t => perm g (A t)
  near {ι : Type} [Finite ι] {A B : Posn → L.Sub ι} {H ε δ} :
    Spanned H ε A → Q.IsFn ⊤ B → (∀ᶠ t in cocompact Posn, dist (A t) (B t) ≤ δ) → Spanned H (ε + δ) B
  save : ∃ C : ℕ, ∀ {ι κ : Type} [Finite ι] [Finite κ] {A : Posn → L.Sub ι} {H ε θ : ℝ} (f : Mat ι κ), Spanned H ε A → Nat.card ι + 2 ≤ H → H⁻¹ ≤ ε →
    (∀ s t : Posn, H ≤ exp t.1 → ‖s - t‖ ≤ exp (-H) → dist (A s) (A t) ≤ ε) → θ ∈ Icc H⁻¹ H → Q.Save (H ^ C) fun x => H ≤ x.1 →
      |Q.reductionRankModulo x θ (A x.1.frob) (ker f) - Q.taylor θ 0 A fun _ => ker f| ≤ 25 * ε + 2 * Q.drift H⁻¹ A x.1.frob

end RankTwoForms.Square
