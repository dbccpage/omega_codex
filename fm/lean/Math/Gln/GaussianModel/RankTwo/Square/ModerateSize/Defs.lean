import Gln.GaussianModel.RankTwo.Square.Functions
import Gln.GaussianModel.RankTwo.Square.Interpolation.HeightBoundsCost.TiltedHeights
import Gln.GaussianModel.MaassForms.RichFields.Cancellation
import Gln.GaussianModel.Foundations.Motives.Reductions.Defs

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Graphs Maass Lin.Sub Filter Topology MeasureTheory Set Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {I ι : Type} [Finite ι] {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings]

structure Sized (P : SubField L) (ε H : ℝ) (A : Posn → L.Sub ι) : Prop where
  isFn : Q.IsFn P A
  costs : BoundedAtBothEndsCost P H H A
  continuous : Continuous A
  one_le : 1 ≤ H
  low {t : Posn} : H ≤ exp t.1 → Low P ε (H * exp t.1) (A t)
  dist_le {s t : Posn} : H ≤ exp t.1 → ‖s - t‖ ≤ H⁻¹ → dist (A s) (A t) ≤ ε
  drift_le {t : Posn} : H ≤ exp t.1 → Q.drift H⁻¹ A t ≤ ε

structure Rational (P : SubField L) (l : Filter I) (t : I → ℝ) (A : I → Posn → L.Sub ι) : Prop where
  tendsto : Tendsto t l atTop
  isFn : ∀ᶠ i in l, Q.IsFn P (A i)
  near : ∀ ε > 0, ∀ᶠ i in l, ∃ B, Q.Sized P ε (exp (ε * t i)) B ∧ ∀ σ : Posn, σ.1 ≥ t i → dist (A i σ) (B σ) ≤ ε

def Agrees (ε h t : ℝ) (A B : Posn → L.Sub ι) (x : PrimePlace L) : Prop :=
  ∀ σ : Posn, σ.1 ≥ t → ∀ θ > 0, |σ.1 - log x.1| ≤ h → |log θ| ≤ h → |Q.reductionRankModulo x θ (A σ) (B σ) - Q.taylor θ (σ - x.1.frob) A B| ≤ ε

structure RationalLaws (P : SubField L) (l : Filter I) (t : I → ℝ) : Prop where
  const {ι : Type} [Finite ι] {X : I → L.Sub ι} : (∀ ε > 0, ∀ᶠ i in l, P (X i) ∧ Low P ε (exp (ε * t i)) (X i)) → Q.Rational P l t fun i _ => X i
  fixed {ι : Type} [Finite ι] {P' : SubField L} [ExactField P'] {A : Posn → L.Sub ι} : Θ.field ≤ P' → P' ≤ P → Q.IsFn P' A → Q.Rational P l t fun _ => A
  kernel {F : I → Q.Factor} {ξ : I → Posn} {ℓ h : I → ℝ} : (∀ ε > 0, ∀ᶠ i in l, ℓ i ∈ Ioc 0 1 ∧ 0 < h i ∧
    (F i).width + (F i).width⁻¹ + exp |(ξ i).1| + (ℓ i)⁻¹ + h i + (h i)⁻¹ ≤ exp (ε * t i)) → Q.Rational P l t fun i σ => (F i).K (strip (σ + ξ i) (ℓ i) (h i))
  values {ι : Type} [Finite ι] {F : I → Q.Factor} {ℓ h : I → ℝ} {U : I → L.Sub ι} (c : ∀ i, Cancel (F i).sites ⊥ ((F i).T (ℓ i * h i))) :
    (∀ ε > 0, ∀ᶠ i in l, (c i).In (constants L).toClass ∧ P (U i) ∧ Bdl (U i) ∧ On (c i).newᶜ (U i) ∧ ℓ i ∈ Ioc 0 1 ∧ 0 < h i ∧ ℓ i * h i ≤ (F i).width ∧
      ht (U i) + (F i).width + (ℓ i)⁻¹ + (h i)⁻¹ ≤ exp (ε * t i)) → Q.Rational P l t fun i σ => (c i).down (U i ⊔ ((F i).K (strip σ (ℓ i) (h i))).pow ι)
  inf {ι : Type} [Finite ι] {A B : I → Posn → L.Sub ι} : Q.Rational P l t A → Q.Rational P l t B → Q.Rational P l t fun i σ => A i σ ⊓ B i σ
  map {ι κ : Type} [Finite ι] [Finite κ] {A : I → Posn → L.Sub ι} (f : Mat ι κ) : Q.Rational P l t A → Q.Rational P l t fun i σ => (A i σ).map f
  comap {ι κ : Type} [Finite ι] [Finite κ] {A : I → Posn → L.Sub ι} (f : Mat κ ι) : Q.Rational P l t A → Q.Rational P l t fun i σ => (A i σ).comap f
  copy {ι : Type} [Finite ι] {A : I → Posn → L.Sub ι} (g : I → Equiv.Perm Site) : Q.Rational P l t A → Q.Rational P l t fun i σ => perm (g i) (A i σ)
  generic {ι : Type} [Finite ι] {A B : I → Posn → L.Sub ι} : Q.Rational P l t A → Q.Rational P l t B →
    ∀ ε > 0, ∀ᶠ i in l, ∀ σ : Posn, σ.1 ≥ t i → |exc (A i σ) (B i σ) - genericExcess (A i) (B i)| ≤ ε
  exists_loss {ι : Type} [Finite ι] {A B : I → Posn → L.Sub ι} : Q.Rational P l t A → Q.Rational P l t B → ∀ ε > 0, ∃ δ > 0, ∀ᶠ i in l,
    ∃ loss : L.Place → ℝ, 0 ≤ loss ∧ Integrable loss ∧ ∫ v, loss v ≤ exp (ε * t i) ∧
      ∀ᵐ v, Motives.RegularPlace v → ∀ p, loss v < Q.unit (p, v) → Q.Agrees ε (δ * t i) (t i) (A i) (B i) (p, v)
  reduced {ι : Type} [Finite ι] {A B : I → Posn → L.Sub ι} : Q.Rational P l t A → Q.Rational P l t B → ∀ ε > 0, ∃ δ > 0, ∀ᶠ i in l,
    ∀ s ≥ t i / 2, window Θ.primes 1 s {x | ¬Q.Agrees ε (δ * t i) (t i) (A i) (B i) x} ≤ .ofReal ε

class Rationals : Prop where
  out {I : Type} {P : SubField L} {l : Filter I} {t : I → ℝ} : Θ.field ≤ P → Tendsto t l atTop → Q.RationalLaws P l t
  jets_le {ι : Type} [Finite ι] {P ε η H} {t : Posn} {ℓ h} {A : Posn → L.Sub ι} {F : Q.Factor} {U} : Q.Sized P ε H A → (∀ t, On F.sitesᶜ (A t)) → Bdl U →
    F.Follows η U A → H ≤ exp t.1 → ℓ ∈ Ioc 0 (volOf H⁻¹) → h ∈ Ioc 0 H⁻¹ → 2 ≤ H → F.jets (strip t ℓ h) U (A t) ≤ η + 2 * ε

structure Probe (ι : Type) [Finite ι] where
  {κ μ ν : Type}
  [finite : Finite κ]
  [finite' : Finite μ]
  [finite'' : Finite ν]
  B : Posn → L.Sub μ
  isFn : Q.IsFn ⊤ B
  f : Mat (κ × ι ⊕ μ) ν

attribute [instance] Probe.finite Probe.finite' Probe.finite''

variable {Q} in
def Probe.value (T : Q.Probe ι) (θ : ℝ) (ξ : Posn) (A : Posn → L.Sub ι) : ℝ := Q.taylor θ ξ (fun t => ((A t).right T.κ).prod (T.B t)) fun _ => ker T.f

class Smoothing : Prop where
  out {ι α : Type} [Finite ι] [Finite α] (T : α → Q.Probe ι) : ∀ ε > 0, ∃ C : ℕ, ∀ H ≥ (2 : ℝ), ∃ ℓ ∈ Icc (H ^ C)⁻¹ (volOf H⁻¹),
    ∀ (P : SubField L) (A : Posn → L.Sub ι) (S : Set Site), Θ.field ≤ P → Q.IsFn P A → BoundedAtBothEndsCost P H H A → S.Countable → (∀ t, On Sᶜ (A t)) →
      ∃ V : Posn → L.Sub ι, (∀ t, P (V t) ∧ On Sᶜ (V t)) ∧ (∀ η ∈ Ioc 0 1, Q.Sized P η ((H / η) ^ C) V) ∧
        ∀ a (ξ : Posn), exp |ξ.1| ≤ H → ∀ θ ∈ Icc H⁻¹ H, |(T a).value θ ξ V - (∫ σ in boxAt ξ ℓ, (T a).value θ σ A) / ℓ| ≤ ε

end RankTwoForms.Square
