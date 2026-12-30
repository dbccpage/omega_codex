import Gln.GaussianModel.MaassForms.RichFields.Subfield
import Gln.GaussianModel.RankTwo.Arithmetic.Stepanov.Defs
import Gln.GaussianModel.RankTwo.Algebraicity.Defs

noncomputable section
namespace RankTwoForms.Arithmetic.Legs
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Integers Maass Filter Topology MeasureTheory Real

variable (Λ : Legs) {L : Lin} [World L]

variable (L) in
def far : SubField (FieldUltrapower Λ.𝒰 L) := sInf {F | ∀ (ι : Type) [Finite ι] (Z : ℕ → L.Sub ι), Λ.IsFar Z → F (ulim Λ.𝒰 Z)}

variable [Sheaves L] [Places L] {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings] (P : SubField L)

def rational : SubField (FieldUltrapower Λ.𝒰 L) :=
  sInf {F | ∀ (ι : Type) [Finite ι] (A : ℕ → Posn → L.Sub ι), Q.Rational P Λ.𝒰 (fun n => (Λ.σ n).1) A → F (ulim Λ.𝒰 fun n => A n (posn (Λ.σ n)))}

def base : SubField (FieldUltrapower Λ.𝒰 L) := Λ.rational Q P ⊓ Λ.far L

def toFar : SitedFieldEmbedding (Λ.base Q P).lin (Λ.far L).lin := SubField.inclusion inf_le_right

def HasMeasureBoundedBelow {X : Type} [MeasurableSpace X] (μ : ℕ → Measure X) (𝒱 : Ultrafilter (ℕ × X)) : Prop :=
  ∀ G ∈ 𝒱, ∃ c > 0, ∀ᶠ n in Λ.𝒰, c ≤ μ n {x | (n, x) ∈ G}

structure Reduction (𝒱 : Ultrafilter (ℕ × PrimePlace L)) where
  Ω : Lin
  [tensor : Tensor Ω]
  [complete : Complete Ω]
  [rich : IsRich Ω]
  red : Point (FieldUltrapower Λ.𝒰 L) Ω
  point : Point (FieldUltrapower 𝒱 L) Ω
  isReduction : Remote.IsReduction (·.2.2) (fun y => Λ.D y.1 * Q.unit y.2) (𝓝[>] 0) point
  reduction_ultralimit {ι : Type} [Finite ι] (X : ℕ → L.Sub ι) : red (ulim Λ.𝒰 X) = point (ulim 𝒱 fun y => X y.1)
  far : SitedFieldEmbedding (Λ.far L).lin Ω
  far_eq {ι : Type} [Finite ι] (Z : (Λ.far L).lin.Sub ι) : far Z = red ((Λ.far L).incl Z)

attribute [instance] Reduction.tensor Reduction.complete Reduction.rich

structure Residue (𝒱 : Ultrafilter (ℕ × PrimePlace L)) extends Λ.Reduction Q 𝒱 where
  near : SubField Ω
  near_iff {ι : Type} [Finite ι] {Y : Ω.Sub ι} : near Y ↔ Y ∈ closure ((red ·) '' {X | Λ.rational Q P X})
  near_isRich : near.Rich
  averaged {Y} : Λ.rational Q P Y → Algebraicity₂.Averaged (Λ.toFar Q P) far (red Y)

class Residues : Prop where
  out (Λ : Legs) {P : SubField L} {ℓ 𝒱} {t : ℕ → ℝ} : Θ.field ≤ P → Λ.HasMeasureBoundedBelow (fun n => window Θ.primes ℓ (t n)) 𝒱 →
    (∀ᶠ y : ℕ × PrimePlace L in 𝒱, (Λ.σ y.1).1 - log y.2.1 ∈ Set.Icc 0 2) → Nonempty (Λ.Residue Q P 𝒱)

end RankTwoForms.Arithmetic.Legs
