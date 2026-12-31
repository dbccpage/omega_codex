import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Defs
import Gln.GaussianModel.MaassForms.Reduction.ValuationRanks.ElementaryDivisors

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField
open Maass.Adic (Scalars)
open Maass.Reduction.ValuationRanks.Valuations (pol HasValue poles Numbers ord)

variable {ι κ : Type} [Finite ι] [Finite κ]

abbrev Tests (F : Lin) := ℝ → ∀ {ι κ : Type} [Finite ι] [Finite κ], Mat ι κ → F.Sub ι → ℝ

def testAt {L : Lin} [World L] [Sheaves L] [Places L] (V : L.Div) (v : L.Place) : Tests L :=
  fun θ _ _ _ _ f X => ∫ t in 0..1, Remote.rkAt v (t * (ord V v * θ)) f X

structure Prevaluation (F : Lin) [Tensor F] where
  Ω : Lin
  [tensor : Tensor Ω]
  [complete : Complete Ω]
  point : Galois.Point F Ω
  const : SubField F
  constants : Reduction.Valuation.HasConstants point const
  power : ℝ → Scalars F
  ne_zero (s : ℝ) : power s ≠ 0
  mul_le (s t : ℝ) : pol point.toSpec (Scalars.val (power s * power t / power (s + t))) ≤ 0
  le_mul (s t : ℝ) : pol point.toSpec (Scalars.val (power (s + t) / (power s * power t))) ≤ 0
  zero {s : ℝ} : 0 < s → HasValue point.toSpec (Scalars.val (power s)) 0

attribute [instance] Prevaluation.tensor
attribute [instance] Prevaluation.complete

def Prevaluation.count {F : Lin} [Tensor F] (v : Prevaluation F) (s : ℝ) (f : Mat ι κ) (X : F.Sub ι) : ℝ :=
  rk (poles v.point.toSpec (X.comap .fst ⊓ ((v.power s)⁻¹ • Lin.Map.ofMat f : F.Map ι κ).graph))

def Prevaluation.test {F : Lin} [Tensor F] (v : Prevaluation F) : Tests F := fun θ _ _ _ _ f X => ∫ t in 0..1, v.count (t * θ) f X

variable {I : Type} (𝒰 : Ultrafilter I) (F : I → Lin) [∀ i, Tensor (F i)]

structure ValuedLimit (t : ∀ i, Tests (F i)) where
  K : Lin
  [tensor : Tensor K]
  [valued : ValuedField K]
  point : Galois.Point (FieldUltraproduct 𝒰 F) K
  surjective {ι : Type} [Finite ι] (Y : K.Sub ι) : ∃ X, point X = Y
  tendsto_test {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : ∀ i, (F i).Sub ι) [HasLim X] {θ} :
    0 < θ → Tendsto (fun i => t i θ f (X i)) 𝒰 (𝓝 (test θ f (point (ulim 𝒰 X))))

attribute [instance] ValuedLimit.tensor ValuedLimit.valued

variable {𝒰 F} in
def ValuedLimit.lim {t : ∀ i, Tests (F i)} (V : ValuedLimit 𝒰 F t) (X : ∀ i, (F i).Sub ι) : V.K.Sub ι := V.point (ulim 𝒰 X)

class ValuedLimits : Prop where
  of_places {I : Type} (𝒰 : Ultrafilter I) [Unbounded (𝒰 : Filter I)] (L : I → Lin) [∀ i, World (L i)] [∀ i, Sheaves (L i)] [∀ i, Places (L i)]
    [∀ i, HasCopies (L i)] {V : ∀ i, (L i).Div} (N : ∀ i, Numbers (V i)) (v : ∀ i, (L i).Place) {θ : I → ℝ} :
    (∀ᶠ i in 𝒰, 0 < ord (V i) (v i) ∧ 0 < θ i) → ∃ A : ValuedLimit 𝒰 L fun i s => testAt (V i) (v i) (s * θ i),
      ∀ s, scalarGraph s = A.lim fun i => (Scalars.val ((N i).toFun (s * θ i))).graph
  of_prevaluations {I : Type} (𝒰 : Ultrafilter I) [Unbounded (𝒰 : Filter I)] (F : I → Lin) [∀ i, Tensor (F i)] [∀ i, Complete (F i)]
    (v : ∀ i, Prevaluation (F i)) {θ : I → ℝ} : (∀ᶠ i in 𝒰, 0 < θ i) → ∃ A : ValuedLimit 𝒰 F fun i s => (v i).test (s * θ i),
      ∀ s, scalarGraph s = A.lim fun i => (Scalars.val ((v i).power (s * θ i))).graph

end RankTwoForms
