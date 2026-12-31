import Gln.GaussianModel.SteinbergRankThree.Adic.DeepReduction
import Gln.GaussianModel.SteinbergRankThree.Labels.Defs
import Gln.GaussianModel.SteinbergRankThree.Labels.SlowlyVaryingFunctions
import Gln.GaussianModel.RankTwo.BaseField.Existence.NumberFieldCodesDefs
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.MergingSites
import Gln.GaussianModel.MaassForms.HardSubspace.Existence

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Filter MeasureTheory
open GaussianFoundations.Motives (HasReadings)

structure Origin where
  τ : Scale
  L : Lin
  [world : World L]
  [isLarge : Integers.Large L]
  [readings : HasReadings L]
  W : AllFields τ L
  codes : RayClassTheory.Ground W
  separating : HardSubspace₂.Separating (Neutral : Class L)
  dvd (n : ℕ+) : ∀ᶠ i in τ.𝒰, (n : ℕ) ∣ τ.N i

attribute [instance] Origin.world
attribute [instance] Origin.isLarge Origin.readings

theorem Origin.swaps (O : Origin) : (Neutral : Class O.L).HasSwaps := Integers.Large.swaps

structure Origin.Stretch (O : Origin) where
  𝒯 : Ultrafilter ℕ
  e : ℕ → ℕ+
  tendsto : Tendsto (fun n => (e n : ℕ)) 𝒯 atTop
  L : Lin
  [world : World L]
  Λ : ModelUltralimit 𝒯 (fun _ => O.L) (fun n => e n) L

namespace Origin.Stretch
attribute [instance] world
variable {O : Origin} (S : O.Stretch)

abbrev τ : Scale := O.τ.stretch S.𝒯 S.e

abbrev W : AllFields S.τ S.L := .stretch S.Λ fun _ => O.W

instance : HasReadings S.L := Motives.ChargedBitReadingsExist.limit S.Λ.toEquivariantLimit fun _ => O.readings

theorem swaps : (Neutral : Class S.L).HasSwaps := S.Λ.hasSwaps_neutral fun _ => O.swaps

theorem separating : HardSubspace₂.Separating (Neutral : Class S.L) := O.separating.stretch S.Λ

end Origin.Stretch

variable [Datum]

structure LeafTransversalData where
  (P Γ H : Type)
  [leaf : Leaf P]
  [group : Group Γ]
  [onLeaf : MulAction Γ P]
  [across : MulAction Γ H]
  [topology : TopologicalSpace H]
  [measure : MeasureSpace H]
  [leafAction : LeafAction P Γ]
  [transversal : Transversal Γ H]
  window : Set H
  isWindow : IsWindow window

attribute [instance] LeafTransversalData.leaf LeafTransversalData.group LeafTransversalData.onLeaf LeafTransversalData.across LeafTransversalData.topology LeafTransversalData.measure
attribute [instance] LeafTransversalData.leafAction LeafTransversalData.transversal

def LeafTransversalData.Separates (X : LeafTransversalData) : Prop := ∀ {τ : Scale} {L : Lin} [World L] [HasReadings L] {W : AllFields τ L} {𝒱 : Ultrafilter ℕ}
  {K : Lin} [Tensor K] [ValuedField K] [AdicField (τ.outer 𝒱) K], (Neutral : Class L).HasSwaps → Deep W 𝒱 K → Separated X.P K X.Γ X.H

structure Ground {O : Origin} (S : O.Stretch) (𝒱 : Ultrafilter ℕ) where
  K : Lin
  [tensor : Tensor K]
  [valued : ValuedField K]
  [adicField : AdicField (S.τ.outer 𝒱) K]
  deep : Deep S.W 𝒱 K
  labels (X : LeafTransversalData) : X.Separates → Nonempty (Labelling X.P K X.Γ X.window)
  test_neutral {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : S.L.Sub ι} {θ : ℝ} : Neutral X → 0 < θ →
    ValuedField.test θ f (deep.hat (udiag 𝒱 _ X)) = rk (X.map f)

attribute [instance] Ground.tensor Ground.valued Ground.adicField

def Origin.HasLabels (O : Origin) : Prop := ∀ (S : O.Stretch) {𝒱 : Ultrafilter ℕ}, (𝒱 : Filter ℕ) ≤ atTop →
  ∀ {J : Type} [Countable J] {ι κ : J → Type} [∀ j, Finite (ι j)] [∀ j, Finite (κ j)] (f : ∀ j, Mat (ι j) (κ j)) (X : ∀ j, S.L.Sub (ι j)),
    ∃ 𝔊 : Ground S 𝒱, ∀ j, rk ((X j).map (f j)) ≤ rk ((𝔊.deep.hat (udiag 𝒱 _ (X j))).map (f j))

end SteinbergRankThree
