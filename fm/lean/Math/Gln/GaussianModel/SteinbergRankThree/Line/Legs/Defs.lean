import Gln.GaussianModel.SteinbergRankThree.Line.Defs
import Gln.GaussianModel.SteinbergRankThree.Line.Box.Defs

noncomputable section
namespace SteinbergRankThree.Line
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass.Legs Filter Topology
open GaussianFoundations.Ideles (Place)

class Squares : Prop where
  out {F : Type} [Field F] [NumberField F] {L : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] (Θ : Integers.Theta L) {div : Place F → L.Div}
    {ι : Type} [Countable ι] {V : ι → Cl F → ℝ → L.Sub Unit} {𝒱 : Ultrafilter ℕ} {π : ℕ → Cl F} :
    (𝒱 : Filter ℕ) ≤ atTop → Tendsto π atTop (fine F) → (∀ i, IsBox div (V i)) → ∀ᶠ N in covers Θ, ∀ A : SteinbergRankThree.Artin N.1 F, A.IsTrue N.2 div →
      (Flows N.2 A.group fun p : ι × Cl F => V p.1 p.2) → TwoLegs N.2 A.rel 𝒱 π fun i c => V i c 1

end SteinbergRankThree.Line
