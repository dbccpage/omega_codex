import Gln.GaussianModel.MaassForms.RichFields.Ultraproduct
import Gln.GaussianModel.Foundations.Places.Values
import Gln.GaussianModel.Foundations.Slopes.Height
import Gln.GaussianModel.Foundations.Defs.FactorExchange
import Gln.GaussianModel.Foundations.Motives.Reductions.Defs

noncomputable section
namespace Maass.Remote
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places Filter Topology
variable {L Ω : Lin} [World L] [Sheaves L] [Places L] {I ι κ : Type} [Finite ι] [Finite κ]

def rkAt (v : L.Place) (a : ℝ) (f : Mat ι κ) (X : L.Sub ι) : ℝ := Nat.card κ - tailOf f X v a

def meetAt (v : L.Place) (a : ℝ) (X Y : L.Sub ι) : ℝ := rk X + rk Y - rkAt v a (.fst + .snd) (X.prod Y)

def IsReduction [Sited Ω] {𝒱 : Ultrafilter I} (v : I → L.Place) (a : I → ℝ) (l : Filter ℝ) (red : Point (FieldUltrapower 𝒱 L) Ω) : Prop :=
  ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) (X : I → L.Sub ι) [HasLim X],
    Tendsto (fun h => limUnder 𝒱 fun i => rkAt (v i) (h * a i) f (X i)) l (𝓝 (rk ((red (ulim 𝒱 X)).map f)))

class Reductions : Prop where
  out {L : Lin} [World L] [Sheaves L] [Places L] {I : Type} (𝒱 : Ultrafilter I) (v : I → L.Place) {a : I → ℝ} {l : Filter ℝ} :
    (∀ᶠ i in 𝒱, Motives.RegularPlace (v i) ∧ 0 < a i) → l = 𝓝[>] 0 ∨ l = atTop → ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (red : Point (FieldUltrapower 𝒱 L) Ω),
      IsReduction v a l red ∧ ((Neutral : Class L).HasSwaps → IsRich Ω) ∧
        ∀ F : SubField Ω, (∀ (ι : Type) [Finite ι] (X : (FieldUltrapower 𝒱 L).Sub ι), F (red X)) → F = ⊤

end Maass.Remote
