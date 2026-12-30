import Gln.GaussianModel.MaassForms.TwoLegs.ExactSolutions.Defs
import Gln.GaussianModel.SteinbergRankThree.Line.PoleFrames
import Gln.GaussianModel.MaassForms.AdicConstants.Completion.Defs

namespace SteinbergRankThree.Legs
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Legs Filter Topology SteinbergRankThree.Line
open GaussianFoundations.Nullstellensatz (SitedUltraproduct)
open scoped Classical

variable {τ : Scale} {F : Type} [Field F] [NumberField F] {v : Ideles.Place F} {𝒱 : Ultrafilter ℕ} {L Ω k : Lin} [World L] [Tensor Ω] [Tensor k]
  (Λ : SitedUltraproduct 𝒱 (fun _ => L) Ω) (hat : Galois.Point Ω k) {𝓜 : Matrices τ F Adic.Admissible L}

structure Reduces (j : ℤ) (P : ℕ → Polys 𝓜) (T : Maass.Frame k (Shift v) (Away v)) : Prop where
  sites (m) : (P m).sites ⊆ T.sites
  width : Tendsto (fun m : ℕ => (P m).width / (Ideles.pnorm v : ℝ) ^ (m + j)) 𝒱 (𝓝 T.width)
  K {D : Line.Div v} {d : ℕ → F →₀ ℝ} : (∀ (m : ℕ) (a : F), d m a = if a ∈ disc v (m + j) then D (addr v a) else 0) →
    T.K D = hat (Λ.lim fun m => (P m).K (d m))

variable (𝓜) in
def Bridge (C : Curve k (Shift v) (Away v)) : Prop := ∀ (j : ℤ) (R : Set Site), R.Countable → ∀ w > 0,
  ∃ T ∈ C.frames, T.width = w ∧ Disjoint R T.sites ∧ ∃ P : ℕ → Polys 𝓜, Reduces Λ hat j P T

end SteinbergRankThree.Legs
