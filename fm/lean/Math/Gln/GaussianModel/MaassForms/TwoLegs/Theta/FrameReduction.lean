import Gln.GaussianModel.MaassForms.TwoLegs.ExactSolutions.Defs
import Gln.GaussianModel.MaassForms.Line.PoleFrames
import Gln.GaussianModel.MaassForms.AdicConstants.Completion.Defs

namespace Maass.Legs
open GaussianFoundations GaussianFoundations.Galois Filter Topology Line
open GaussianFoundations.Nullstellensatz (SitedUltraproduct)
open scoped Classical

variable {ℓ : ℕ} [Fact ℓ.Prime] {τ : Scale} {F : Type} [Field F] [NumberField F] {𝒱 : Ultrafilter ℕ} {L Ω k : Lin} [World L] [Tensor Ω] [Tensor k]
  (Λ : SitedUltraproduct 𝒱 (fun _ => L) Ω) (hat : Point Ω k) {𝓜 : Matrices τ F Adic.Admissible L} (z : F)

structure Reduces (j : ℤ) (P : ℕ → Polys 𝓜) (T : Frame k (Shift ℓ) (Plane ℓ)) : Prop where
  sites (m) : (P m).sites ⊆ T.sites
  width : Tendsto (fun m : ℕ => (P m).width / (ℓ : ℝ) ^ (2 * (m + j))) 𝒱 (𝓝 T.width)
  K {D : Div ℓ} {d : ℕ → F →₀ ℝ} : (∀ (m : ℕ) (a : Fin 2 → ℚ), d m (a 0 - z * a 1) = if a ∈ disc ℓ (m + j) then D (addr ℓ a) else 0) →
    T.K D = hat (Λ.lim fun m => (P m).K (d m))

variable (𝓜) in
def Bridge (C : Curve k (Shift ℓ) (Plane ℓ)) : Prop := ∀ (j : ℤ) (R : Set Site), R.Countable → ∀ w > 0,
  ∃ T ∈ C.frames, T.width = w ∧ Disjoint R T.sites ∧ ∃ P : ℕ → Polys 𝓜, Reduces Λ hat z j P T

end Maass.Legs
