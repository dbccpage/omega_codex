import Gln.GaussianModel.RankTwo.SignComparison.Twist.CastelnuovoFrames
import Gln.GaussianModel.RankTwo.SignComparison.Twist.NearLegPoints
import Gln.GaussianModel.RankTwo.BaseChange.Existence

noncomputable section
namespace RankTwoForms.Same.Twist
open GaussianFoundations GaussianFoundations.Galois Maass Points Heights Heights.Complete Filter
variable {Ω K : Lin} [Tensor Ω] [GaussianFoundations.Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} (Q : Sample S f)
  {𝓢 : Component.Surface K Q.P} (𝓕 : Frames 𝓢)

variable (𝓢) in
def Computes (s : Leg) (d : Fin 2 → ℝ) (Z : Sys (Fun K)) (Λ ε : ℝ) (X : Frame K Q.P) : Prop := ∀ v ∈ ({𝓢.w, 𝓢.g} : Set _), ∀ Y, (Q.leg s).IsLattice v Z Y →
  |(X.toSample₂ * Y).hull v (Λ * (s * X.κ)) / (s * X.κ * (X.rank * Z.rank)) - (S.surf.map (legEmb S f s)).V.hull Z d Λ| ≤ ε

def Scales : Prop := ∀ ⦃s : Leg⦄ ⦃a b ε : ℝ⦄ (t : Finset (Sys (Fun K) × ℝ)), (0 : ℝ) < s → 0 < a → 0 < b → 0 < ε → (∀ p ∈ t, (S.surf.map (legEmb S f s)).Fixed p.1 ∧ 0 ≤ p.2) →
  ∃ᶠ y in tamePairs 𝓕 a b, ∀ p ∈ t, Computes Q 𝓢 s ![b, a / s] p.1 p.2 ε y.1 ∧ Computes Q 𝓢 s ![b, a / s] p.1 p.2 ε (y.1.toSpace • y.2)

end RankTwoForms.Same.Twist
