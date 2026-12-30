import Gln.GaussianModel.RankTwo.Multipliers.CentresAndBalls
import Gln.GaussianModel.RankTwo.Algebraicity.LabelsAndBlindings

namespace RankTwoForms
open Filter Topology Surf Algebraicity₂

class Multipliers : Prop where
  out {K F : Ground} (_ : Origin K) (e : K.Hom F) {a D} {c : ℝ} : Nef (a, D) → Nef (a, -D) → 0 < c →
    ∃ C : ℕ, ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ (β : Type) [Fintype β], Fintype.card β ≤ η⁻¹ → ∃ ε > 0,
      ∀ (Q : Residue e) (γ), Nef γ → dist (Q.near.cl γ) (Q.far.cl (a, D)) ≤ ε →
        ∃ (P : _) (I : Type) (𝒰 : Ultrafilter I), ‖P - D‖ ≤ c ∧ Nonempty (Labels (Q.upow 𝒰) ((F.diag 𝒰).prim P) C η β)

end RankTwoForms
