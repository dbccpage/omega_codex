import Gln.GaussianModel.RankTwo.Descent.Module
import Gln.GaussianModel.RankTwo.Lift.NearModule.Defs
import Gln.GaussianModel.RankTwo.Points.Legs.ScalingInvariantBalance

noncomputable section
namespace RankTwoForms.Lift.Near
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Heights Points MeasureTheory

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] (S : GenericSurface Ω) {j : SitedFieldEmbedding S.const.lin E}

structure SubspacePairCondition.Asks (q : SubspacePairCondition Ω) (U : Set Lattices.Lat) (c c' : Leg) (a : ℝ) (p : ℝ × ℝ) (ε : ℝ) : Prop where
  set : q.U = U
  fst : sys ⊤ q.A = S.prod (blocksAt c c' p.1 p.2 0 ⌊a / p.1⌋₊)
  snd : sys ⊤ q.A' = S.prod (blocksAt c c' p.1 p.2 ⌊a / p.1⌋₊ 0)
  price : q.Λ = c * c' * a ^ 2
  hull : q.m ≤ (volume.real U - ε) * q.Λ

variable {S} (𝓛 : Legs S j)

structure Supplies (V : Set Lattices.Lat) (𝒟 : Set (SubspacePairCondition Ω)) (𝒵 : Set (Pad S)) : Prop where
  modules (s t) : ↑s ⊆ 𝒟 → ↑t ⊆ 𝒵 → HasModules 𝓛 s t
  demands (c c' : Leg) {ε : ℝ} : 0 < ε → ∀ᶠ a : ℝ in atTop, ∀ᶠ p in Descent.late, ∀ q : SubspacePairCondition Ω,
    q.Asks S V c c' a p ε ∧ c * a ≤ q.ρ' ∧ c' * a / 2 ≤ q.ρ ∨ q.Asks S Vᶜ c c' a p ε ∧ c * a / 2 ≤ q.ρ' ∧ c' * a ≤ q.ρ ∨
      q.Asks S .univ c c' a p ε ∧ 1 ≤ q.ρ * (1 - rk q.A) ∧ 1 ≤ q.ρ' * (1 - rk q.A') → q ∈ 𝒟
  pads (c c' : Leg) {z ε : ℝ} : 0 < z → 0 < ε → ∃ η > 0, ∀ X (Z : Pad S), Descent.IsBox S z η X →
    sys (S.const.incl Z.N) Z.A = (S.act (.ofLegs c c')).sysMap X → ε * Z.rank ≤ Z.err →
      volume.real V * ((c * z + 1) * (c' * z + 2)) + volume.real Vᶜ * ((c * z + 2) * (c' * z + 1)) + ε ≤ Z.v → Z ∈ 𝒵

def HasLift : Prop := ∀ V, MeasurableSet V → volume.real V ∈ Set.Ioo 0 1 → ∃ 𝒟 𝒵, Supplies 𝓛 V 𝒟 𝒵

end RankTwoForms.Lift.Near
