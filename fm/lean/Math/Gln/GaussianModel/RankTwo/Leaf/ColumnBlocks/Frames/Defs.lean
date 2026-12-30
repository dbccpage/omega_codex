import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Defs
import Gln.GaussianModel.RankTwo.MainComponent.Frames.Defs

noncomputable section
namespace RankTwoForms.Leaf.Near
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Filter Topology Points Component Descent

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f}
  (𝓢 : Surface K Q.P)

structure Seed where
  p : ℝ × ℝ
  ω : LegTurn
  κ : ℝ
  M : Samp K Q.P
  fst_pos : 0 < p.1
  snd_pos : 0 < p.2
  pos : 0 < κ
  piece : ∃ s σ, 𝓢.Piece s σ M

variable {𝓢} in
def Seed.frame (x : Seed 𝓢) (A b : ℝ) : Samp K Q.P := x.M * Q.plain (turned x.ω x.p A b)

abbrev members (ω : LegTurn) (p : ℝ × ℝ) : Member × Member := ((skew p.1 p.2).turn ω, (skew p.1 p.2).mirror.turn ω)

theorem degree_members (ω p j k) : Member.degree (pair (members ω p) j k) = Member.degree (blocks p.1 p.2 j k) := by ext; simp [pair, blocks]

structure IsAsymptoticFrameFilter (l : Filter (Seed 𝓢)) : Prop where
  tendsto : Tendsto Seed.p l late
  small : ∀ ε > 0, ∀ᶠ x in l, ∃ σ > 0, 𝓢.Small (members x.ω x.p) σ ε x.M
  slight : ∀ ε > 0, ∀ᶠ x in l, 𝓢.Slight (members x.ω x.p) ε x.M
  flat : ∀ A > 0, ∀ b > 0, ∀ ε > 0, ∀ᶠ x in l,
    (1 - ε) * (A * b * x.κ) * 𝓢.w (x.frame A b).rank ≤ ((x.frame A b).map red).hull 𝓢.w (A * b * x.κ)
  absorbs (s) : ∀ A > 0, ∀ b > 0, ∀ Λ ≥ 0, ∀ ε > 0, ∀ᶠ x in l,
    (x.frame A b * Q.plain s).hull 𝓢.w (Λ * x.κ) ≤ (S.hull (S.prod s) ![A, b] Λ + ε) * x.κ * 𝓢.w (x.frame A b * Q.plain s).rank

def seeds : Filter (Seed 𝓢) := sSup {l | IsAsymptoticFrameFilter 𝓢 l}

def Reaches (F B : Samp K Q.P) (U : Set Lattices.Lat) (μ b Λ : ℝ) : Prop :=
  ∀ θ ∈ Set.Ioc 0 1, b * μ * 𝓢.w (F * B).rank ≤ (F * B).hullAt (𝓢.w.restrict (𝓢.plane ⁻¹' U)) θ (Λ * μ)

def IsComplete (B : Samp K Q.P) (U : Set Lattices.Lat) (t b Λ : ℝ) : Prop :=
  ∀ᶠ A in atTop, ∀ᶠ x in seeds 𝓢, Reaches 𝓢 (x.frame A t) B U (A * x.κ) b Λ

end RankTwoForms.Leaf.Near
