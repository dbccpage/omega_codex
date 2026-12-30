import Gln.GaussianModel.RankTwo.GenericSurface.Bases.Defs

namespace RankTwoForms
open GaussianFoundations Maass

structure GenericSurface.Completes {Ω : Lin} [Tensor Ω] (S : GenericSurface Ω) (m m' : Member) (σ η : ℝ) (O : Sys Ω) (κ : ℝ) : Prop where
  «over» : O.Over S.const ⊤
  pos : 0 < κ
  piece : ∃ s, IsPieceOf S.const O (S.prod s) ∧ σ * (S.prod s).rank ≤ O.rank ∧ ∀ i, (s.map (·.scale i)).sum ≤ σ * η
  hull (j k : ℕ) : j * m.scale 0 ≤ η⁻¹ → k * m'.scale 1 ≤ η⁻¹ → ∀ Λ ∈ Set.Icc 0 η⁻¹,
    |(O * S.prod (.replicate j m + .replicate k m')).hull S.const (Λ * κ) / κ - min (j * m.scale 0 * (k * m'.scale 1)) Λ| ≤ η

end RankTwoForms
