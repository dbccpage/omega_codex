import Gln.GaussianModel.SteinbergForms.Frames.FrameInclusion
import Gln.GaussianModel.SteinbergForms.Frames.Shadows.Defs
import Gln.GaussianModel.SteinbergRankThree.Frames.TightSystems.Balls.Defs

noncomputable section

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

abbrev HasBalls (G : DimGroup) : Prop := SteinbergRankThree.HasBalls G

namespace Variety.Var
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} (v : S.Var)

structure Corrects : Prop where
  widen {T T' α} : T ∈ v.frames → T' ∈ v.frames → S.Fits T α → α ≠ 0 → (∀ i, T.width i < T'.width i) → ∀ ε > 0,
    Into v.const ε (v.pad T α) (v.pad T' α)
  step : ∃ ε₀ > 0, ∃ r₀ : ℕ, ∀ᶠ γ : Cell G in G.thin, ∀ᶠ β : Cell G in G.thin, ∀ r ≥ r₀, ∀ {s w : Width} {ε X Y}, s.Pos → (r / 8 : ℝ) • s ≤ w →
    v.Has ε₀ s (s • γ) X → v.Has ε w (s • β) Y → v.Has (ε + 2 * 2⁻¹ ^ r) (w + (r / 2 : ℝ) • s) (s • β) (X ^ r * Y)

structure HasWronskians (κ : ℝ) : Prop where
  onto {t : Width} {s ε : ℝ} : t.Pos → 0 < s → 0 < ε → ∀ᶠ ψ : Cell G in G.plateau t, ∀ T ∈ v.frames, s • t ≤ T.width →
    (1 - ε) * (T.unit * ψ.area) ≤ exc T.space (T.K v.pt ψ)
  lower {h : ℝ} : 0 < h → h < κ → ∀ᶠ m : ℕ in atTop, ∀ {t : Width} {s : ℝ}, t.Pos → 0 < s → ∀ᶠ ψ in G.plateau t, ∀ᶠ α in G.thin, ∀ {ε ε' X Y},
    Sys.Over X v.const v.field → (∀ T ∈ v.frames, T.width = s • t → Into v.const ε (v.pad T ψ) X) → v.Has ε' ((h * m) • t) α Y →
      v.Has (m * ε + ε' + h) ((m * (κ - h)) • t) α (X ^ m * Y)
  upper {h : ℝ} : 0 < h → ∀ᶠ m : ℕ in atTop, ∀ {t : Width} {s s' : ℝ}, t.Pos → 0 < s → 0 < s' → ∀ᶠ ψ in G.plateau t, ∀ᶠ α : Cell G in G.thin,
    ∃ T ∈ v.frames, ∃ T' ∈ v.frames, s • t ≤ T.width ∧ s' • t ≤ T'.width ∧
      ∀ Λ ≥ 0, (v.pad T ψ ^ m * v.pad T' α).hull v.const Λ ≤ G.vol ((m * (s + κ + h) + s') • t) / α.area

end Variety.Var
end SteinbergForms
