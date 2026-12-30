import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Faces.AbstractTerm
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FaceValues.RayForLiftTests

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Main.Choices
variable {G : Given} (C : Choices G) [C.HasGrids] (s : ℝ) (a : Fin 2 → signs)

def powerCellTest (H : (Summit.convex C.Top).Convex) (w : Prime.Weight C.Λ) (μ : ℕ → MeasureTheory.Measure w.zone.Space) (x y : ℝ) (k : Option (Fin 2)) (l : ℝ) (o : Deg H) (m j : ℕ)
    (χ : Deg H → ℝ) : ℝ := Grand.fdeg G.n * x * y * MeasureTheory.integral (μ m) fun v => letI y := (C.tower.towerLevels.C j).q (w.graph v)
  l⁻¹ * Fibres.cutoffAt G.n C.bandData.ρ s (GaussianFoundations.Flow.pos _ y) ^ (Fibres.Finer.factorConditions C s a k).factors.length * C.density a k j H (Products.Rough.shift o χ) y

end FormsAsCovers.Summit.Main.Choices
