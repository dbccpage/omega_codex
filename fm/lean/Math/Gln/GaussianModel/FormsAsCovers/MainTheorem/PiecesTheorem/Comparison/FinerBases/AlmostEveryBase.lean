import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FinerBases.FixingAllFunctions
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.CountableFamily

namespace FormsAsCovers.Summit.Prime.Yoneda

theorem eventually_fixes_cover {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [Grand.Arith L] {F : Powers.CoverField L} [h : Closed.IsCover F] (𝓣 : F.Two) :
    ∀ᶠ B in FormsAsCovers.Near.Diagonal.large 𝓣, ∀ s, Fixes B.2 s := by
  obtain ⟨_, _, rfl⟩ := h; apply eventually_fixes_all

end FormsAsCovers.Summit.Prime.Yoneda
