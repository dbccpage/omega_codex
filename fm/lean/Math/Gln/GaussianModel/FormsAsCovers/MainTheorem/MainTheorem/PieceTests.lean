import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.TestHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.EventualTermOfStage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.ProfileIntegral
import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.ChoicesExist
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Boxes.GenericBoxComparison
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Tower.GenericTowerComparison
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Tower.BaseIsCover
import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.Models
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.DefinableSubspaces.FrameVolumes

noncomputable section
namespace FormsAsCovers.Summit.Main
open Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Close Filter Topology Fibres Choices
open GaussianFoundations (Lin)
open GaussianFoundations.Laurent.UltraPower (diag)
open Prime.Term (TestConstants Densities Stand Query groundConsts)

variable {G : Given} {C : Choices G} [C.HasGrids] {Q H} (F : C.Frame Q H)

variable (C) in
def Choices.IsTied : Prop := C.tower.Obeys (Prime.IsTied C.L G.n) ∧ C.tower.Rises (Prime.AreTied C.L G.n)

def Choices.Frame.densities (a : Fin 2 → signs) : Densities F.frame C.tower.towerLevels.C where
  first S := F.solution a S (some 1)
  double S := F.solution a S none
  product M S j n E := F.solution a (S.add (Products.Lat.Dir.one.by 1)) (some 0) j n E - M.l • F.solution a S (some 0) j n E + M.ε • F.solution a S none j n E

def Choices.Frame.IsServed (a : Fin 2 → signs) (π : TestConstants C.dim F.frame.r₁) (size letters q q₂ q' : ℕ) (y K ε η' cost η : ℝ) : Prop :=
  ∃ (A : C.base.counted.Atlas) (f : A.model.Lower C.top (C.base.pull · ∘ C.place 0)) (κ : _), ∀ {E : Products.Lat.Stage F.frame} (S : Prime.Settled (groundConsts f) κ E), letI := S.field
    ∀ {i} (home : Prime.Yoneda.ClosureSquareData i) (𝒬 : Query S.stage) (θ γ : ℝ) (late : π.Late 𝒬.M size),
      letI 𝒮 : Stand A (C.base.pull · ∘ C.place 0) C.tower.towerLevels.C S := { f, 𝔽 := C.surface.F, i, home, closed := home.closed, 𝒟 := F.densities a, π, 𝒬, size, letters, C := cost, η, θ, γ, y, late }
      (∀ n, (diag Variety.late).comp ((diag Variety.late).comp (Prime.Yoneda.baseConstsEmbedding (S.Z n).base.flat (Prime.Yoneda.marked C.holds) f)) = i) →
      𝒬.M.q = q ∧ 𝒬.M.C = K ∧ 𝒬.M.ε = ε ∧ 𝒬.M.q' = q' * q₂ * q ∧ 𝒬.M.η = η' ∧ 𝒬.q₂ = q₂ →
      ∀ (k₀ : Lin) [GaussianFoundations.Ranked k₀], GaussianFoundations.Emb k₀ home.k.lin → (∀ rows shared, ∃ D, Prime.Yoneda.Decides C.surface.F k₀ (Fin letters) rows shared π.rows late.c θ γ late.ζ D) → ∃ place, 𝒮.Serves place

end FormsAsCovers.Summit.Main
