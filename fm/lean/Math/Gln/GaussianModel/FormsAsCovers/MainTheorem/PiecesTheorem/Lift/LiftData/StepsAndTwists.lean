import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.LiftWeight
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Tests.ThreeTestsExist
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Faces.ThreeRows

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.Interior.Sited

open Summit.Main Choices Transport
open Grand.Limit (IsConvex majorant)

variable {G : Given} {C : Choices G} [C.HasGrids] {Q H} {F : C.Frame Q H} {E : Products.Lat.Stage F.frame} {𝒬 : Term.Query E} {I : Numbers} {π : Term.TestConstants C.dim F.frame.r₁} {D₁ D₂ z₁ z₂ β}
  {x : 𝒬.Spot} (Z : Sited I π D₁ D₂ z₁ z₂ β x) (n : F.ι)

def stride : Fin 2 → Deg H := ![value n Z.f.layout.g, I.k • value n Z.f.layout.v + value n Z.f.layout.e]

def turn : Fin 2 → Deg H := ![boxRowCount C.top I.N • value n Z.f.layout.g - F.frame.deg (Z.B.corner (Z.f.b + boxRowCount C.top I.N * Z.f.layout.y)) n,
  -(I.A • I.k • value n Z.f.layout.v) + (I.k + (C.dim + 1)) • value n Z.f.layout.e]

structure IsShaped (i : Fin 2) (D : C.T.P → ℝ) (l : List (C.Top → ℝ)) (r : ℝ) : Prop where
  ample : IsAmple (C.top.self.all.rich H) (Z.stride n i)
  strict : ∃ δ > (0 : ℝ), δ • majorant ≤ (Z.stride n i).1
  ne {Φ : Deg H} : 0 ≤ Φ.1 → Z.stride n i + Φ ≠ 0
  round : Grand.Limit.IsConvex (r • (Z.stride n i).1 - D ∘ C.place i)
  lines : Lift.Spans (r • Z.stride n i) (F.N n) l
  twist : Dom (C.top.self.all.rich H) (r • Z.stride n i) (Z.turn n i)

end FormsAsCovers.Summit.Prime.Interior.Sited
