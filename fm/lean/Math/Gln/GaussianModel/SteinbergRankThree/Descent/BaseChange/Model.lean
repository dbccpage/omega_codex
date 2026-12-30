import Gln.GaussianModel.SteinbergRankThree.Descent.BaseChange.Classes
import Gln.GaussianModel.SteinbergRankThree.Frames.Classes

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass Descent

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] [IsRich K] {W : Weil Z} {σ : Action Z K}

instance (A : Base 𝔾) : MulAction 𝔾 A.P := A.action

instance {A : Base 𝔾} {j : SitedFieldEmbedding A.k K} (c : A.Change j) : MulAction 𝔾 c.P := c.action

abbrev Model.base (𝓜 : Model W σ) : Base 𝔾 where
  k := K
  Ω := 𝓜.Fn
  P := 𝓜.P
  S := 𝓜.S
  v := 𝓜.v
  connected := Surface.Ground.connected_of_eq 𝓜.frames_eq
  const := 𝓜.const
  const_eq := 𝓜.const_eq

def Descent.Base.Good (A : Base 𝔾) (X : Sys A.Ω) : Prop := ∃ s : A.v.Stage, (∃ N n, G.toLevel N n ≤ s.level) ∧ s.variety.Finite X

end SteinbergRankThree
