import Gln.GaussianModel.SteinbergRankThree.Separation.Orbit.DenseOrbits
import Gln.GaussianModel.SteinbergRankThree.Separation.Orbit.Ideals
import Gln.GaussianModel.SteinbergRankThree.Separation.Orbit.Transport
import Gln.GaussianModel.SteinbergRankThree.Frames.ExactModel.Defs

namespace SteinbergRankThree.Model
open GaussianFoundations GaussianFoundations.Galois Maass

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ}

variable (𝓜) in
def ModelHasUniformTests : Prop := Frame.HasUniformTests 𝓜.S.frames (Set.range G.toGt) (Set.range 𝓜.cm)

theorem ModelHasUniformTests.denseOrbits (h : 𝓜.ModelHasUniformTests) : 𝓜.v.DenseOrbits (Set.range G.toGt) :=
  (Frame.HasUniformTests.anti h 𝓜.v.subset le_rfl).denseOrbits ⟨1, map_one _⟩ <| (𝓜.dense (Classical.arbitrary Special).point).mono fun _ ⟨g, e⟩ =>
    e ▸ ⟨⟨_, 𝓜.cm.map_smul ..⟩, (𝓜.rational _).smul g⟩

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction 𝔾 P] {S : Surface Ω 𝔾 P} {v : S.Var} {N : NearModel W σ v}

theorem ComesFrom.ideals (c : 𝓜.ComesFrom N) (h : S.Ideals) : 𝓜.S.Ideals := h.full.of_hom c.hom 𝓜.frames_eq.ge

theorem ComesFrom.modelHasUniformTests_of_comesFrom (c : 𝓜.ComesFrom N) (h : Frame.HasUniformTests S.frames (Set.range G.toGt) (Set.range N.cm)) : 𝓜.ModelHasUniformTests :=
  (h.full.of_hom c.hom 𝓜.rational fun y T m ψ => by rw [c.hom_emb (𝓜.rational y T m ψ), c.emb_K (𝓜.v.subset m), c.pt_cm]).anti 𝓜.frames_eq.ge le_rfl

end SteinbergRankThree.Model
