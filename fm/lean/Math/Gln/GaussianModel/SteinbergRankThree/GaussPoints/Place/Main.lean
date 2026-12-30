import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Place.FrobeniusValuation
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Place.BaseChange.Main
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Place.Values.Main
import Gln.GaussianModel.SteinbergRankThree.Separation.Orbit.Transport

namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Maass

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ}

theorem nonempty_setting [PointsExtend] (𝓜 : Model W σ) (x : Place W σ) : Nonempty (Setting 𝓜 x) := by
  obtain ⟨𝓞⟩ := nonempty_over 𝓜 x.old
  obtain ⟨act, a, b⟩ := 𝓞.exists_action
  obtain ⟨V, h⟩ := 𝓞.exists_values
  choose val c k using fun y => h _ (𝓜.rational y)
  exact ⟨⟨𝓞, act, a, b, _, V.emb, V.isScalingEmbedding₂, val, fun y => (c y).eq, fun y g => k y _ _ g⟩⟩

theorem Over.denseOrbits {L : Lin} [Tensor L] [Complete L] {j : SitedFieldEmbedding K L} (𝓞 : Over 𝓜 j)
    (h : Frame.HasUniformTests 𝓜.S.frames (Set.range G.toGt) (Set.range 𝓜.cm)) : 𝓞.v.DenseOrbits (Set.range G.toGt) := by
  have e : 𝓞.v.frames = (·.map 𝓞.old) '' 𝓜.S.frames := by rw [𝓞.frames_eq, 𝓞.toFrames_eq]
  refine Frame.HasUniformTests.denseOrbits (A := Set.range 𝓜.cm) (e ▸ h.map 𝓞.old) ⟨1, map_one _⟩ ?_
  rw [𝓞.generic_eq]
  refine (𝓜.dense (Classical.arbitrary Special).point).mono ?_
  rintro _ ⟨g, rfl⟩
  refine ⟨⟨_, 𝓜.cm.map_smul ..⟩, fun T m ψ => ?_⟩
  obtain ⟨U, k, rfl⟩ := e ▸ m
  exact 𝓞.toMap.const ((𝓜.rational _).smul g U (𝓜.frames_eq ▸ k) ψ)

end SteinbergRankThree.Gauss
