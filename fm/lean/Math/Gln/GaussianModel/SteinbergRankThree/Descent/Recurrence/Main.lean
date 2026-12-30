import Gln.GaussianModel.SteinbergRankThree.Descent.Recurrence.Limit
import Gln.GaussianModel.SteinbergRankThree.Descent.Recurrence.Transport
import Gln.GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.FlatExtensions
import Gln.GaussianModel.SteinbergRankThree.Picard.Defs
import Gln.GaussianModel.SteinbergRankThree.Picard.AdicFieldExtensions

namespace SteinbergRankThree.Descent
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Picard Picard.Wild

variable [Datum] {τ : Scale} {k K F : Lin} [Tensor k] [Complete k] [IsRich k] [Tensor K] [ValuedField K] [AdicField τ K] [Tensor F] [Complete F]
  [IsRich F] {Z : Flow} {W : Weil Z} {σ : Action Z k} {𝓜 : Model W σ} {ξ : SitedFieldEmbedding k K} {j : SitedFieldEmbedding K F} {𝓕 : Set (Frame K 𝔾 Lam.Point)} {κ : 𝔾 → ℝ}

theorem Base.LaminationFrames.exists_exact (L : 𝓜.base.LaminationFrames ξ) (adic : Adic j) (h : WideFramesNearlyContain ((·.map j) '' 𝓕) κ) (move : ∀ T ∈ 𝓕, ∀ g, T.move g ∈ 𝓕)
    (wide : ∃ w, ∀ T ∈ L.S.frames, w ≤ T.width → ∃ T' ∈ 𝓕, T'.IsCopy T) : ∃ B : 𝓜.base.Over, B.Adic ξ ∧
      ∀ (𝒰 : Ultrafilter ℕ) (s : ℕ → ℝ), Tendsto s 𝒰 atTop → Exact (𝓜.base.extend (far σ B.base 𝒰 s)).v.toGround κ := by
  obtain ⟨w, wide⟩ := wide
  let d := udiag (Frame.allKeys 𝔾 Lam.Point) F
  refine ⟨𝓜.base.extend ((d.comp j).comp ξ), ⟨_, _, inferInstance, inferInstance, d.comp j, .id _, adic.flat (flatExt_udiag _ _), rfl⟩,
    fun 𝒰 s => exact_far 𝓜 L.hom (d.comp j) _ (fun X => congrArg (d.comp j ·) (L.hom_emb X)) (.of_wide (v := w) ((h.map d).of_iso ?_ ?_))⟩
  · rintro _ ⟨_, ⟨T, m, rfl⟩, rfl⟩ g
    exact ⟨_, ⟨_, move T m g, rfl⟩, by simp only [Frame.map_move]⟩
  rintro _ ⟨⟨U, m, rfl⟩, l⟩
  obtain ⟨T, m, c⟩ := L.hom.mem m
  obtain ⟨T', m, c'⟩ := wide T m (l.trans_eq c.width)
  have c := (c'.trans c).map j
  exact ⟨_, ⟨_, ⟨T', m, rfl⟩, rfl⟩, c.map d, fun _ => c.exists_exact⟩

end SteinbergRankThree.Descent
