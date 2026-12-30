import Gln.GaussianModel.SteinbergRankThree.Shimura.SpecialPointLines
import Gln.GaussianModel.SteinbergRankThree.Line.Dilation.Embeddings
import Gln.GaussianModel.SteinbergRankThree.Labels.GroundFields

namespace SteinbergRankThree
open GaussianFoundations Maass Filter

theorem Origin.HasLabels.eventually_rational [Datum] [Line.SmallLaws] {O : Origin} [Sheaves O.L] [Places O.L] (h : O.HasLabels) (S : O.Stretch)
    {𝒱 : Ultrafilter ℕ} (free : (𝒱 : Filter ℕ) ≤ atTop) :
    ∀ᶠ N in Legs.covers O.codes.Θ, ∀ᶠ 𝔽 : SmallField N.2 in atTop, ∀ s : Set (RankTest S.L), s.Countable →
      ∃ 𝔊 : Ground S 𝒱, KeepsRanks (fun X => 𝔊.deep.hat (udiag 𝒱 S.L X)) s ∧ Nonempty (𝔊.deep.Rational 𝔽) := by
  filter_upwards [Deep.eventually_rational 𝒱 S.Λ O.codes] with N k
  obtain ⟨ψ, st⟩ := exists_stretches S.Λ N.2
  filter_upwards [k ψ st] with 𝔽 ⟨r, c, rational⟩ s count
  have := (c.union count).to_subtype
  obtain ⟨𝔊, keeps⟩ := h S free (fun t : ↥(r ∪ s) => t.1.2.2.1) (·.1.2.2.2)
  exact ⟨𝔊, fun t m => keeps ⟨t, .inr m⟩, rational _ fun t m => keeps ⟨t, .inl m⟩⟩

end SteinbergRankThree
