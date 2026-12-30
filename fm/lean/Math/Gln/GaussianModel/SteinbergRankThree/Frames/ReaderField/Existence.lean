import Gln.GaussianModel.SteinbergRankThree.Frames.ReaderField.Basic
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.GroundField
import Gln.GaussianModel.SteinbergRankThree.Shimura.Main
import Gln.GaussianModel.SteinbergRankThree.Line.SmallSubfields.Main

namespace SteinbergRankThree
open GaussianFoundations Maass Filter

theorem Origin.HasLabels.eventually_nonempty_rational_readers [Datum] {O : Origin} [Sheaves O.L] [Places O.L] (h : O.HasLabels) (S : O.Stretch) {𝒱 : Ultrafilter ℕ}
    (free : (𝒱 : Filter ℕ) ≤ atTop) :
    ∀ᶠ N in Legs.covers O.codes.Θ, ∀ᶠ 𝔽 : SmallField N.2 in atTop, ∀ s : Set (RankTest S.L), s.Countable →
      ∃ (𝔊 : Ground S 𝒱) (r : 𝔊.deep.Rational 𝔽), KeepsRanks (fun X => 𝔊.deep.hat (udiag 𝒱 S.L X)) s ∧
        ∀ S₀ : Surface 𝔊.K 𝔾 Lam.Point, S₀.frames = Lam.frames 𝔊.K → Nonempty (GenericPointFieldData r.W 𝔽.action r.emb S₀) := by
  filter_upwards [h.eventually_rational S free] with N k
  filter_upwards [k, O.eventually_nonempty_basicPatternCoordinates N.2] with 𝔽 rational basic s count
  obtain ⟨𝔊, keeps, ⟨r⟩⟩ := rational s count
  exact ⟨𝔊, r, keeps, fun S₀ e => ⟨Classical.ofNonempty, (basic 𝔊 r).some, e, 𝔊.presents _ (e ▸ S₀.subset_full), r.lines⟩⟩

end SteinbergRankThree
