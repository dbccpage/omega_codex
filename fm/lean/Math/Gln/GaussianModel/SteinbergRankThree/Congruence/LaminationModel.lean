import Gln.GaussianModel.SteinbergRankThree.Congruence.BaseFields
import Gln.GaussianModel.SteinbergRankThree.Frames.ExactModel
import Gln.GaussianModel.SteinbergRankThree.Frames.Lamination
import Gln.GaussianModel.SteinbergRankThree.Frames.Main
import Gln.GaussianModel.SteinbergRankThree.Separation.FibredModels

namespace SteinbergRankThree.Join

theorem Start.exists_model [Datum] {O} (X : Start O) :
    ∃ 𝓜 : Model X.r.W X.𝔽.action, 𝓜.Fibred ∧ Nonempty (𝓜.base.LaminationFrames X.r.emb) := by
  obtain ⟨label, -⟩ := X.𝔊.exists_baseLabel isCompact_empty
  obtain ⟨S, frames, -, ideals, -, -, grids⟩ := label.exists_surface
    (Q := fun F => ∀ S : Surface X.𝔊.K _ _, S.frames = Lam.frames _ → S.nhd = F.nhd → S.HasGrids CMPoint.toLam)
    ((Lam.eventually_hasGrids X.𝔊.K).mono fun _ h => .of_forall fun _ => h)
  obtain ⟨R⟩ := X.readers frames
  obtain ⟨𝓜, ⟨c⟩⟩ := (R.nearModel R.nearFrames (grids S frames rfl)).exists_model
  exact ⟨𝓜, R.fibred ideals c, c.laminated.nonempty⟩

end SteinbergRankThree.Join
