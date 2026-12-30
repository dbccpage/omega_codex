import Gln.Motives.AbelianVarieties.Model.GaussianModel
import Gln.Motives.AbelianVarieties.Model.BaseHypothesis
import Gln.GaussianModel.FiniteCovers.Entropy.Existence

noncomputable section
namespace AbelianMotives

theorem Base.exists_system (B : Base) : ∃ S : ShtukaTheory.System, Nonempty (S.In B.L) := by
  haveI := B.ground.large
  haveI := B.ground.readings
  obtain ⟨G, -⟩ := FiniteCoverTheory.Entropy.exists_gauss B.R.ext (C := B.R.curve.C) (fun _ _ _ n => B.R.const n) Set.countable_empty
  obtain ⟨S, I, -⟩ := ShtukaTheory.exists_system G
  exact ⟨S, ⟨I⟩⟩

end AbelianMotives
