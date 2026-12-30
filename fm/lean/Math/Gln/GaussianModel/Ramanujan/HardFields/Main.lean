import Gln.GaussianModel.Ramanujan.HardFields.Flags
import Gln.GaussianModel.Ramanujan.HardFields.WireCrossingDiagonalArgument.Main
import Gln.GaussianModel.Ramanujan.HardFields.FarMatrices.Main
import Gln.GaussianModel.Ramanujan.HardFields.Witness.Main

namespace RamanujanBound

theorem HardFields.witnesses (p : ℕ) [Fact p.Prime] : HardFields.Witnesses p := by
  obtain ⟨c, pos, h⟩ := shortWords p (not_crossingBuilt p)
  refine ⟨c, pos, h.mono fun n h ι _ _ q 𝓛 e lo hi few => ?_⟩
  have : Nonempty ι := Fintype.card_pos_iff.1 (by simp [e])
  exact (h ι q 𝓛 e lo hi few).hasWitness p pos

theorem exists_isHard (p : ℕ) [Fact p.Prime] : ∃ F : Fld p, IsHard F.L := (HardFields.witnesses p).exists_isHard

end RamanujanBound
