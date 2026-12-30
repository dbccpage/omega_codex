import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Comparison.Definitions
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.DeRhamCharacters
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.PrescribedInfinityComponent
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.CharacterLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.StableLattice
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime

open DworkFamily.St

namespace RegularReciprocity
open St

theorem DeRhamCharPotCrystalline.chO (p : ℕ) [Fact p.Prime] : DeRhamCharPotCrystalline.ChO p := by
  intro F _ r hr hd P hP hp
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota p
  have er : r = PolarisedDeformation.c1 fun g => Matrix.GeneralLinearGroup.det (r g) := LocalCoefficients.Lift.eq_r1 r
  rw [er] at hr hd ⊢
  obtain ⟨η, a, ν, -, -, hν, he⟩ := PolarisedDeformation.quotientKrullDim.setup ι _ hr hd
  obtain ⟨-, w, -⟩ := LocalCoefficients.rChar_at_l hν P hP hp
  obtain ⟨k', le, fk, c⟩ := TotallyRealModularity.PrescribedInfinityComponent.potCrystalline_rank_one_of_weilDeligne w
  exact ⟨k', le, fk, LocalCoefficients.Lift.cris_up c fk le_rfl fun g hg => (he g (PadicHodgeComparison.gal_anti le hg.2)).symm⟩

theorem hChar : DeRhamCharacterPotCrystalline := DeRhamCharPotCrystalline.hChar_of PadicHodgeComparison.ctx DworkFamily.T.lat DeRhamCharPotCrystalline.chO

end RegularReciprocity
