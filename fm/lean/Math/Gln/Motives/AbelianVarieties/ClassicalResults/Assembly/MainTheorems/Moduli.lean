import Gln.Motives.AbelianVarieties.ClassicalResults.Assembly.MainTheorems.FamilyStatements
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.Main
import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.InAbelianSchemes.Main

namespace AbelianMotives.ClassicalResults₂
open ShtukaTheory.Abelian

theorem Known₂'.moduli' (K : Known₂') : ∃ M : Moduli' 2, ∀ g, 0 < g → Curves.HasCurves' (M.family g) :=
  let ⟨_, m, l⟩ := K.witness
  moduli_of versalFamilyProperties_holds siegelBaseProperties_holds SiegelFamily.siegelFamily_member_holds (Cv.curvesHead 2) m l

theorem Known₂'.moduli (K : Known₂') : ∃ M : Moduli 2, M.Pairing ∧ M.HasCurves := Curves.moduli K.moduli'

theorem abelianVarieties₂_of_halfTwist (K : Known₂') (h : Hodge.HalfTwist 2) :
    TheoremB 2 ∧ RationalSystemQuaternionicRealization ∧ NewformOccurs ∧ NewformQuaternion :=
  abelianVarieties_of_halfTwist K.faltings h K.moduli'

end AbelianMotives.ClassicalResults₂
