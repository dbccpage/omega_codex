import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.GaloisRepresentations
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.SemisimpleCompatibility
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.Levels
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Oddness.DeterminantSign
namespace RegularReciprocity.ReciprocityAssembly₂
open St
theorem lgZero (l3 : GaloisRepExistsConjUnramified) : LocalGlobalMonodromyZero := (LocalGlobal₂.localGlobalImplications_holds ((ccAe basic).2.1 l3)).2.2 (LocalGlobal₂.zeroOf l3)
theorem localGlobalSemisimple_of_galoisRepExists (l3 : GaloisRepExistsAlmostEverywhere) (h : LocalGlobal₂.LocalGlobalSemisimple₂) : LocalGlobalSemisimple ∧ GaloisRepresentationExists := ⟨(LocalGlobal₂.localGlobalImplications_holds l3).1 h, LocalGlobal₂.allOf l3 h⟩
theorem localGlobalFull_of_galoisRepExists (l3 : GaloisRepExistsAlmostEverywhere) (h : LocalGlobal₂.LocalGlobalFull₂) : LocalGlobalFull ∧ ∀ k, FontaineMazurIrreducible k → FontaineMazurExactUnramified k := ⟨(LocalGlobal₂.localGlobalImplications_holds l3).2.1 h, LocalGlobal₂.levOf h⟩
theorem reciprocityAtAllUnramified_of_l4_l3_l3irr {k : Kind} (l4 : FontaineMazurIrreducible k) (l3 : GaloisRepresentationExists) (i : GaloisRepresentationIrreducible) : ReciprocityAtAllUnramified k := (ccAe basic).2.2 k l4 l3 i
theorem oddTwo {k : Kind} (l4 : FontaineMazurIrreducible k) : OddTwo k := LocalGlobal₂.twoOf k l4
theorem oddSign {k : Kind} (s : LocalGlobal₂.ConjugateSelfDualPairingSymmetric) (l4 : FontaineMazurIrreducible k) : OddSign k ∧ LocalGlobal₂.OddCases k :=
  ⟨LocalGlobal₂.signOf s k l4, LocalGlobal₂.oddCases k (LocalGlobal₂.signOf s k l4) (oddTwo l4)⟩
end RegularReciprocity.ReciprocityAssembly₂
