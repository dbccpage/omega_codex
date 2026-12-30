import Gln.Reciprocity.FontaineMazur.Automorphy.Conditional.Main
import Gln.Reciprocity.FontaineMazur.Automorphy.HasseWeil.Main
import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.SolubleRadical
import Gln.Functoriality.SmallRank.GaloisRepresentations.Polarisable.Main
import Gln.Functoriality.SmallRank.Assembly.CuspForms.Main

instance FontaineMazurTheory.Automorphy.borrowed : FontaineMazurTheory.Automorphy.Borrowed :=
  ⟨FontaineMazurTheory.Automorphy.Fields.monomialArtin_of_towers SolubleTowers.towers, UnitaryTraceFormula.galWeak, fun E _ _ cm _ => ((RamanujanSelberg.main ℚ).2.2.2.2 E).2 (.inr cm)⟩

theorem FontaineMazurTheory.automorphic : FontaineMazurTheory.PureRepresentationsAreAutomorphic ℚ RamanujanSelberg.Form.Tempered := FontaineMazurTheory.pureRepresentationsAreTempered (RamanujanSelberg.main ℚ).2.1

theorem FontaineMazurTheory.automorphicAtGoodPrimes : FontaineMazurTheory.PureRepresentationsMatchAtGoodPrimes ℚ RamanujanSelberg.Form.IsTemperedAtAlmostAllPlaces := FontaineMazurTheory.pureRepresentationsMatchAtGoodPrimes

theorem FontaineMazurTheory.hasseWeil : FontaineMazurTheory.HasseWeilForPureRepresentations := FontaineMazurTheory.hasseWeilForPureRepresentations
