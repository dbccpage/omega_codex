import Gln.Reciprocity.AllWeights.Assembly.MainTheorems.BaseHypothesesProof
import Gln.Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.LocalLanglandsUniqueness
import Gln.Reciprocity.AllWeights.GaloisRepresentations.WeightMonodromy.Main
import Gln.Reciprocity.AllWeights.GaloisRepresentations.FrobeniusSemisimplicity.Theorems
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.CompatibilityAtEll
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.DeRham
import Gln.PadicHodgeTheory.DeRham.Global.Main
import Gln.Reciprocity.FontaineMazur.Conclusions.EllipticCurves
import Gln.Functoriality.SmallRank.Assembly.CuspForms.Main

open FontaineMazurTheory FontaineMazurTheory.Automorphy FontaineMazurTheory.Automorphy.Parameters

theorem ReciprocityAllWeights.AdmissibleFields₃.classes : Borrowed ∧ Correspondence ∧ Modularity :=
  ⟨⟨Fields.monomialArtin_of_towers ReciprocityAllWeights.base.1, ReciprocityAllWeights.base.2.1, fun E _ _ cm _ => ((RamanujanSelberg.main ℚ).2.2.2.2 E).2 (.inr cm)⟩,
    ⟨ReciprocityAllWeights.base.2.2.1, ReciprocityAllWeights.base.2.2.2.1⟩, ⟨ReciprocityAllWeights.base.2.2.2.2.1, ReciprocityAllWeights.base.2.2.2.2.2⟩⟩

theorem ReciprocityAllWeights.AdmissibleFields₃.everyField : (GlobalDeRham.ArithmeticRepresentationsAreDeRham ∧ ReciprocityAllWeights.WeightMonodromy₂.WeightMonodromy ∧ ReciprocityAllWeights.CorrespondenceIsUnique) ∧
    (ReciprocityAllWeights.FrobeniusSemisimplicity₂.FrobeniusSemisimplicity ∧ ReciprocityAllWeights.FrobeniusSemisimplicity₂.ForTateTwists ∧ ReciprocityAllWeights.FrobeniusSemisimplicity₂.StrongCompatibility ∧ ReciprocityAllWeights.FrobeniusSemisimplicity₂.StrongIndependence) ∧
    ReciprocityAllWeights.LocalGlobalCompatibility.FontaineLocalGlobalCompatibility ∧ ReciprocityAllWeights.LocalGlobalCompatibility.WeilDeligneDefinitionsAgree ∧ ReciprocityAllWeights.LocalGlobalCompatibility.DeRhamDefinitionsAgree ∧ ReciprocityAllWeights.LocalGlobalCompatibility.RingsAgree := by
  obtain ⟨_, _, _⟩ := ReciprocityAllWeights.AdmissibleFields₃.classes
  exact ⟨⟨GlobalDeRham.arithmeticRepresentationsAreDeRham, ReciprocityAllWeights.WeightMonodromy₂.weightMonodromy, ReciprocityAllWeights.correspondenceIsUnique⟩, ReciprocityAllWeights.FrobeniusSemisimplicity₂.all_of,
    ReciprocityAllWeights.LocalGlobalCompatibility.fontaineLocalGlobalCompatibility_of ReciprocityAllWeights.base.2.2.1, ReciprocityAllWeights.LocalGlobalCompatibility.weilDeligneDefinitionsAgree_at_ell, ReciprocityAllWeights.LocalGlobalCompatibility.deRhamAgrees, ReciprocityAllWeights.LocalGlobalCompatibility.ringsAgree⟩
