import Gln.Reciprocity.FontaineMazur.Automorphy.MainTheorems
import Gln.Reciprocity.FontaineMazur.Automorphy.Parameters.LocalGlobalCompatibility
import Gln.Reciprocity.FontaineMazur.Conclusions.EveryPlace
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
import Gln.Functoriality.SmallRank.EllipticCurves.HasseWeil.Main

instance FontaineMazurTheory.Automorphy.Parameters.correspondence : FontaineMazurTheory.Automorphy.Parameters.Correspondence := ⟨LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal, LocalLanglandsCorrespondence.Top.theoremC⟩
instance FontaineMazurTheory.Automorphy.Parameters.modularity : FontaineMazurTheory.Automorphy.Parameters.Modularity := ⟨TotallyRealModularity.modFld, TotallyRealModularity.localFactorNonIntegralJ_holds⟩
theorem FontaineMazurTheory.parametersExist : ∃ (𝔔 : ∀ p, FontaineMazurTheory.Local.Parameters.PrimeAbove (AlgebraicClosure ℚ) p) (𝒮 : Set (FontaineMazurTheory.Local.Parameters.Parameter 𝔔)), FontaineMazurTheory.IsLocalLanglands 𝒮 := FontaineMazurTheory.Automorphy.Parameters.exists_isLocalLanglands
theorem FontaineMazurTheory.haveTheirForms : FontaineMazurTheory.GeometricRepresentationsHaveTheirForms := FontaineMazurTheory.geometricRepresentationsHaveTheirForms
theorem FontaineMazurTheory.hasseWeilTrue : FontaineMazurTheory.HasseWeilWithTrueFactors := FontaineMazurTheory.hasseWeilWithTrueFactors
