import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobalAtP.GeometricLevels
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ExactParameters
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.PrimitiveTraces
open scoped NumberField Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.WeilGroupConjugation

theorem over_self_of_mem_decomposition (x : WeilDeligneTheory.Pt) {s : CharactersWithLocalConditions.G} (hs : s ∈ x.D) : WeilDeligneTheory.Ov x x s :=
  ⟨le_rfl, (Subgroup.mem_inf.1 hs).2, (MulAction.mem_stabilizer_iff.1 (Subgroup.mem_inf.1 hs).1).symm⟩

theorem weilGroup_conj_stable : WeilGroupNormalInDecomposition := fun x s g hs hg => ((over_self_of_mem_decomposition x hs).memW WeilDeligneTheory.weil).1 hg

theorem parameterChar_classFunction : ParameterCharClassFunction := fun x φ s g hs hg => by
  have h1 := congrFun (LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.paramChar_restrict_of_over (over_self_of_mem_decomposition x hs) φ) g
  rw [WeilDeligneTheory.restrictConjCharacter_of_mem hg] at h1
  have o1 : WeilDeligneTheory.Ov x x 1 := ⟨le_rfl, one_mem _, by simp⟩
  have h2 : AutomorphicRepresentationsGL.resP x x s φ = φ := by
    rw [(WeilDeligneDictionary.indep.2.1 x x s 1 (over_self_of_mem_decomposition x hs) o1).1, WeilDeligneDictionary.indep.2.2 x φ]
  rw [h2] at h1
  exact h1.symm

end RegularReciprocity.WeilGroupConjugation
namespace RegularReciprocity.LocalGlobal₂
theorem localGlobalAtPImplication_holds : LocalGlobalAtPImplication :=
  RegularReciprocity.WeilGroupConjugation.localGlobalAtPImplication_of_charClassFunction (fun hL3 => RegularReciprocity.WeilDeligneComparison₂.sphericalCompatibility_of_galoisRepExists hL3) (LocalCorrespondence.MOD_of_supercuspidalCorrespondenceExists LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) LocalCorrespondence.Fin0.modelExistsAtPoint_holds (LocalCoefficients.Det.parOps LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal)
    RegularReciprocity.WeilDeligneComparison₂.recI WeilDeligneDictionary.flat WeilDeligneDictionary.indep RegularReciprocity.WeilGroupConjugation.weilGroup_conj_stable RegularReciprocity.WeilGroupConjugation.parameterChar_classFunction
end RegularReciprocity.LocalGlobal₂
