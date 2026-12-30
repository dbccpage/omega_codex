import Gln.Reciprocity.LocalLanglands.Conjugates.Propositions
import Gln.Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.InfinitesimalCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.ParameterOperations
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField

namespace LocalLanglandsTheory.ConjugatesUnderAutComplex
open AutomorphicRepresentationsGL (Cusp)
open ReciprocityAllWeights.GaloisAwayFromEll

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {r : ℕ} (Q : Cusp F (Fin r))

theorem lTwist_real : lTwist Q = Q.twAbs (((1 - (r : ℝ)) / 2 : ℝ) : ℂ) := congrArg Q.twAbs (by push_cast; rfl)

theorem choices : St_choices := fun F _ r Q pos => by
  have ops (v) := LocalCoefficients.Det.parOps LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal r (WeilDeligneTheory.ptV F v) Q
  refine ⟨fun v => (LocalCoefficients.locF_holds F r Q v).1, fun v => (((LocalCoefficients.locInf F r Q).1 v).1 _).2 rfl, fun v => (((LocalCoefficients.locInf F r Q).2 v).1 _).2 rfl,
    (LocalHarmonicAnalysis.flathAll F r Q).part ∅, Q.twAbs_val _, fun v => ?_, forall_congr' fun e => ?_, Q.twAbs (-((1 - (r : ℂ)) / 2)), ?_, ?_⟩
  · exact (congrArg (Cusp.par (WeilDeligneTheory.ptV F v)) (lTwist_real Q)).trans (((ops v).2.2.1 _).trans (ops v).2.2.2.1.symm)
  · rw [lTwist, inf_twAbs pos, Multiset.forall_mem_map_iff]
    exact forall₂_congr fun z _ => exists_congr fun a => ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  · exact (BaseChangeAndInduction.CuspFormLocalComponents₂.twAbs_add ..).trans (by rw [neg_add_cancel, BaseChangeAndInduction.CuspFormLocalComponents₂.twAbs_zero])
  · rintro Q₀ rfl
    rw [lTwist, BaseChangeAndInduction.CuspFormLocalComponents₂.twAbs_add, add_neg_cancel, BaseChangeAndInduction.CuspFormLocalComponents₂.twAbs_zero]

end LocalLanglandsTheory.ConjugatesUnderAutComplex
