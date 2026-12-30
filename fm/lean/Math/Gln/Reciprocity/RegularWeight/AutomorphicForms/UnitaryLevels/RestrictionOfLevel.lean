import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryLevels.CharacterTwist
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.LeviDoubleCosets
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryLevels.ProjectionAndSection
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryLevels.LevelMapAlgebra
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryLevels.LeviSectionComponents
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.LeviEmbedding
section

noncomputable section
namespace IntegralDuality

theorem rmN : Classicality.SectionRestrictionMapDefs.RmN := rmN_of_dcL Classicality.LeviDoubleCosetTheorem.leviDoubleCosets_holds

end IntegralDuality

end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl IsLev)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
open NormFunctor (IwahoriPowerSubgroupPi piQ diamondElementPi LvJ levelAwayFromPrime)
open Classicality Classicality.SectionRestrictionMapDefs Classicality.T
open IntegralDuality.UnitaryBlockComponents (blk)
open IntegralDuality.PlaceTransportTheta (trP thH leviEmbedding cPc)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
theorem rcLev : RcLev := by
  intro _ L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 h1 h2 h3 h4 h5 h6 h7 h8 n k hk
  obtain ⟨hkK, hkp⟩ := Subgroup.mem_inf.1 hk
  have hkp' : (𝒬₂.D n).p k ∈ IwahoriPowerSubgroupPi (Λ₂.w n) Rank.r (l ^ n) := Subgroup.mem_comap.1 hkp
  have hsec := rmSec L l q U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E Lc pv κ 𝒢 h1 h2 h3 h4 h5 h6 h7 h8 k (h6.K ▸ hkK)
  refine ⟨⟨(𝒢.sA k).1, hsec.2⟩, Subgroup.mem_inf.2 ⟨?_, Subgroup.mem_comap.2 ?_⟩, rfl⟩
  · rw [h5.K, Subgroup.mem_subgroupOf]; exact hsec.1
  · have e : (𝒬t.D n).p ⟨(𝒢.sA k).1, hsec.2⟩ = leviEmbedding h4 n ((𝒬₂.D n).p k) := funext fun i => by
      rw [h5.proj]
      show unitaryLocalComponent (Λ.w n i) (𝒢.sA k).1 = _
      rw [LeviSectionComponents.sa_cmp 𝒢.prA 𝒢.sA 𝒢.isSiegelProjectionA 𝒢.hsA (Λ.w n i) (Λ₂.w n (Fin.natAdd q i)) (cPc h4 n i)]
      show _ = blk (trP (h4.fst n i).fst.symm Rank.r ((𝒬₂.D n).p k (Fin.castAdd q i)),
        thH (UnitaryLift.cL (cPc h4 n i)) Rank.r ((𝒬₂.D n).p k (Fin.natAdd q i)))
      rw [h6.proj, h6.proj, LeviSectionComponents.trP_cmpGL]
    rw [e]
    exact (LeviEmbeddingLevelMembership.leviMemLevelIff_holds L l q U Λ Λ₂ h4 n (l ^ n) _).2 hkp'
end IntegralDuality

end
end
