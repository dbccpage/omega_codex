import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobalAtP.Statements
import Gln.Reciprocity.RegularWeight.PadicGroups.ParahoricVectors.UnipotentInertia

open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedVariables false

noncomputable section
namespace SemistableCompatibility.Z

theorem liftGOf : LiftGOf := by
  intro hL hG b2 h5 lift p n₀ m _ ι K _ μ μ' R R' π' P₀ n1 fK mu rep unr aut cg span off drR reg drR' pure stb hP₀ hp
  have : FiniteDimensional ℚ K := fK.1.fd
  obtain ⟨Y', av', -, hY'⟩ := b2 p K Unit (fun _ => n₀ * m) (fun _ => R) K fK (fun _ => rep) inferInstance
  obtain ⟨L, _, π, ext, ra, att, phi⟩ := lift p n₀ m ι K μ μ' R R' π' P₀ n1 fK mu rep unr aut cg span off drR reg
    drR' pure stb hP₀ hp Y' av'
  have hKL : K ≤ L := NormFunctor.MonodromyRankSemisimple.le_of_chain ext.chain
  have : FiniteDimensional ℚ L := ext.fd.1.fd
  have cm : IsCMField L := NormFunctor.MonodromyRankSemisimple.cm_of_fd ext.fd
  have ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal L) (gen R) := NormFunctor.MonodromyRankSemisimple.semiS_of_spanR span (hY' L hKL inferInstance ext.disj)
  have hn : 0 < n₀ * m := by omega
  refine (hG p).down _ K L P₀ R hKL inferInstance fun j hj => ?_
  let FC1 : AutomorphicRepresentationsGL.FC (n₀ * m) := ⟨L, inferInstance, π⟩
  obtain ⟨R₀, N₀, hwd, htr⟩ := h5 p (n₀ * m) ι FC1 R P₀ hP₀ j hn ⟨inferInstance, Or.inr inferInstance⟩ ra
    ⟨att, ss⟩ hj
  obtain ⟨V, hV⟩ := (hL p).ex (n₀ * m) (FC1.pt P₀ hP₀) j ι R R₀ N₀ hj hwd
  have hPW : IsWeilDeligneRepAtPlaceOverP (FC1.pt P₀ hP₀) j ι R V := ⟨R₀, N₀, hwd, hV⟩
  have hsup := (hL p).sup _ (FC1.pt P₀ hP₀) j ι R₀ N₀ V (FC1.normalizedTwistParameter P₀ hP₀) hj hV htr
  have hE : RegularReciprocity.FullCompatibilityAwayFromP.ExponentsWithinHalf (FC1.normalizedTwistParameter P₀ hP₀) := NormFunctor.MonodromyRankSemisimple.expC_rec π hn ra P₀ hP₀
  have tightHullExists₂ := PhiModuleTheory.N.l10 (WeilDeligneTheory.locOf (FC1.pt P₀ hP₀)) V.par (FC1.normalizedTwistParameter P₀ hP₀) (NormFunctor.MonodromyRankSemisimple.lawsLoc _)
    (RegularReciprocity.FullCompatibilityAwayFromP.segInj _) (RegularReciprocity.FullCompatibilityAwayFromP.dimPos (NormFunctor.MonodromyRankSemisimple.lawsLoc _)) hsup (RegularReciprocity.FullCompatibilityAwayFromP.of_exponentsWithinHalf hE)
  obtain ⟨J, hJ⟩ := (hL p).ty _ (FC1.pt P₀ hP₀) j ι R V hPW
  have hrk := (hL p).rk _ (FC1.pt P₀ hP₀) j ι R V J hj hPW hJ
  have heq : V.par = FC1.normalizedTwistParameter P₀ hP₀ := tightHullExists₂.2 fun k => le_antisymm (tightHullExists₂.1 k) (by
    rw [hrk k, NormFunctor.GaleRyserInequalities.monodromyRank_eq_jordanTypePowerRank]
    exact phi hP₀ j J hj hJ k)
  exact (hL p).small _ (FC1.pt P₀ hP₀) j ι R V hj hPW (heq ▸ hE)

end SemistableCompatibility.Z
