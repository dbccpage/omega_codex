import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.FixedVectorRefinement
open scoped NumberField Matrix Classical
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace EichlerShimuraIwahori
theorem iwahoriInertiaUnipotent_of (h : EichlerShimuraIwahori.EichlerShimuraIwahoriAnyRank) : DeRhamReciprocity.F.ResidualRamificationStatements.IwahoriInertiaUnipotent := by
  intro p _ ι K _ π r P hF hc hra ha hs hP hsp hp hI
  exact EichlerShimuraIwahori.IwahoriInertiaUnipotent₂.inertia_sub_one_pow_eq_zero_of_iwahori h ι K 2 (by norm_num) π r P hF hc hra ha hs hP hsp hp hI
theorem inertia_unipotent_of_split_iwahori (h : EichlerShimuraIwahori.EichlerShimuraIwahoriAnyRank) {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (n : ℕ)
    (hn : 0 < n) (π : Cusp K (Fin n)) (r : Rep n (Ol p)) (P : Ideal Zb) (hF : PolarisedDeformation.Fd K) (hc : PolarisedDeformation.IsUnitaryConjSelfDual π)
    (hra : π.IsRegularAlgebraic) (ha : AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf n) r) (hs : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r)) (hP : P.IsMaximal)
    (hsp : PolarisedDeformation.Spl K P) (hp : (p : Zb) ∉ P) (hI : PolarisedDeformation.HasIwahoriFixedVector π P) :
    ∀ g ∈ Ine P ⊓ Gal K, ((gen r g).val - 1) ^ n = 0 :=
  EichlerShimuraIwahori.IwahoriInertiaUnipotent₂.inertia_sub_one_pow_eq_zero_of_iwahori h ι K n hn π r P hF hc hra ha hs hP hsp hp hI
end EichlerShimuraIwahori
