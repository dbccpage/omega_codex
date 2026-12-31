import Gln.Reciprocity.RegularWeight.Families.Classicality.ClassicalQuotient
import Gln.Reciprocity.RegularWeight.Families.CoefficientRings.DistributionTransport
import Gln.Reciprocity.RegularWeight.Families.CoefficientRings.PowerSeriesPresentation
section

noncomputable section
namespace Classicality
namespace BadModuleTransport
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D PhiModuleTheory.O

theorem kap_eq {F : Type} [Field F] {O : Subring F} {B : Type} [CommRing B] [Algebra O B] {J : Type} [Fintype J]
    (μ : J → ℤ) (u : J → Oˣ) : kapPow (A := B) μ u = ∏ j, Units.map (algebraMap O B).toMonoidHom (u j) ^ μ j := rfl

section
variable {F : Type} [Field F] {O : Subring F} {B B' : Type} [CommRing B] [CommRing B'] [Algebra O B]
  [Algebra O B'] (e : B ≃+* B') (hO : ∀ o, e (algebraMap O B o) = algebraMap O B' o)
include hO

theorem monomialEval_map (L : LocalDataAtP O) (s : ℕ) (S : Finset L.Emb) (j : CosetMonomialIndex L s S) (p : Pt L s S) :
    cosetMonomialValue L s S B' j p = e (cosetMonomialValue L s S B j p) := by
  unfold cosetMonomialValue
  split_ifs
  · simp [Finsupp.prod, map_prod, map_pow, hO]
  · rw [map_zero]

theorem kap_map {J : Type} [Fintype J] (μ : J → ℤ) (u : J → Oˣ) :
    ((kapPow (A := B') μ u : B'ˣ) : B') = e ((kapPow (A := B) μ u : Bˣ) : B) := by
  have : Units.map (e : B →+* B').toMonoidHom (kapPow (A := B) μ u) = kapPow (A := B') μ u := by
    rw [kap_eq, kap_eq, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_zpow]
    congr 1
    ext
    simp [hO]
  rw [← this]; rfl

theorem weightTwist_map (L : LocalDataAtP O) (s : ℕ) (S : Finset L.Emb) (lam i : L.Emb → Fin L.m → ℤ) (γ : L.IntegralMatrix₂)
    (p : Pt L s S) : twW L s S B' lam i γ p = e (twW L s S B lam i γ p) := by
  simp only [twW, map_mul, map_prod, map_pow, hO, kap_map e hO]
end

theorem isBad {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (s : ℕ) (A : Type) [CommRing A] (ϖ : A)
    (𝔪 : Ideal A) {B B' : Type} [CommRing B] [CommRing B'] [Algebra A B] [Algebra O B] [Algebra A B']
    [Algebra O B'] (e : B ≃+* B') (hA : ∀ a, e (algebraMap A B a) = algebraMap A B' a)
    (hO : ∀ o, e (algebraMap O B o) = algebraMap O B' o) (lam i : L.Emb → Fin L.m → ℤ) (M : ProfiniteCoefficientModule A L.IwahoriTorusMonoid)
    (h : IsBad L s A ϖ 𝔪 B lam i M) : IsBad L s A ϖ 𝔪 B' lam i M := by
  obtain ⟨K, ε, hK, hD, hR⟩ := h
  refine ⟨fun δ x y => e (K δ x y), ε.trans (LinearEquiv.piCongrRight fun _ => DistributionModuleTransport.lin e hA),
    DistributionModuleTransport.ker e hA hK, DistributionModuleTransport.isDistributionModule_transport e hA hK hD, fun γ => ?_⟩
  have := DistributionModuleTransport.repr e (ev' := cosetMonomialValue L s Finset.univ B')
    (W' := fun p _ _ => twW L s Finset.univ B' lam i γ.1 p)
    (fun j p => monomialEval_map e hO L s _ j p) (fun p _ _ => weightTwist_map e hO L s _ lam i γ.1 p) (hR γ)
  rw [hA] at this
  exact this

end BadModuleTransport
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open AdelicSymplecticBasics (Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa GLq localComponentGL)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)

noncomputable section
namespace Classicality
namespace CoefficientRingComparison

theorem linkBOf : T.LinkBOf := by
  intro hQ _ l _ E L _ _ q U _ Λ 𝒬 ix J S hA hB _ O' _ LB 𝔇 W ϖ s B _ _ _ eB lam i M u 𝒦 z f w₀ _
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  let iA : Algebra (PS E hA) (PS E hB) := (eB.toRingHom.comp (algebraMap (PS E hA) B)).toAlgebra
  let iO : Algebra O' (PS E hB) := (eB.toRingHom.comp (algebraMap O' B)).toAlgebra
  have hC : ∀ (h : ℕ) (x : OE E), algebraMap (OE E) (PS E h) x = MvPowerSeries.C x := fun h x => by
    simp [MvPowerSeries.algebraMap_apply]
  have : IsScalarTower (OE E) (PS E hA) (PS E hB) := IsScalarTower.of_algebraMap_eq fun x => by
    rw [hC, hC]; exact (h12 x).2.symm
  have hsurj : Function.Surjective (algebraMap (PS E hA) (PS E hB)) := eB.surjective.comp h11
  have hbad := BadModuleTransport.isBad LB s (PS E hA) (MvPowerSeries.C ϖ) (maximalIdeal _) (B' := PS E hB) eB
    (fun a => rfl) (fun o => rfl) lam i M h14
  exact hQ l E L q U Λ 𝒬 ix J S hA hB O' LB 𝔇 W ϖ s lam i M u 𝒦 z f w₀ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hsurj
    (fun x => (h12 x).1) h13 hbad h15 h16 h17 h18 h19

end CoefficientRingComparison
end Classicality
end
end
section

namespace Classicality

theorem linkBOf_holds : Classicality.T.LinkBOf := CoefficientRingComparison.linkBOf

theorem quotient_powerSeries_holds : Classicality.T.PowerSeriesQuotientByLinear := PowerSeriesPresentationQuotient.quotient_powerSeries

end Classicality

end
