import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.HeckeRingsGaloisPoints
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.SolubleDescent
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.Assembly.VanishingBelowMiddleDegree.TrivialCharacter
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.ScaledMultisetPolynomials
section
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace WeightedShifting
namespace CompletelySplitPrime

theorem exists_ell : GaloisOfStatements.ExistsEll := by
  intro F _ _ T S
  classical
  have hc : ChebDen := WeilDeligneTheory.chebDen ClassFieldsTheory.chebotarev_holds₂
  have d1 : HasDirichletDensityOne Set.univ := AutomorphicRepresentationsGL.dens_univ ClassFieldsTheory.chebotarev_holds₂
  have hF : FiniteDimensional ℚ F := inferInstance
  obtain ⟨l, hl, -, -, hn, -, hD⟩ := pick_split (N := F) hc hF d1 d1
    (T.sup id + S.sup fun w => Ideal.absNorm w.asIdeal)
  refine ⟨l, hl, fun hT => ?_, MiddleDegreeVanishing.PlacesUpToConjugation.splitC hl hD, fun w hw hlw => ?_⟩
  · have := Finset.le_sup (f := id) hT
    simp only [id] at this
    omega
  · have h1 := MiddleDegreeVanishing.PlacesUpToConjugation.absNorm_eq hl hD w hlw
    have h2 := Finset.le_sup (f := fun w : AdelicSymplecticBasics.Pl F => Ideal.absNorm w.asIdeal) hw
    omega

end CompletelySplitPrime
end WeightedShifting
end
end
section
namespace WeightedShifting
namespace SplitPrimeSatakeParameter

theorem existsEll_holds : GaloisOfStatements.ExistsEll := CompletelySplitPrime.exists_ell

theorem satPar_holds : GaloisOfStatements.SatPar := SatakeParabolicCompatibility.sat_par

end SplitPrimeSatakeParameter
end WeightedShifting
end
section
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace GenericElementNonzero₂

theorem genericElementNonzero_holds (hSE : GaloisOfStatements.SatEv) : GaloisOfStatements.GenericElementNonzero := by
  intro hPS F _ _ p _ ι n P wt S ℓ hn hwt hS hp hSph hℓ hspl hℓS
  obtain ⟨σ, hσ⟩ := hPS F n P wt hwt
  suffices h : ∀ᶠ j : ℤ in atTop, thP p ι n S P (siegelSatake p n S j (gen p (2 * n) S ℓ)) ≠ 0 by
    obtain ⟨j₀, hj⟩ := eventually_atTop.1 h
    exact ⟨j₀, hj⟩
  have hfin : {w : Pl F | (ℓ : 𝓞 F) ∈ w.asIdeal}.Finite :=
    Set.finite_coe_iff.mp (AutomorphicCohomology.ConjugatePlacePairs.finite_over (E := F) hℓ)
  have hall : ∀ᶠ j : ℤ in atTop, ∀ w ∈ hfin.toFinset,
      thP p ι n S P (siegelSatake p n S j (heckeResultantGenericElement (2 * n) ℓ (tu p (2 * n) S w))) ≠ 0 :=
    (eventually_all_finset _).2 fun w hw => PlaceEigenvalueEvaluation.place_ev hSE SplitPrimeSatakeParameter.satPar_holds ι P ℓ hn hS hp hSph hℓ
      hspl hℓS σ hσ ((Set.Finite.mem_toFinset hfin).1 hw)
  filter_upwards [hall] with j hj
  rw [gen, finprod_mem_eq_finite_toFinset_prod _ hfin, map_prod, map_prod]
  exact Finset.prod_ne_zero_iff.2 hj

end GenericElementNonzero₂
end WeightedShifting

end
end
