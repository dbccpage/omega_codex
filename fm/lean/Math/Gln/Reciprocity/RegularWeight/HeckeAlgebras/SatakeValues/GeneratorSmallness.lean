import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.LimitRepresentation
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.AuxiliaryPrimeChoice
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.BrauerNesbitt
section

open ChangeOfWeight Filter NumberField CategoryTheory
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace SmallGenerators
open T UnitTorsionStatements
def UniformizerSmall : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ M s, (∀ o, o F.v₀ = true → IsSidonDirection (Z := Z) (o := o) M s) →
  ∀ o (Φ : PowerSeriesCellFamily Z o), Φ.Ok → ∀ j, ∀ z' : ConePolynomialRing F →+* Ql l, (∀ b, z' (Φ.ρ₀ b) = Φ.pointOnThirdRing b) →
    (∀ b, (∀ x : ModP Φ j, b • x = 0) → z' b = 0) → ‖z' (weightSpaceMap Φ (MvPowerSeries.C F.ϖ))‖ < 1
def LeviGeneratorsSmall : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ M s, (∀ o, o F.v₀ = true → IsSidonDirection (Z := Z) (o := o) M s) →
  ∀ o (Φ : PowerSeriesCellFamily Z o), Φ.Ok → ∀ j, ∀ z' : ConePolynomialRing F →+* Ql l, (∀ b, z' (Φ.ρ₀ b) = Φ.pointOnThirdRing b) →
    (∀ b, (∀ x : ModP Φ j, b • x = 0) → z' b = 0) →
    ∀ x, ∀ w : ∀ n, F.𝒬₂.WeylInvariantLevelRing F.I n, (∀ n, InvariantRing.val _ _ (w n) = Z.ρ n (F.𝒬t.laurentToHecke F.I n (blockEsymmSub (firstBlock Rank.r) 𝒢.τ x))) →
      ‖z' (fun n => MvPolynomial.C (TensorExtensionRing.inl _ _ _ (w n)))‖ < 1
def LeviGeneratorsSmallOf : Prop := IntPt → ResidualCentralCharacter → ResSep → CentralElementsAction → PrincipalSplitPrimeExists → RayClassFieldExists → LeviGeneratorsSmall
end SmallGenerators
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField CategoryTheory
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ResidualTorusValues
open T UnitTorsionStatements SmallGenerators
def ResidualTorusValue : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ M s, (∀ o, o F.v₀ = true → IsSidonDirection (Z := Z) (o := o) M s) →
  ∀ o (Φ : PowerSeriesCellFamily Z o), Φ.Ok → ∀ j, ∀ z' : ConePolynomialRing F →+* Ql l, (∀ b, z' (Φ.ρ₀ b) = Φ.pointOnThirdRing b) →
    (∀ b, (∀ x : ModP Φ j, b • x = 0) → z' b = 0) → ∀ i : Fin q, ∃ tv : Fin (2 * Rank.r) → Ql l,
      (∀ x : Fin q × Bool × Fin (2 * Rank.r + 1), x.1 = i → ∀ w : ∀ n, F.𝒬₂.WeylInvariantLevelRing F.I n,
        (∀ n, InvariantRing.val _ _ (w n) = Z.ρ n (F.𝒬t.laurentToHecke F.I n (blockEsymmSub (firstBlock Rank.r) 𝒢.τ x))) →
        z' (fun n => MvPolynomial.C (TensorExtensionRing.inl _ _ _ (w n))) =
          ((if x.2.1 then firstBlock Rank.r else (firstBlock Rank.r)ᶜ).val.map tv).esymm x.2.2 -
          ((if x.2.1 then firstBlock Rank.r else (firstBlock Rank.r)ᶜ).val.map
            fun a => (((𝒢.τ (i, a) : (OE E)ˣ) : OE E) : Ql l)).esymm x.2.2) ∧
      Finset.univ.val.map tv = Finset.univ.val.map (fun a => (((𝒢.τ (i, a) : (OE E)ˣ) : OE E) : Ql l)) ∧
      ‖((firstBlock Rank.r).val.map tv).prod - ∏ a ∈ firstBlock Rank.r, (((𝒢.τ (i, a) : (OE E)ˣ) : OE E) : Ql l)‖ < 1
def ResidualTorusValueOf : Prop := IntPt → ResidualCentralCharacter → CentralElementsAction → PrincipalSplitPrimeExists → RayClassFieldExists → ResidualTorusValue
end ResidualTorusValues
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField CategoryTheory
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace BlockSymmetricValues
open T UnitTorsionStatements SmallGenerators ResidualTorusValues
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F}
def vz (𝒢 : PointGaloisData Z) (z' : ConePolynomialRing F →+* Ql l) (x : Fin q × Bool × Fin (2 * Rank.r + 1)) : Ql l :=
  if h : ∃ w : ∀ n, F.𝒬₂.WeylInvariantLevelRing F.I n, ∀ n, InvariantRing.val _ _ (w n) = Z.ρ n (F.𝒬t.laurentToHecke F.I n (blockEsymmSub (firstBlock Rank.r) 𝒢.τ x)) then
    z' (fun n => MvPolynomial.C (TensorExtensionRing.inl _ _ _ (h.choose n))) else 0
def cv (𝒢 : PointGaloisData Z) (z' : ConePolynomialRing F →+* Ql l) (i : Fin q) (b : Bool) (d : ℕ) : Ql l :=
  if h : d < 2 * Rank.r + 1 then vz 𝒢 z' (i, b, ⟨d, h⟩) +
    ((if b then firstBlock Rank.r else (firstBlock Rank.r)ᶜ).val.map fun a => (((𝒢.τ (i, a) : (OE E)ˣ) : OE E) : Ql l)).esymm d else 0
end
def BlockValuesMulEsymm : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ M s, (∀ o, o F.v₀ = true → IsSidonDirection (Z := Z) (o := o) M s) →
  ∀ o (Φ : PowerSeriesCellFamily Z o), Φ.Ok → ∀ j, ∀ z' : ConePolynomialRing F →+* Ql l, (∀ b, z' (Φ.ρ₀ b) = Φ.pointOnThirdRing b) →
    (∀ b, (∀ x : ModP Φ j, b • x = 0) → z' b = 0) → ∀ (i : Fin q) (d : ℕ), d ≤ 2 * Rank.r →
      ∑ k ∈ Finset.range (d + 1), cv 𝒢 z' i true k * cv 𝒢 z' i false (d - k) =
        (Finset.univ.val.map fun a => (((𝒢.τ (i, a) : (OE E)ˣ) : OE E) : Ql l)).esymm d
def BlockDeterminantSmall : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ M s, (∀ o, o F.v₀ = true → IsSidonDirection (Z := Z) (o := o) M s) →
  ∀ o (Φ : PowerSeriesCellFamily Z o), Φ.Ok → ∀ j, ∀ z' : ConePolynomialRing F →+* Ql l, (∀ b, z' (Φ.ρ₀ b) = Φ.pointOnThirdRing b) →
    (∀ b, (∀ x : ModP Φ j, b • x = 0) → z' b = 0) → ∀ i : Fin q,
      ‖vz 𝒢 z' (i, true, ⟨Rank.r, by omega⟩)‖ < 1
def BlockValuesMulEsymmOf : Prop := IntPt → ResidualCentralCharacter → CentralElementsAction → PrincipalSplitPrimeExists → RayClassFieldExists → BlockValuesMulEsymm
def BlockDeterminantSmallOf : Prop := IntPt → ResidualCentralCharacter → CentralElementsAction → PrincipalSplitPrimeExists → RayClassFieldExists → BlockDeterminantSmall
end BlockSymmetricValues
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField CategoryTheory IsLocalRing
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq siegel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace WeightSpaceBounds
open T UnitTorsionStatements
def WeightSpaceBoundGL : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ o (Φ : PowerSeriesCellFamily Z o), Φ.Ok →
  ∃ D, FinAll (Y := GLLines L Rank.r) Φ.𝒳₂ F.PG IntegralDuality.InvariantDownwardFamily.all (bdG L Rank.r) D
def SiegelStratumBound : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ o (Φ : PowerSeriesCellFamily Z o), Φ.Ok →
  ∃ D, (Φ.𝒳₂.inf F.Gl.π).HasBoundedCohomology (F.Pt.comapGlobalGroup (siegel L).subtype) IntegralDuality.InvariantDownwardFamily.all (bdP F.Gl.π) D
def SiegelStratumBoundOf : Prop := IwahoriLevelBounds → SiegelStratumInflation → ConcreteClassicalityData → BrF → WeightSpaceBoundGL → SiegelStratumBound
def MonomialFiltrationData : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ o (Φ : PowerSeriesCellFamily Z o), Φ.Ok →
  IsNoetherianRing (PS E 2) ∧ IsAdicComplete (maximalIdeal (PS E 2)) (PS E 2) ∧
  ∃ (ϖ : PS E 2) (v w : (PS E 2)ˣ) (k h e : ℕ) (ls : List (PS E 2)), h < k ∧ (l : PS E 2) = ϖ ^ e * w ∧ 0 < e ∧ ϖ ∈ maximalIdeal (PS E 2) ∧ (∀ x ∈ ls, x ∈ maximalIdeal (PS E 2)) ∧
    IsTopologicallyNilpotentOn (maximalIdeal (PS E 2)) Φ.Mt ∧ CompactnessFiltrationData (F.Pt.comapGlobalGroup (siegel L).subtype) (Sum.inl ()) ϖ k ls Φ.Mt ∧ ϖ ^ h * (v : PS E 2) = Φ.uB
def MonomialFiltrationDataOf : Prop := MonomialModuleCompactness → MonomialModuleProperties → MonomialFiltrationData
def DiagonalMonomialAction : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ o (Φ : PowerSeriesCellFamily Z o), Φ.Ok →
  (∀ j k, j ≠ k → Φ.𝔞.a (F.Pt.t (Sum.inl ())) j k = 0) ∧ ∀ j, PowerSeries.C F.ϖ ^ LocalDataAtPrime.deg j ∣ Φ.𝔞.a (F.Pt.t (Sum.inl ())) j j
def MonomialFiltrationDataOfDiagonal : Prop := MonomialModuleCompactness → DiagonalMonomialAction → MonomialFiltrationData
def ConeLimitFiniteOfBounds : Prop := FinitenessAndCompactness → TwOf → TowerLongExactSequence → TwLaw → TwFin → TowerNakayama → TwDep → SiegelStratumBound → MonomialFiltrationData → ConeLimitFiniteOverWeightSpace
def ConeLimitFiniteOfDiagonal : Prop := FinitenessAndCompactness → MonomialModuleCompactness → IwahoriLevelBounds → SiegelStratumInflation → TwOf → TowerLongExactSequence → TwLaw → TwFin → TowerNakayama → TwDep → ConcreteClassicalityData → BrF → DiagonalMonomialAction → ConeLimitFiniteOverWeightSpace
end WeightSpaceBounds
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField CategoryTheory
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace SmallDeterminantReduction
open T UnitTorsionStatements SmallGenerators ResidualTorusValues BlockSymmetricValues WeightSpaceBounds
def BlockDeterminantSmallOfFinite : Prop := IntPt → ResidualCentralCharacter → CentralElementsAction → PrincipalSplitPrimeExists → RayClassFieldExists → ConeLimitFiniteOverWeightSpace → SiegelStratumBound → MonomialFiltrationData → CentralActsByCoefficients → BlockDeterminantSmall
def ResidualTorusValueOfFinite : Prop := IntPt → ResidualCentralCharacter → CentralElementsAction → PrincipalSplitPrimeExists → RayClassFieldExists → ConeLimitFiniteOverWeightSpace → SiegelStratumBound → MonomialFiltrationData → CentralActsByCoefficients → ResidualTorusValue
end SmallDeterminantReduction
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace PointCharacterEigenvalues
open T
def FrobeniusTracesOfZeta : Prop := BoundaryPointStatements.PointFactorsThroughUltrafilter → PointReducibility.LimitRepFrobeniusTraces
def ZCh : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ o (Φ : PowerSeriesCellFamily Z o), Φ.Ok → ∀ x : ∀ n, F.𝒬t.T F.I n,
  Φ.pointOnThirdRing (fun n => F.tU n (x n)) = Z.ζ (fun n => MvPolynomial.C (Z.ρW n (F.𝒬t.tW F.I n (x n))))
def PlF : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ n (w : Pl L), w ∉ F.PlacesWithAuxiliary n → cP w ≠ w →
  w ∈ PointReducibility.cA (l := l) 𝒢.c 𝒢.E₀ L →
  w ∈ 𝒢.W n ∧ cP w ∈ 𝒢.W n ∧ Ideal.absNorm (cP w).asIdeal = Ideal.absNorm w.asIdeal ∧ w ∉ UnitaryTraceFormula.ovP L l ∧ cP w ∉ UnitaryTraceFormula.ovP L l ∧
    w ∉ F.S ∧ cP w ∉ F.S ∧ cP (cP w) = w ∧ cP w ≠ w ∧ (∀ a, w ≠ F.Λ₂.w n a) ∧ (∀ a, cP w ≠ F.Λ₂.w n a) ∧
    ∀ a, w ≠ F.Λ.w n a ∧ w ≠ cP (F.Λ.w n a)
def FrC : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ (w : Pl L) (φ : G), FrAt w φ → FrAt (cP w) (𝒢.cx * φ * 𝒢.cx⁻¹)
def EigenvalueSumsEqTrace : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (A : GL (Fin m) (Ql l)) (c : Ql l),
  (eig A.val).esymm 1 = A.val.trace ∧ ((eig A.val).map fun x => c / x).esymm 1 = c * (A⁻¹).val.trace
end PointCharacterEigenvalues
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace PointValueLimit
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  [IsDiscreteValuationRing (OE E)] {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F}
theorem zetaLim_of (hZ : Z.Ok) (hU : ∀ b : ∀ n, MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n),
    (∀ᶠ n in (U : Filter ℕ), b n = 0) → Z.ζ b = 0) (a : ℕ → ℕ) (u : AutomorphyLiftingStatement.Ql l)
    (ha : ∀ K : ℕ, ∀ᶠ n in (U : Filter ℕ), ‖((a n : ℕ) : AutomorphyLiftingStatement.Ql l) - u‖ ≤ ‖(l : AutomorphyLiftingStatement.Ql l)‖ ^ K) :
    Z.ζ (fun n => ((a n : ℕ) : MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n))) = u := by
  have hl1 : ‖(l : AutomorphyLiftingStatement.Ql l)‖ < 1 := by
    have : (l : AutomorphyLiftingStatement.Ql l) = algebraMap ℚ_[l] (AutomorphyLiftingStatement.Ql l) (l : ℚ_[l]) := (map_natCast _ _).symm
    rw [this]
    exact (PadicAlgCl.norm_extends l _).trans_lt Padic.norm_p_lt_one
  have hnat : ∀ m : ℕ, ‖(m : AutomorphyLiftingStatement.Ql l)‖ ≤ 1 := fun m => AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 (natCast_mem (AutomorphyLiftingStatement.Ol l) m)
  have hv1 : ∀ b, ‖Z.ζ b‖ ≤ 1 := fun b => AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 (Subring.mem_inf.1 (hZ.val b)).2
  have key : ∀ K : ℕ, ‖Z.ζ (fun n => ((a n : ℕ) : MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n))) - u‖ ≤
      3 * ‖(l : AutomorphyLiftingStatement.Ql l)‖ ^ K := by
    intro K
    obtain ⟨v, hv⟩ : ∃ v : ℕ, ∀ᶠ n in (U : Filter ℕ), a n % l ^ K = v := by
      by_contra h
      simp only [not_exists] at h
      have h' : ∀ᶠ n in (U : Filter ℕ), ∀ v ∈ Finset.range (l ^ K), a n % l ^ K ≠ v :=
        (Filter.eventually_all_finset _).2 fun v _ => Ultrafilter.eventually_not.2 (h v)
      obtain ⟨n, hn⟩ := h'.exists
      exact hn _ (Finset.mem_range.2 (Nat.mod_lt _ (pow_pos (Fact.out : l.Prime).pos K))) rfl
    have hz := hU
      ((fun n => ((a n : ℕ) : MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n))) -
        (l : ∀ n, MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n)) ^ K *
          (fun n => ((a n / l ^ K : ℕ) : MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n))) -
        (v : ∀ n, MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n))) (hv.mono fun n hn => by
          simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.natCast_apply]
          rw [← hn, sub_sub, sub_eq_zero, ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod])
    rw [map_sub, map_sub, map_mul, map_pow, map_natCast, map_natCast, sub_eq_zero, sub_eq_iff_eq_add] at hz
    obtain ⟨n, hn1, hn2⟩ := (hv.and (ha K)).exists
    have e0 := congrArg (fun x : ℕ => (x : AutomorphyLiftingStatement.Ql l)) (Nat.div_add_mod (a n) (l ^ K))
    push_cast at e0
    rw [hn1] at e0
    have e2 : Z.ζ (fun n => ((a n : ℕ) : MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n))) - u =
        (l : AutomorphyLiftingStatement.Ql l) ^ K * Z.ζ (fun n => ((a n / l ^ K : ℕ) : MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n))) +
          (((a n : ℕ) : AutomorphyLiftingStatement.Ql l) - u) - (l : AutomorphyLiftingStatement.Ql l) ^ K * ((a n / l ^ K : ℕ) : AutomorphyLiftingStatement.Ql l) := by
      rw [hz]; linear_combination e0
    rw [e2]
    have b1 : ‖(l : AutomorphyLiftingStatement.Ql l) ^ K * Z.ζ (fun n => ((a n / l ^ K : ℕ) : MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n)))‖ ≤
        ‖(l : AutomorphyLiftingStatement.Ql l)‖ ^ K := by
      rw [norm_mul, norm_pow]; exact mul_le_of_le_one_right (by positivity) (hv1 _)
    have b3 : ‖(l : AutomorphyLiftingStatement.Ql l) ^ K * ((a n / l ^ K : ℕ) : AutomorphyLiftingStatement.Ql l)‖ ≤ ‖(l : AutomorphyLiftingStatement.Ql l)‖ ^ K := by
      rw [norm_mul, norm_pow]; exact mul_le_of_le_one_right (by positivity) (hnat _)
    calc _ ≤ _ + _ := norm_sub_le _ _
      _ ≤ (_ + _) + _ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ _ := by linarith
  by_contra hne
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)) three_pos) hl1
  have := key K
  linarith [mul_lt_mul_of_pos_left hK (three_pos : (0 : ℝ) < 3), mul_div_cancel₀ ‖Z.ζ (fun n => ((a n : ℕ) : MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n))) - u‖ (three_ne_zero : (3 : ℝ) ≠ 0)]
end
end PointValueLimit
end Classicality
end
end
section

open AutomorphyLiftingStatement (Ql)
open scoped Classical

noncomputable section
namespace Classicality
namespace BlockTraceEigenvalues
theorem tr_blk {R : Type} [CommRing R] (m : ℕ) (A D : Matrix (Fin m) (Fin m) R) :
    (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 D)).trace = A.trace + D.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← finSumFinEquiv.sum_comp]
  simp [Fintype.sum_sum_type]
theorem sum_one {R : Type} [CommRing R] (r : ℕ) (hr : 1 ≤ r) (f : ℕ → ℕ → R) :
    ∑ a ∈ Finset.range (r + 1), ∑ b ∈ Finset.range (r + 1), (if a + b = 1 then f a b else 0) = f 0 1 + f 1 0 := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Finset.sum_range_succ']
  simp
  rw [Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun k _ => if_neg (by omega)]
  ring
theorem eigenvalueSumsEqTrace_holds : PointCharacterEigenvalues.EigenvalueSumsEqTrace := by
  intro l _ m A c
  have h : A.val.charpoly = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol A.val.charpoly.roots :=
    (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (Matrix.charpoly_monic _)
      IsAlgClosed.card_roots_eq_natDegree).symm
  constructor
  · simp [eig, Multiset.esymm, Multiset.powersetCard_one, Matrix.trace_eq_sum_roots_charpoly]
  · have e : A.val * (A⁻¹).val = 1 := by simp
    have h2 := AutomorphicRepresentationsGL.GaloisRepresentationBasics.charpoly_inv₂ h e
    rw [Matrix.trace_eq_sum_roots_charpoly ((A⁻¹).val), h2, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, Polynomial.roots_multiset_prod_X_sub_C]
    simp [eig, Multiset.esymm, Multiset.powersetCard_one, Multiset.sum_map_mul_left, div_eq_mul_inv]
end BlockTraceEigenvalues
end Classicality
end
end
