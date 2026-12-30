import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeValues.UniformizerSmallness
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeValues.ElementarySymmetricFunctions
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeValues.DiagonalTorusElement
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeValues.GeneratorSmallness
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.CentralCharacter
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ResidueFields.NullIdeal
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryCohomology.LevelDescent
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
section

open ChangeOfWeight Filter NumberField CategoryTheory
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace FullSymmetricFunctions
open T UnitTorsionStatements BlockSymmetricValues LaurentEsymmInvariance BlockIndexPositions WeylInvariantRepresentative PointAgreement EsymmOfSumsAndRoots
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F} [IsDiscreteValuationRing (OE E)]
def cst2 (Z : TwistedFamilyData F) (c : OE E) : ∀ n, F.𝒬₂.WeylInvariantLevelRing F.I n := fun n => Z.Pk₂.𝒟.s n c
def constantInvariantTilde (Z : TwistedFamilyData F) (c : OE E) : ∀ n, F.𝒬t.WeylInvariantLevelRing F.I n := fun n => Z.Pkt.𝒟.s n c
theorem val_cst2 (c : OE E) (n : ℕ) : InvariantRing.val _ _ (cst2 Z c n) = F.𝒬₂.o F.I n c := by
  rw [cst2, Z.Pk₂.hD.hs n c, Z.Pk₂.hE.s, Z.Pk₂.hC.s n]
theorem val_constantInvariantTilde (c : OE E) (n : ℕ) : InvariantRing.val _ _ (constantInvariantTilde Z c n) = F.𝒬t.o F.I n c := by
  rw [constantInvariantTilde, Z.Pkt.hD.hs n c, Z.Pkt.hE.s, Z.Pkt.hC.s n]
theorem rhoW_constantInvariantTilde (hZ : Z.Ok) (c : OE E) : (fun n => Z.ρW n (constantInvariantTilde Z c n)) = cst2 Z c := by
  funext n
  apply Subtype.ext
  show InvariantRing.val _ _ (Z.ρW n (constantInvariantTilde Z c n)) = InvariantRing.val _ _ (cst2 Z c n)
  rw [hZ.rhoW n, val_constantInvariantTilde, hZ.rho.o n, val_cst2]
def yfull (F : UnitaryHeckeFrame l E L q U) (i : Fin q) (d : ℕ) (n : ℕ) : F.𝒬t.WeylInvariantLevelRing F.I n :=
  ⟨F.𝒬t.laurentToHecke F.I n (((Finset.univ : Finset (Fin (2 * Rank.r))).val.map fun a => laurentVar (OE E) (i, a)).esymm d), fun w => by
    have e : F.𝒬t.laurentToHecke F.I n (((Finset.univ : Finset (Fin (2 * Rank.r))).val.map fun a => laurentVar (OE E) (i, a)).esymm d) =
        ((Finset.univ : Finset (Fin (2 * Rank.r))).val.map fun a =>
          ((F.𝒬t.t F.I n (i, (Equiv.refl _) a) : (F.𝒬t.R F.I n)ˣ) : F.𝒬t.R F.I n)).esymm d := by
      rw [map_esymm, Multiset.map_map]
      congr 1
      exact Multiset.map_congr rfl fun a _ => lau_laurentVar _ _ n _
    rw [e]
    exact esymm_fixed (fun z => ((F.𝒬t.t F.I n z : (F.𝒬t.R F.I n)ˣ) : F.𝒬t.R F.I n))
      (fun w z => by simp only [GlobalLevelData.t]; exact smul_laurentVariable w z) i (Equiv.refl _) d w⟩
theorem rho_full (hZ : Z.Ok) (i : Fin q) (d n : ℕ) :
    InvariantRing.val _ _ (Z.ρW n (yfull F i d n)) =
      ∑ k ∈ Finset.range (d + 1), (TT F i n true).esymm k * (TT F i n false).esymm (d - k) := by
  rw [hZ.rhoW n]
  show Z.ρ n (F.𝒬t.laurentToHecke F.I n (((Finset.univ : Finset (Fin (2 * Rank.r))).val.map fun a => laurentVar (OE E) (i, a)).esymm d)) = _
  rw [univ_val Rank.r, Multiset.map_add, esymm_add, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_mul]
  have h1 := rho_blk hZ n i true k
  have h2 := rho_blk hZ n i false (d - k)
  simp only [if_true, Bool.false_eq_true, if_false] at h1 h2
  rw [h1, h2]
def BlockElementarySymmetric (𝒢 : PointGaloisData Z) (i : Fin q) (b : Bool) (k : ℕ) : OE E :=
  ((if b then firstBlock Rank.r else (firstBlock Rank.r)ᶜ).val.map fun a => ((𝒢.τ (i, a) : (OE E)ˣ) : OE E)).esymm k
theorem TT_split (hZ : Z.Ok) (𝒢 : PointGaloisData Z) (i : Fin q) (b : Bool) (k n : ℕ) (h : k < 2 * Rank.r + 1) :
    (TT F i n b).esymm k = InvariantRing.val _ _ (invariantRepresentative hZ 𝒢 (i, b, ⟨k, h⟩) n) + F.𝒬₂.o F.I n (BlockElementarySymmetric 𝒢 i b k) := by
  rw [val_wrep_eq, rho_lau_phiL hZ]
  simp only [BlockElementarySymmetric, sub_add_cancel]
def SymmetricFunctionRepresentative (hZ : Z.Ok) (𝒢 : PointGaloisData Z) (i : Fin q) (b : Bool) (k : ℕ) : ∀ n, F.𝒬₂.WeylInvariantLevelRing F.I n :=
  if h : k < 2 * Rank.r + 1 then fun n => invariantRepresentative hZ 𝒢 (i, b, ⟨k, h⟩) n else 0
theorem esymm_eq_sum_block_mul (hZ : Z.Ok) (𝒢 : PointGaloisData Z) (i : Fin q) (d : ℕ) (hd : d ≤ 2 * Rank.r) :
    (fun n => Z.ρW n (yfull F i d n)) = ∑ k ∈ Finset.range (d + 1),
      (SymmetricFunctionRepresentative hZ 𝒢 i true k + cst2 Z (BlockElementarySymmetric 𝒢 i true k)) * (SymmetricFunctionRepresentative hZ 𝒢 i false (d - k) + cst2 Z (BlockElementarySymmetric 𝒢 i false (d - k))) := by
  funext n
  apply Subtype.ext
  show InvariantRing.val _ _ (Z.ρW n (yfull F i d n)) = InvariantRing.val _ _ _
  rw [rho_full hZ, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [Pi.mul_apply, Pi.add_apply, Pi.add_apply, map_mul, map_add, map_add, SymmetricFunctionRepresentative, dif_pos (by omega), SymmetricFunctionRepresentative, dif_pos (by omega),
    val_cst2, val_cst2, TT_split hZ 𝒢 i true k n (by omega), TT_split hZ 𝒢 i false (d - k) n (by omega)]
end
end FullSymmetricFunctions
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
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace FullSymmetricValues
open T UnitTorsionStatements SmallGenerators ResidualTorusValues BlockSymmetricValues ResidualTorusValueProof LaurentEsymmInvariance BlockIndexPositions WeylInvariantRepresentative PointAgreement FullSymmetricFunctions EsymmOfSumsAndRoots
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F} [IsDiscreteValuationRing (OE E)] [IsLocalRing (PS E 2)] {o : F.Lc.V → Bool}
theorem zP_psi2_const (hZ : Z.Ok) (Φ : PowerSeriesCellFamily Z o) (c : OE E) : Φ.pointOnSecondRing (constantPolynomialHom F (cst2 Z c)) = (c : Ql l) := by
  rw [zP_psi2_eq_zeta_C]
  exact hZ.con c
theorem z_cst (hZ : Z.Ok) (Φ : PowerSeriesCellFamily Z o) (z' : ConePolynomialRing F →+* Ql l) (h₁ : ∀ b, z' (Φ.ρ₀ b) = Φ.pointOnThirdRing b) (c : OE E) :
    z' (constantPolynomialHom F (cst2 Z c)) = (c : Ql l) := by
  rw [← rhoW_constantInvariantTilde hZ, agree Φ z' h₁, rhoW_constantInvariantTilde hZ, zP_psi2_const hZ]
theorem zP_psi2_WN_eq_zero (hZ : Z.Ok) (𝒢 : PointGaloisData Z) (hG : 𝒢.Ok) (Φ : PowerSeriesCellFamily Z o) (i : Fin q) (b : Bool) (k : ℕ) (h : k < 2 * Rank.r + 1) :
    Φ.pointOnSecondRing (constantPolynomialHom F (SymmetricFunctionRepresentative hZ 𝒢 i b k)) = 0 := by
  rw [SymmetricFunctionRepresentative, dif_pos h, zP_psi2_eq_zeta_C]
  exact hG.tau _ _ (val_wrep_eq hZ 𝒢 _)
theorem apply_constantPolynomialHom_WN (hZ : Z.Ok) (𝒢 : PointGaloisData Z) (z' : ConePolynomialRing F →+* Ql l) (i : Fin q) (b : Bool) (k : ℕ) (h : k < 2 * Rank.r + 1) :
    z' (constantPolynomialHom F (SymmetricFunctionRepresentative hZ 𝒢 i b k)) = vz 𝒢 z' (i, b, ⟨k, h⟩) := by
  rw [SymmetricFunctionRepresentative, dif_pos h]
  exact apply_C_inl_eq_vz 𝒢 z' _ _ (val_wrep_eq hZ 𝒢 _)
theorem coe_EN_eq_esymm (𝒢 : PointGaloisData Z) (i : Fin q) (b : Bool) (k : ℕ) :
    ((BlockElementarySymmetric 𝒢 i b k : OE E) : Ql l) = ((if b then firstBlock Rank.r else (firstBlock Rank.r)ᶜ).val.map fun a => (((𝒢.τ (i, a) : (OE E)ˣ) : OE E) : Ql l)).esymm k := by
  rw [BlockElementarySymmetric]
  have e := map_esymm (SubringClass.subtype (OE E)) ((if b then firstBlock Rank.r else (firstBlock Rank.r)ᶜ).val.map fun a => ((𝒢.τ (i, a) : (OE E)ˣ) : OE E)) k
  rw [Multiset.map_map] at e
  exact e
theorem full_fixed (hZ : Z.Ok) (𝒢 : PointGaloisData Z) (hG : 𝒢.Ok) (Φ : PowerSeriesCellFamily Z o) (z' : ConePolynomialRing F →+* Ql l)
    (h₁ : ∀ b, z' (Φ.ρ₀ b) = Φ.pointOnThirdRing b) (i : Fin q) (d : ℕ) (hd : d ≤ 2 * Rank.r) :
    ∑ k ∈ Finset.range (d + 1), cv 𝒢 z' i true k * cv 𝒢 z' i false (d - k) =
      (Finset.univ.val.map fun a => (((𝒢.τ (i, a) : (OE E)ˣ) : OE E) : Ql l)).esymm d := by
  have A := agree Φ z' h₁ (yfull F i d)
  rw [esymm_eq_sum_block_mul hZ 𝒢 i d hd, map_sum, map_sum, map_sum] at A
  have hl : ∀ k ∈ Finset.range (d + 1), z' (constantPolynomialHom F ((SymmetricFunctionRepresentative hZ 𝒢 i true k + cst2 Z (BlockElementarySymmetric 𝒢 i true k)) *
      (SymmetricFunctionRepresentative hZ 𝒢 i false (d - k) + cst2 Z (BlockElementarySymmetric 𝒢 i false (d - k))))) = cv 𝒢 z' i true k * cv 𝒢 z' i false (d - k) := by
    intro k hk
    rw [Finset.mem_range] at hk
    simp only [map_mul, map_add]
    rw [apply_constantPolynomialHom_WN hZ 𝒢 z' i true k (by omega), apply_constantPolynomialHom_WN hZ 𝒢 z' i false (d - k) (by omega), z_cst hZ Φ z' h₁, z_cst hZ Φ z' h₁,
      cv, cv, dif_pos (by omega), dif_pos (by omega), coe_EN_eq_esymm, coe_EN_eq_esymm]
  have hr : ∀ k ∈ Finset.range (d + 1), Φ.pointOnSecondRing (constantPolynomialHom F ((SymmetricFunctionRepresentative hZ 𝒢 i true k + cst2 Z (BlockElementarySymmetric 𝒢 i true k)) *
      (SymmetricFunctionRepresentative hZ 𝒢 i false (d - k) + cst2 Z (BlockElementarySymmetric 𝒢 i false (d - k))))) =
        ((BlockElementarySymmetric 𝒢 i true k : OE E) : Ql l) * ((BlockElementarySymmetric 𝒢 i false (d - k) : OE E) : Ql l) := by
    intro k hk
    rw [Finset.mem_range] at hk
    simp only [map_mul, map_add]
    rw [zP_psi2_WN_eq_zero hZ 𝒢 hG Φ i true k (by omega), zP_psi2_WN_eq_zero hZ 𝒢 hG Φ i false (d - k) (by omega), zP_psi2_const hZ, zP_psi2_const hZ,
      zero_add, zero_add]
  rw [Finset.sum_congr rfl hl, Finset.sum_congr rfl hr] at A
  rw [A, univ_val Rank.r, Multiset.map_add, esymm_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coe_EN_eq_esymm, coe_EN_eq_esymm]
  simp only [if_true, Bool.false_eq_true, if_false]
end
theorem blockValuesMulEsymm_holds : BlockValuesMulEsymm := by
  intro _ l _ E L _ _ q U _ _ F Z hF₀ hZ₀ hZ 𝒢 hG M s hs o Φ hΦ j z' h₁ h₂ i d hd
  exact full_fixed hZ₀ 𝒢 hG Φ z' h₁ i d hd
theorem blockValuesMulEsymmOf_holds : BlockValuesMulEsymmOf := fun _ _ _ _ _ => blockValuesMulEsymm_holds
end FullSymmetricValues
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField CategoryTheory
open scoped Classical

noncomputable section
namespace Classicality
namespace ResidualTorusValueMain
open T UnitTorsionStatements SmallGenerators ResidualTorusValues BlockSymmetricValues SmallDeterminantReduction WeightSpaceBounds
theorem blockValuesMulEsymmOf_holds : BlockValuesMulEsymmOf := FullSymmetricValues.blockValuesMulEsymmOf_holds
theorem residualTorusValueOf_of (hD : BlockDeterminantSmallOf) : ResidualTorusValueOf := ResidualTorusValueProof.residualTorusValueOf_of FullSymmetricValues.blockValuesMulEsymmOf_holds hD
theorem residualTorusValueOfFinite_of (hD : BlockDeterminantSmallOfFinite) : ResidualTorusValueOfFinite := fun a b c d e f g h k =>
  ResidualTorusValueProof.residualTorusValue_of FullSymmetricValues.blockValuesMulEsymm_holds (hD a b c d e f g h k)
end ResidualTorusValueMain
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
namespace WeightSpaceMapAgreement
open T UnitTorsionStatements
theorem weightSpaceMap_eq_of_sections [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
    {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F} [IsLocalRing (PS E 2)] {o : F.Lc.V → Bool} (Φ : PowerSeriesCellFamily Z o)
    (h1 : ∀ n, Φ.𝒳t.s n = TensorExtensionRing.inr (OE E) (PS E 2) (F.𝒬t.WeylInvariantLevelRing F.I n))
    (h2 : ∀ n, Φ.𝒳₂.s n = TensorExtensionRing.inr (OE E) (PS E 2) (F.𝒬₂.WeylInvariantLevelRing F.I n)) :
    weightSpaceMap Φ = (Φ.𝒳₂.inf F.Gl.π).al (IxU Rank.r) := by
  ext x n : 2
  have hm : ∀ y, (Algebra.TensorProduct.map (Z.ρW n) (AlgHom.id (OE E) (PS E 2))) (TensorExtensionRing.inr (OE E) (PS E 2) (F.𝒬t.WeylInvariantLevelRing F.I n) y) =
      TensorExtensionRing.inr (OE E) (PS E 2) (F.𝒬₂.WeylInvariantLevelRing F.I n) y := fun y => by
    simp only [TensorExtensionRing.inr, AlgHom.toRingHom_eq_coe]
    erw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul, map_one]
    rfl
  simp only [weightSpaceMap, PowerSeriesCellFamily.ρ₀, piMvPolynomialMap, PrimeToPFunctor.al, PrimeToPFunctor.inf, RingHom.comp_apply, RingHom.pi_apply, Pi.evalRingHom_apply, h1, h2]
  exact (MvPolynomial.map_C _ _).trans (congrArg MvPolynomial.C (hm x))
end WeightSpaceMapAgreement
namespace SatakeSubmultiset
open T UnitTorsionStatements
theorem intO_of_monomialFiltrationData (hFM : FinitenessAndCompactness) (hOf : TwOf) (hLes : TowerLongExactSequence) (hLaw : TwLaw) (hFin : TwFin) (hNak : TowerNakayama) (hDep : TwDep)
    (hBP : WeightSpaceBounds.SiegelStratumBound) (hFil : WeightSpaceBounds.MonomialFiltrationData) : PointsOverIntegral := by
  intro _ l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢 o Φ hΦ j z' hO b
  have hfin : IsFiniteUpToPower (weightSpaceMap Φ) l (ModP Φ j) := by
    obtain ⟨D, hBd⟩ := hBP l E L q U F Z hF hZ hB 𝒢 h𝒢 o Φ hΦ
    obtain ⟨hN, hC, ϖ, v, w, k, h, e, ls, hk, hp, he, hϖ, hls, hNil, hFD, huB⟩ := hFil l E L q U F Z hF hZ hB 𝒢 h𝒢 o Φ hΦ
    have key := hFM hOf hLes hLaw hFin hNak hDep (PS E 2) _ _ (IxU Rank.r) _ U _ (Φ.𝒳₂.inf F.Gl.π)
      (F.Pt.comapGlobalGroup (siegel L).subtype) IntegralDuality.InvariantDownwardFamily.all (bdP F.Gl.π) D hBd
    have := hN; have := hC
    have k2 := (key Φ.Mt (Sum.inl ()) ϖ v w k h e l ls hk hp he hϖ hls (le_of_eq hΦ.ex₂.2.2) hNil hFD).1 j
    rw [huB] at k2
    rw [WeightSpaceMapAgreement.weightSpaceMap_eq_of_sections Φ hΦ.ext.1.s₁ hΦ.ex₂.1.s₁]
    exact k2
  obtain ⟨E', -, hE'⟩ := (ApZ_holds l E L q U F Z hF hZ hB 𝒢 h𝒢 o Φ hΦ).1.fin
  refine RootNormBound.norm_le_one (weightSpaceMap Φ) hfin z' (fun a => ?_) hO.2 b
  change ‖z' (Φ.ρ₀ (Φ.𝒳t.al (IxU Rank.r) a))‖ ≤ 1
  rw [hO.1]
  exact (LocalLiftingRing.mem_coefficientRing_iff.1 (hE' _)).2
end SatakeSubmultiset
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace SatakeLabels
open T UnitTorsionStatements SatakeSubmultiset
def SatakeOperatorLabels : Prop := ForallPointsOver fun l _ E L _ _ q U F Z 𝒢 z' => ∀ (i : ∀ n, F.𝒬₂.I n) (y : ∀ n, F.𝒬₂.WeylInvariantLevelRing F.I n),
  (∀ n, (∃ j, F.ix₂ n j = F.ix₂ n (i n) ∧ y n = F.𝒬₂.tW F.I n (MvPolynomial.X j)) ∨ ((F.ix₂ n (i n)).2.1 = 0 ∧ y n = 1)) →
    vW z' y = valueAtOperators z' i
def PlacesStableUnderConj : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ n (w : Pl L), w ∈ 𝒢.W n → cP w ∈ 𝒢.W n
def SatSubOfR : Prop := BoundaryPointStatements.PointFactorsThroughUltrafilter → SatakeOperatorLabels → PlacesStableUnderConj → SatSub
end SatakeLabels
end Classicality
end
end
section

open NumberField
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ConjugatePlaceStability

theorem absNorm_conj {K : Type} [Field K] [NumberField K] [IsCMField K] (w : Pl K) :
    Ideal.absNorm (AutomorphyLiftingStatement.conjPlace K w).asIdeal = Ideal.absNorm w.asIdeal := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  refine Nat.card_congr (Ideal.quotientEquiv _ _ (IsCMField.ringOfIntegersComplexConj K).toRingEquiv ?_).toEquiv
  exact (Ideal.map_comap_of_surjective _ (IsCMField.ringOfIntegersComplexConj K).surjective _).symm

theorem conj_conj {K : CharactersWithLocalConditions.Fld} [NumberField K] [IsCMField K] (w : Pl K) : cP (cP w) = w :=
  AutomorphyLiftingStatement.cPl_cPl w

theorem mem_addQ_of_conj {K : CharactersWithLocalConditions.Fld} [NumberField K] [IsCMField K] {q : ℕ} (S : Finset (Pl K))
    (hS : ∀ v ∈ S, cP v ∈ S) (u : Fin q → Pl K) (w : Pl K) (h : cP w ∈ WeightedShifting.addTaylorWilesPlaces S u) : w ∈ WeightedShifting.addTaylorWilesPlaces S u := by
  unfold WeightedShifting.addTaylorWilesPlaces at h ⊢
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at h ⊢
  rcases h with (h | ⟨i, hi⟩) | ⟨i, hi⟩
  · left; left
    have := hS _ h
    rwa [conj_conj] at this
  · right; refine ⟨i, ?_⟩
    rw [hi, conj_conj]
  · left; right; refine ⟨i, ?_⟩
    have := congrArg cP hi
    rwa [conj_conj, conj_conj] at this

end ConjugatePlaceStability
open ConjugatePlaceStability in
theorem RC.wConj_holds : SatakeLabels.PlacesStableUnderConj := by
  intro _ l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 hG n w hw
  obtain ⟨S₀, -, hshp⟩ := hF.lev.shp
  have hS : ∀ v ∈ F.S, cP v ∈ F.S := fun v hv => (hshp.split v hv).2
  obtain ⟨h1, h2, h3, h4⟩ := hw
  refine ⟨fun h => h1 (mem_addQ_of_conj F.S hS _ w h), ?_, ?_, ?_⟩
  · intro h
    apply h2
    have := congrArg cP h
    rw [conj_conj, conj_conj] at this
    exact this
  · exact UnitarySimilitudeShimura.E.splitE_c hG.base.1.iq h3
  · show ¬ _ ∣ Ideal.absNorm (AutomorphyLiftingStatement.conjPlace L w).asIdeal ^ 2 - 1
    rw [absNorm_conj]; exact h4
end Classicality

end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace InteriorCohomologyKernel
namespace PadicWeightAtPlace
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U}
def padicWeightAt {d : ℕ} (W : F.Lc.G (2 * Rank.r) →* Matrix (Fin d) (Fin d) E) (inV : LocalGeneralLinearGroup₂ F →* F.Lc.G (2 * Rank.r)) :
    LocalGeneralLinearGroup₂ F →* Matrix (Fin d) (Fin d) (Ql l) :=
  ((algebraMap E (Ql l)).mapMatrix.toMonoidHom.comp W).comp inV
end
def InEx : Prop := T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∃ inV : LocalGeneralLinearGroup₂ F →* F.Lc.G (2 * Rank.r), IsIn F inV ∧
  ∀ u ∈ SymplecticTransfer.IntegralGLSubgroup (F.pv F.v₀) (Fin (2 * Rank.r)), ∀ i j, (inV u F.v₀).val i j ∈ F.Lc.Ov F.v₀ ∧ (inV u F.v₀)⁻¹.val i j ∈ F.Lc.Ov F.v₀
def WeightCongruentOneAtDeepLevel : Prop := T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ (μ : F.Lc.Emb → Fin (2 * Rank.r) → ℤ) (d : ℕ)
  (W : F.Lc.G (2 * Rank.r) →* Matrix (Fin d) (Fin d) E) (inV : LocalGeneralLinearGroup₂ F →* F.Lc.G (2 * Rank.r)),
  IsAlgW ((𝒢.ι : Ql l →+* ℂ).comp (algebraMap E (Ql l))) F.v₀ μ W → IsIn F inV →
  ∀ s : ℕ, ∃ m, ∀ x ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ (F.pv F.v₀) (2 * Rank.r) m, ∀ a b, ‖(padicWeightAt W inV x - 1) a b‖ ≤ ‖(l : Ql l)‖ ^ s
def UnitaryWeightDescription : Prop := T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ (μ : F.Lc.Emb → Fin (2 * Rank.r) → ℤ) (d : ℕ)
  (W : F.Lc.G (2 * Rank.r) →* Matrix (Fin d) (Fin d) E) (inV : LocalGeneralLinearGroup₂ F →* F.Lc.G (2 * Rank.r)),
  (∀ e, F.Lc.pl e = F.v₀ → Monotone (μ e)) → IsAlgW ((𝒢.ι : Ql l →+* ℂ).comp (algebraMap E (Ql l))) F.v₀ μ W → IsIn F inV →
  (∀ s : ℕ, ∃ m, ∀ x ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ (F.pv F.v₀) (2 * Rank.r) m, ∀ a b, ‖(padicWeightAt W inV x - 1) a b‖ ≤ ‖(l : Ql l)‖ ^ s) →
  ∃ w : AutomorphicCohomology.UnitaryWeight L, AutomorphicCohomology.WeightComponentContinuity 𝒢.ι w (F.pv F.v₀) (padicWeightAt W inV) ∧ ∀ δ i, htW 𝒢.ι w.a 𝒢.j δ i = μ (𝒢.em δ) i + i.val
end PadicWeightAtPlace
end InteriorCohomologyKernel
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace InteriorCohomologyKernel
namespace UnitaryWeightComparison
open PadicWeightAtPlace
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U}
theorem dep_v0 {μ : F.Lc.Emb → Fin (2 * Rank.r) → ℤ} {d : ℕ} {W : F.Lc.G (2 * Rank.r) →* Matrix (Fin d) (Fin d) E}
    {ιc : E →+* ℂ} (h : IsAlgW ιc F.v₀ μ W) (g g' : F.Lc.G (2 * Rank.r)) (hg : g F.v₀ = g' F.v₀) : W g = W g' := by
  obtain ⟨dd, ξ, P, P', -, h1, -, hW⟩ := h
  have hx : (W g).map ιc * P = (W g').map ιc * P := by
    rw [hW, hW]
    congr 2
    ext a b
    refine Finset.prod_congr rfl fun e _ => ?_
    have hge : g (F.Lc.pl e.1) = g' (F.Lc.pl e.1) := by rw [e.2]; exact hg
    rw [hge]
  have hx' : (W g).map ιc = (W g').map ιc := by
    have := congrArg (· * P') hx
    simpa only [Matrix.mul_assoc, h1, Matrix.mul_one] using this
  exact Matrix.ext fun a b => ιc.injective (congrFun (congrFun hx' a) b)
end
set_option maxHeartbeats 1600000 in
theorem wtOf_of (hI : InEx) (hC : WeightCongruentOneAtDeepLevel) (hG : UnitaryWeightDescription) : WtOf := by
  intro iR l iF E L iN iC q U iD iL F Z hF hZ hB 𝒢 h𝒢 o Φ k y hmono hcl
  have hI' := @hI iR l iF E L iN iC q U iD iL F Z hF hZ hB 𝒢 h𝒢
  beta_reduce at hI'
  obtain ⟨inV, hin, hint⟩ := hI'
  have hcl' := hcl ((𝒢.ι : Ql l →+* ℂ).comp (algebraMap E (Ql l)))
  clear hcl
  cases hcl' with
  | intro d h =>
  obtain ⟨W, W₀, M', halg, hrel, htriv, hnil, hcont, hintW, hsK, hfin, hnz⟩ := h
  have hC' := @hC iR l iF E L iN iC q U iD iL F Z hF hZ hB 𝒢 h𝒢 
  beta_reduce at hC'
  have hc := hC' (muK Z o k) d W inV halg hin
  have hG' := @hG iR l iF E L iN iC q U iD iL F Z hF hZ hB 𝒢 h𝒢
  beta_reduce at hG'
  have t1 := hG' (muK Z o k) d W inV
  have t4 := t1 hmono halg hin
  obtain ⟨w, hw, hht⟩ := t4 hc
  refine ⟨⟨d, padicWeightAt W inV, W₀, M', inV⟩, w, ⟨hin, ?_, htriv, hnil, hcont, ?_, ?_⟩, hw, hht, hfin, ?_⟩
  rotate_left 3
  · with_reducible_and_instances exact hnz
  · intro δ g a ha x hx x' hx' hδ hv
    have h1 : W (inV g) = W δ := dep_v0 halg _ _ hv
    have h2 := hrel δ a ha x hx x' hx' hδ
    show (algebraMap E (Ql l)).mapMatrix (W (inV g)) = _
    rw [h1, h2]
    refine Matrix.ext fun i j => ?_
    simp [Matrix.map_apply, Matrix.smul_apply, piE, map_zpow₀]
    rfl
  · intro u hu i j
    obtain ⟨o', ho⟩ := hintW (inV u) (fun a b => hint u hu a b) i j
    show algebraMap E (Ql l) (W (inV u) i j) ∈ OE E
    rw [← ho]
    exact o'.2
  · intro u i j
    exact (W (inV u) i j).2
end UnitaryWeightComparison
end InteriorCohomologyKernel
end Classicality
end
end
