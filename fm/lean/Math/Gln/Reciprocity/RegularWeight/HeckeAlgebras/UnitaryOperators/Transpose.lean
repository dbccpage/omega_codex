import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.LatticeStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.HeckeSystem
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.UnitaryOperators.GenericElement
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.UnitaryOperators.SplitPlaces
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa unitaryLocalComponent unitaryProductLevel₂ IsLocalUnitaryEmbedding)
open ArithmeticGroupCohomology (Level)
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
variable [Rank]
open ConjugateInvolutionOrbits (conjPlaceComponentHom conjPlaceComponentHom_mem_integralGL conjPlaceComponentHom_surjOn_integralGL embedding_conjPlaceComponentHom orb_fin ne_c cc)
namespace OperatorTransposeCompatibility
variable {E : Fld} [NumberField E] [IsCMField E]

theorem overPrime_cP {ℓ : ℕ} (w : Pl E) : (ℓ : 𝓞 E) ∈ (UnitaryLift.cP w).asIdeal ↔ (ℓ : 𝓞 E) ∈ w.asIdeal := by
  show (ℓ : 𝓞 E) ∈ Ideal.comap _ w.asIdeal ↔ _
  rw [Ideal.mem_comap, map_natCast]

theorem unitaryHeckeOperator_eq_doubleCoset {ℓ : ℕ} (w : Pl E) (i : ℕ) (hc : (ℓ : 𝓞 E) ∈ w.asIdeal ∧ 1 ≤ i ∧ i ≤ 2 * Rank.r) (hw : UnitaryLift.cP w ≠ w) :
    UnitaryHeckeGenerators.opU ℤ ℓ (w, i) = ArithmeticGroupCohomology.dbl ℤ (IwahoriModel.VC.UnitaryInvolutionComparison.jU w hw) (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk w (2 * Rank.r) i) := by
  unfold UnitaryHeckeGenerators.opU
  rw [if_pos hc, UnitaryHeckeGenerators.jw, dif_pos hw]

theorem unitaryHeckeOperator_eq_one {ℓ : ℕ} (w : Pl E) (i : ℕ) (hc : ¬ ((ℓ : 𝓞 E) ∈ w.asIdeal ∧ 1 ≤ i ∧ i ≤ 2 * Rank.r)) :
    UnitaryHeckeGenerators.opU ℤ ℓ (w, i) = 1 := by
  unfold UnitaryHeckeGenerators.opU
  rw [if_neg hc]

theorem mem_J {J : LocalLevelFamily E} {u : Pl E} {x : UUa E} (hx : x ∈ unitaryProductLevel₂ J) : unitaryLocalComponent u x ∈ J u :=
  Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 hx u)

theorem opTr_of (hH : HeckeOperatorsCommuteModIdeal) : OpTr := by
  intro E _ _ ℓ hℓ hsplit J hJ p
  obtain ⟨w, i⟩ := p
  by_cases hc : (ℓ : 𝓞 E) ∈ w.asIdeal ∧ 1 ≤ i ∧ i ≤ 2 * Rank.r
  · have hc' : (ℓ : 𝓞 E) ∈ (UnitaryLift.cP w).asIdeal ∧ 1 ≤ i ∧ i ≤ 2 * Rank.r := ⟨(OperatorTransposeCompatibility.overPrime_cP w).2 hc.1, hc.2⟩
    have hw := hsplit w hc.1
    have hm := (hH E ℓ hℓ hsplit ℤ J (Level.triv ℤ (unitaryProductLevel₂ J)) hJ rfl (fun _ _ => rfl)).1
    have hl := hm (w, i)
    have hl' := hm (UnitaryLift.cP w, i)
    rw [OperatorTransposeCompatibility.unitaryHeckeOperator_eq_doubleCoset w i hc hw] at hl
    rw [OperatorTransposeCompatibility.unitaryHeckeOperator_eq_doubleCoset (UnitaryLift.cP w) i hc' (ne_c hw)] at hl'
    show ArithmeticGroupCohomology.ReversedDiagonalTranspose.TrRel (unitaryProductLevel₂ J) (UnitaryHeckeGenerators.opU ℤ ℓ (w, i)) (UnitaryHeckeGenerators.opU ℤ ℓ (UnitaryLift.cP w, i))
    rw [OperatorTransposeCompatibility.unitaryHeckeOperator_eq_doubleCoset w i hc hw, OperatorTransposeCompatibility.unitaryHeckeOperator_eq_doubleCoset (UnitaryLift.cP w) i hc' (ne_c hw)]
    obtain ⟨k₁, h₁, k₂, h₂, e⟩ := DoubleCosetRelation.dbl_rel w hw (fun j => if (j : ℕ) < i then 1 else 0)
    have hj : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)), IwahoriModel.VC.UnitaryInvolutionComparison.jU w hw k ∈ unitaryProductLevel₂ J := fun k hk => by
      refine Subgroup.mem_iInf.2 fun u => Subgroup.mem_comap.2 ?_
      by_cases h1 : u = w
      · subst h1
        rw [(IwahoriModel.VC.UnitaryInvolutionComparison.isLocalUnitaryEmbedding_splitPlace _ hw).self, hJ _ hc.1]; exact hk
      by_cases h2 : u = UnitaryLift.cP w
      · subst h2
        rw [hJ _ hc'.1]; exact conjPlaceComponentHom_mem_integralGL w hw hk
      · rw [(IwahoriModel.VC.UnitaryInvolutionComparison.isLocalUnitaryEmbedding_splitPlace _ hw).other _ u h1 h2]; exact one_mem _
    have hi : ∀ h, IwahoriModel.VC.UnitaryInvolutionComparison.jU w hw h ∈ unitaryProductLevel₂ J → h ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) := fun h hh => by
      have := OperatorTransposeCompatibility.mem_J (u := w) hh
      rwa [(IwahoriModel.VC.UnitaryInvolutionComparison.isLocalUnitaryEmbedding_splitPlace _ hw).self, hJ _ hc.1] at this
    have hi' : ∀ h, IwahoriModel.VC.UnitaryInvolutionComparison.jU (UnitaryLift.cP w) (ne_c hw) h ∈ unitaryProductLevel₂ J → h ∈ SymplecticTransfer.IntegralGLSubgroup (UnitaryLift.cP w) (Fin (2 * Rank.r)) :=
      fun h hh => by
        have := OperatorTransposeCompatibility.mem_J (u := UnitaryLift.cP w) hh
        rwa [(IwahoriModel.VC.UnitaryInvolutionComparison.isLocalUnitaryEmbedding_splitPlace _ (ne_c hw)).self, hJ _ hc'.1] at this
    exact ArithmeticGroupCohomology.ReversedDiagonalTranspose.tr_dbl (IwahoriModel.VC.UnitaryInvolutionComparison.jU w hw) (IwahoriModel.VC.UnitaryInvolutionComparison.jU (UnitaryLift.cP w) (ne_c hw)) (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)))
      (SymplecticTransfer.IntegralGLSubgroup (UnitaryLift.cP w) (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk w (2 * Rank.r) i) (UnitaryTraceFormula.tk (UnitaryLift.cP w) (2 * Rank.r) i) (conjPlaceComponentHom w hw)
      (embedding_conjPlaceComponentHom w hw) (fun k hk => conjPlaceComponentHom_surjOn_integralGL w hw hk) (fun k hk => conjPlaceComponentHom_mem_integralGL w hw hk) h₁ h₂ e (orb_fin _ _) (orb_fin _ _)
      hj hi hi' hl hl'
  · have hc' : ¬ ((ℓ : 𝓞 E) ∈ (UnitaryLift.cP w).asIdeal ∧ 1 ≤ i ∧ i ≤ 2 * Rank.r) := by
      rwa [OperatorTransposeCompatibility.overPrime_cP w]
    show ArithmeticGroupCohomology.ReversedDiagonalTranspose.TrRel (unitaryProductLevel₂ J) (UnitaryHeckeGenerators.opU ℤ ℓ (w, i)) (UnitaryHeckeGenerators.opU ℤ ℓ (UnitaryLift.cP w, i))
    rw [OperatorTransposeCompatibility.unitaryHeckeOperator_eq_one w i hc, OperatorTransposeCompatibility.unitaryHeckeOperator_eq_one (UnitaryLift.cP w) i hc']
    exact ArithmeticGroupCohomology.ReversedDiagonalTranspose.tr_one

end OperatorTransposeCompatibility
end AutomorphicCohomology
end
end
section
namespace AutomorphicCohomology
variable [IwahoriModel.Rank]

theorem opTr_holds (hH : HeckeOperatorsCommuteModIdeal) : OpTr := OperatorTransposeCompatibility.opTr_of hH

theorem resultantDependsOnInitialTerms_holds : ResultantDependsOnInitialTerms := HeckePolynomialPresentation.resultantDependsOnInitialTerms₂

end AutomorphicCohomology
end
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa unitaryLocalComponent unitaryProductLevel₂ IsLocalUnitaryEmbedding)
open ArithmeticGroupCohomology (Level polyOp cosetCoef)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
variable [Rank]
namespace GenericElementIntegrality
theorem gen_int (hH : HeckeOperatorsCommuteModIdeal) (hT : OpTr) (hP : ResultantDependsOnInitialTerms) : GenInt := by
  intro E _ _ ℓ hℓ hs
  have hsp : ∀ w : Pl E, (ℓ : 𝓞 E) ∈ w.asIdeal → UnitaryLift.cP w ≠ w := fun w hw => AutomorphicCohomology.splitC_ne _ ℓ hℓ hs w hw
  have hJ0 : ∀ w : Pl E, (ℓ : 𝓞 E) ∈ w.asIdeal → (fun w : Pl E => if (ℓ : 𝓞 E) ∈ w.asIdeal then
      SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) else ⊤) w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) := fun w hw => if_pos hw
  refine ⟨fun n x => cosetCoef (UnitaryHeckeGenerators.K0 E ℓ) (GenericOperatorSymmetry.zN E ℓ n) x, fun n x => GenericOperatorSymmetry.sym hH hT hℓ hsp _ hJ0 n x,
    fun Λ T _ _ _ J a g hJ hg n x => ?_⟩
  rw [GenericElementCosetCoefficients.gen_cc hH hP hℓ hsp J hJ a g hg n x,
    CosetCoefficientsOverPrime.cc_over hJ (GenericOperatorSymmetry.zN E ℓ n) (CosetCoefficientsOverPrime.poly_supp ℤ (UnitaryHeckeGenerators.genericHeckePolynomial E ℓ ^ n)) x]
theorem gen_same (hH : HeckeOperatorsCommuteModIdeal) (hT : OpTr) (hP : ResultantDependsOnInitialTerms) : GenSame := by
  intro E _ _ ℓ hℓ hs Λ Λ' T T' _ _ _ _ _ _ J a a' g g' hJ hg hg' n tr t ht
  rw [Set.mem_singleton_iff] at ht
  subst ht
  have hsp : ∀ w : Pl E, (ℓ : 𝓞 E) ∈ w.asIdeal → UnitaryLift.cP w ≠ w := fun w hw => AutomorphicCohomology.splitC_ne _ ℓ hℓ hs w hw
  refine ⟨g' ^ n, Ideal.subset_span rfl, fun x => cosetCoef (unitaryProductLevel₂ J) (GenericOperatorSymmetry.zN E ℓ n) x,
    fun x => ⟨GenericElementCosetCoefficients.gen_cc hH hP hℓ hsp J hJ a g hg n x, ?_⟩⟩
  rw [GenericElementCosetCoefficients.gen_cc hH hP hℓ hsp J hJ a' g' hg' n x]
  cases tr
  · rfl
  · simp only [if_true]
    rw [GenericOperatorSymmetry.sym hH hT hℓ hsp J hJ n x]
end GenericElementIntegrality
theorem sphAct_holds : SphAct := GenericElementConjugationSwap.sph_act heckeOperatorsCommuteModIdeal_holds
theorem genInt_holds : GenInt := GenericElementIntegrality.gen_int heckeOperatorsCommuteModIdeal_holds (opTr_holds heckeOperatorsCommuteModIdeal_holds) resultantDependsOnInitialTerms_holds
theorem genSame_holds : GenSame := GenericElementIntegrality.gen_same heckeOperatorsCommuteModIdeal_holds (opTr_holds heckeOperatorsCommuteModIdeal_holds) resultantDependsOnInitialTerms_holds
end AutomorphicCohomology
end
end
