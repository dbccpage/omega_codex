import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Nonpolarised.LatticeSplitting
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SymmetricPowerProducts.InertialBlockPurity
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.FrobeniusInertiaField
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.TameKummerCharacter
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SymmetricPowerProducts.FreePermutationCycles
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SymmetricPowerProducts.GaloisPurity
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Nonpolarised.ClebschGordan
import Gln.Reciprocity.RegularWeight.LinearAlgebra.JordanTypes.GradedRanks
import Gln.Reciprocity.RegularWeight.LinearAlgebra.JordanTypes.EigenspaceDimensions
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.TensorPurity
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.InductionLemmas
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SymmetricPowerProducts.PolarisationSymInd
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SymmetricPowerProducts.SeparableCharacteristicPolynomial
import Gln.Reciprocity.RegularWeight.EllipticCurves.CMBase.PlaneCubicPointCounts
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
namespace GenericityFromMonodromy
namespace GaloisWeightMonodromy
open LocalFrobeniusWeights

theorem galoisWeightMonodromyBlocks_of (hF : ExistsFrobeniusInertiaGenerator) (hC : FrobeniusConjugation₃) (hCh : CharacterUnramifiedPure) (hA : UpA) (hY : UpY) (hB : TensorEqConjugateBlockMatrix) : GaloisWeightMonodromyBlocks := by
  intro p s D N _ ι L M I _ σ Y w θ wθ k eZ eB Z B P _ _ hGO hRps hPm hpP productStatement₂ hInd _ _ hYr hθr hloc
    m L' A hLL' hfd hAr hU N' hN'
  have hQ := fun i => hC p P (σ i) hPm hpP
  have eCh := fun i => hCh p ι M _ θ wθ (hQ i).1 (hQ i).2.1 hθr (hloc i).2
  choose Kc hKc1 hKc2 hKc3 using eCh
  have eY := fun it : I × Fin s =>
    hY p ι M _ (Y it.2) (w it.2) (hQ it.1).1 (hQ it.1).2.1 (hYr it.2) ((hloc it.1).1 it.2)
  choose Ky hKy1 hKy2 hKy3 using eY
  obtain ⟨Ka, hKa1, hKa2, hKa3⟩ := hA p m ι L' P A hPm hpP hAr hU
  obtain ⟨i0, -⟩ := hRps.2 1 (one_mem _)
  have : ∀ i, FiniteDimensional ℚ (Kc i) := hKc2
  have : ∀ it, FiniteDimensional ℚ (Ky it) := hKy2
  have : FiniteDimensional ℚ Ka := hKa2
  obtain ⟨K, hK0K, hKf, hKn, hq1, φ, hφF, hφD, hφe, τ, hτG, hτD, hτe⟩ :=
    hF p ((((L' ⊔ N') ⊔ Ka) ⊔ ⨆ i, Kc i) ⊔ ⨆ it, Ky it) P inferInstance hPm hpP
  have hKyK : ∀ it, Ky it ≤ K := fun it => (le_iSup Ky it).trans (le_sup_right.trans hK0K)
  have hKcK : ∀ i, Kc i ≤ K := fun i =>
    (le_iSup Kc i).trans (le_sup_right.trans (le_sup_left.trans hK0K))
  have hKaK : Ka ≤ K := le_sup_right.trans (le_sup_left.trans (le_sup_left.trans hK0K))
  have hN'K : N' ≤ K :=
    le_sup_right.trans (le_sup_left.trans (le_sup_left.trans (le_sup_left.trans hK0K)))
  have hL'K : L' ≤ K :=
    le_sup_left.trans (le_sup_left.trans (le_sup_left.trans (le_sup_left.trans hK0K)))
  have hMK : M ≤ K := (hKc1 i0).trans (hKcK i0)
  have hφK : φ ∈ Gal K := hφF.1
  have hτK : τ ∈ Gal K := hτG.1.2
  have hcj := fun i => (hQ i).2.2 K φ τ hKf hKn hφF hτG
  obtain ⟨aA, haA⟩ := (hKa3 K hKaK hKf).2 φ hφF
  refine ⟨φ, ⟨⟨hφD, galMono hL'K hφK⟩, galMono hN'K hφK⟩, τ, ⟨⟨hτD, galMono hL'K hτK⟩, galMono hN'K hτK⟩,
    hτe, GaloisComparison.qq K P, hq1, hφe, aA, hB p s D N m L M I σ Y θ k eZ eB Z B A hGO hRps productStatement₂ hInd φ (galMono hMK hφK),
    hB p s D N m L M I σ Y θ k eZ eB Z B A hGO hRps productStatement₂ hInd τ (galMono hMK hτK), ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have h := (hKc3 i K (hKcK i) hKf).2 _ (hcj i).1
    rw [(hcj i).2.2] at h
    exact h
  · intro i
    have h := (hKc3 i K (hKcK i) hKf).1 _ (hcj i).2.1.1
    simp [GaloisPurity.cθ, h]
  · exact (hKa3 K hKaK hKf).1 τ hτG.1
  · exact haA
  · intro i t
    obtain ⟨h1, h2, -, h4⟩ := hKy3 (i, t) K (hKyK (i, t)) hKf _ _ (hcj i).1 (hcj i).2.1
    rw [(hcj i).2.2] at h2 h4
    exact ⟨h1, h2, h4⟩

theorem galoisWeightMonodromyBlocks_holds : GaloisWeightMonodromyBlocks :=
  galoisWeightMonodromyBlocks_of exists_frobenius_inertia_field GaloisWeightAssembly.frobeniusConjugation_holds characterUnramifiedPure_holds upA_holds upY_holds GaloisWeightAssembly.tensorEqConjugateBlockMatrix_holds

end GaloisWeightMonodromy
end GenericityFromMonodromy
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Kronecker Classical
open Polynomial AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.N
namespace GenericityFromMonodromy
namespace UnipotentLogarithm
open DeRhamReciprocity.F DeRhamReciprocity.F.GaloisPurity
open TruncatedLogBlockDiagonal PurityReindex PurityBlockDiagonal TensorBlockMatrix ScalarKroneckerWeights RamifiedBlockWeight
variable {p : ℕ} [Fact p.Prime] {s : ℕ} (k : Fin s → ℕ) {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}

theorem symTensor_one' (y : I → Fin s → Matrix (Fin 2) (Fin 2) (Ql p)) :
    BlockSymPowerTensor k 1 y = Matrix.blockDiagonal fun i => Tm k (y i) := by
  simp [BlockSymPowerTensor]

theorem one_one' : BlockSymPowerTensor k (1 : I → Ql p) (1 : I → Fin s → Matrix (Fin 2) (Fin 2) (Ql p)) = 1 := by
  rw [symTensor_one']
  rw [show (fun i => Tm k ((1 : I → Fin s → Matrix (Fin 2) (Fin 2) (Ql p)) i)) = 1 from funext fun i => symPowerTensor_one k]
  exact Matrix.blockDiagonal_one

theorem mk_pow' (y : I → Fin s → Matrix (Fin 2) (Fin 2) (Ql p)) (n : ℕ) :
    SymmetricPowerSumKronecker (m := m) k 1 y 1 ^ n = SymmetricPowerSumKronecker (m := m) k 1 (y ^ n) 1 := by
  induction n with
  | zero => rw [pow_zero, pow_zero, SymmetricPowerSumKronecker, one_one', Matrix.one_kronecker_one]
  | succ n ih => rw [pow_succ, ih, Mk_mul, mul_one, mul_one, pow_succ]

theorem lg_matrix_eq_lgT {d : ℕ} (X : Matrix (Fin d) (Fin d) (Ql p)) : lg X = lgT X := by
  unfold lg lgT; rw [Fintype.card_fin]

theorem mk_nzN (hT : TmN) (ι : Ql p ≃+* ℂ) (q : ℕ) (hq : 1 < q) (w : Fin s → ℤ)
    (yφ yτ : I → Fin s → Matrix (Fin 2) (Fin 2) (Ql p)) (hy : ∀ i, LocalBlockHypotheses₂ ι q w (yφ i) (yτ i)) :
    IsNilpotent (SymmetricPowerSumKronecker (m := m) k 1 yτ 1 - 1) ∧
      IsMonodromyPureFintype ι q 0 (SymmetricPowerSumKronecker (m := m) k 1 (fun i t => zeta ι q (w t) • yφ i t) 1) (lgT (SymmetricPowerSumKronecker (m := m) k 1 yτ 1)) := by
  have hb : ∀ i, IsNilpotent (Tm k (yτ i) - 1) ∧
      IsMonodromyPureFintype ι q 0 (Tm k fun t => zeta ι q (w t) • yφ i t) (lgT (Tm k (yτ i))) :=
    fun i => hT p ι q s k w (yφ i) (yτ i) hq (hy i)
  have hn : IsNilpotent (BlockSymPowerTensor k 1 yτ - 1) := by
    rw [symTensor_one']; exact nil_bd _ fun i => (hb i).1
  refine ⟨?_, ?_⟩
  · rw [SymmetricPowerSumKronecker, kron_one_right]; exact nil_bd _ fun _ => hn
  · rw [SymmetricPowerSumKronecker, SymmetricPowerSumKronecker, kron_one_right, kron_one_right, lgT_blockDiagonal _ (fun _ => hn)]
    refine isMonodromyPureFintype_blockDiagonal ι q 0 _ _ fun _ => ?_
    rw [symTensor_one', symTensor_one', lgT_blockDiagonal _ (fun i => (hb i).1)]
    exact isMonodromyPureFintype_blockDiagonal ι q 0 _ _ fun i => (hb i).2

end UnipotentLogarithm

open DeRhamReciprocity.F.GaloisPurity TruncatedLogBlockDiagonal PurityReindex PurityBlockDiagonal TensorBlockMatrix ScalarKroneckerWeights RamifiedBlockWeight UnipotentLogarithm in
theorem algGl_of (hC : CommutingGradingShift) (hU : PureWeightMul) (hSU : SymPowerPureWeight₃) : AlgGl := by
  intro hT p _ ι I _ s D N m q k eZ eB w wθ aA aφ aτ yφ yτ Aφ Aτ hq hM
  obtain ⟨ha, haτ, hAτ, hAφ, hy⟩ := hM
  have e_aτ : aτ = 1 := funext haτ
  subst e_aτ hAτ
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  set y1 : I → Fin s → Matrix (Fin 2) (Fin 2) (Ql p) := fun i t => zeta ι q (w t) • yφ i t with hy1
  set y2 : I → Fin s → Matrix (Fin 2) (Fin 2) (Ql p) :=
    fun i t => (zeta ι q (w t))⁻¹ • (1 : Matrix (Fin 2) (Fin 2) (Ql p)) with hy2
  obtain ⟨hnil, hpure1⟩ := mk_nzN (m := m) k hT ι q hq w yφ yτ (fun i => hy i)
  have e12 : y1 * y2 = yφ := by
    funext i t
    simp only [Pi.mul_apply, hy1, hy2]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_inv_cancel₀ (zeta_ne ι hq _), one_smul]
  have e21 : y2 * y1 = yφ := by
    funext i t
    simp only [Pi.mul_apply, hy1, hy2]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ (zeta_ne ι hq _), one_smul]
  have hfac : SymmetricPowerSumKronecker (m := m) k aφ yφ Aφ = SymmetricPowerSumKronecker k 1 y1 1 * SymmetricPowerSumKronecker k aφ y2 Aφ := by
    rw [Mk_mul, one_mul, one_mul, e12]
  have hcom : SymmetricPowerSumKronecker (m := m) k 1 y1 1 * SymmetricPowerSumKronecker k aφ y2 Aφ = SymmetricPowerSumKronecker k aφ y2 Aφ * SymmetricPowerSumKronecker k 1 y1 1 := by
    rw [Mk_mul, Mk_mul, one_mul, mul_one, one_mul, mul_one, e12, e21]
  have hyU : ∀ i t, IsPureOfWeight ι q (-(w t : ℝ)) (y2 i t) := by
    intro i t
    simp only [hy2]
    refine isPureOfWeight_smul_one ι q _ _ ?_
    rw [map_inv₀, norm_inv, inv_pow, norm_zeta, ← Real.rpow_neg (Nat.cast_nonneg q)]
  have hr1 : IsPureOfWeight ι q (∑ t, (k t : ℝ) * (-(w t : ℝ)) + (-(wθ : ℝ))) (SymmetricPowerSumKronecker (m := m) k aφ y2 1) := by
    rw [SymmetricPowerSumKronecker, kron_one_right]
    refine isPureOfWeight_blockDiagonal ι q _ _ fun _ => ?_
    rw [BlockSymPowerTensor]
    refine isPureOfWeight_blockDiagonal ι q _ _ fun i => ?_
    rw [show aφ i • Tm k (y2 i) = Tm k (y2 i) * (aφ i • (1 : Matrix (∀ t, Fin (k t + 1)) (∀ t, Fin (k t + 1)) (Ql p))) by
      rw [Matrix.mul_smul, Matrix.mul_one]]
    exact hU p ι _ q _ _ _ _ hq' (by rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul])
      (isPureOfWeight_Tm k hU hSU ι q hq _ (y2 i) (hyU i)) (isPureOfWeight_smul_one ι q _ _ (ha i))
  have hrA : IsPureOfWeight ι q aA (SymmetricPowerSumKronecker (m := m) (I := I) k 1 1 Aφ) := by
    rw [SymmetricPowerSumKronecker, one_one' (p := p) (I := I) k, kron_one_left (J := (∀ t, Fin (k t + 1)) × I) Aφ, isPureOfWeight_reindex]
    exact isPureOfWeight_blockDiagonal ι q _ _ fun _ => hAφ
  have hr : IsPureOfWeight ι q ((∑ t, (k t : ℝ) * (-(w t : ℝ)) + (-(wθ : ℝ))) + aA) (SymmetricPowerSumKronecker (m := m) k aφ y2 Aφ) := by
    rw [show SymmetricPowerSumKronecker (m := m) k aφ y2 Aφ = SymmetricPowerSumKronecker k aφ y2 1 * SymmetricPowerSumKronecker k 1 1 Aφ by rw [Mk_mul, mul_one, mul_one, one_mul]]
    exact hU p ι _ q _ _ _ _ hq' (by rw [Mk_mul, Mk_mul, mul_one, one_mul, mul_one, one_mul, mul_one, one_mul])
      hr1 hrA
  have hpure : IsMonodromyPureFintype ι q (0 + ((∑ t, (k t : ℝ) * (-(w t : ℝ)) + (-(wθ : ℝ))) + aA))
      (SymmetricPowerSumKronecker (m := m) k aφ yφ Aφ) (lgT (SymmetricPowerSumKronecker (m := m) k 1 yτ 1)) := by
    rw [hfac]; exact isMonodromyPureFintype_shift ι q 0 _ (hC p ι _ q _ _ _ hq' hcom hr) hpure1
  have hre : ∀ X Y : Matrix (((∀ t, Fin (k t + 1)) × I) × Fin m) (((∀ t, Fin (k t + 1)) × I) × Fin m) (Ql p),
      Matrix.reindex (nE k eZ eB).symm (nE k eZ eB).symm X * Matrix.reindex (nE k eZ eB).symm (nE k eZ eB).symm Y =
        Matrix.reindex (nE k eZ eB).symm (nE k eZ eB).symm (X * Y) := fun X Y =>
    (map_mul (Matrix.reindexAlgEquiv (Ql p) (Ql p) (nE k eZ eB).symm) X Y).symm
  have hrp : ∀ (X : Matrix (((∀ t, Fin (k t + 1)) × I) × Fin m) (((∀ t, Fin (k t + 1)) × I) × Fin m) (Ql p)) (n : ℕ),
      Matrix.reindex (nE k eZ eB).symm (nE k eZ eB).symm X ^ n =
        Matrix.reindex (nE k eZ eB).symm (nE k eZ eB).symm (X ^ n) := fun X n =>
    (map_pow (Matrix.reindexAlgEquiv (Ql p) (Ql p) (nE k eZ eB).symm) X n).symm
  refine ⟨0 + ((∑ t, (k t : ℝ) * (-(w t : ℝ)) + (-(wθ : ℝ))) + aA), ?_, ?_, ?_⟩
  · rw [symPowerSumTensorMatrix_eq_reindex]; exact nil_reindex _ hnil
  · have hyy : yφ * yτ = yτ ^ q * yφ := by
      funext i t; simp only [Pi.mul_apply, Pi.pow_apply]; exact (hy i t).2.1
    rw [symPowerSumTensorMatrix_eq_reindex, symPowerSumTensorMatrix_eq_reindex, hrp, hre, hre, mk_pow', Mk_mul, Mk_mul, hyy, mul_one, one_mul, mul_one, one_mul]
  · rw [symPowerSumTensorMatrix_eq_reindex, symPowerSumTensorMatrix_eq_reindex, lg_matrix_eq_lgT, lgT_reindex]
    exact isMonodromyPureFintype_reindex ι q _ _ hpure

end GenericityFromMonodromy
end DeRhamReciprocity.N
end
end
section

namespace DeRhamReciprocity.N
namespace GenericityFromMonodromy
namespace GenericMonodromyAssembly

theorem algGl_holds : AlgGl :=
  algGl_of DeRhamReciprocity.F.GaloisPurity.commutingGradingShift_holds DeRhamReciprocity.F.GaloisPurity.pureWeightMul_holds
    DeRhamReciprocity.F.GaloisPurity.SymPowerPureWeight.symPowerPureWeight₂

theorem genericityFromPurityAnyMonodromy_of_tmN (hT : TmN) : GenericityFromPurityAnyMonodromy :=
  genericityFromPurityAnyMonodromy_of DeRhamReciprocity.F.PureMonodromyGeneric.pureLoweringOperatorVanishes_holds DeRhamReciprocity.F.GaloisPurity.frobeniusScalesUnipotentLog_holds GaloisWeightMonodromy.galoisWeightMonodromyBlocks_holds (algGl_holds hT)

end GenericMonodromyAssembly
end GenericityFromMonodromy
end DeRhamReciprocity.N

end
section

namespace DeRhamReciprocity.N
open PureGradingSl2Type in
theorem grRk_all : GrRk := gradedRank_of_lefschetz LefschetzRanks.lefschetzRankFormula_holds LefschetzRanks.lefschetzOfRankBound_holds
open PureGradingSl2Type in
theorem unipotentClebschGordan_holds : UnipotentClebschGordan := ClebschGordanPurity.unipotentClebschGordan_of characterDeterminesJordanType_holds slGr_holds grRk_all jacobsonMorozovForType_holds kroneckerSumOfTriples_holds expLogPreservesJordanType_holds
open PureGradingSl2Type in
theorem tensorProductPure_holds : TensorProductPure := ClebschGordanPurity.tensorProductPure_of slGr_holds grRk_all jacobsonMorozovForType_holds kroneckerSumOfTriples_holds pureGr_holds kroneckerProductGrades_holds
theorem genericityFromPurityAnyMonodromy_holds : GenericityFromPurityAnyMonodromy := GenericityFromMonodromy.GenericMonodromyAssembly.genericityFromPurityAnyMonodromy_of_tmN (GenericityFromMonodromy.tensorSymMatrix_pure_of_tensorProductPure tensorProductPure_holds)
theorem coreNOf_holds : CoreNOf := nonpolarisedFillerCore_implication_of F.BlockFamilyCore.coReg_holds F.BlockFamilyCore.coIrr_holds F.ProductAutomorphyPolarization.emptyProductEqCharacter_holds
  F.ProductAutomorphyPolarization.productSuccSplit_holds F.ProductAutomorphyPolarization.symProductIrreducibility_holds
end DeRhamReciprocity.N
end
