import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.LeviImageOfLevel
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.GeneralLinearFaces
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.DoubleCosetPushforward
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.TensorLatticeStatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.InductionCases
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.CyclotomicCharacterReduction
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriLevel.ConjugateIwahori
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.LocalHeckeOperators
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriFaces.IwahoriOperators
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.NormValuationInequality
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Satake.IwahoriSatake
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.LeviProjection
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.DoubleCosetComposition
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalOperators.SphericalUniqueness
section
open NumberField Matrix Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace SiegelUnipotentApproximation
open UnipotentShapeNormBounds SiegelUnipotentPowers ConjugateEntryBounds
theorem ent_conj_le {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] (w : Pl F)
    (G' Z G : Matrix ι ι (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (C δ : ℝ) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hG' : ∀ i j, ‖AutomorphicRepresentationsGL.ev w (G' i j)‖ ≤ C) (hG : ∀ i j, ‖AutomorphicRepresentationsGL.ev w (G i j)‖ ≤ C)
    (hZ : ∀ i j, ‖AutomorphicRepresentationsGL.ev w (Z i j)‖ * (C * C) ≤ δ) (i j : ι) : ‖AutomorphicRepresentationsGL.ev w ((G' * Z * G) i j)‖ ≤ δ := by
  simp only [Matrix.mul_apply, Finset.sum_mul, map_sum, map_mul]
  refine SymplecticTransfer.norm_sum_le_of_le_local _ _ hδ fun l _ => SymplecticTransfer.norm_sum_le_of_le_local _ _ hδ fun k _ => ?_
  rw [norm_mul, norm_mul]
  calc ‖AutomorphicRepresentationsGL.ev w (G' i k)‖ * ‖AutomorphicRepresentationsGL.ev w (Z k l)‖ * ‖AutomorphicRepresentationsGL.ev w (G l j)‖ ≤ C * ‖AutomorphicRepresentationsGL.ev w (Z k l)‖ * C := by
        gcongr
        · exact hG' i k
        · exact hG l j
    _ = ‖AutomorphicRepresentationsGL.ev w (Z k l)‖ * (C * C) := by ring
    _ ≤ δ := hZ k l
theorem denseJ : DenseJ := by
  intro _ E _ _ p _ S₀ S J pr prq hsh hpr hprq g x hpx
  have h11 : (UnitaryLift.mat x.1).toBlocks₁₁ = 1 := by
    ext i j
    simp only [toBlocks₁₁, of_apply]
    rw [← hpr x i j, hpx]; rfl
  have h21 : (UnitaryLift.mat x.1).toBlocks₂₁ = 0 := x.2
  obtain ⟨h22, hXs⟩ := unip_shape x.1 h21 h11
  obtain ⟨Xb, hXb⟩ : ∃ Xb, (UnitaryLift.mat x.1).toBlocks₁₂ = Xb := ⟨_, rfl⟩
  rw [hXb] at hXs
  have hxm : UnitaryLift.mat x.1 = 1 + fromBlocks 0 Xb 0 0 := by
    conv_lhs => rw [← fromBlocks_toBlocks (UnitaryLift.mat x.1)]
    rw [h11, h21, h22, hXb]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  obtain ⟨T, C, hC1, hTC⟩ := exists_finset_adele_bound (F := E) (fun q : Bool × UnitaryLift.EvenUnitaryIndex Rank.r × UnitaryLift.EvenUnitaryIndex Rank.r =>
    if q.1 then UnitaryLift.mat g.1 q.2.1 q.2.2 else UnitaryLift.mat g.1⁻¹ q.2.1 q.2.2)
  have hG : ∀ w i j, ‖AutomorphicRepresentationsGL.ev w (UnitaryLift.mat g.1 i j)‖ ≤ if w ∈ T then C else 1 := fun w i j => by
    simpa using hTC w (true, i, j)
  have hG' : ∀ w i j, ‖AutomorphicRepresentationsGL.ev w (UnitaryLift.mat g.1⁻¹ i j)‖ ≤ if w ∈ T then C else 1 := fun w i j => by
    simpa using hTC w (false, i, j)
  have hmex : ∀ w : Pl E, ∃ m, UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m ≤ J w := fun w =>
    (AutomorphicCohomology.principalCongruenceBasis_holds E (2 * Rank.r) w).1 (J w) (hsh.lev.1 w).1
  choose mf hmf using hmex
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (C * C) (by norm_num : (1 : ℝ) < 2)
  set N := ∑ w ∈ S, mf w with hN
  have hNw : ∀ w ∈ S, mf w ≤ N := fun w hw => Finset.single_le_sum (fun _ _ => Nat.zero_le _) hw
  have hS₀c : ∀ w ∈ S₀, cP w ∈ S₀ := fun w hw => (hsh.cj w).2 hw
  obtain ⟨B, hB, hBS, hBT⟩ := ConjugatePlaceApproximation.approx Xb hXs S₀ (T ∪ S) hS₀c (M + N)
  let f := algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)
  have hBsk : B ∈ skewAdjoint (Matrix (Fin Rank.r) (Fin Rank.r) E) := by
    rw [skewAdjoint.mem_iff]
    show Bᴴ = -B
    rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact hB
  let γ0 : UUq E := UnitaryLift.nH ⟨B, hBsk⟩
  have hγm : UnitaryLift.mat γ0 = fromBlocks 1 B 0 1 := rfl
  have hsg : γ0 ∈ siegel E := by
    show (UnitaryLift.mat γ0).toBlocks₂₁ = 0
    rw [hγm, toBlocks_fromBlocks₂₁]
  let u0 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := fromBlocks 0 (B.map f) 0 0
  have hr : UnitaryLift.mat (rationalToAdelicUnitary₂ E γ0) = 1 + u0 := by
    show (UnitaryLift.mat γ0).map f = _
    rw [hγm]
    ext (i | i) (j | j) <;> simp [u0, Matrix.one_apply, apply_ite f]
  have hu0 : u0 * u0 = 0 := by simp [u0, fromBlocks_multiply]
  have hq1 : ∀ w : Pl E, 0 ≤ (SymplecticTransfer.qv w)⁻¹ := fun w => inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ w).le
  have hq2 : ∀ w : Pl E, (SymplecticTransfer.qv w)⁻¹ ≤ 1 := fun w => inv_le_one_of_one_le₀ (SymplecticTransfer.one_lt_residueCard₇ w).le
  have hu0b : ∀ w ∈ S₀, ∀ i j, ‖AutomorphicRepresentationsGL.ev w (u0 i j)‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ N := by
    intro w hw i j
    have hq : (SymplecticTransfer.qv w)⁻¹ ^ (M + N) ≤ (SymplecticTransfer.qv w)⁻¹ ^ N := pow_le_pow_of_le_one (hq1 w) (hq2 w) (by omega)
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [u0, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.zero_apply, map_zero, norm_zero, Matrix.map_apply]
    · exact pow_nonneg (hq1 w) N
    · exact (hBS w hw i j).trans hq
    · exact pow_nonneg (hq1 w) N
    · exact pow_nonneg (hq1 w) N
  have hcong : γ0 ∈ AutomorphicCohomology.unitaryCongruenceSubgroup₂ S₀ J := by
    simp only [AutomorphicCohomology.unitaryCongruenceSubgroup₂, Subgroup.mem_iInf, Subgroup.mem_comap, MonoidHom.comp_apply]
    intro w hw
    have hk := mem_principalCongruence_of_one_add_squareZero w (rationalToAdelicUnitary₂ E γ0) u0 hr hu0 N (hu0b w hw)
    exact hmf w (principalCongruence_antitone₂ w _ (hNw w (hsh.sub hw)) hk)
  have hpq : prq ⟨γ0, hsg⟩ = 1 := by
    ext i j
    rw [hprq, hγm]
    simp [Matrix.one_apply]
  let γ : SiegelDatumStatements.siegelParabolicArithmeticSubgroup S₀ J := ⟨γ0, hcong, hsg⟩
  refine ⟨γ, hpq, ?_⟩
  let Z : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := fromBlocks 0 (Xb - B.map f) 0 0
  have hy1 : UnitaryLift.mat ((rationalToAdelicUnitary₂ E γ0)⁻¹ * x.1) = 1 + Z := by
    have hinv := (pow_mats (rationalToAdelicUnitary₂ E γ0) u0 hr hu0 1).2
    rw [pow_one] at hinv
    rw [mat_mul, hinv, hxm]
    ext (i | i) (j | j) <;>
      simp [u0, Z, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type, Matrix.add_apply, sub_eq_add_neg]
  have hZ : Z * Z = 0 := by simp [Z, fromBlocks_multiply]
  have hgg : UnitaryLift.mat g.1 * UnitaryLift.mat g.1⁻¹ = 1 := by rw [← mat_mul, mul_inv_cancel]; rfl
  have hgg' : UnitaryLift.mat g.1⁻¹ * UnitaryLift.mat g.1 = 1 := by rw [← mat_mul, inv_mul_cancel]; rfl
  set V := UnitaryLift.mat g.1⁻¹ * Z * UnitaryLift.mat g.1 with hVdef
  have hz : UnitaryLift.mat (g.1⁻¹ * ((rationalToAdelicUnitary₂ E γ0)⁻¹ * x.1) * g.1) = 1 + V := by
    rw [mat_mul, mat_mul, hy1, Matrix.mul_add, Matrix.mul_one, add_mul, hgg', hVdef]
  have hV : V * V = 0 := by
    rw [hVdef]
    calc _ = UnitaryLift.mat g.1⁻¹ * Z * (UnitaryLift.mat g.1 * UnitaryLift.mat g.1⁻¹) * Z * UnitaryLift.mat g.1 := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hgg, Matrix.mul_one, Matrix.mul_assoc (UnitaryLift.mat g.1⁻¹), hZ]; simp
  have hZb : ∀ w ∉ S₀, ∀ a b, ‖AutomorphicRepresentationsGL.ev w (Z a b)‖ ≤ if w ∈ T ∪ S then (SymplecticTransfer.qv w)⁻¹ ^ (M + N) else 1 := by
    intro w hw a b
    have h0 : 0 ≤ if w ∈ T ∪ S then (SymplecticTransfer.qv w)⁻¹ ^ (M + N) else (1 : ℝ) := by
      split_ifs
      · exact pow_nonneg (hq1 w) _
      · exact zero_le_one
    rcases a with i | i <;> rcases b with j | j <;>
      simp only [Z, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.zero_apply, map_zero, norm_zero, Matrix.sub_apply, Matrix.map_apply]
    · exact h0
    · exact hBT w hw i j
    · exact h0
    · exact h0
  change _ ∈ unitaryProductLevel₂ _
  rw [unitaryProductLevel₂, Subgroup.mem_iInf]
  intro w
  rw [Subgroup.mem_comap]
  split_ifs with hwS
  · trivial
  by_cases hwT : w ∈ T ∪ S
  · have hVb : ∀ i j, ‖AutomorphicRepresentationsGL.ev w (V i j)‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ N := by
      intro i j
      refine ent_conj_le w _ Z _ C _ (by linarith) (pow_nonneg (hq1 w) N) (fun a b => ?_) (fun a b => ?_)
        (fun a b => ?_) i j
      · have := hG' w a b; split_ifs at this <;> linarith
      · have := hG w a b; split_ifs at this <;> linarith
      · have h1 : ‖AutomorphicRepresentationsGL.ev w (Z a b)‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ (M + N) := by simpa [hwT] using hZb w hwS a b
        have h2 : (SymplecticTransfer.qv w)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) (SymplecticTransfer.two_le_residueCard₃ w)
        have h3 : (SymplecticTransfer.qv w)⁻¹ ^ M ≤ (1 / 2) ^ M := pow_le_pow_left₀ (hq1 w) h2 M
        have h4 : ‖AutomorphicRepresentationsGL.ev w (Z a b)‖ ≤ (1 / 2) ^ M * (SymplecticTransfer.qv w)⁻¹ ^ N := by
          rw [pow_add] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right h3 (pow_nonneg (hq1 w) N))
        calc ‖AutomorphicRepresentationsGL.ev w (Z a b)‖ * (C * C) ≤ ((1 / 2) ^ M * (SymplecticTransfer.qv w)⁻¹ ^ N) * 2 ^ M :=
              mul_le_mul h4 hM.le (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by positivity) (pow_nonneg (hq1 w) N))
          _ = (SymplecticTransfer.qv w)⁻¹ ^ N := by
              rw [mul_comm ((1 / 2 : ℝ) ^ M), mul_assoc, ← mul_pow]; norm_num
    have hk := mem_principalCongruence_of_one_add_squareZero w _ V hz hV N hVb
    by_cases hwS' : w ∈ S
    · exact hmf w (principalCongruence_antitone₂ w _ (hNw w hwS') hk)
    · rw [hsh.off w hwS']; exact principalCongruence_le_integralGL₂ _ _ _ hk
  · have hwS' : w ∉ S := fun h => hwT (Finset.mem_union_right _ h)
    have hwT' : w ∉ T := fun h => hwT (Finset.mem_union_left _ h)
    rw [hsh.off w hwS']
    apply integralGL_unip w _ V hz hV
    intro i j
    refine ent_conj w _ Z _ 1 zero_le_one (fun a b => by simpa [hwT'] using hG' w a b)
      (fun a b => by simpa [hwT'] using hG w a b) (fun a b => ?_) i j
    rw [mul_one, mul_one]; simpa [hwT] using hZb w hwS a b
end SiegelUnipotentApproximation
end WeightedShifting
end
end
section
namespace WeightedShifting
theorem denseJ_holds : DenseJ := SiegelUnipotentApproximation.denseJ
end WeightedShifting
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localComponentGL)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace TwistingCharacterDeterminant
theorem levA_le_integralGL {F : Fld} [NumberField F] (iw : Prop) (n : ℕ) (w : Pl F) : iwahoriOrHyperspecialLevel₂ iw n w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin n) := by
  unfold iwahoriOrHyperspecialLevel₂
  split_ifs
  · exact (Subgroup.closure_le _).2 fun _ hg => hg.1
  · exact le_rfl
theorem levW_le_integralGL {F : Fld} [NumberField F] [IsCMField F] (iw : Prop) (n : ℕ) (a : Pl F) (m : Pl F → ℕ) (w : Pl F) :
    IwahoriLevelDatumStatements.mixedCongruenceLevel iw n a m w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin n) := by
  unfold IwahoriLevelDatumStatements.mixedCongruenceLevel
  split_ifs
  · exact levA_le_integralGL iw n w
  · intro g hg
    exact (((UnitaryTraceFormula.os0 F w n).2.2.2.2.2.1 (m w)).2.2.1 _).1 hg |>.1
theorem zpow_aux {p : ℕ} [Fact p.Prime] (u : (Ol p)ˣ) (z : Ql p) (h : ((u : Ol p) : Ql p) * z = 1) (j : ℤ) :
    (((u ^ j : (Ol p)ˣ) : Ol p) : Ql p) * z ^ j = 1 := by
  have e : (((u ^ j : (Ol p)ˣ) : Ol p) : Ql p) = ((u : Ol p) : Ql p) ^ j := by
    have h2 := congrArg Units.val (map_zpow (Units.map (algebraMap (Ol p) (Ql p)).toMonoidHom) u j)
    rw [Units.val_zpow_eq_zpow_val] at h2
    exact h2
  have hz : z = ((u : Ol p) : Ql p)⁻¹ := eq_inv_of_mul_eq_one_right h
  rw [e, hz, ← mul_zpow, mul_inv_cancel₀ (left_ne_zero_of_mul_eq_one h), one_zpow]
theorem nu_rat_det {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Finset (Pl F)) (iw : Prop)
    (a : Pl F) (m : Pl F → ℕ) (j : ℤ) (hov : UnitaryTraceFormula.ovP F p ⊆ S) (γ : GLq F n) (hγ : γ ∈ arithmeticGroupOfLevel n S (IwahoriLevelDatumStatements.mixedCongruenceLevel iw n a m)) :
    (((AdelicOrderCharacter.nu p n S j (rationalToAdelicGL₅ F n γ) : (Ol p)ˣ) : Ol p) : Ql p) * nDet p γ ^ j = 1 := by
  have hx : ∀ w ∈ S, ‖algebraMap F (Fv F w) (Matrix.GeneralLinearGroup.det γ : F)‖ = 1 := by
    intro w hw
    have hγ' := hγ
    simp only [arithmeticGroupOfLevel, Subgroup.mem_iInf, Subgroup.mem_comap, MonoidHom.comp_apply] at hγ'
    have hK := levW_le_integralGL iw n a m w (hγ' w hw)
    have e : algebraMap F (Fv F w) (Matrix.GeneralLinearGroup.det γ : F) = (localComponentGL w (rationalToAdelicGL₅ F n γ)).val.det := by
      have := congrArg Units.val (NormCharacterRational.det_rat w γ); simpa using this.symm
    rw [e]
    exact SymplecticTransfer.norm_det_integralGLSubgroup hK
  have hP := OrderProductFormula.productFormulaAwayFromS_holds F p S (Matrix.GeneralLinearGroup.det γ) hov hx
  have hpos : 0 < Algebra.norm ℚ (Matrix.GeneralLinearGroup.det γ : F) :=
    ArithmeticGroupCohomology.DegreeOneReductionModPower.norm_pos' (Matrix.GeneralLinearGroup.det γ).ne_zero
  rw [abs_of_pos hpos] at hP
  rw [NormCharacterRational.nu_rat]
  refine zpow_aux _ _ ?_ j
  convert hP using 2
  simp [nDet]
end TwistingCharacterDeterminant
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localComponentGL)
open IwahoriModel (Rank)
open scoped Classical Matrix
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace CongruenceSubgroupTranslation
theorem cong_eq {p : ℕ} [Fact p.Prime] {k d₁ d₂ : ℕ} (X Y : Matrix (Fin d₁) (Fin d₂) (Ol p)) (c : Ol p)
    (h : (X - c • Y).map (algebraMap (Ol p) (Ok p k)) = 0) : X.map (CoefficientMapReduction.rk p k) = c • Y.map (CoefficientMapReduction.rk p k) := by
  ext i j
  have := congrFun (congrFun h i) j
  simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, map_sub, Matrix.zero_apply, sub_eq_zero] at this
  rw [Matrix.map_apply, Matrix.smul_apply, Matrix.map_apply, this, smul_eq_mul, map_mul, Algebra.smul_def]
theorem inv_val {p : ℕ} [Fact p.Prime] (u : (Ol p)ˣ) (z : Ql p) (h : ((u : Ol p) : Ql p) * z = 1) :
    (((u⁻¹ : (Ol p)ˣ) : Ol p) : Ql p) = z := by
  have hu := congrArg (algebraMap (Ol p) (Ql p)) (Units.inv_mul u)
  rw [map_mul, map_one] at hu
  calc (((u⁻¹ : (Ol p)ˣ) : Ol p) : Ql p) = (((u⁻¹ : (Ol p)ˣ) : Ol p) : Ql p) * (((u : Ol p) : Ql p) * z) := by
        rw [h, mul_one]
    _ = z := by rw [← mul_assoc]; erw [hu]; rw [one_mul]
theorem transW_of (hN1 : IntegralDuality.InteriorMapNaturality) : WeightLatticeStatements.TransW := by
  intro _ iw F _ _ p _ S a m k j c nC dW dM sg Γ W WM P I A hS hov ha hm hΓ hA hPI hcong q
  set j₀ : ℤ := if sg then (j : ℤ) else -(j : ℤ) with hj₀
  refine ⟨j₀, by by_cases h : sg <;> simp [j₀, h], ?_⟩
  intro t ht y hy
  set ν := AdelicOrderCharacter.nu p Rank.r S j₀
  have h1 : ∀ u ∈ (hyperspecialAwayLevel p Rank.r S).K, ν u = 1 := fun u hu => NormCharacterValues.nu_level p u hu
  have h2 : ∀ u ∈ (hyperspecialAwayLevel p Rank.r S).K, ν⁻¹ u = 1 := fun u hu => by simp [h1 u hu]
  have hνL : ∀ γ : Γ, ((((ν (rationalToAdelicGL₅ F Rank.r γ.1))⁻¹ : (Ol p)ˣ) : Ol p) : Ql p) = nDet p γ.1 ^ j₀ := fun γ =>
    inv_val _ _ (TwistingCharacterDeterminant.nu_rat_det p Rank.r S iw a m j₀ hov γ.1 (hΓ γ.2))
  have hf : ∀ i (γ : Γ), (WM γ * I i).map (CoefficientMapReduction.rk p k) =
      ((ν⁻¹ (rationalToAdelicGL₅ F Rank.r γ.1) : (Ol p)ˣ) : Ol p) • (I i * W γ).map (CoefficientMapReduction.rk p k) := fun i γ => by
    rw [MonoidHom.inv_apply]; exact cong_eq _ _ _ (hcong γ _ (hνL γ) i).1
  have hb : ∀ i (γ : Γ), (W γ * P i).map (CoefficientMapReduction.rk p k) =
      ((ν (rationalToAdelicGL₅ F Rank.r γ.1) : (Ol p)ˣ) : Ol p) • (P i * WM γ).map (CoefficientMapReduction.rk p k) := fun i γ => by
    rw [cong_eq _ _ _ (hcong γ _ (hνL γ) i).2, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
  have key := AnnihilationSum.kill_sum hN1 (IntegralDuality.InvariantSubspaceFamily.prop ((IntegralDuality.stdRep F (Fin Rank.r)).comp Γ.subtype)).spanDownwardFamily
    (AutomorphicCohomology.coefficientModule A (wRep p k dW W) ((rationalToAdelicGL₅ F Rank.r).comp Γ.subtype)) (AutomorphicCohomology.coefficientModule A (wRep p k dM WM) ((rationalToAdelicGL₅ F Rank.r).comp Γ.subtype))
    (fun i => CoefficientMapReduction.twistedCoeffMap A k (I i) ν⁻¹ h2) (fun i => CoefficientMapReduction.twistedCoeffMap A k (P i) ν h1)
    (fun i γ v => CoefficientMapReduction.twistedCoeffMap_equivariant A k W WM (I i) ν⁻¹ h2 (hf i) γ v)
    (fun i γ v => CoefficientMapReduction.twistedCoeffMap_equivariant A k WM W (P i) ν h1 (hb i) γ v)
    ((p : HeckeRingGLAwayS p Rank.r S) ^ c) (tw p Rank.r S j₀ t) t (fun v => by
      rw [CoefficientMapReduction.sum_twistedCoeffMap_comp A k P I hPI ν h1 h2 v, ← algebraMap_smul (HeckeRingGLAwayS p Rank.r S) ((p : Ol p) ^ c) v]
      simp) (fun i v => CoefficientMapReduction.twistedCoeffMap_hecke_smul A k (I i) j₀ h2 hA t v) q ht
  exact key y hy
end CongruenceSubgroupTranslation
end WeightedShifting
end
end
section
namespace WeightedShifting
theorem interiorAllDegreesAnyWeight_of (hTT : TensorLatticeShiftingUntwisted) (hLE : NormDetTwistedWeightLattice) (hG : ∀ n, IwahoriLevelDatumStatements.GeometricDatumIntermediateLevel n) (hF : IntegralDuality.FinTop) (hN1 : IntegralDuality.InteriorMapNaturality)
    (hWM : WeightLatticeStatements.WeightLatticeExists) : ∀ n, 0 < n → InteriorAllDegreesAnyWeight n :=
  AllDegreesAnyWeight.interiorAllDegreesAnyWeight_of hTT hLE hG hF hWM (CongruenceSubgroupTranslation.transW_of hN1)
theorem transW_holds (hN1 : IntegralDuality.InteriorMapNaturality) : WeightLatticeStatements.TransW := CongruenceSubgroupTranslation.transW_of hN1
end WeightedShifting
end
section
open scoped Classical
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level dbl)
open IwahoriModel (Rank)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace SplitPlaceUnitaryAction
open LocalHeckeOperators PlaceHeckeIdeal LocalUnitaryEmbedding UnitaryDistantCommutation ConjugatePlaceIwahori LevelRestrictionPair
variable [Rank] {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
theorem spl_far (S : Finset (Pl E)) (v : Pl E) (hS : ∀ w ∈ S, UnitaryLift.cP w ∈ S) (w : Pl E) (hw : w ∉ UnitaryCusps.Face.sPlus S v) :
    w ∉ S ∧ UnitaryLift.cP w ∉ S ∧ w ≠ v ∧ w ≠ UnitaryLift.cP v ∧ UnitaryLift.cP w ≠ v ∧ UnitaryLift.cP w ≠ UnitaryLift.cP v := by
  simp only [UnitaryCusps.Face.sPlus, Finset.mem_insert, not_or] at hw
  obtain ⟨h1, h2, h3⟩ := hw
  refine ⟨h3, fun h => h3 (by simpa [cc] using hS _ h), h1, h2, fun e => h2 (by rw [← e, cc]), fun e => h1 ?_⟩
  have := congrArg UnitaryLift.cP e
  rwa [cc, cc] at this
theorem exists_isUnitaryIwahoriOperator (p : ℕ) [Fact p.Prime] (S : Finset (Pl E)) (v : Pl E) (hS : ∀ w ∈ S, UnitaryLift.cP w ∈ S) (hv : v ∉ S)
    (hc : UnitaryLift.cP v ≠ v) :
    ∃ a : (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S (UnitaryIwahoriStatements.unitaryIwahoriLevel v)).Act (IwahoriUnitaryHeckeRing p Rank.r S v), UnitaryIwahoriStatements.IsHeckeActionUnitaryIwahori p S v a := by
  have ex : ∀ w : {w : Pl E // w ∉ UnitaryCusps.Face.sPlus S v ∧ UnitaryLift.cP w ≠ w}, ∃ j, IwahoriModel.VH.IsLocalUnitaryEmbedding w.1 j := fun w =>
    (IwahoriModel.VC.localUnitaryEmbedding_exists E w.1 w.2.2).exists
  choose jj hjj using ex
  obtain ⟨jv, hjv⟩ := (IwahoriModel.VC.localUnitaryEmbedding_exists E v hc).exists
  have hcv : UnitaryLift.cP v ∉ S := fun h => hv (by simpa [cc] using hS _ h)
  set L := AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S (UnitaryIwahoriStatements.unitaryIwahoriLevel v) with hL
  have far := fun w : {w : Pl E // w ∉ UnitaryCusps.Face.sPlus S v ∧ UnitaryLift.cP w ≠ w} => spl_far S v hS w.1 w.2.1
  have fcK : ∀ w : {w : Pl E // w ∉ UnitaryCusps.Face.sPlus S v ∧ UnitaryLift.cP w ≠ w}, ∀ x ∈ L.K, ∃ k, jj w k ∈ L.K ∧
      ∀ h, Commute (x * (jj w k)⁻¹) (jj w h) := fun w =>
    fac_u (fun u => if u ∈ S then ⊤ else UnitaryIwahoriStatements.unitaryIwahoriLevel v u) w.1 (jj w) (hjj w)
  have fcV : ∀ x ∈ L.K, ∃ k, jv k ∈ L.K ∧ ∀ h, Commute (x * (jv k)⁻¹) (jv h) :=
    fac_u (fun u => if u ∈ S then ⊤ else UnitaryIwahoriStatements.unitaryIwahoriLevel v u) v jv hjv
  have rsK : ∀ w : {w : Pl E // w ∉ UnitaryCusps.Face.sPlus S v ∧ UnitaryLift.cP w ≠ w}, L.res (jj w) = Level.triv (Ol p) (LocalIntegralGLSubgroup w.1) :=
    fun w => res_w p S v w.1 (far w).1 (far w).2.1 (far w).2.2.1 (far w).2.2.2.1 (far w).2.2.2.2.1 (far w).2.2.2.2.2
      (jj w) (hjj w)
  have rsI : L.res jv = Level.triv (Ol p) (AutomorphicRepresentationsGL.Iw v (2 * Rank.r)) := res_v p S v hv hcv jv hjv
  let o : UnitaryTraceFormula.Ix (2 * Rank.r) (UnitaryCusps.Face.sPlus S v) ⊕ Fin (Rank.r + 1) → MonoidAlgebra (Ol p) (IwahoriModel.VH.UUa E) := Sum.elim
    (fun x => dbl (Ol p) (jj x.1) (LocalIntegralGLSubgroup x.1.1) (UnitaryTraceFormula.tk x.1.1 (2 * Rank.r) x.2))
    (fun k => dbl (Ol p) jv (AutomorphicRepresentationsGL.Iw v (2 * Rank.r)) (UnitaryTraceFormula.tk v (2 * Rank.r) k))
  have pl : ∀ (w : {w : Pl E // w ∉ UnitaryCusps.Face.sPlus S v ∧ UnitaryLift.cP w ≠ w}) (δ δ' : GL (Fin (2 * Rank.r)) (Fv E w.1)),
      (∀ i j, i ≠ j → δ.val i j = 0) → (∀ i j, i ≠ j → δ'.val i j = 0) → _ := fun w δ δ' hd hd' =>
    PlaceHeckeIdeal.place L w.1 (jj w) (fcK w) (rsK w) δ δ' hd hd'
  have plI : ∀ k k' : ℕ, _ := fun k k' =>
    UnitaryCusps.IwahoriCosetOperators.placeI L v jv fcV rsI (UnitaryTraceFormula.tk v (2 * Rank.r) k) (UnitaryTraceFormula.tk v (2 * Rank.r) k')
      (UnitaryCusps.IwahoriCosetOperators.isDominantDiagonal_tk v _ k) (UnitaryCusps.IwahoriCosetOperators.isDominantDiagonal_tk v _ k')
  have mem : ∀ x, o x ∈ L.hecke := by
    rintro (x | k)
    · exact (pl x.1 (UnitaryTraceFormula.tk x.1.1 _ x.2) (UnitaryTraceFormula.tk x.1.1 _ x.2) (minusculeDiagonal_apply_of_ne _ _) (minusculeDiagonal_apply_of_ne _ _)).1
    · exact (plI k k).1
  have key : ∀ x y : UnitaryTraceFormula.Ix (2 * Rank.r) (UnitaryCusps.Face.sPlus S v), y.1.1 = UnitaryLift.cP x.1.1 →
      o (Sum.inl x) * o (Sum.inl y) - o (Sum.inl y) * o (Sum.inl x) ∈ L.ideal := by
    rintro ⟨⟨w, hw⟩, i⟩ ⟨⟨w', hw'⟩, k⟩ h
    simp only at h
    subst h
    exact pairL p L w (jj ⟨w, hw⟩) (jj ⟨UnitaryLift.cP w, hw'⟩) (hjj ⟨w, hw⟩) (hjj ⟨UnitaryLift.cP w, hw'⟩) (fcK ⟨w, hw⟩) (rsK ⟨w, hw⟩)
      (UnitaryTraceFormula.tk w (2 * Rank.r) (i : ℕ)) (UnitaryTraceFormula.tk (UnitaryLift.cP w) (2 * Rank.r) (k : ℕ)) (minusculeDiagonal_apply_of_ne w (i : ℕ))
      (tk_inv_apply_eq_zero_of_ne (UnitaryLift.cP w) (k : ℕ)) (minusculeDiagonal_apply_of_ne (UnitaryLift.cP w) (k : ℕ))
  have comm : ∀ x y, o x * o y - o y * o x ∈ L.ideal := by
    rintro (x | k) (y | k')
    · by_cases e : x.1 = y.1
      · obtain ⟨w, i⟩ := x
        obtain ⟨w', i'⟩ := y
        simp only at e
        subst e
        exact (pl w (UnitaryTraceFormula.tk w.1 _ i) (UnitaryTraceFormula.tk w.1 _ i') (minusculeDiagonal_apply_of_ne _ _) (minusculeDiagonal_apply_of_ne _ _)).2
      by_cases e2 : y.1.1 = UnitaryLift.cP x.1.1
      · exact key x y e2
      by_cases e3 : x.1.1 = UnitaryLift.cP y.1.1
      · have := neg_mem (key y x e3)
        rwa [neg_sub] at this
      · have e1 : y.1.1 ≠ x.1.1 := fun h => e (Subtype.ext h.symm)
        show dbl (Ol p) (jj x.1) _ _ * dbl (Ol p) (jj y.1) _ _ - dbl (Ol p) (jj y.1) _ _ * dbl (Ol p) (jj x.1) _ _ ∈ _
        rw [dbl_map _ _ _ (orb_fin x.1.1 _ (minusculeDiagonal_apply_of_ne _ _)), dbl_map _ _ _ (orb_fin y.1.1 _ (minusculeDiagonal_apply_of_ne _ _)),
          PlaceHeckeIdeal.mapDomain_mul_mapDomain_comm₂ _ _ (fun a b => comm_far x.1.1 y.1.1 (jj x.1) (jj y.1) (hjj _) (hjj _) e1 e2 a b), sub_self]
        exact zero_mem _
    · show dbl (Ol p) (jj x.1) _ _ * dbl (Ol p) jv _ _ - dbl (Ol p) jv _ _ * dbl (Ol p) (jj x.1) _ _ ∈ _
      rw [dbl_map _ _ _ (orb_fin x.1.1 _ (minusculeDiagonal_apply_of_ne _ _)), dbl_map _ _ _ (UnitaryCusps.IwahoriCosetOperators.finite_iwahori_orbit_of_isDominantDiagonal v _ (UnitaryCusps.IwahoriCosetOperators.isDominantDiagonal_tk v _ _)),
        PlaceHeckeIdeal.mapDomain_mul_mapDomain_comm₂ _ _ (fun a b => comm_far x.1.1 v (jj x.1) jv (hjj _) hjv (far x.1).2.2.1.symm
          (far x.1).2.2.2.2.1.symm a b), sub_self]
      exact zero_mem _
    · show dbl (Ol p) jv _ _ * dbl (Ol p) (jj y.1) _ _ - dbl (Ol p) (jj y.1) _ _ * dbl (Ol p) jv _ _ ∈ _
      rw [dbl_map _ _ _ (orb_fin y.1.1 _ (minusculeDiagonal_apply_of_ne _ _)), dbl_map _ _ _ (UnitaryCusps.IwahoriCosetOperators.finite_iwahori_orbit_of_isDominantDiagonal v _ (UnitaryCusps.IwahoriCosetOperators.isDominantDiagonal_tk v _ _)),
        PlaceHeckeIdeal.mapDomain_mul_mapDomain_comm₂ _ _ (fun a b => (comm_far y.1.1 v (jj y.1) jv (hjj _) hjv (far y.1).2.2.1.symm
          (far y.1).2.2.2.2.1.symm b a).symm), sub_self]
      exact zero_mem _
    · exact (plI k k').2
  obtain ⟨a, -, ha⟩ := (ArithmeticGroupCohomology.actMk (Ol p) (IwahoriModel.VH.UUa E) _ L).1 o mem comm
  refine ⟨a, fun x => ⟨x.1.2.2, jj x.1, hjj x.1, ?_⟩, fun k => ⟨hc, jv, hjv, ?_⟩⟩
  · rw [ha (Sum.inl x)]
    show dbl (Ol p) (jj x.1) _ _ - _ ∈ _
    rw [dbl_map _ _ _ (orb_fin x.1.1 _ (minusculeDiagonal_apply_of_ne _ _)), sub_self]
    exact zero_mem _
  · rw [ha (Sum.inr k)]
    show dbl (Ol p) jv _ _ - _ ∈ _
    rw [dbl_map _ _ _ (UnitaryCusps.IwahoriCosetOperators.finite_iwahori_orbit_of_isDominantDiagonal v _ (UnitaryCusps.IwahoriCosetOperators.isDominantDiagonal_tk v _ _)), sub_self]
    exact zero_mem _
end SplitPlaceUnitaryAction
end WeightedShifting
end
end
section
open AdelicSymplecticBasics (Pl)
noncomputable section
namespace WeightedShifting
theorem unitaryIwahoriActionExists_holds : UnitaryIwahoriStatements.UnitaryIwahoriActionExists := by
  intro _ F _ _ p _ S v hS hv hc
  exact SplitPlaceUnitaryAction.exists_isUnitaryIwahoriOperator p S v hS hv hc
end WeightedShifting
end
end
section
open scoped NumberField Matrix
open NumberField Matrix MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa prodGL localComponentGL localToAdelicGL dbl)
open IwahoriModel (Rank)
open UnitaryCusps.Face (iwahoriPairLevel TIw)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace IwahoriLevelDuality
open ResidueCardinalityCongruence SphericalDoubleCosetCongruence UnitarySatakeSum
section act
variable {R G T T' : Type} [CommRing R] [Group G] [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T'] {L : Level R G}
def actionCompAlgHom (B : L.Act T) (f : T' →ₐ[R] T) : L.Act T' where
  op t := B.op (f t)
  mem t := B.mem _
  add s t := by simpa only [map_add] using B.add (f s) (f t)
  mul s t := by simpa only [map_mul] using B.mul (f s) (f t)
  alg s := by simpa only [AlgHom.commutes] using B.alg s
end act
section lev
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]
theorem mem_levI {n : ℕ} {S : Finset (Pl F)} {v : Pl F} {g : GLa F n} :
    g ∈ (iwahoriPairLevel p n S v).K ↔ ∀ w, w ∉ S → localComponentGL w g ∈ UnitaryCusps.Face.iwahoriAtConjugatePair v n w := by
  show g ∈ prodGL _ ↔ _
  simp only [prodGL, Subgroup.mem_iInf, Subgroup.mem_comap]
  refine ⟨fun h w hw => by simpa [hw] using h w, fun h w => ?_⟩
  by_cases hw : w ∈ S
  · simp [hw]
  · simpa [hw] using h w hw
theorem locGL_mem_levI {n : ℕ} {S : Finset (Pl F)} {v w : Pl F} (hw : w ∉ S) {k : GL (Fin n) (Fv F w)}
    (hk : k ∈ UnitaryCusps.Face.iwahoriAtConjugatePair v n w) : localToAdelicGL w k ∈ (iwahoriPairLevel p n S v).K := by
  rw [mem_levI]
  intro u hu
  by_cases h : u = w
  · subst h; rw [cmp_loc_self]; exact hk
  · rw [cmp_loc_ne h]; exact one_mem _
theorem jIw_off {n : ℕ} {v w : Pl F} (h1 : w ≠ v) (h2 : w ≠ cP v) : UnitaryCusps.Face.iwahoriAtConjugatePair v n w = SymplecticTransfer.IntegralGLSubgroup w (Fin n) := by
  unfold UnitaryCusps.Face.iwahoriAtConjugatePair; rw [if_neg (by tauto)]
theorem jIw_v {n : ℕ} (v : Pl F) : UnitaryCusps.Face.iwahoriAtConjugatePair v n v = AutomorphicRepresentationsGL.Iw v n := by
  unfold UnitaryCusps.Face.iwahoriAtConjugatePair; rw [if_pos (Or.inl rfl)]
theorem jIw_c {n : ℕ} (v : Pl F) : UnitaryCusps.Face.iwahoriAtConjugatePair v n (cP v) = AutomorphicRepresentationsGL.Iw (cP v) n := by
  unfold UnitaryCusps.Face.iwahoriAtConjugatePair; rw [if_pos (Or.inr rfl)]
end lev
section sat
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]
theorem rvG {n : ℕ} {S : Finset (Pl F)} {K : Subgroup (GLa F n)} (B : (Level.triv (Ol p) K).Act (HeckeRingGLAwayS p n S))
    (hB : ∀ x : IxG n S, B.op (X x) - dbl (Ol p) (localToAdelicGL x.1.1) (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin n))
      (if x.2.2 then UnitaryTraceFormula.tk x.1.1 n x.2.1 else (UnitaryTraceFormula.tk x.1.1 n x.2.1)⁻¹) ∈ (Level.triv (Ol p) K).ideal)
    (w : Pl F) (hwS : w ∉ S) (hwc : cP w ≠ w) (hK : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n), localToAdelicGL w k ∈ K) (β : Bool) (i : ℕ)
    (hi : i ≤ n) :
    B.op (tv p n S w i β) - dbl (Ol p) (localToAdelicGL w) (SymplecticTransfer.IntegralGLSubgroup w (Fin n)) (SatakeGeneratorStatements.dT w n i β) ∈ (Level.triv (Ol p) K).ideal := by
  by_cases h0 : i = 0
  · subst h0
    rw [tv, if_pos rfl, satakeDiagonal_zero_eq_one]
    have := sub_mem (act_one B) (dbl_one (R := Ol p) (localToAdelicGL w) (SymplecticTransfer.IntegralGLSubgroup w (Fin n)) K hK (one_mem _))
    simpa using this
  · have hc : w ∉ S ∧ cP w ≠ w ∧ i ≤ n := ⟨hwS, hwc, hi⟩
    rw [tv, if_neg h0, dif_pos hc]
    have h := hB (⟨w, hwS, hwc⟩, ⟨i, by omega⟩, β)
    dsimp only at h
    unfold SatakeGeneratorStatements.dT
    exact h
theorem satSumG [Rank] {S : Finset (Pl F)} {K : Subgroup (GLa F Rank.r)} (B : (Level.triv (Ol p) K).Act (HeckeRingGLAwayS p Rank.r S))
    (hB : ∀ x : IxG Rank.r S, B.op (X x) - dbl (Ol p) (localToAdelicGL x.1.1) (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin Rank.r))
      (if x.2.2 then UnitaryTraceFormula.tk x.1.1 Rank.r x.2.1 else (UnitaryTraceFormula.tk x.1.1 Rank.r x.2.1)⁻¹) ∈ (Level.triv (Ol p) K).ideal)
    (hK : ∀ u, u ∉ S → ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin Rank.r), localToAdelicGL u k ∈ K) (w : Pl F) (hwp : w ∉ UnitaryTraceFormula.ovP F p)
    (hwS : w ∉ S) (hwc : cP w ≠ w) (hcS : cP w ∉ S) (k : ℕ) (hk : k < 2 * Rank.r + 1) :
    B.op (siegelSatake p Rank.r S 0 (X ((⟨w, hwS, hwc⟩, ⟨k, hk⟩) : UnitaryTraceFormula.Ix (2 * Rank.r) S))) -
      ∑ q ∈ (Finset.range (Rank.r + 1) ×ˢ Finset.range (Rank.r + 1)).filter (fun q => q.1 + q.2 = k),
        ((Ideal.absNorm w.asIdeal : Ol p) ^ (q.1 * (Rank.r - q.2))) •
          (dbl (Ol p) (localToAdelicGL w) (SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r)) (UnitaryTraceFormula.tk w Rank.r q.1) *
            dbl (Ol p) (localToAdelicGL (cP w)) (SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin Rank.r)) (UnitaryTraceFormula.tk (cP w) Rank.r q.2)⁻¹) ∈ (Level.triv (Ol p) K).ideal := by
  have hq : ((qu p w : (Ol p)ˣ) : Ol p) = ((Ideal.absNorm w.asIdeal : ℕ) : Ol p) := residueCardUnit_coe_eq_absNorm w hwp
  rw [siegelSatake, AlgHom.comp_apply, tw_zero, AlgHom.id_apply, aeval_X, Finset.sum_filter, Finset.sum_product]
  refine act_sum B _ _ _ fun a ha => act_sum B _ _ _ fun b hb => ?_
  have ha' : a ≤ Rank.r := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
  have hb' : b ≤ Rank.r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)
  dsimp only
  by_cases hab : a + b = k
  · rw [if_pos hab, if_pos hab, hq, ← MvPolynomial.algebraMap_eq, mul_assoc]
    exact act_smul B _ (act_mul B (rvG B hB w hwS hwc (hK w hwS) true a ha')
      (rvG B hB (cP w) hcS (cc_ne hwc) (hK _ hcS) false b hb'))
  · rw [if_neg hab, if_neg hab, sub_zero]; exact act_zero B
end sat
section lvu
variable [Rank] {F : Fld} [NumberField F] [IsCMField F]
theorem unitaryIwahoriLevel_off {v w : Pl F} (h1 : w ≠ v) (h2 : w ≠ cP v) : UnitaryIwahoriStatements.unitaryIwahoriLevel v w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) := by
  unfold UnitaryIwahoriStatements.unitaryIwahoriLevel; rw [if_neg (by tauto)]
theorem unitaryIwahoriLevel_v (v : Pl F) : UnitaryIwahoriStatements.unitaryIwahoriLevel v v = AutomorphicRepresentationsGL.Iw v (2 * Rank.r) := by
  unfold UnitaryIwahoriStatements.unitaryIwahoriLevel; rw [if_pos (Or.inl rfl)]
theorem unitaryIwahoriLevel_c (v : Pl F) : UnitaryIwahoriStatements.unitaryIwahoriLevel v (cP v) = AutomorphicRepresentationsGL.Iw (cP v) (2 * Rank.r) := by
  unfold UnitaryIwahoriStatements.unitaryIwahoriLevel; rw [if_pos (Or.inr rfl)]
theorem sPlus_not {S : Finset (Pl F)} {v w : Pl F} (h : w ∉ UnitaryCusps.Face.sPlus S v) : w ∉ S ∧ w ≠ v ∧ w ≠ cP v := by
  simp only [UnitaryCusps.Face.sPlus, Finset.mem_insert, not_or] at h
  exact ⟨h.2.2, h.1, h.2.1⟩
theorem sPlus_mem {S : Finset (Pl F)} {v w : Pl F} (h1 : w ∉ S) (h2 : w ≠ v) (h3 : w ≠ cP v) : w ∉ UnitaryCusps.Face.sPlus S v := by
  simp only [UnitaryCusps.Face.sPlus, Finset.mem_insert, not_or]
  exact ⟨h2, h3, h1⟩
end lvu
section dual
theorem iwahori_le_iwahori₅ {F : Type} [Field F] [NumberField F] {w : Pl F} {n : ℕ} : TameTaylorWilesSystems.IwahoriSubgroup₃ w n ≤ AutomorphicRepresentationsGL.Iw w n := fun x hx => by
  have h := (TameTaylorWilesSystems.DoubleCosetRepresentatives₅.memIw TameTaylorWilesSystems.finIdx).1 hx
  exact AutomorphicCohomology.UnipotentTorusConjugation.memI.2 ⟨fun i j => ⟨(AutomorphicCohomology.UnipotentTorusConjugation.nle _).2 (h.1 i j).1, (AutomorphicCohomology.UnipotentTorusConjugation.nle _).2 (h.1 i j).2⟩,
    fun i j hij => (AutomorphicCohomology.UnipotentTorusConjugation.nlt _).2 (h.2 i j hij)⟩
theorem dualT_mem_iwahori {F : Type} [Field F] [NumberField F] [IsCMField F] (w : Pl F) {n : ℕ} {g : GL (Fin n) (Fv F w)}
    (hg : g ∈ AutomorphicRepresentationsGL.Iw w n) : ArithmeticGroupCohomology.SiegelBlockRelations.antiTransposeInv (UnitaryLift.cL (E := F) (w := w) rfl) g ∈ AutomorphicRepresentationsGL.Iw (cP w) n :=
  iwahori_le_iwahori₅ (ArithmeticGroupCohomology.SiegelBlockRelations.antiTransposeInv_mem_parahoric _ (DefiniteUnitaryGroup.valuation_localConj _ rfl) _
    (fun i j h => by simp only [Fin.val_rev] at h ⊢; have := i.2; omega) g (AutomorphicCohomology.UnipotentTorusConjugation.iwahori_le_iwahori₃ hg))
end dual
end IwahoriLevelDuality
end WeightedShifting
end
end
section
open scoped NumberField Matrix
open NumberField Matrix MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa prodGL localComponentGL localToAdelicGL dbl)
open IwahoriModel (Rank)
open UnitaryCusps.Face (iwahoriPairLevel TIw IsIwahoriOperatorAction sPlus)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace SphericalGeneratorSatakeRelation
open ResidueCardinalityCongruence SphericalDoubleCosetCongruence UnitarySatakeSum IwahoriLevelDuality
theorem genS [Rank] (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (S : Finset (Pl F)) (v : Pl F)
    (A : (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S (UnitaryIwahoriStatements.unitaryIwahoriLevel v)).Act (IwahoriUnitaryHeckeRing p Rank.r S v)) (B : (iwahoriPairLevel p Rank.r S v).Act (TIw p Rank.r S v))
    (pr : IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r) (hU : UnitaryLift.Unr F) (hS : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S)
    (hovP : UnitaryTraceFormula.ovP F p ⊆ S) (hA : UnitaryIwahoriStatements.IsHeckeActionUnitaryIwahori p S v A) (hB : IsIwahoriOperatorAction p B) (hpr : IsSiegelProjection pr)
    (x : UnitaryTraceFormula.Ix (2 * Rank.r) (sPlus S v)) : ∃ y : MonoidAlgebra (Ol p) (IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)),
      A.op (X (Sum.inl x)) - MonoidAlgebra.mapDomain (IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype y ∈
        (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S (UnitaryIwahoriStatements.unitaryIwahoriLevel v)).ideal ∧
      B.op (twistedIwahoriSiegelSatake p Rank.r S v 0 (X (Sum.inl x))) - MonoidAlgebra.mapDomain pr y ∈ (iwahoriPairLevel p Rank.r S v).ideal := by
  obtain ⟨⟨w, hwS', hwc⟩, ⟨k, hk⟩⟩ := x
  obtain ⟨hwS, hwv, hwcv⟩ := sPlus_not hwS'
  have hcS : cP w ∉ S := fun h => hwS (by have := (hS _ h).2; rwa [show cP (cP w) = w from AutomorphyLiftingStatement.cPl_cPl w] at this)
  have hcv : cP w ≠ v := fun h => hwcv (by rw [← h]; exact (AutomorphyLiftingStatement.cPl_cPl w).symm)
  have hccv : cP w ≠ cP v := fun h => hwv (by
    have e := congrArg cP h
    rwa [show cP (cP w) = w from AutomorphyLiftingStatement.cPl_cPl w, show cP (cP v) = v from AutomorphyLiftingStatement.cPl_cPl v] at e)
  have hcS' : cP w ∉ sPlus S v := sPlus_mem hcS hcv hccv
  obtain ⟨-, j, hj, hAx⟩ := hA.1 (⟨w, hwS', hwc⟩, ⟨k, hk⟩)
  dsimp only at hAx
  obtain ⟨pB, hpB⟩ := exists_isSiegelLeviProjection (Fv F w)
  obtain ⟨τ, hτK, hτd, hjK, hjP⟩ := LocalSiegelParabolicEmbedding.locEmb F w j pr pB hU hwc hj hpr hpB
  obtain ⟨o, h1, h2⟩ := locSat2 F w (Ol p) k pB hpB (by omega)
  let ιP : AutomorphicCohomology.parJ (Fv F w) (2 * Rank.r) Rank.r →* IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) :=
    { toFun := fun g => ⟨j g.1, (hjP g).fst⟩
      map_one' := Subtype.ext (map_one j)
      map_mul' := fun a b => Subtype.ext (map_mul j _ _) }
  have hjL : ∀ g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)), j g ∈ (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S (UnitaryIwahoriStatements.unitaryIwahoriLevel v)).K := by
    intro g hg
    show j g ∈ IwahoriModel.VH.unitaryProductLevel₂ _
    simp only [IwahoriModel.VH.unitaryProductLevel₂, Subgroup.mem_iInf, Subgroup.mem_comap]
    intro u
    by_cases hu : u ∈ S
    · simp [hu]
    · rw [if_neg hu]
      by_cases h1 : u = w
      · subst h1; rw [hj.self, unitaryIwahoriLevel_off hwv hwcv]; exact hg
      · by_cases h2 : u = cP w
        · subst h2; rw [unitaryIwahoriLevel_off hcv hccv]; exact hjK g hg
        · rw [hj.other g u h1 h2]; exact one_mem _
  refine ⟨MonoidAlgebra.mapDomain ιP o, ?_, ?_⟩
  · have e1 : MonoidAlgebra.mapDomain (IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype (MonoidAlgebra.mapDomain ιP o) =
        MonoidAlgebra.mapDomainAlgHom (Ol p) (Ol p) j
          (MonoidAlgebra.mapDomain (AutomorphicCohomology.parJ (Fv F w) (2 * Rank.r) Rank.r).subtype o) := by
      show _ = MonoidAlgebra.mapDomain _ _
      rw [← mapDomain_comp_monoidHom_eq, ← mapDomain_comp_monoidHom_eq]; rfl
    have hm := mapDomain_mem_triv_ideal (R := Ol p) j _ (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S (UnitaryIwahoriStatements.unitaryIwahoriLevel v)).K hjL h1
    rw [e1, ← sub_add_sub_cancel _ (MonoidAlgebra.mapDomainAlgHom (Ol p) (Ol p) j
      (dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk w (2 * Rank.r) k)))]
    refine add_mem hAx ?_
    rw [← map_sub]
    exact hm
  · have hwp : w ∉ UnitaryTraceFormula.ovP F p := fun h => hwS (hovP h)
    let B' := actionCompAlgHom B (rename Sum.inl : HeckeRingGLAwayS p Rank.r (sPlus S v) →ₐ[Ol p] TIw p Rank.r S v)
    have hB' : ∀ x : IxG Rank.r (sPlus S v), B'.op (X x) - dbl (Ol p) (localToAdelicGL x.1.1) (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin Rank.r))
        (if x.2.2 then UnitaryTraceFormula.tk x.1.1 Rank.r x.2.1 else (UnitaryTraceFormula.tk x.1.1 Rank.r x.2.1)⁻¹) ∈ (iwahoriPairLevel p Rank.r S v).ideal := by
      intro x
      show B.op (rename Sum.inl (X x)) - _ ∈ _
      rw [rename_X]
      exact hB.1 x
    have hKs : ∀ u, u ∉ sPlus S v → ∀ z ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin Rank.r), localToAdelicGL u z ∈ (iwahoriPairLevel p Rank.r S v).K := by
      intro u hu z hz
      obtain ⟨h1, h2, h3⟩ := sPlus_not hu
      exact locGL_mem_levI h1 (by rw [jIw_off h2 h3]; exact hz)
    have hs := satSumG B' hB' hKs w hwp hwS' hwc hcS' k hk
    have eS : twistedIwahoriSiegelSatake p Rank.r S v 0 (X (Sum.inl ((⟨w, hwS', hwc⟩, ⟨k, hk⟩) : UnitaryTraceFormula.Ix (2 * Rank.r) (sPlus S v)))) =
        rename Sum.inl (siegelSatake p Rank.r (sPlus S v) 0 (X ((⟨w, hwS', hwc⟩, ⟨k, hk⟩) : UnitaryTraceFormula.Ix (2 * Rank.r) (sPlus S v)))) := by
      rw [twistedIwahoriSiegelSatake, aeval_X, Sum.elim_inl]
    rw [eS]
    have hcomm : ∀ a b, Commute (localToAdelicGL w a) (((localToAdelicGL (cP w)).comp τ) b) := fun a b => loc_comm (Ne.symm hwc) a _
    let Φ : GL (Fin Rank.r) (Fv F w) × GL (Fin Rank.r) (Fv F w) →* GLa F Rank.r :=
      MonoidHom.noncommCoprod (localToAdelicGL w) ((localToAdelicGL (cP w)).comp τ) hcomm
    have e3 : MonoidAlgebra.mapDomain pr (MonoidAlgebra.mapDomain ιP o) =
        MonoidAlgebra.mapDomainAlgHom (Ol p) (Ol p) Φ (MonoidAlgebra.mapDomain pB o) := by
      show _ = MonoidAlgebra.mapDomain _ _
      rw [← mapDomain_comp_monoidHom_eq, ← mapDomain_comp_monoidHom_eq]
      exact congrArg (fun f => MonoidAlgebra.mapDomain (R := Ol p) f o) (congrArg DFunLike.coe (MonoidHom.ext fun g => (hjP g).snd))
    have hKw : ∀ z ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r), localToAdelicGL w z ∈ (iwahoriPairLevel p Rank.r S v).K := hKs w hwS'
    have hKc : ∀ z ∈ SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin Rank.r), localToAdelicGL (cP w) z ∈ (iwahoriPairLevel p Rank.r S v).K := hKs (cP w) hcS'
    have hΦK : ∀ z ∈ (SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r)).prod (SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r)), Φ z ∈ (iwahoriPairLevel p Rank.r S v).K := fun z hz =>
      mul_mem (hKw _ (Subgroup.mem_prod.1 hz).1) (hKc _ (hτK _ (Subgroup.mem_prod.1 hz).2))
    have hm2 := mapDomain_mem_triv_ideal (R := Ol p) Φ _ (iwahoriPairLevel p Rank.r S v).K hΦK h2
    replace hm2 : MonoidAlgebra.mapDomainAlgHom (Ol p) (Ol p) Φ _ ∈ (iwahoriPairLevel p Rank.r S v).ideal := hm2
    have cl : ∀ δ, MonoidAlgebra.mapDomainAlgHom (Ol p) (Ol p) Φ (MonoidAlgebra.mapDomain (MonoidHom.inl _ _)
        (dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r)) δ)) = dbl (Ol p) (localToAdelicGL w) (SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r)) δ := by
      intro δ
      show MonoidAlgebra.mapDomain _ _ = _
      rw [map_dbl, map_dbl]
      congr 1
      exact MonoidHom.ext fun x => by simp [Φ]
    have cr : ∀ δ, MonoidAlgebra.mapDomainAlgHom (Ol p) (Ol p) Φ (MonoidAlgebra.mapDomain (MonoidHom.inr _ _)
        (dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r)) δ)) = MonoidAlgebra.mapDomain (localToAdelicGL (cP w))
          (MonoidAlgebra.mapDomain τ (dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r)) δ)) := by
      intro δ
      show MonoidAlgebra.mapDomain _ _ = _
      rw [← mapDomain_comp_monoidHom_eq, ← mapDomain_comp_monoidHom_eq]
      exact congrArg (fun f => MonoidAlgebra.mapDomain (R := Ol p) f _)
        (congrArg DFunLike.coe (MonoidHom.ext fun x => by simp [Φ]))
    rw [map_sub, map_sum] at hm2
    simp only [heckeDoubleCosetTensor, map_smul, map_mul, cl, cr, Finset.filter_congr_decidable] at hm2
    have hd : ∀ i, i ≤ Rank.r → MonoidAlgebra.mapDomain (localToAdelicGL (cP w)) (MonoidAlgebra.mapDomain τ
        (dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r)) (UnitaryTraceFormula.tk w Rank.r i))) -
        dbl (Ol p) (localToAdelicGL (cP w)) (SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin Rank.r)) (UnitaryTraceFormula.tk (cP w) Rank.r i)⁻¹ ∈ (iwahoriPairLevel p Rank.r S v).ideal := by
      intro i hi
      have h3 := mapDomain_mem_triv_ideal (R := Ol p) (localToAdelicGL (cP w)) _ (iwahoriPairLevel p Rank.r S v).K hKc (hτd (Ol p) i hi)
      replace h3 : MonoidAlgebra.mapDomainAlgHom (Ol p) (Ol p) (localToAdelicGL (cP w)) _ ∈ (iwahoriPairLevel p Rank.r S v).ideal := h3
      have e : dbl (Ol p) (localToAdelicGL (cP w)) (SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin Rank.r)) (UnitaryTraceFormula.tk (cP w) Rank.r i)⁻¹ =
          MonoidAlgebra.mapDomainAlgHom (Ol p) (Ol p) (localToAdelicGL (cP w))
            (dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin Rank.r)) (UnitaryTraceFormula.tk (cP w) Rank.r i)⁻¹) := by
        show _ = MonoidAlgebra.mapDomain _ _
        rw [map_dbl, MonoidHom.comp_id]
      rw [map_sub] at h3
      rw [e]
      exact h3
    have hsd := UnitaryGeneratorCongruence.sum_cong (iwahoriPairLevel p Rank.r S v).ideal ((Finset.range (Rank.r + 1) ×ˢ Finset.range (Rank.r + 1)).filter
      (fun q => q.1 + q.2 = k)) (fun q => (Ideal.absNorm w.asIdeal : Ol p) ^ (q.1 * (Rank.r - q.2)))
      (fun q => dbl (Ol p) (localToAdelicGL w) (SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r)) (UnitaryTraceFormula.tk w Rank.r q.1))
      (fun q => MonoidAlgebra.mapDomain (localToAdelicGL (cP w)) (MonoidAlgebra.mapDomain τ
        (dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r)) (UnitaryTraceFormula.tk w Rank.r q.2))))
      (fun q => dbl (Ol p) (localToAdelicGL (cP w)) (SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin Rank.r)) (UnitaryTraceFormula.tk (cP w) Rank.r q.2)⁻¹)
      (fun q hq => hd q.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 (Finset.mem_filter.1 hq).1).2)))
    rw [e3]
    have eB : ∀ t, B'.op t = B.op (rename Sum.inl t) := fun t => rfl
    rw [eB] at hs
    have key : ∀ a b c d c' d' : MonoidAlgebra (Ol p) (GLa F Rank.r), c' = c → d' = d →
        (a - c) - (b - d) - (d' - c') = a - b := by
      intro a b c d c' d' h1 h2; subst h1 h2; abel
    have := sub_mem (sub_mem hs hm2) hsd
    refine (congrArg (· ∈ (iwahoriPairLevel p Rank.r S v).ideal) ?_).mp this
    refine key _ _ _ _ _ _ ?_ ?_
    · first | rfl | (congr 1; ext; simp)
    · first | rfl | (congr 1; ext; simp)
end SphericalGeneratorSatakeRelation
end WeightedShifting
end
end
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace IwahoriDoubleCosetComparison
theorem asAlgebraHom_iwahori_doubleCoset_eq_hecke [IwahoriModel.Rank] (E : Fld) [NumberField E] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (w : Pl E) (N k : ℕ)
    (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin N) w)) (y : ρ.Y) :
    ρ.π.asAlgebraHom (AutomorphicCohomology.zC ι (ArithmeticGroupCohomology.dbl (Ol p) (MonoidHom.id _) (AutomorphicRepresentationsGL.Iw w N) (UnitaryTraceFormula.tk w N k))) y =
      UnitaryBaseChange.hk ρ (AutomorphicRepresentationsGL.Iw w N) (SymplecticTransfer.tμ N w (NonPolarizableAndCovers.fundamentalCoweight N k)) y := by
  have hf : (UnitaryTraceComparison.dc (AutomorphicRepresentationsGL.Iw w N) (UnitaryTraceFormula.tk w N k)).Finite := (NonPolarizableAndCovers.iwahoriOperatorsMultiply_holds E w N).1 _
  rw [AutomorphicCohomology.TypeVectorHeckePoint.complexify_eq_mapRingHom, AutomorphicCohomology.TypeVectorHeckePoint.map_dbl ι _ _ hf, AutomorphicCohomology.DoubleCosetOrbitIsotypic.act_dbl _ _ _ hf]
  rfl
end IwahoriDoubleCosetComparison
theorem iwahoriDoubleCosetOperatorEq_holds [IwahoriModel.Rank] : IwahoriLiftingStatements.IwahoriDoubleCosetOperatorEq := fun E _ p _ ι w N k ρ y _ => IwahoriDoubleCosetComparison.asAlgebraHom_iwahori_doubleCoset_eq_hecke E p ι w N k ρ y
theorem iwahoriMapsToConjugateIwahori_holds [IwahoriModel.Rank] : IwahoriLiftingStatements.IwahoriMapsToConjugateIwahori := fun E _ _ w j hj z hz =>
  ConjugatePlaceIwahori.cmpUU_mem_iwahori w (UnitaryLift.cP w) (UnitaryLift.conjPlace_conjPlace₆ w) j hj z hz
end WeightedShifting
end
end
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open AutomorphicComparison (Rp GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace SphericalMultiplicityOne
theorem line_main (E : Fld) [NumberField E] (w : Pl E) (N : ℕ) (ρ : Rp (GLv (Fin N) w)) (hN : 0 < N) (hg : ρ.Good)
    (n : ℕ) (y : Fin n → ρ.Y) (hy : ∀ i, ∀ z ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N), ρ.π z (y i) = y i) (hli : LinearIndependent ℂ y) :
    n ≤ 1 := by
  by_contra h
  rw [not_le] at h
  have nz : NeZero N := ⟨hN.ne'⟩
  set i0 : Fin n := ⟨0, by omega⟩
  set i1 : Fin n := ⟨1, h⟩
  have y0 : y i0 ≠ 0 := hli.ne_zero i0
  have hs : ρ.Sph := ⟨y i0, y0, hy i0⟩
  obtain ⟨z, -, T, hi, he⟩ := UnitaryTraceFormula.LocalRepresentationTraces.emb hg hs
  obtain ⟨c, hc⟩ := UnitaryTraceFormula.LocalRepresentationTraces.line hi he (hy i1) (hy i0) y0
  have inj : Function.Injective ![i0, i1] := by
    intro a b e; fin_cases a <;> fin_cases b <;> simp_all [i0, i1, Fin.ext_iff]
  have l2 : LinearIndependent ℂ ![y i0, y i1] := by
    convert hli.comp _ inj using 1
    ext k; fin_cases k <;> rfl
  have hp := LinearIndependent.pair_iff.1 l2 c (-1)
  have := (hp (by rw [hc]; simp)).2
  norm_num at this
end SphericalMultiplicityOne
theorem sphericalVectorsAtMostLine_holds [IwahoriModel.Rank] : IwahoriLiftingStatements.SphericalVectorsAtMostLine := fun E _ w N ρ hN hg n y hy hli =>
  SphericalMultiplicityOne.line_main E w N ρ hN hg n y hy hli
end WeightedShifting
end
end
