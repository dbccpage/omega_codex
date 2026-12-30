import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.HermitianDomain
import Gln.Reciprocity.RegularWeight.EtaleCohomology.UnitaryVanishing.RestrictionTheorem
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.ClosedSubschemeCriterion
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.MajorantPositivity
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.RelationCalculus
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.CMPointFrame
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.PELDatum
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.CoverContext
import Gln.Reciprocity.RegularWeight.ModuliSpaces.AutomorphyFactor.CocycleData
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open Matrix Topology
noncomputable section
namespace IwahoriModel
namespace ComplexSimilitudePaths
open _root_.MiddleDegreeVanishing.GeneralLinearPathConnected (joined_sub)
open MatrixMoebiusCocycle
def PositiveComplexSimilitudes : Subgroup (GL (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ) where
  carrier := {g | ∃ c : ℝ, 0 < c ∧ g.valᴴ * UnitaryCusps.Sfm ℂ * g.val = (c : ℂ) • UnitaryCusps.Sfm ℂ}
  one_mem' := ⟨1, one_pos, by simp⟩
  mul_mem' := by
    rintro a b ⟨μ, h0, hμ⟩ ⟨ν, h1, hν⟩
    refine ⟨μ * ν, mul_pos h0 h1, ?_⟩
    rw [Units.val_mul, conjTranspose_mul, show b.valᴴ * a.valᴴ * UnitaryCusps.Sfm ℂ * (a.val * b.val) =
      b.valᴴ * (a.valᴴ * UnitaryCusps.Sfm ℂ * a.val) * b.val by simp only [Matrix.mul_assoc], hμ, Matrix.mul_smul,
      Matrix.smul_mul, hν, smul_smul]
    push_cast; ring_nf
  inv_mem' := by
    rintro a ⟨μ, h0, hμ⟩
    refine ⟨μ⁻¹, inv_pos.2 h0, ?_⟩
    have e : (a⁻¹).valᴴ * (a.valᴴ * UnitaryCusps.Sfm ℂ * a.val) * (a⁻¹).val = UnitaryCusps.Sfm ℂ := by
      have h1 : (a⁻¹).valᴴ * a.valᴴ = 1 := by
        rw [← conjTranspose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, conjTranspose_one]
      have h2 : a.val * (a⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      calc _ = ((a⁻¹).valᴴ * a.valᴴ) * UnitaryCusps.Sfm ℂ * (a.val * (a⁻¹).val) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
    rw [hμ, Matrix.mul_smul, Matrix.smul_mul] at e
    have hμ' : (μ : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    calc _ = ((μ⁻¹ : ℝ) : ℂ) • (μ : ℂ) • ((a⁻¹).valᴴ * UnitaryCusps.Sfm ℂ * (a⁻¹).val) := by
          rw [smul_smul]; push_cast; rw [inv_mul_cancel₀ hμ', one_smul]
      _ = _ := by rw [e]
abbrev blk (a b c d : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ := fromBlocks a b c d
theorem blk_mul (a b c d a' b' c' d' : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) :
    blk a b c d * blk a' b' c' d' = blk (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') :=
  fromBlocks_multiply _ _ _ _ _ _ _ _
theorem blockMatrix_conjTranspose (a b c d : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) : (blk a b c d)ᴴ = blk aᴴ cᴴ bᴴ dᴴ := fromBlocks_conjTranspose _ _ _ _
theorem splitFormMatrix_eq_blockMatrix : UnitaryCusps.Sfm ℂ = blk 0 1 1 0 := rfl
theorem blk_one : blk 1 0 0 1 = 1 := fromBlocks_one
theorem blk_cont {X : Type} [TopologicalSpace X] {a b c d : X → Matrix (Fin Rank.r) (Fin Rank.r) ℂ} (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) : Continuous fun x => blk (a x) (b x) (c x) (d x) :=
  Continuous.matrix_fromBlocks ha hb hc hd
theorem splitFormMatrix_det_ne_zero : (UnitaryCusps.Sfm ℂ).det ≠ 0 := by
  have h : UnitaryCusps.Sfm ℂ * UnitaryCusps.Sfm ℂ = 1 := by rw [splitFormMatrix_eq_blockMatrix, blk_mul]; simp
  intro h0
  have := congrArg Matrix.det h
  rw [det_mul, h0, zero_mul, det_one] at this
  exact zero_ne_one this
theorem det_ne_of_sim (M : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ) (c : ℂ) (hc : c ≠ 0)
    (h : Mᴴ * UnitaryCusps.Sfm ℂ * M = c • UnitaryCusps.Sfm ℂ) : M.det ≠ 0 := by
  intro h0
  have := congrArg Matrix.det h
  rw [det_mul, h0, mul_zero, det_smul] at this
  exact mul_ne_zero (pow_ne_zero _ hc) splitFormMatrix_det_ne_zero this.symm
theorem joinedSim (a b : PositiveComplexSimilitudes) (M : unitInterval → Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ) (hM : Continuous M)
    (c : unitInterval → ℝ) (hc : ∀ t, 0 < c t) (hS : ∀ t, (M t)ᴴ * UnitaryCusps.Sfm ℂ * M t = (c t : ℂ) • UnitaryCusps.Sfm ℂ)
    (h0 : M 0 = a.1.val) (h1 : M 1 = b.1.val) : Joined a b :=
  joined_sub PositiveComplexSimilitudes a b M hM (fun t => det_ne_of_sim _ _ (by exact_mod_cast (hc t).ne') (hS t))
    (fun t => ⟨c t, hc t, hS t⟩) h0 h1
end ComplexSimilitudePaths
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open Matrix Topology
noncomputable section
namespace IwahoriModel
namespace ScalarParabolicPaths
open _root_.MiddleDegreeVanishing.GeneralLinearPathConnected (gl_path inv_cont unitOfDetNeZero)
open MatrixMoebiusCocycle ComplexSimilitudePaths
def scM (s : ℝ) : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ := (s : ℂ) • 1
theorem scalarMatrix_similitude (s : ℝ) : (scM s)ᴴ * UnitaryCusps.Sfm ℂ * scM s = ((s ^ 2 : ℝ) : ℂ) • UnitaryCusps.Sfm ℂ := by
  rw [scM, conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_one, smul_smul]
  simp [pow_two]
def scU (s : ℝ) (hs : 0 < s) : PositiveComplexSimilitudes := ⟨unitOfDetNeZero (scM s) (det_ne_of_sim _ ((s ^ 2 : ℝ) : ℂ) (by
  exact_mod_cast (pow_pos hs 2).ne') (scalarMatrix_similitude s)), ⟨s ^ 2, pow_pos hs 2, scalarMatrix_similitude s⟩⟩
theorem joined_one_scalarSimilitude (s : ℝ) (hs : 0 < s) : Joined (1 : PositiveComplexSimilitudes) (scU s hs) := by
  have hp : ∀ t : unitInterval, 0 < 1 + (t : ℝ) * (s - 1) := fun t => by
    rcases lt_or_ge (t : ℝ) 1 with h | h
    · nlinarith [t.2.1, mul_nonneg t.2.1 hs.le]
    · have : (t : ℝ) = 1 := le_antisymm t.2.2 h
      rw [this]; linarith
  refine joinedSim 1 _ (fun t => scM (1 + (t : ℝ) * (s - 1))) (by unfold scM; fun_prop)
    (fun t => (1 + (t : ℝ) * (s - 1)) ^ 2) (fun t => pow_pos (hp t) 2) (fun t => scalarMatrix_similitude _) ?_ ?_
  · simp [scM]
  · show scM (1 + ((1 : unitInterval) : ℝ) * (s - 1)) = scM s
    simp
def siegelParabolicMatrix (A K : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ := blk A (K * (Aᴴ)⁻¹) 0 (Aᴴ)⁻¹
theorem isUnit_det_conjTranspose {A : Matrix (Fin Rank.r) (Fin Rank.r) ℂ} (hA : A.det ≠ 0) : IsUnit (Aᴴ).det := by
  rw [det_conjTranspose]; exact isUnit_iff_ne_zero.2 (star_ne_zero.2 hA)
theorem par_sim (A K : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) (hA : A.det ≠ 0) (hK : Kᴴ + K = 0) :
    (siegelParabolicMatrix A K)ᴴ * UnitaryCusps.Sfm ℂ * siegelParabolicMatrix A K = ((1 : ℝ) : ℂ) • UnitaryCusps.Sfm ℂ := by
  have hAH := isUnit_det_conjTranspose hA
  have h1 : Aᴴ * (Aᴴ)⁻¹ = 1 := mul_nonsing_inv _ hAH
  have h2 : ((Aᴴ)⁻¹)ᴴ * A = 1 := by
    have := congrArg conjTranspose h1
    rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_one] at this
  have hB : ((Aᴴ)⁻¹)ᴴ * (K * (Aᴴ)⁻¹) + (K * (Aᴴ)⁻¹)ᴴ * (Aᴴ)⁻¹ = 0 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_add, ← Matrix.add_mul, add_comm K, hK]
    simp
  rw [siegelParabolicMatrix, blockMatrix_conjTranspose, splitFormMatrix_eq_blockMatrix, blk_mul, blk_mul]
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one, zero_add, add_zero, conjTranspose_zero]
  rw [h1, h2, hB]
  simp
theorem complexMoebiusMap_siegelParabolicMatrix (A K : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) (hA : A.det ≠ 0) : complexMoebiusMap (siegelParabolicMatrix A K) (-1) = -(A * Aᴴ) + K := by
  have hAH := isUnit_det_conjTranspose hA
  simp only [complexMoebiusMap, siegelParabolicMatrix, blk, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂, Matrix.zero_mul, zero_add]
  rw [nonsing_inv_nonsing_inv _ hAH, Matrix.add_mul, Matrix.mul_assoc K, nonsing_inv_mul _ hAH, Matrix.mul_one]
  simp
theorem par_joined (A : GL (Fin Rank.r) ℂ) (K : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) (hK : Kᴴ + K = 0) (g : PositiveComplexSimilitudes)
    (hg : g.1.val = siegelParabolicMatrix A.val K) : Joined 1 g := by
  obtain ⟨M, hM, hd, h0, h1⟩ := gl_path A
  have hi : Continuous fun t => ((M t)ᴴ)⁻¹ := inv_cont hM.matrix_conjTranspose fun t => (isUnit_det_conjTranspose (hd t)).ne_zero
  refine joinedSim 1 g (fun t => siegelParabolicMatrix (M t) (((t : ℝ) : ℂ) • K))
    (blk_cont hM (((by fun_prop : Continuous fun t : unitInterval => ((t : ℝ) : ℂ) • K)).matrix_mul hi)
      continuous_const hi) (fun _ => 1) (fun _ => one_pos) (fun t => par_sim _ _ (hd t) ?_) ?_ ?_
  · rw [conjTranspose_smul]; simp only [Complex.star_def, Complex.conj_ofReal]; rw [← smul_add, hK, smul_zero]
  · simp [siegelParabolicMatrix, h0]
  · simp [siegelParabolicMatrix, h1, hg]
end ScalarParabolicPaths
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open Matrix Topology
noncomputable section
namespace IwahoriModel
namespace BlockDiagonalPaths
open MatrixMoebiusCocycle ComplexSimilitudePaths
def c0 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ := blk 1 (-1) 1 1
def sP : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ := blk 1 0 0 (-1)
theorem cayleyMatrix_conjTranspose : c0ᴴ = blk 1 1 (-1) 1 := by rw [c0, blockMatrix_conjTranspose]; simp
theorem two_blk : (2 : ℂ) • blk 1 0 0 1 = blk ((2 : ℂ) • 1) 0 0 ((2 : ℂ) • 1) := by
  rw [fromBlocks_smul]; simp
theorem cayleyMatrix_conjTranspose_mul_self : c0ᴴ * c0 = (2 : ℂ) • 1 := by
  rw [cayleyMatrix_conjTranspose, c0, blk_mul, ← blk_one, two_blk]
  congr 1 <;> simp [two_smul]
theorem cayleyMatrix_mul_conjTranspose : c0 * c0ᴴ = (2 : ℂ) • 1 := by
  rw [cayleyMatrix_conjTranspose, c0, blk_mul, ← blk_one, two_blk]
  congr 1 <;> simp [two_smul]
theorem cayleyMatrix_congr_splitFormMatrix : c0ᴴ * UnitaryCusps.Sfm ℂ * c0 = (2 : ℂ) • sP := by
  rw [cayleyMatrix_conjTranspose, c0, splitFormMatrix_eq_blockMatrix, blk_mul, blk_mul, sP, fromBlocks_smul]
  congr 1 <;> simp [two_smul]
theorem cayleyMatrix_congr_diagonalForm : c0 * sP * c0ᴴ = (2 : ℂ) • UnitaryCusps.Sfm ℂ := by
  rw [cayleyMatrix_conjTranspose, c0, sP, splitFormMatrix_eq_blockMatrix, blk_mul, blk_mul, fromBlocks_smul]
  congr 1 <;> simp [two_smul]
def kdM (a d : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ := (1 / 2 : ℂ) • (c0 * blk a 0 0 d * c0ᴴ)
theorem blockUnitary_preserves_diagonalForm (a d : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) (ha : aᴴ * a = 1) (hd : dᴴ * d = 1) :
    (blk a 0 0 d)ᴴ * sP * blk a 0 0 d = sP := by
  rw [blockMatrix_conjTranspose, sP, blk_mul, blk_mul]
  simp [ha, hd]
theorem cayleyBlockUnitary_isometry (a d : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) (ha : aᴴ * a = 1) (hd : dᴴ * d = 1) :
    (kdM a d)ᴴ * UnitaryCusps.Sfm ℂ * kdM a d = ((1 : ℝ) : ℂ) • UnitaryCusps.Sfm ℂ := by
  have hct : (kdM a d)ᴴ = (1 / 2 : ℂ) • (c0 * (blk a 0 0 d)ᴴ * c0ᴴ) := by
    rw [kdM, conjTranspose_smul, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    simp
  have e : (c0 * (blk a 0 0 d)ᴴ * c0ᴴ) * UnitaryCusps.Sfm ℂ * (c0 * blk a 0 0 d * c0ᴴ) =
      c0 * (blk a 0 0 d)ᴴ * (c0ᴴ * UnitaryCusps.Sfm ℂ * c0) * blk a 0 0 d * c0ᴴ := by
    simp only [Matrix.mul_assoc]
  rw [hct, kdM, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, e, cayleyMatrix_congr_splitFormMatrix]
  have e2 : c0 * (blk a 0 0 d)ᴴ * ((2 : ℂ) • sP) * blk a 0 0 d * c0ᴴ =
      (2 : ℂ) • (c0 * ((blk a 0 0 d)ᴴ * sP * blk a 0 0 d) * c0ᴴ) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [e2, blockUnitary_preserves_diagonalForm a d ha hd, cayleyMatrix_congr_diagonalForm, smul_smul, smul_smul, smul_smul]
  norm_num
theorem cayleyBlockUnitary_one : kdM 1 1 = 1 := by
  rw [kdM, blk_one, Matrix.mul_one, cayleyMatrix_mul_conjTranspose, smul_smul]; norm_num
theorem joined_one_cayleyBlockUnitary (a d : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) (ha : aᴴ * a = 1) (hd : dᴴ * d = 1) (g : PositiveComplexSimilitudes)
    (hg : g.1.val = kdM a d) : Joined 1 g := by
  obtain ⟨Ma, ca, ua, a0, a1⟩ := UnitaryPath.unitary_path a ha
  obtain ⟨Md, cd, ud, d0, d1⟩ := UnitaryPath.unitary_path d hd
  refine joinedSim 1 g (fun t => kdM (Ma t) (Md t)) ?_ (fun _ => 1) (fun _ => one_pos)
    (fun t => cayleyBlockUnitary_isometry _ _ (ua t) (ud t)) (by simp [a0, d0, cayleyBlockUnitary_one]) (by simp [a1, d1, hg])
  have hb : Continuous fun t => blk (Ma t) 0 0 (Md t) := blk_cont ca continuous_const continuous_const cd
  have hc : Continuous fun t => c0 * blk (Ma t) 0 0 (Md t) * c0ᴴ :=
    (continuous_const.matrix_mul hb).matrix_mul continuous_const
  exact hc.const_smul (1 / 2 : ℂ)
end BlockDiagonalPaths
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open Matrix Topology
open scoped ComplexOrder
noncomputable section
namespace IwahoriModel
namespace StabilizerBlockForm
open _root_.MiddleDegreeVanishing.GeneralLinearPathConnected (unitOfDetNeZero)
open MatrixMoebiusCocycle ComplexSimilitudePaths BlockDiagonalPaths
theorem smul_rows (N M : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) (s : ℂ) : s • stackedBlockRows N M = stackedBlockRows (s • N) (s • M) := by
  ext (i | i) j <;> simp
theorem blk_rows (a b c d X Y : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) :
    blk a b c d * stackedBlockRows X Y = stackedBlockRows (a * X + b * Y) (c * X + d * Y) := fromBlocks_mul_fromRows _ _ _ _ _ _
theorem c0_inv (k : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ) :
    (1 / 2 : ℂ) • (c0 * ((1 / 2 : ℂ) • (c0ᴴ * k * c0)) * c0ᴴ) = k := by
  have e : c0 * (c0ᴴ * k * c0) * c0ᴴ = (c0 * c0ᴴ) * k * (c0 * c0ᴴ) := by simp only [Matrix.mul_assoc]
  rw [Matrix.mul_smul, Matrix.smul_mul, e, cayleyMatrix_mul_conjTranspose, smul_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
  norm_num
theorem cayleyConjugate_preserves_diagonalForm (k : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ) (hk : kᴴ * UnitaryCusps.Sfm ℂ * k = ((1 : ℝ) : ℂ) • UnitaryCusps.Sfm ℂ) :
    ((1 / 2 : ℂ) • (c0ᴴ * k * c0))ᴴ * sP * ((1 / 2 : ℂ) • (c0ᴴ * k * c0)) = sP := by
  have hct : ((1 / 2 : ℂ) • (c0ᴴ * k * c0))ᴴ = (1 / 2 : ℂ) • (c0ᴴ * kᴴ * c0) := by
    rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    simp
  have e : (c0ᴴ * kᴴ * c0) * sP * (c0ᴴ * k * c0) = c0ᴴ * kᴴ * (c0 * sP * c0ᴴ) * k * c0 := by
    simp only [Matrix.mul_assoc]
  have e2 : c0ᴴ * kᴴ * ((2 : ℂ) • UnitaryCusps.Sfm ℂ) * k * c0 = (2 : ℂ) • (c0ᴴ * (kᴴ * UnitaryCusps.Sfm ℂ * k) * c0) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [hct, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, e, cayleyMatrix_congr_diagonalForm, e2, hk]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  rw [cayleyMatrix_congr_splitFormMatrix, smul_smul]
  norm_num
theorem stab_form (k : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ) (hk : kᴴ * UnitaryCusps.Sfm ℂ * k = ((1 : ℝ) : ℂ) • UnitaryCusps.Sfm ℂ)
    (hb : (moebiusDenominator k (-1)).det ≠ 0) (hm : complexMoebiusMap k (-1) = -1) :
    ∃ a d : Matrix (Fin Rank.r) (Fin Rank.r) ℂ, aᴴ * a = 1 ∧ dᴴ * d = 1 ∧ k = kdM a d := by
  have hN : k.toBlocks₁₁ * (-1) + k.toBlocks₁₂ = -moebiusDenominator k (-1) := by
    have e : (k.toBlocks₁₁ * (-1) + k.toBlocks₁₂) * (moebiusDenominator k (-1))⁻¹ * moebiusDenominator k (-1) = -1 * moebiusDenominator k (-1) :=
      congrArg (· * moebiusDenominator k (-1)) hm
    rwa [Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hb), Matrix.mul_one, Matrix.neg_mul,
      Matrix.one_mul] at e
  set M := moebiusDenominator k (-1) with hM
  set k' := (1 / 2 : ℂ) • (c0ᴴ * k * c0) with hk'
  have hr : k' * stackedBlockRows 0 1 = stackedBlockRows 0 M := by
    have e1 : c0 * stackedBlockRows 0 1 = stackedBlockRows (-1) 1 := by rw [c0, blk_rows]; simp
    have e2 : k * stackedBlockRows (-1) 1 = stackedBlockRows (-M) M := by rw [mul_rows, hN]
    have e3 : c0ᴴ * stackedBlockRows (-M) M = stackedBlockRows 0 ((2 : ℂ) • M) := by rw [cayleyMatrix_conjTranspose, blk_rows]; simp [two_smul]
    rw [hk', Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, e1, e2, e3, smul_rows]
    simp [smul_smul]
  rw [mul_rows] at hr
  obtain ⟨r1, r2⟩ := fromRows_inj hr
  have hb12 : k'.toBlocks₁₂ = 0 := by simpa using r1
  have hb22 : k'.toBlocks₂₂ = M := by simpa [moebiusDenominator] using r2
  have hkb : k' = blk k'.toBlocks₁₁ 0 k'.toBlocks₂₁ M := by
    conv_lhs => rw [← fromBlocks_toBlocks k', hb12, hb22]
  have hS := cayleyConjugate_preserves_diagonalForm k hk
  rw [← hk', hkb, blockMatrix_conjTranspose, sP, blk_mul, blk_mul] at hS
  simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, conjTranspose_zero,
    Matrix.mul_neg, Matrix.neg_mul] at hS
  obtain ⟨s1, s2, s3, s4⟩ := fromBlocks_inj.1 hS
  have hd : Mᴴ * M = 1 := neg_injective s4
  have hd' : M * Mᴴ = 1 := mul_eq_one_comm.1 hd
  have hc : k'.toBlocks₂₁ = 0 := by
    have h3 := neg_eq_zero.1 s3
    calc k'.toBlocks₂₁ = (M * Mᴴ) * k'.toBlocks₂₁ := by rw [hd', Matrix.one_mul]
      _ = M * (Mᴴ * k'.toBlocks₂₁) := Matrix.mul_assoc _ _ _
      _ = 0 := by rw [h3, Matrix.mul_zero]
  have ha : (k'.toBlocks₁₁)ᴴ * k'.toBlocks₁₁ = 1 := by rw [hc] at s1; simpa using s1
  have hk2 : k' = blk k'.toBlocks₁₁ 0 0 M := by
    calc k' = _ := hkb
      _ = _ := by rw [hc]
  refine ⟨_, M, ha, hd, ?_⟩
  rw [kdM, ← hk2]
  exact (c0_inv k).symm
theorem posDef_exists_factor_mul_conjTranspose (P : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) (hP : P.PosDef) : ∃ A : GL (Fin Rank.r) ℂ, A.val * A.valᴴ = P := by
  have hH := hP.1
  have spec : P = (hH.eigenvectorUnitary : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) *
      diagonal (fun k => (hH.eigenvalues k : ℂ)) * star (hH.eigenvectorUnitary : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) := by
    conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  set U := (hH.eigenvectorUnitary : Matrix (Fin Rank.r) (Fin Rank.r) ℂ)
  set s : Fin Rank.r → ℂ := fun k => ((Real.sqrt (hH.eigenvalues k) : ℝ) : ℂ)
  set B : Matrix (Fin Rank.r) (Fin Rank.r) ℂ := U * diagonal s
  have e : diagonal s * (diagonal s)ᴴ = diagonal (fun k => (hH.eigenvalues k : ℂ)) := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1
    funext k
    simp only [s, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hP.eigenvalues_pos k).le]
  have hB : B * Bᴴ = P := by
    calc B * Bᴴ = U * (diagonal s * (diagonal s)ᴴ) * star U := by
          simp only [B, conjTranspose_mul, star_eq_conjTranspose, Matrix.mul_assoc]
      _ = P := by rw [e]; exact spec.symm
  have hd : B.det ≠ 0 := by
    intro h
    have e := congrArg Matrix.det hB
    rw [det_mul, h, zero_mul] at e
    exact hP.det_pos.ne e
  exact ⟨unitOfDetNeZero B hd, hB⟩
end StabilizerBlockForm
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open Matrix Topology
open scoped ComplexOrder
noncomputable section
namespace IwahoriModel
namespace SimilitudeGroupConnected
open _root_.MiddleDegreeVanishing.GeneralLinearPathConnected (unitOfDetNeZero)
open MatrixMoebiusCocycle ComplexSimilitudePaths ScalarParabolicPaths BlockDiagonalPaths StabilizerBlockForm
theorem complexMoebiusMap_one (z : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) : complexMoebiusMap 1 z = z := by
  have h11 : toBlocks₁₁ (1 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ) = 1 := by ext i j; simp [toBlocks₁₁, one_apply]
  have h12 : toBlocks₁₂ (1 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ) = 0 := by ext i j; simp [toBlocks₁₂, one_apply]
  have h21 : toBlocks₂₁ (1 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ) = 0 := by ext i j; simp [toBlocks₂₁, one_apply]
  have h22 : toBlocks₂₂ (1 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ) = 1 := by ext i j; simp [toBlocks₂₂, one_apply]
  simp [complexMoebiusMap, h11, h12, h21, h22]
theorem neg_one_dom : (-((-1 : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) + (-1)ᴴ)).PosDef := by
  have e : -((-1 : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) + (-1)ᴴ) = (2 : ℝ) • (1 : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) := by
    simp [two_smul]
  rw [e]
  exact Matrix.PosDef.one.smul two_pos
abbrev IsSplitFormIsometry (M : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ) : Prop := Mᴴ * UnitaryCusps.Sfm ℂ * M = ((1 : ℝ) : ℂ) • UnitaryCusps.Sfm ℂ
theorem iso_mul {a b : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ} (ha : IsSplitFormIsometry a) (hb : IsSplitFormIsometry b) : IsSplitFormIsometry (a * b) := by
  show (a * b)ᴴ * UnitaryCusps.Sfm ℂ * (a * b) = _
  rw [conjTranspose_mul, show bᴴ * aᴴ * UnitaryCusps.Sfm ℂ * (a * b) = bᴴ * (aᴴ * UnitaryCusps.Sfm ℂ * a) * b by
    simp only [Matrix.mul_assoc], ha]
  have hb' : bᴴ * UnitaryCusps.Sfm ℂ * b = ((1 : ℝ) : ℂ) • UnitaryCusps.Sfm ℂ := hb
  simp only [Complex.ofReal_one, one_smul] at hb' ⊢
  exact hb'
theorem iso_inv (p : GL (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ) (h : IsSplitFormIsometry p.val) : IsSplitFormIsometry (p⁻¹).val := by
  have h1 : (p⁻¹).valᴴ * p.valᴴ = 1 := by
    rw [← conjTranspose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, conjTranspose_one]
  have h2 : p.val * (p⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have e : (p⁻¹).valᴴ * (p.valᴴ * UnitaryCusps.Sfm ℂ * p.val) * (p⁻¹).val = UnitaryCusps.Sfm ℂ := by
    calc _ = ((p⁻¹).valᴴ * p.valᴴ) * UnitaryCusps.Sfm ℂ * (p.val * (p⁻¹).val) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
  rw [h] at e
  show (p⁻¹).valᴴ * UnitaryCusps.Sfm ℂ * (p⁻¹).val = _
  simpa using e
theorem sc_mul (s : ℝ) (hs : 0 < s) : scU s hs * scU s⁻¹ (inv_pos.2 hs) = 1 := by
  refine Subtype.ext (Units.ext ?_)
  show scM s * scM s⁻¹ = 1
  have : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [scM, scM, Matrix.smul_mul, Matrix.one_mul, smul_smul]
  push_cast
  rw [mul_inv_cancel₀ this, one_smul]
theorem scale_iso (g : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ) (c : ℝ) (hc : 0 < c)
    (hS : gᴴ * UnitaryCusps.Sfm ℂ * g = (c : ℂ) • UnitaryCusps.Sfm ℂ) : IsSplitFormIsometry (scM (Real.sqrt c)⁻¹ * g) := by
  have hs : (Real.sqrt c : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hc).ne'
  have hss : (Real.sqrt c : ℂ) * Real.sqrt c = c := by exact_mod_cast Real.mul_self_sqrt hc.le
  have e : scM (Real.sqrt c)⁻¹ * g = ((Real.sqrt c : ℂ))⁻¹ • g := by simp [scM]
  show (scM (Real.sqrt c)⁻¹ * g)ᴴ * UnitaryCusps.Sfm ℂ * (scM (Real.sqrt c)⁻¹ * g) = _
  rw [e, conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, hS, smul_smul, smul_smul]
  congr 1
  simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_one]
  field_simp
  rw [sq, hss]
theorem sim_joined (g : PositiveComplexSimilitudes) : Joined 1 g := by
  obtain ⟨c, hc, hS⟩ := g.2
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have hsi := inv_pos.2 hs
  set g₁ : PositiveComplexSimilitudes := scU (Real.sqrt c)⁻¹ hsi * g with hg₁
  have hG : IsSplitFormIsometry g₁.1.val := scale_iso g.1.val c hc hS
  have hn := neg_one_dom
  obtain ⟨hb1, hz⟩ := neg_step g₁.1.val 1 one_pos hG (-1) hn
  set z := complexMoebiusMap g₁.1.val (-1) with hzdef
  obtain ⟨A, hA⟩ := posDef_exists_factor_mul_conjTranspose ((1 / 2 : ℝ) • (-(z + zᴴ))) (hz.smul (by norm_num))
  have hAd : A.val.det ≠ 0 := isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 A.isUnit)
  set K : Matrix (Fin Rank.r) (Fin Rank.r) ℂ := (1 / 2 : ℂ) • (z - zᴴ) with hKdef
  have hK : Kᴴ + K = 0 := by
    rw [hKdef, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
    ext i j
    simp
    ring
  have hzK : -(A.val * A.valᴴ) + K = z := by
    rw [hA, hKdef]
    ext i j
    simp
    ring
  have hps : IsSplitFormIsometry (siegelParabolicMatrix A.val K) := par_sim A.val K hAd hK
  set p : GL (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ := unitOfDetNeZero (siegelParabolicMatrix A.val K) (det_ne_of_sim _ _ (by simp) hps) with hp
  have hpS : p ∈ PositiveComplexSimilitudes := ⟨1, one_pos, hps⟩
  have hpj : Joined (1 : PositiveComplexSimilitudes) ⟨p, hpS⟩ := par_joined A K hK _ rfl
  have hzp : complexMoebiusMap p.val (-1) = z := by
    rw [show p.val = siegelParabolicMatrix A.val K from rfl, complexMoebiusMap_siegelParabolicMatrix _ _ hAd, hzK]
  have hbp := (neg_step p.val 1 one_pos hps (-1) hn).1
  set k : PositiveComplexSimilitudes := (⟨p, hpS⟩ : PositiveComplexSimilitudes)⁻¹ * g₁ with hk
  have hkv : k.1.val = (p⁻¹).val * g₁.1.val := rfl
  have hkS : IsSplitFormIsometry k.1.val := by rw [hkv]; exact iso_mul (iso_inv p hps) hG
  have hbk := (neg_step k.1.val 1 one_pos hkS (-1) hn).1
  have hmk : complexMoebiusMap k.1.val (-1) = -1 := by
    rw [hkv, complexMoebiusMap_mul _ _ _ hb1, ← hzdef, ← hzp, ← complexMoebiusMap_mul _ _ _ hbp, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, complexMoebiusMap_one]
  obtain ⟨a, d, ha, hd, hke⟩ := stab_form k.1.val hkS hbk hmk
  have hkj := joined_one_cayleyBlockUnitary a d ha hd k hke
  have hg1 : (⟨p, hpS⟩ : PositiveComplexSimilitudes) * k = g₁ := by rw [hk, mul_inv_cancel_left]
  have hgg : g = scU (Real.sqrt c) hs * g₁ := by rw [hg₁, ← mul_assoc, sc_mul, one_mul]
  have hfin := (joined_one_scalarSimilitude _ hs).mul (hpj.mul hkj)
  rw [hg1, ← hgg] at hfin
  simpa using hfin
end SimilitudeGroupConnected
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Topology
set_option warn.classDefReducibility false
open scoped ComplexOrder
noncomputable section
namespace IwahoriModel
namespace ComplexSimilitudes
open _root_.MiddleDegreeVanishing.GeneralLinearPathConnected (inv_cont)
open MatrixMoebiusCocycle HermitianDomainMoebiusAction ComplexSimilitudePaths SimilitudeGroupConnected
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
abbrev SimilitudeGroupProduct (F : Type) [Field F] [NumberField F] [IsCMField F] : Type := InfinitePlace F → PositiveComplexSimilitudes
theorem step (g : PositiveComplexSimilitudes) (z : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) (hz : (-(z + zᴴ)).PosDef) :
    (moebiusDenominator g.1.val z).det ≠ 0 ∧ (-(complexMoebiusMap g.1.val z + (complexMoebiusMap g.1.val z)ᴴ)).PosDef :=
  neg_step _ g.2.choose g.2.choose_spec.1 g.2.choose_spec.2 z hz
def productMoebiusAction : MulAction (SimilitudeGroupProduct F) (HermitianDomain F) where
  smul h ζ := ⟨fun w => complexMoebiusMap (h w).1.val (ζ.1 w), fun w => (step (h w) _ (ζ.2 w)).2⟩
  one_smul ζ := Subtype.ext (funext fun w => complexMoebiusMap_one (ζ.1 w))
  mul_smul _ b ζ := Subtype.ext (funext fun w => complexMoebiusMap_mul _ _ _ (step (b w) _ (ζ.2 w)).1)
theorem continuous_complexMoebiusMap {X : Type} [TopologicalSpace X] {G : X → Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ}
    {z : X → Matrix (Fin Rank.r) (Fin Rank.r) ℂ} (hG : Continuous G) (hz : Continuous z)
    (hd : ∀ x, (moebiusDenominator (G x) (z x)).det ≠ 0) : Continuous fun x => complexMoebiusMap (G x) (z x) := by
  have h11 : Continuous fun x => (G x).toBlocks₁₁ := hG.matrix_submatrix _ _
  have h12 : Continuous fun x => (G x).toBlocks₁₂ := hG.matrix_submatrix _ _
  have h21 : Continuous fun x => (G x).toBlocks₂₁ := hG.matrix_submatrix _ _
  have h22 : Continuous fun x => (G x).toBlocks₂₂ := hG.matrix_submatrix _ _
  have hb : Continuous fun x => moebiusDenominator (G x) (z x) := (h21.matrix_mul hz).add h22
  exact ((h11.matrix_mul hz).add h12).matrix_mul (inv_cont hb hd)
theorem cts : @ContinuousSMul (SimilitudeGroupProduct F) (HermitianDomain F) productMoebiusAction.toSMul _ _ := by
  let _ := productMoebiusAction (F := F)
  refine ⟨Continuous.subtype_mk (continuous_pi fun w => ?_) _⟩
  refine continuous_complexMoebiusMap (G := fun p : SimilitudeGroupProduct F × HermitianDomain F => (p.1 w).1.val) (z := fun p => p.2.1 w) ?_ ?_ fun p => ?_
  · exact Units.continuous_val.comp (continuous_subtype_val.comp ((continuous_apply w).comp continuous_fst))
  · exact (continuous_apply w).comp (continuous_subtype_val.comp continuous_snd)
  · exact (step (p.1 w) _ (p.2.2 w)).1
def rho : GUq F →* SimilitudeGroupProduct F where
  toFun γ := fun w => ⟨Matrix.GeneralLinearGroup.map w.embedding γ.1,
    ⟨fac γ, by exact_mod_cast fac_pos γ, emb_sim γ w⟩⟩
  map_one' := funext fun w => Subtype.ext (map_one _)
  map_mul' a b := funext fun w => Subtype.ext (map_mul (Matrix.GeneralLinearGroup.map w.embedding) a.1 b.1)
end ComplexSimilitudes
theorem orientU : OrU := fun F _ _ _ => ⟨ComplexSimilitudes.SimilitudeGroupProduct F, inferInstance, inferInstance, inferInstance, ComplexSimilitudes.productMoebiusAction,
  ComplexSimilitudes.cts, ComplexSimilitudes.rho, fun g => ⟨fun _ => rfl, ⟨Path.pi fun w => (SimilitudeGroupConnected.sim_joined (ComplexSimilitudes.rho g w)).somePath⟩⟩⟩
theorem vbU (ui : UnIff) (us : UniformisationSurjective) (ue : ComplexPointsUniformised) (en : IwahoriModel.SG.Entry) (lc : IwahoriModel.SG.LevelStructureCalculus) (rc : IwahoriModel.SG.RelCalc)
    (lo : UniformisationLocalHomeomorph) : UniformisationQuotientInputs := uniformisationQuotientInputs_of_localHomeomorph ui us ue en lc rc lo orientU
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace IwahoriModel
namespace UniformizationRigidity
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Cl
variable {k : Type} [Field k] [NumberField k] {D : IwahoriModel.SG.Dat k} {i : IwahoriModel.SG.Lev D} {T : Type} [CommRing T]
  {s : 𝓞 k →+* ℂ}
theorem p_chase {C : Type*} [Category C] {W A A' P P' : C} (pj : W ⟶ A) (mB : A ⟶ A') (pj' : W ⟶ A') (t : P ⟶ A)
    (t' : P' ⟶ A') (θ : P ⟶ P') (e : W ⟶ P) (e' : W ⟶ P') [IsIso t'] [IsIso θ] (hPB : pj ≫ mB = pj')
    (h1 : e ≫ t = pj) (h2 : e' ≫ t' = pj') (h3 : e ≫ θ = e') : pj ≫ mB ≫ inv t' ≫ inv θ ≫ t = pj := by
  rw [← Category.assoc pj, hPB, ← h2, ← h1, ← h3]; simp
theorem rig_eq {U : IwahoriModel.SG.NaiveModuliObject i T} {χ : T →+* ℂ} {v v' : IwahoriModel.SG.NaiveModuliObject i ℂ} {g : v.X.A ⟶ U.X.A} {g' : v'.X.A ⟶ U.X.A}
    (hbc : U.IsNaiveObjectBaseChange χ v g) (hbc' : U.IsNaiveObjectBaseChange χ v' g') {p p' : IwahoriModel.SG.InfiniteLevelPoint D s} {t : Hom p.X v.X} {t' : Hom p'.X v'.X}
    {θ : Hom p.X p'.X} (ht : IwahoriModel.SG.IsLevelImageBy i p v t) (ht' : IwahoriModel.SG.IsLevelImageBy i p' v' t')
    (hθ : IwahoriModel.SG.PObj.IsIsoBy p.toPObj p'.toPObj θ) (hη : ∀ y, Hom.app θ _ (p.μ.η y) = p'.μ.η y) :
    Hom.m θ ≫ Hom.m t' ≫ g' = Hom.m t ≫ g := by
  obtain ⟨b, hb⟩ := bcHom_holds T ℂ χ D.g D.g U.X v.X g U.X v'.X g' hbc.1 hbc'.1
  have hB : Hom.m (b (Hom.id U.X)) ≫ g' = g := by
    have := (hb (Hom.id U.X)).1
    rwa [show Hom.m (Hom.id U.X) = 𝟙 _ from rfl, Category.comp_id] at this
  set B := b (Hom.id U.X) with hBdef
  have pb := hbc.1.pb
  have pb' := hbc'.1.pb
  have hBi : IsIso (Hom.m B) := by
    have e : Hom.m B = (pb.isoIsPullback _ _ pb').hom := by
      refine pb'.hom_ext ?_ ?_
      · rw [hB, IsPullback.isoIsPullback_hom_fst]
      · rw [IsPullback.isoIsPullback_hom_snd]; exact Hom.over B
    rw [e]; infer_instance
  have hti := ht.1
  have hti' := ht'.1
  have hθi := hθ.1
  obtain ⟨ti, hti0⟩ := _root_.UnitaryShimuraModels.Lvc.exists_inv t
  obtain ⟨ti', hti0'⟩ := _root_.UnitaryShimuraModels.Lvc.exists_inv t'
  obtain ⟨θi, hθ0⟩ := _root_.UnitaryShimuraModels.Lvc.exists_inv θ
  let Θ : Hom v.X v.X := Hom.comp t (Hom.comp θi (Hom.comp ti' B))
  have hΘ : Hom.m Θ = Hom.m B ≫ inv (Hom.m t') ≫ inv (Hom.m θ) ≫ Hom.m t := by
    simp only [Θ, Hom.comp_m, hti0', hθ0, Category.assoc]
  have hΘi : IsIso (Hom.m Θ) := by rw [hΘ]; infer_instance
  have he : Hom.m Θ ≫ v.u.f = v.u.f := Hom.over Θ
  have key := PolarisedAbelianScheme.iso_hom_eq_id_of_three_le i.hn
    (Nat.cast_ne_zero.2 (by have := i.hn; omega)).isUnit v.u (@asIso _ _ _ _ (Hom.m Θ) hΘi) he
    (fun {T} t x y => congrArg Subtype.val (Θ.2 t x y)) ?_ ?_
  · have k2 : Hom.m Θ = 𝟙 _ := key
    have hN : Hom.m B ≫ (inv (Hom.m t') ≫ inv (Hom.m θ) ≫ Hom.m t) = 𝟙 _ := by rw [← hΘ]; exact k2
    have e1 : Hom.m B = inv (Hom.m t) ≫ Hom.m θ ≫ Hom.m t' := by
      rw [← cancel_mono (inv (Hom.m t') ≫ inv (Hom.m θ) ≫ Hom.m t), hN]; simp
    calc Hom.m θ ≫ Hom.m t' ≫ g' = Hom.m t ≫ (inv (Hom.m t) ≫ Hom.m θ ≫ Hom.m t') ≫ g' := by simp
      _ = Hom.m t ≫ g := by rw [← e1, hB]
  · intro j
    rw [asIso_hom, hΘ]
    have key2 : ∀ q : Spec (CommRingCat.of ℂ) ⟶ v.X.A, q ≫ g = (v'.u.P j).1 ≫ g' →
        q ≫ v.X.f = (v'.u.P j).1 ≫ v'.X.f → q ≫ Hom.m B = (v'.u.P j).1 := fun q h1 h2 => pb'.hom_ext
      (by rw [Category.assoc, hB]; exact h1)
      (by rw [Category.assoc, show Hom.m B ≫ v'.X.f = v.X.f from Hom.over B]; exact h2)
    have hPB := key2 (v.u.P j).1 ((hbc.2.2.2.1 j).trans (hbc'.2.2.2.1 j).symm)
      ((v.u.P j).2.trans (v'.u.P j).2.symm)
    have h1 := (ht.2.2.2.1 j).trans (by rw [_root_.UnitaryShimuraModels.HeckeRelationCalculus.specMap_algebraMap_self₄, Category.id_comp])
    have h2 := (ht'.2.2.2.1 j).trans (by rw [_root_.UnitaryShimuraModels.HeckeRelationCalculus.specMap_algebraMap_self₄, Category.id_comp])
    have h3 : (p.μ.η ((i.n : ℚ)⁻¹ • D.e j)).1 ≫ Hom.m θ = (p'.μ.η ((i.n : ℚ)⁻¹ • D.e j)).1 := by
      have := congrArg Subtype.val (hη ((i.n : ℚ)⁻¹ • D.e j))
      rwa [Hom.app_val] at this
    exact p_chase _ _ _ _ _ _ _ _ hPB h1 h2 h3
  · intro q
    refine ⟨⊤, trivial, ?_⟩
    have hpv := v.u.pol_isInvertible
    have hpv' := v'.u.pol_isInvertible
    have hU := U.u.pol_isInvertible
    have c1 := (_root_.UnitaryShimuraModels.Lvc.locallyIso_iff_class_eq (invertible_pullback _ hpv) (invertible_tensorPower p.inv i.t)).1 ht.2.2.1
    have c1' := (_root_.UnitaryShimuraModels.Lvc.locallyIso_iff_class_eq (invertible_pullback _ hpv') (invertible_tensorPower p'.inv i.t)).1 ht'.2.2.1
    rw [cl_tensorPower p.inv] at c1
    rw [cl_tensorPower p'.inv] at c1'
    have c1a : pbc (Hom.m t) (cl v.u.pol hpv) = i.t • cl p.L p.inv := c1
    have c1b : pbc (Hom.m t') (cl v'.u.pol hpv') = i.t • cl p'.L p'.inv := c1'
    have c2 : pbc (Hom.m θ) (cl p'.L p'.inv) = cl p.L p.inv :=
      (_root_.UnitaryShimuraModels.Lvc.locallyIso_iff_class_eq (invertible_pullback _ p'.inv) p.inv).1 hθ.2.2
    have c3 : pbc g (cl U.u.pol hU) = cl v.u.pol hpv := (cl_eq (h := invertible_pullback g hU) (h' := hpv)).2 hbc.2.2.1
    have c3' : pbc g' (cl U.u.pol hU) = cl v'.u.pol hpv' := (cl_eq (h := invertible_pullback g' hU) (h' := hpv')).2 hbc'.2.2.1
    have cB : pbc (Hom.m B) (cl v'.u.pol hpv') = cl v.u.pol hpv := by
      have e : pbc (Hom.m B) (pbc g' (cl U.u.pol hU)) = cl v.u.pol hpv := by rw [picPullback_comp, hB, c3]
      exact (congrArg (pbc (Hom.m B)) c3').symm.trans e
    have cθ : pbc (inv (Hom.m θ)) (cl p.L p.inv) = cl p'.L p'.inv := by
      rw [← c2, picPullback_comp, IsIso.inv_hom_id, picPullback_id]
    have ct : pbc (inv (Hom.m t')) (i.t • cl p'.L p'.inv) = cl v'.u.pol hpv' := by
      rw [← c1b, picPullback_comp, IsIso.inv_hom_id, picPullback_id]; rfl
    obtain ⟨I⟩ := (cl_eq (h := invertible_pullback (Hom.m Θ) hpv) (h' := hpv)).1 (by
      show pbc (Hom.m Θ) (cl v.u.pol hpv) = cl v.u.pol hpv
      rw [hΘ, ← picPullback_comp, ← picPullback_comp, ← picPullback_comp, c1a, map_nsmul, cθ, ct]
      exact cB)
    exact ⟨(Scheme.Modules.pullback _).mapIso I⟩
end UniformizationRigidity
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
open scoped TensorProduct
noncomputable section
namespace IwahoriModel
namespace FrameDataUniqueness
open _root_.UnitaryShimuraModels.AbS (Hom)
open UniformizationFromData (jH exists_periodMap_eq_of_mem_lattice eta_pt uniformisationRelation_of_datum)
open UnIff (thetaX)
abbrev epA : (_root_.UnitaryShimuraModels.dualNumberIdeal : Ideal (DualNumber ℂ)) := ⟨DualNumber.eps, Ideal.mem_span_singleton_self _⟩
theorem eps_inj {V : Type} [AddCommGroup V] [Module ℂ V] {u u' : V} (h : epA ⊗ₜ[ℂ] u = epA ⊗ₜ[ℂ] u') : u = u' := by
  let φ : (_root_.UnitaryShimuraModels.dualNumberIdeal : Ideal (DualNumber ℂ)) →ₗ[ℂ] ℂ :=
    (TrivSqZeroExt.sndHom ℂ ℂ) ∘ₗ ((_root_.UnitaryShimuraModels.dualNumberIdeal : Ideal (DualNumber ℂ)).subtype.restrictScalars ℂ)
  let K := TensorProduct.lift ((LinearMap.lsmul ℂ V).comp φ)
  have hK : ∀ w : V, K (epA ⊗ₜ[ℂ] w) = w := fun w => by
    simp [K, φ, epA]
  rw [← hK u, h, hK]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
variable {c : UnitaryPELSetting F} {ε : Fin c.D.g ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex Rank.r} {i : IwahoriModel.SG.Lev c.D} {R : Type} [CommRing R]
  {s₀ : 𝓞 c.k →+* R} {S : IwahoriModel.SG.Sh i s₀} {ω : _root_.UnitaryShimuraModels.Coc S.X} {o : IwahoriModel.SG.HodgeBundleLieFrames S ω} {a : ω.I} {y : Sp ℂ ⟶ S.X}
  {Z : UnitaryCusps.InfiniteFrame F} {x : GUa F}
theorem chi_eq (D D' : PhiDat c ε o a y Z x) : D.χ = D'.χ := by
  have h : specMapOfRingHom₂ D.χ ≫ (ω.aff a).fromSpec = specMapOfRingHom₂ D'.χ ≫ (ω.aff a).fromSpec := D.hy.symm.trans D'.hy
  rw [cancel_mono] at h
  exact (CommRingCat.hom_ext_iff.1 (Spec.map_injective h) : _)
theorem tan_chase {C : Type*} [Category C] {W P P' A A' B : C} (u : W ⟶ P) (u' u'' : W ⟶ P') (m : P ⟶ P') (t : P ⟶ A)
    (t' : P' ⟶ A') (g : A ⟶ B) (g' : A' ⟶ B) (ev : W ⟶ A) (ev' : W ⟶ A') (τ : W ⟶ B) (rig : m ≫ t' ≫ g' = t ≫ g)
    (h1 : u ≫ t = ev) (h2 : u ≫ m = u') (h4 : u'' ≫ t' = ev') (t1 : ev ≫ g = τ) (t2 : ev' ≫ g' = τ) :
    (u' ≫ t') ≫ g' = (u'' ≫ t') ≫ g' := by
  calc (u' ≫ t') ≫ g' = u ≫ m ≫ t' ≫ g' := by rw [← h2]; simp
    _ = ev ≫ g := by rw [rig, ← h1]; simp
    _ = (u'' ≫ t') ≫ g' := by rw [t1, h4, t2]
theorem tan_chase₂ {C : Type*} [Category C] {W P A B : C} {a b : W ⟶ P} (m : P ⟶ A) (f : A ⟶ B) (f₀ : P ⟶ B)
    (e : m ≫ f = f₀) (hab : a ≫ f₀ = b ≫ f₀) : (a ≫ m) ≫ f = (b ≫ m) ≫ f := by
  rw [Category.assoc, Category.assoc, e, hab]
theorem frame_eq (D D' : PhiDat c ε o a y Z x) (θ : Hom D.p.X D'.p.X) (Dθ : D.d.V →ₗ[ℂ] D'.d.V)
    (hD : _root_.UnitaryShimuraModels.AbS.Lie.IsDifferentialOf D.d D'.d θ Dθ) (hi : IsIso (Hom.m D'.t))
    (rig : Hom.m θ ≫ Hom.m D'.t ≫ D'.g = Hom.m D.t ≫ D.g) (r : Fin c.D.g) : Dθ (D.bs' r) = D'.bs' r := by
  have hχ := chi_eq D D'
  have hbc' : (o.u a).IsNaiveObjectBaseChange D.χ D'.v D'.g := by rw [hχ]; exact D'.hbc
  have htan' : _root_.UnitaryShimuraModels.IsTangentBaseChange D.χ (o.d a) D'.e₁ D'.g (o.f a) D'.bs := by rw [hχ]; exact D'.htan
  have h1 := congrArg Subtype.val (D.hD (DualNumber ℂ) _root_.UnitaryShimuraModels.dualNumberIdeal _root_.UnitaryShimuraModels.dualNumberIdeal_mul_self epA (D.bs' r))
  have h2 := congrArg Subtype.val (hD (DualNumber ℂ) _root_.UnitaryShimuraModels.dualNumberIdeal _root_.UnitaryShimuraModels.dualNumberIdeal_mul_self epA (D.bs' r))
  have h3 := congrArg Subtype.val (D'.hD (DualNumber ℂ) _root_.UnitaryShimuraModels.dualNumberIdeal _root_.UnitaryShimuraModels.dualNumberIdeal_mul_self epA (Dθ (D.bs' r)))
  have h4 := congrArg Subtype.val (D'.hD (DualNumber ℂ) _root_.UnitaryShimuraModels.dualNumberIdeal _root_.UnitaryShimuraModels.dualNumberIdeal_mul_self epA (D'.bs' r))
  rw [_root_.UnitaryShimuraModels.AbS.Hom.app_val, D.hb] at h1
  rw [_root_.UnitaryShimuraModels.AbS.Hom.app_val] at h2 h3
  rw [_root_.UnitaryShimuraModels.AbS.Hom.app_val, D'.hb] at h4
  have t1 := D.htan (DualNumber ℂ) _root_.UnitaryShimuraModels.dualNumberIdeal _root_.UnitaryShimuraModels.dualNumberIdeal_mul_self epA r
  have t2 := htan' (DualNumber ℂ) _root_.UnitaryShimuraModels.dualNumberIdeal _root_.UnitaryShimuraModels.dualNumberIdeal_mul_self epA r
  have keyP := hbc'.1.pb.hom_ext
    (tan_chase _ _ _ _ _ _ _ _ _ _ _ rig h1 h2 h4 t1 t2)
    (tan_chase₂ (Hom.m D'.t) D'.v.X.f D'.p.X.f (_root_.UnitaryShimuraModels.AbS.Hom.over D'.t)
      ((D'.d.τ (DualNumber ℂ) _root_.UnitaryShimuraModels.dualNumberIdeal _root_.UnitaryShimuraModels.dualNumberIdeal_mul_self (epA ⊗ₜ Dθ (D.bs' r))).2.trans
        (D'.d.τ (DualNumber ℂ) _root_.UnitaryShimuraModels.dualNumberIdeal _root_.UnitaryShimuraModels.dualNumberIdeal_mul_self (epA ⊗ₜ D'.bs' r)).2.symm))
  exact eps_inj (D'.d.inj _ _ _ (Subtype.ext ((cancel_mono _).1 keyP)))
theorem dat_eq (ui : UnIff) (rc : IwahoriModel.SG.RelCalc) (un0 : _root_.UnitaryShimuraModels.DifferentialInducesHom) (hZ : UnitaryCusps.IsNeg Z)
    (D D' : PhiDat c ε o a y Z x) : D.val = D'.val := by
  have hr : IwahoriModel.SG.Rel (1 : c.D.G) D.p D'.p :=
    RelOfUniformization.rel_of_translate ui c 1 hZ (uniformisationRelation_of_datum D) (by rw [map_one, mul_one]; exact uniformisationRelation_of_datum D')
  obtain ⟨θ, hθ, hη⟩ := (rc _ c.D ℂ c.sC).2.2.2.1 D.p D'.p hr
  have hbc' : (o.u a).IsNaiveObjectBaseChange D.χ D'.v D'.g := by rw [chi_eq D D']; exact D'.hbc
  have rig := UniformizationRigidity.rig_eq D.hbc hbc' D.hlv D'.hlv hθ hη
  obtain ⟨Dθ, hDθ, -⟩ := _root_.UnitaryShimuraModels.lieD_holds ℂ _ _ D.p.X D'.p.X D.d D'.d θ
  have hfr := frame_eq D D' θ Dθ hDθ D'.hlv.1 rig
  have hind := _root_.UnitaryShimuraModels.Un.ind_of D.hun D'.hun un0 D.hℓ D'.hℓ hDθ
  obtain ⟨T, hT⟩ : ∃ T, T = D'.ℓ.toLinearMap ∘ₗ Dθ ∘ₗ D.ℓ.symm.toLinearMap := ⟨_, rfl⟩
  rw [← hT] at hind
  have hj : ∀ u, T (jH D u) = jH D' u := fun u => by
    have hmem : ∀ u, (T.toAddMonoidHom.comp (jH D) - jH D') u ∈ D'.Γ := fun u => by
      refine (_root_.UnitaryShimuraModels.Un.pt_eq_iff D'.hun).1 ?_
      show _root_.UnitaryShimuraModels.Un.pt D'.hun (T (jH D u)) = _
      rw [← hind (jH D u), ← eta_pt, hη, eta_pt]
    exact sub_eq_zero.1 (_root_.UnitaryShimuraModels.Un.add_zero D'.hun.lat _ hmem u)
  have hjR : ∀ z, T z = D'.jR (D.jR.symm z) := fun z => by
    have e : T.restrictScalars ℝ = D'.jR.toLinearMap ∘ₗ D.jR.symm.toLinearMap :=
      _root_.UnitaryShimuraModels.Un.lat_ext D.hun.lat fun z hz => by
        obtain ⟨u, rfl⟩ := exists_periodMap_eq_of_mem_lattice D hz
        show T (jH D u) = D'.jR (D.jR.symm (D.jR (archimedeanEmbeddingVector u)))
        rw [hj, LinearEquiv.symm_apply_apply]
        rfl
    exact LinearMap.congr_fun e z
  have hrow : ∀ r, D.jR.symm (D.ℓ (D.bs' r)) = D'.jR.symm (D'.ℓ (D'.bs' r)) := fun r => by
    have e := hjR (D.ℓ (D.bs' r))
    rw [hT] at e
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at e
    rw [← hfr r, e, LinearEquiv.symm_apply_apply]
  unfold PhiDat.val
  simp only [hrow]
end FrameDataUniqueness
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
noncomputable section
namespace IwahoriModel
theorem valueIndependentOfDatum_of_relationIff (ui : UnIff) (rc : IwahoriModel.SG.RelCalc) (un0 : _root_.UnitaryShimuraModels.DifferentialInducesHom) : ValueIndependentOfDatum := by
  intro F _ _ _ u a j Z hZ
  by_cases h : Nonempty (PhiDat u.c u.ε u.o a (u.pt j Z) Z (u.x j))
  · obtain ⟨D⟩ := h
    exact ⟨D.val, phiAt_iff.2 fun D' => FrameDataUniqueness.dat_eq ui rc un0 hZ D D'⟩
  · exact ⟨0, phiAt_iff.2 fun D' => (h ⟨D'⟩).elim⟩
namespace FrameDataExistence
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem dat_ex (rc : IwahoriModel.SG.RelCalc) (en : IwahoriModel.SG.Entry) (u : CoverUniformisationData F) (a : u.ω.I) (j : u.J) {Z : UnitaryCusps.InfiniteFrame F}
    (hZ : UnitaryCusps.IsNeg Z) (hc : ⊤ ≤ (u.pt j Z) ⁻¹ᵁ u.ω.U a) :
    ∃ D : PhiDat u.c u.ε u.o a (u.pt j Z) Z (u.x j), LinearIndependent ℂ D.bs' := by
  obtain ⟨hf, q, o', hl', hu, hc'⟩ := (u.spec j Z hZ).2
  obtain ⟨o, hl⟩ := en _ u.c.D ℂ u.c.sC u.i q
  have hk := u.hk.2 ℂ (algebraMap u.R ℂ)
  rw [u.comp] at hk
  have hy : u.pt j Z ≫ u.S.c = u.S.pt (algebraMap u.R ℂ) o := by
    have := hk q q o' o (u.π j Z ≫ u.b') u.injC ((rc _ u.c.D ℂ u.c.sC).1 q) hl' hl hc'
    simpa only [Category.assoc] using this
  have hyf : u.pt j Z ≫ u.S.f = specMapOfRingHom₂ (algebraMap u.R ℂ) := by
    show u.π j Z ≫ u.b' ≫ u.p ≫ u.S.f = _
    rw [u.hk.1, ← Category.assoc]; exact hf
  obtain ⟨χ, v, e₁, g, bs, t, Γ, e, jR, d, ℓ, Dt, h1, -, h2, h3, h4, hU, hJ, -, -, hη, h5, h6⟩ :=
    IwahoriModel.UnitaryUniformisation.phiData F u.c u.i u.R u.s₀ (algebraMap u.R ℂ) u.S u.ω u.o a (u.pt j Z) Z (u.x j) q o hc hyf hl hu hy
  exact ⟨⟨χ, v, e₁, g, bs, q, t, Γ, e, jR, d, ℓ, Dt.toLinearMap, fun r => Dt.symm (bs r), h1, h2, h3, h4, hU, hJ, hη, h5,
    h6, fun r => by simp⟩, bs.linearIndependent.map' Dt.symm.toLinearMap (LinearEquiv.ker _)⟩
end FrameDataExistence
theorem phiNe (ui : UnIff) (rc : IwahoriModel.SG.RelCalc) (un0 : _root_.UnitaryShimuraModels.DifferentialInducesHom) (en : IwahoriModel.SG.Entry) : PhiNe := by
  intro F _ _ _ u a j Z hZ hc
  obtain ⟨D, hD⟩ := FrameDataExistence.dat_ex rc en u a j hZ hc
  have e := phiAt_iff.1 (PhiValueChangeOfFrame.phiValue_spec (valueIndependentOfDatum_of_relationIff ui rc un0 F u a j Z hZ)) D
  show phiValue u.c u.ε u.o a (u.pt j Z) Z (u.x j) ≠ 0
  rw [e]
  exact CoframeInjectivity.val_ne hZ D hD
end IwahoriModel
end
end
