import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SymmetricPowerProducts.FreePermutationCycles
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.SymmetricPowerMatrix
section

open scoped Matrix Kronecker
open Polynomial AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.GaloisPurity
namespace RamifiedBlockWeight
open TruncatedLogBlockDiagonal PurityReindex PurityBlockDiagonal TensorBlockMatrix ScalarKroneckerWeights
variable {p : ℕ} [Fact p.Prime] {s : ℕ} (k : Fin s → ℕ)

theorem isPureOfWeight_Tm (hU : PureWeightMul) (hS : SymPowerPureWeight₃) (ι : Ql p ≃+* ℂ) (q : ℕ) (hq : 1 < q) (b : Fin s → ℝ)
    (y : Fin s → Matrix (Fin 2) (Fin 2) (Ql p)) (hy : ∀ t, IsPureOfWeight ι q (b t) (y t)) :
    IsPureOfWeight ι q (∑ t, (k t : ℝ) * b t) (Tm k y) := by
  classical
  have key : ∀ S : Finset (Fin s),
      IsPureOfWeight ι q (∑ t ∈ S, (k t : ℝ) * b t) (Tm k (fun t => if t ∈ S then y t else 1)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have e : (fun t : Fin s => if t ∈ (∅ : Finset (Fin s)) then y t else 1) = 1 := by funext t; simp
      rw [e, symPowerTensor_one, Finset.sum_empty]; exact isPureOfWeight_zero_one ι q
    | insert t S ht ih =>
      have e1 : (fun t' => if t' ∈ insert t S then y t' else 1) =
          (fun t' => if t' = t then y t' else 1) * (fun t' => if t' ∈ S then y t' else 1) := by
        funext t'
        by_cases h1 : t' = t
        · subst h1; simp [ht]
        · simp [h1]
      have e2 : (fun t' => if t' = t then y t' else 1) * (fun t' => if t' ∈ S then y t' else 1) =
          (fun t' => if t' ∈ S then y t' else 1) * (fun t' => if t' = t then y t' else 1) := by
        funext t'
        by_cases h1 : t' = t
        · subst h1; simp [ht]
        · simp [h1]
      rw [e1, ← symPowerTensor_mul, Finset.sum_insert ht]
      have hc : Tm k (fun t' => if t' = t then y t' else 1) * Tm k (fun t' => if t' ∈ S then y t' else 1) =
          Tm k (fun t' => if t' ∈ S then y t' else 1) * Tm k (fun t' => if t' = t then y t' else 1) := by
        rw [symPowerTensor_mul, symPowerTensor_mul, e2]
      have h1 : IsPureOfWeight ι q ((k t : ℝ) * b t) (Tm k (fun t' => if t' = t then y t' else 1)) := by
        rw [Tm_eq_reindex_blockDiagonal k t _ (fun t' h => by simp [h]), isPureOfWeight_reindex]
        refine isPureOfWeight_blockDiagonal ι q _ _ fun _ => ?_
        simp only [if_pos rfl]
        exact hS p ι q (k t) (b t) (y t) hq (hy t)
      exact hU p ι _ q _ _ _ _ (by exact_mod_cast hq) hc h1 ih
  have := key Finset.univ
  simpa using this

def zeta (ι : Ql p ≃+* ℂ) (q : ℕ) (e : ℝ) : Ql p := ι.symm ((Real.sqrt ((q : ℝ) ^ e) : ℝ) : ℂ)

theorem norm_zeta (ι : Ql p ≃+* ℂ) (q : ℕ) (e : ℝ) : ‖ι (zeta ι q e)‖ ^ 2 = (q : ℝ) ^ e := by
  rw [zeta, RingEquiv.apply_symm_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (Real.rpow_nonneg (Nat.cast_nonneg q) e)]

theorem zeta_ne (ι : Ql p ≃+* ℂ) {q : ℕ} (hq : 1 < q) (e : ℝ) : zeta ι q e ≠ 0 := by
  intro h
  have := norm_zeta ι q e
  rw [h, map_zero, norm_zero] at this
  have hp : (0 : ℝ) < (q : ℝ) ^ e := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < q)) e
  simp at this; linarith

end RamifiedBlockWeight
end DeRhamReciprocity.F.GaloisPurity
end
end
section

open scoped Matrix Kronecker Classical
open Polynomial AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.GaloisPurity
namespace RamifiedBlockMonodromy
open TruncatedLogBlockDiagonal PurityReindex PurityBlockDiagonal TensorBlockMatrix ScalarKroneckerWeights RamifiedBlockWeight
variable {p : ℕ} [Fact p.Prime] {s : ℕ} (k : Fin s → ℕ)

def LocalBlockHypotheses (ι : Ql p ≃+* ℂ) (q : ℕ) (w : Fin s → ℤ) (yφ yτ : Fin s → Matrix (Fin 2) (Fin 2) (Ql p)) : Prop :=
  (∀ t, IsNilpotent (yτ t - 1) ∧ yφ t * yτ t = yτ t ^ q * yφ t ∧
    ∀ α, (yφ t).charpoly.IsRoot α → ∃ j : ℤ, |j| ≤ 1 ∧ ‖ι α‖ ^ 2 = (q : ℝ) ^ ((j - w t : ℤ) : ℝ) ∧
      (yτ t = 1 → j = 0)) ∧ ∀ t t', yτ t ≠ 1 → yτ t' ≠ 1 → t = t'

def yN (ι : Ql p ≃+* ℂ) (q : ℕ) (w : Fin s → ℤ) (yφ yτ : Fin s → Matrix (Fin 2) (Fin 2) (Ql p)) :
    Fin s → Matrix (Fin 2) (Fin 2) (Ql p) := fun t => if yτ t ≠ 1 then zeta ι q (w t) • yφ t else 1

theorem blk_nz (hC : CommutingGradingShift) (hSC : SymPowerMonodromyPure) (hN : SymPowerUnipotent) (ι : Ql p ≃+* ℂ) (q : ℕ) (hq : 1 < q) (w : Fin s → ℤ)
    (yφ yτ : Fin s → Matrix (Fin 2) (Fin 2) (Ql p)) (hy : LocalBlockHypotheses ι q w yφ yτ) :
    IsNilpotent (Tm k yτ - 1) ∧ IsMonodromyPureFintype ι q 0 (Tm k (yN ι q w yφ yτ)) (lgT (Tm k yτ)) := by
  obtain ⟨hy, hu⟩ := hy
  by_cases h : ∃ t₀, yτ t₀ ≠ 1
  · obtain ⟨t₀, h0⟩ := h
    have hτ : ∀ t, t ≠ t₀ → yτ t = 1 := fun t ht => by
      by_contra hc; exact ht (hu t t₀ hc h0)
    have e1 := Tm_eq_reindex_blockDiagonal k t₀ yτ hτ
    have e2 := Tm_eq_reindex_blockDiagonal k t₀ (yN ι q w yφ yτ) (fun t ht => by simp [yN, hτ t ht])
    have hy1 : yN ι q w yφ yτ t₀ = zeta ι q (w t₀) • yφ t₀ := by simp [yN, h0]
    have hnS : IsNilpotent (symMat (k t₀) (yτ t₀) - 1) := hN p (k t₀) _ (hy t₀).1
    refine ⟨?_, ?_⟩
    · rw [e1]; exact nil_reindex _ (nil_bd _ fun _ => hnS)
    · rw [e1, e2, lgT_reindex, lgT_blockDiagonal _ (fun _ => hnS)]
      refine isMonodromyPureFintype_reindex ι q 0 _ (isMonodromyPureFintype_blockDiagonal ι q 0 _ _ fun _ => ?_)
      rw [hy1, symMat_smul]
      have hSym := hSC p ι q (k t₀) (-(w t₀ : ℝ)) (yφ t₀) (yτ t₀) hq h0 (hy t₀).1 (hy t₀).2.1
        (fun α hα => by
          obtain ⟨j, hj, hn, -⟩ := (hy t₀).2.2 α hα
          refine ⟨j, hj, ?_⟩
          rw [hn]; congr 1; push_cast; ring)
      have hsc : IsPureOfWeight ι q ((k t₀ : ℝ) * (w t₀ : ℝ))
          ((zeta ι q (w t₀)) ^ (k t₀) • (1 : Matrix (Fin (k t₀ + 1)) (Fin (k t₀ + 1)) (Ql p))) := by
        refine isPureOfWeight_smul_one ι q _ _ ?_
        rw [map_pow, norm_pow, ← pow_mul, mul_comm (k t₀) 2, pow_mul, norm_zeta, ← Real.rpow_natCast,
          ← Real.rpow_mul (Nat.cast_nonneg q)]
        congr 1; ring
      have hcomm : symMat (k t₀) (yφ t₀) * ((zeta ι q (w t₀)) ^ (k t₀) • (1 : Matrix (Fin (k t₀ + 1)) (Fin (k t₀ + 1)) (Ql p))) =
          ((zeta ι q (w t₀)) ^ (k t₀) • (1 : Matrix (Fin (k t₀ + 1)) (Fin (k t₀ + 1)) (Ql p))) * symMat (k t₀) (yφ t₀) := by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
      have := isMonodromyPureFintype_shift ι q _ _ (hC p ι _ q _ _ _ (by exact_mod_cast hq) hcomm hsc) hSym
      rwa [show ((k t₀ : ℕ) : ℝ) * (-(w t₀ : ℝ)) + (k t₀ : ℝ) * (w t₀ : ℝ) = 0 by ring] at this
  · push Not at h
    have e0 : yτ = 1 := funext h
    have e1 : yN ι q w yφ yτ = 1 := funext fun t => by simp [yN, h t]
    rw [e1, e0, symPowerTensor_one, lgT_one]
    exact ⟨by simp, isMonodromyPureFintype_one ι (by exact_mod_cast hq)⟩

variable {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}

theorem Zm_one_eq_blockDiagonal (y : I → Fin s → Matrix (Fin 2) (Fin 2) (Ql p)) :
    BlockSymPowerTensor k 1 y = Matrix.blockDiagonal fun i => Tm k (y i) := by
  simp [BlockSymPowerTensor]

theorem mk_nz (hC : CommutingGradingShift) (hSC : SymPowerMonodromyPure) (hN : SymPowerUnipotent) (ι : Ql p ≃+* ℂ) (q : ℕ) (hq : 1 < q) (w : Fin s → ℤ)
    (yφ yτ : I → Fin s → Matrix (Fin 2) (Fin 2) (Ql p)) (hy : ∀ i, LocalBlockHypotheses ι q w (yφ i) (yτ i)) :
    IsNilpotent (SymmetricPowerSumKronecker (m := m) k 1 yτ 1 - 1) ∧
      IsMonodromyPureFintype ι q 0 (SymmetricPowerSumKronecker (m := m) k 1 (fun i => yN ι q w (yφ i) (yτ i)) 1) (lgT (SymmetricPowerSumKronecker (m := m) k 1 yτ 1)) := by
  have hb := fun i => blk_nz k hC hSC hN ι q hq w (yφ i) (yτ i) (hy i)
  have hn : IsNilpotent (BlockSymPowerTensor k 1 yτ - 1) := by
    rw [Zm_one_eq_blockDiagonal]; exact nil_bd _ fun i => (hb i).1
  refine ⟨?_, ?_⟩
  · rw [SymmetricPowerSumKronecker, kron_one_right]; exact nil_bd _ fun _ => hn
  · rw [SymmetricPowerSumKronecker, SymmetricPowerSumKronecker, kron_one_right, kron_one_right, lgT_blockDiagonal _ (fun _ => hn)]
    refine isMonodromyPureFintype_blockDiagonal ι q 0 _ _ fun _ => ?_
    rw [Zm_one_eq_blockDiagonal, Zm_one_eq_blockDiagonal, lgT_blockDiagonal _ (fun i => (hb i).1)]
    exact isMonodromyPureFintype_blockDiagonal ι q 0 _ _ fun i => (hb i).2

end RamifiedBlockMonodromy
end DeRhamReciprocity.F.GaloisPurity
end
end
section

open scoped Matrix Kronecker Classical
open Polynomial AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.GaloisPurity
namespace MonodromyLogarithm
open TruncatedLogBlockDiagonal PurityReindex PurityBlockDiagonal TensorBlockMatrix ScalarKroneckerWeights RamifiedBlockWeight RamifiedBlockMonodromy
variable {p : ℕ} [Fact p.Prime] {s : ℕ} (k : Fin s → ℕ) {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}

theorem Zm_one_one₂ : BlockSymPowerTensor k (1 : I → Ql p) (1 : I → Fin s → Matrix (Fin 2) (Fin 2) (Ql p)) = 1 := by
  rw [Zm_one_eq_blockDiagonal]
  rw [show (fun i => Tm k ((1 : I → Fin s → Matrix (Fin 2) (Fin 2) (Ql p)) i)) = 1 from funext fun i => symPowerTensor_one k]
  exact Matrix.blockDiagonal_one

theorem mk_pow (y : I → Fin s → Matrix (Fin 2) (Fin 2) (Ql p)) (n : ℕ) :
    SymmetricPowerSumKronecker (m := m) k 1 y 1 ^ n = SymmetricPowerSumKronecker (m := m) k 1 (y ^ n) 1 := by
  induction n with
  | zero => rw [pow_zero, pow_zero, SymmetricPowerSumKronecker, Zm_one_one₂, Matrix.one_kronecker_one]
  | succ n ih => rw [pow_succ, ih, Mk_mul, mul_one, mul_one, pow_succ]

theorem lg_eq_lgT_matrix {d : ℕ} (X : Matrix (Fin d) (Fin d) (Ql p)) : lg X = lgT X := by
  unfold lg lgT; rw [Fintype.card_fin]

end MonodromyLogarithm

open TruncatedLogBlockDiagonal PurityReindex PurityBlockDiagonal TensorBlockMatrix ScalarKroneckerWeights RamifiedBlockWeight RamifiedBlockMonodromy MonodromyLogarithm in
theorem blockMatrixLogPure_of (hC : CommutingGradingShift) (hU : PureWeightMul) (hSC : SymPowerMonodromyPure) (hSU : SymPowerPureWeight₃) (hN : SymPowerUnipotent) : BlockMatrixLogPure := by
  intro p _ ι I _ s D N m q k eZ eB w wθ aA aφ aτ yφ yτ Aφ Aτ hq hM
  obtain ⟨ha, haτ, hAτ, hAφ, hy, hu⟩ := hM
  have e_aτ : aτ = 1 := funext haτ
  subst e_aτ hAτ
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  set y1 : I → Fin s → Matrix (Fin 2) (Fin 2) (Ql p) := fun i => yN ι q w (yφ i) (yτ i) with hy1
  set y2 : I → Fin s → Matrix (Fin 2) (Fin 2) (Ql p) :=
    fun i t => if yτ i t ≠ 1 then (zeta ι q (w t))⁻¹ • (1 : Matrix (Fin 2) (Fin 2) (Ql p)) else yφ i t with hy2
  obtain ⟨hnil, hpure1⟩ := mk_nz (m := m) k hC hSC hN ι q hq w yφ yτ (fun i => ⟨hy i, hu i⟩)
  have e12 : y1 * y2 = yφ := by
    funext i t
    by_cases h : yτ i t ≠ 1
    · simp only [Pi.mul_apply, hy1, hy2, yN, if_pos h]
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_inv_cancel₀ (zeta_ne ι hq _), one_smul]
    · simp only [Pi.mul_apply, hy1, hy2, yN, if_neg h, one_mul]
  have e21 : y2 * y1 = yφ := by
    funext i t
    by_cases h : yτ i t ≠ 1
    · simp only [Pi.mul_apply, hy1, hy2, yN, if_pos h]
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ (zeta_ne ι hq _), one_smul]
    · simp only [Pi.mul_apply, hy1, hy2, yN, if_neg h, mul_one]
  have hfac : SymmetricPowerSumKronecker (m := m) k aφ yφ Aφ = SymmetricPowerSumKronecker k 1 y1 1 * SymmetricPowerSumKronecker k aφ y2 Aφ := by
    rw [Mk_mul, one_mul, one_mul, e12]
  have hcom : SymmetricPowerSumKronecker (m := m) k 1 y1 1 * SymmetricPowerSumKronecker k aφ y2 Aφ = SymmetricPowerSumKronecker k aφ y2 Aφ * SymmetricPowerSumKronecker k 1 y1 1 := by
    rw [Mk_mul, Mk_mul, one_mul, mul_one, one_mul, mul_one, e12, e21]
  have hyU : ∀ i t, IsPureOfWeight ι q (-(w t : ℝ)) (y2 i t) := by
    intro i t
    by_cases h : yτ i t ≠ 1
    · simp only [hy2, if_pos h]
      refine isPureOfWeight_smul_one ι q _ _ ?_
      rw [map_inv₀, norm_inv, inv_pow, norm_zeta, ← Real.rpow_neg (Nat.cast_nonneg q)]
    · simp only [hy2, if_neg h]
      intro α hα
      obtain ⟨j, -, hn, hj⟩ := (hy i t).2.2 α hα
      rw [hn, hj (not_not.1 h)]; push_cast; ring_nf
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
    rw [SymmetricPowerSumKronecker, Zm_one_one₂ (p := p) (I := I) k, kron_one_left (J := (∀ t, Fin (k t + 1)) × I) Aφ, isPureOfWeight_reindex]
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
    rw [symPowerSumTensorMatrix_eq_reindex, symPowerSumTensorMatrix_eq_reindex, hrp, hre, hre, mk_pow, Mk_mul, Mk_mul, hyy, mul_one, one_mul, mul_one, one_mul]
  · rw [symPowerSumTensorMatrix_eq_reindex, symPowerSumTensorMatrix_eq_reindex, lg_eq_lgT_matrix, lgT_reindex]
    exact isMonodromyPureFintype_reindex ι q _ _ hpure

end DeRhamReciprocity.F.GaloisPurity
end
end
section

namespace DeRhamReciprocity.F.GaloisPurity

theorem galPure_of_symmetricPower_inputs (hG : GaloisLocalMatrixData) (hC : CommutingGradingShift) (hU : PureWeightMul) (hSC : SymPowerMonodromyPure) (hSU : SymPowerPureWeight₃) (hN : SymPowerUnipotent) :
    PureMonodromyGeneric.GalPure :=
  galPure_of frobeniusScalesUnipotentLog_holds (localMonodromyPurityReduction_of hG (blockMatrixLogPure_of hC hU hSC hSU hN))

end DeRhamReciprocity.F.GaloisPurity

end
section

open scoped Matrix
open Polynomial AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.GaloisPurity
namespace TriangularNilpotent
variable {p : ℕ} [Fact p.Prime]

theorem conj_pow {n : Type} [Fintype n] [DecidableEq n] {S S' X : Matrix n n (Ql p)} (h : S' * S = 1)
    (m : ℕ) : (S * X * S') ^ (m + 1) = S * X ^ (m + 1) * S' := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, pow_succ X (m + 1)]
    calc S * X ^ (m + 1) * S' * (S * X * S') = S * X ^ (m + 1) * (S' * S) * X * S' := by
          simp only [Matrix.mul_assoc]
      _ = S * (X ^ (m + 1) * X) * S' := by rw [h, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem tri_nil (k : ℕ) : IsNilpotent (symMat k !![(1 : Ql p), 1; 0, 1] - 1) := by
  obtain ⟨ht, hd⟩ := PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_tri k !![(1 : Ql p), 1; 0, 1] (by simp)
  have hc : (symMat k !![(1 : Ql p), 1; 0, 1]).charpoly = (X - C 1) ^ (k + 1) := by
    rw [Matrix.charpoly_of_isUpperTriangular _ ht]
    simp only [hd]
    simp
  refine ⟨k + 1, ?_⟩
  have := Matrix.aeval_self_charpoly (symMat k !![(1 : Ql p), 1; 0, 1])
  rwa [hc, map_pow, map_sub, aeval_X, aeval_C, map_one] at this

end TriangularNilpotent

open TriangularNilpotent in
theorem symPowerUnipotent_holds : SymPowerUnipotent := by
  intro p _ k U hU
  have hN2 : (U - 1) ^ 2 = 0 := by simpa using TruncatedLogBlockDiagonal.nil_pow' hU
  by_cases h0 : U - 1 = 0
  · rw [sub_eq_zero.1 h0, PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_one, sub_self]; exact IsNilpotent.zero
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, (U - 1) *ᵥ Pi.single j 1 ≠ 0 := by
    by_contra hc
    push Not at hc
    apply h0
    ext a b
    have := congrFun (hc b) a
    simpa [Matrix.mulVec_single] using this
  set N := U - 1 with hNdef
  set v : Fin 2 → Ql p := Pi.single j 1
  set u := N *ᵥ v with hu
  have hNu : N *ᵥ u = 0 := by rw [hu, Matrix.mulVec_mulVec, ← sq, hN2, Matrix.zero_mulVec]
  set P : Matrix (Fin 2) (Fin 2) (Ql p) := Matrix.of fun a b => if b = 0 then u a else v a with hPdef
  have hPv : ∀ x : Fin 2 → Ql p, P *ᵥ x = x 0 • u + x 1 • v := by
    intro x; funext a
    simp [hPdef, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  have hP : P.det ≠ 0 := by
    intro hd
    obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
    rw [hPv] at hx
    have e2 : x 1 • u = 0 := by
      have := congrArg (N *ᵥ ·) hx
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hNu, smul_zero, zero_add, Matrix.mulVec_zero] at this
      exact this
    have h1 : x 1 = 0 := (smul_eq_zero.1 e2).resolve_right hj
    rw [h1, zero_smul, add_zero] at hx
    have h0' : x 0 = 0 := (smul_eq_zero.1 hx).resolve_right hj
    exact hx0 (by funext a; fin_cases a <;> simp [h0', h1])
  have hUP : U * P = P * !![(1 : Ql p), 1; 0, 1] := by
    have hU' : U = N + 1 := by rw [hNdef, sub_add_cancel]
    ext a b
    rw [hU', Matrix.add_mul, Matrix.one_mul, Matrix.add_apply]
    have c0 : (N * P) a 0 = (N *ᵥ u) a := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, hPdef]
    have c1 : (N * P) a 1 = (N *ᵥ v) a := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, hPdef]
    fin_cases b
    · simp only [Fin.zero_eta] at c0 ⊢
      rw [c0, hNu]; simp [Matrix.mul_apply, Fin.sum_univ_two, hPdef]
    · simp only [Fin.mk_one] at c1 ⊢
      rw [c1, ← hu]; simp [Matrix.mul_apply, Fin.sum_univ_two, hPdef]
  have hinv1 : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.2 hP)
  have hinv2 : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.2 hP)
  have s1 : symMat k P * symMat k P⁻¹ = 1 := by rw [← PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_mul, hinv1, PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_one]
  have s2 : symMat k P⁻¹ * symMat k P = 1 := by rw [← PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_mul, hinv2, PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_one]
  have hconj : symMat k U - 1 = symMat k P * (symMat k !![(1 : Ql p), 1; 0, 1] - 1) * symMat k P⁻¹ := by
    have e : U = P * !![(1 : Ql p), 1; 0, 1] * P⁻¹ := by
      rw [← hUP, Matrix.mul_assoc, hinv1, Matrix.mul_one]
    rw [e, PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_mul, PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, s1]
  obtain ⟨e, he⟩ := tri_nil (p := p) k
  refine ⟨e + 1, ?_⟩
  rw [hconj, conj_pow s2, pow_succ, he, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mul]

end DeRhamReciprocity.F.GaloisPurity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace LocalFrobeniusWeights

def IsGaloisOverRat (K : Fld) : Prop := ∀ g : G, ∀ h ∈ Gal K, g * h * g⁻¹ ∈ Gal K

def ExistsFrobeniusInertiaGenerator : Prop := ∀ (p : ℕ) [Fact p.Prime] (K0 : Fld) (P : Ideal Zb), FiniteDimensional ℚ K0 →
  P.IsMaximal → (p : Zb) ∉ P →
  ∃ K : Fld, K0 ≤ K ∧ FiniteDimensional ℚ K ∧ IsGaloisOverRat K ∧ 1 < GaloisComparison.qq K P ∧
    ∃ φ, IsFrob K P φ ∧ φ ∈ Dec P ∧ eps p φ = (GaloisComparison.qq K P : Ql p) ∧
    ∃ τ, TameTaylorWilesSystems.GeneratesProLInertia p K P τ ∧ τ ∈ Dec P ∧ eps p τ = 1

def FrobeniusConjugation₃ : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Ideal Zb) (σ : G), P.IsMaximal → (p : Zb) ∉ P →
  (σ⁻¹ • P).IsMaximal ∧ (p : Zb) ∉ σ⁻¹ • P ∧
  ∀ (K : Fld) (φ τ : G), FiniteDimensional ℚ K → IsGaloisOverRat K → IsFrob K P φ → TameTaylorWilesSystems.GeneratesProLInertia p K P τ →
    IsFrob K (σ⁻¹ • P) (σ⁻¹ * φ * σ) ∧ TameTaylorWilesSystems.GeneratesProLInertia p K (σ⁻¹ • P) (σ⁻¹ * τ * σ) ∧
    GaloisComparison.qq K (σ⁻¹ • P) = GaloisComparison.qq K P

def CharacterUnramifiedPure : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Fld) (Q : Ideal Zb) (θ : G → (Ol p)ˣ) (wθ : ℤ),
  Q.IsMaximal → (p : Zb) ∉ Q → IsRep (Gal M) (c1 θ) → ChW ι M Q θ wθ →
  ∃ K0 : Fld, M ≤ K0 ∧ FiniteDimensional ℚ K0 ∧ ∀ K : Fld, K0 ≤ K → FiniteDimensional ℚ K →
    (∀ g ∈ Ine Q ⊓ Gal K, θ g = 1) ∧
    ∀ φ, IsFrob K Q φ → ‖ι ((θ φ : Ol p) : Ql p)‖ ^ 2 = (GaloisComparison.qq K Q : ℝ) ^ (-(wθ : ℝ))

def UpA : Prop := ∀ (p m : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L' : Fld) (P : Ideal Zb) (A : Rep m (Ol p)),
  P.IsMaximal → (p : Zb) ∉ P → IsRep (Gal L') A → IsPotentiallyUnramifiedPure ι L' P A →
  ∃ K0 : Fld, L' ≤ K0 ∧ FiniteDimensional ℚ K0 ∧ ∀ K : Fld, K0 ≤ K → FiniteDimensional ℚ K →
    (∀ g ∈ Ine P ⊓ Gal K, (gen A g).val = 1) ∧
    ∀ φ, IsFrob K P φ → ∃ aA : ℝ, ∀ α : Ql p, (gen A φ).val.charpoly.IsRoot α →
      ‖ι α‖ ^ 2 = (GaloisComparison.qq K P : ℝ) ^ aA

def UpY : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Fld) (Q : Ideal Zb) (Y : Rep 2 (Ol p)) (w : ℤ),
  Q.IsMaximal → (p : Zb) ∉ Q → IsRep (Gal M) Y → IsPureOfWeightAt ι M Q Y w →
  ∃ K0 : Fld, M ≤ K0 ∧ FiniteDimensional ℚ K0 ∧ ∀ K : Fld, K0 ≤ K → FiniteDimensional ℚ K →
    ∀ φ τ, IsFrob K Q φ → TameTaylorWilesSystems.GeneratesProLInertia p K Q τ →
      IsNilpotent ((gen Y τ).val - 1) ∧
      (gen Y φ).val * (gen Y τ).val = (gen Y τ).val ^ GaloisComparison.qq K Q * (gen Y φ).val ∧
      ((gen Y τ).val ≠ 1 → InertiaImageInfinite M Q Y) ∧
      ∀ α : Ql p, (gen Y φ).val.charpoly.IsRoot α → ∃ j : ℤ, |j| ≤ 1 ∧
        ‖ι α‖ ^ 2 = (GaloisComparison.qq K Q : ℝ) ^ ((j - w : ℤ) : ℝ) ∧ ((gen Y τ).val = 1 → j = 0)

def TensorEqConjugateBlockMatrix : Prop := ∀ (p s D N m : ℕ) [Fact p.Prime] (L M : Fld) (I : Type) [Fintype I] (σ : I → G)
  (Y : Fin s → Rep 2 (Ol p)) (θ : G → (Ol p)ˣ) (k : Fin s → ℕ) (eZ : Fin D ≃ ∀ t, Fin (k t + 1))
  (eB : Fin N ≃ I × Fin D) (Z : Rep D (Ol p)) (B : Rep N (Ol p)) (A : Rep m (Ol p)),
  GalOver L M → IsCosetRepresentativeSystem L M σ → IsPrd (Gal M) θ Y k eZ Z → IsInducedInBasis L M σ eB Z B →
  ∀ g ∈ Gal M, (gen (tn B A) g).val = GaloisPurity.symPowerSumTensorMatrix k eZ eB (GaloisPurity.cθ σ θ g) (GaloisPurity.cY σ Y g) (gen A g).val

theorem galMono {K₁ K₂ : Fld} (h : K₁ ≤ K₂) : Gal K₂ ≤ Gal K₁ := fun g hg =>
  (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x (h hx)

theorem galoisLocalMatrixData_of_block (hF : ExistsFrobeniusInertiaGenerator) (hC : FrobeniusConjugation₃) (hCh : CharacterUnramifiedPure) (hA : UpA) (hY : UpY) (hB : TensorEqConjugateBlockMatrix) :
    GaloisPurity.GaloisLocalMatrixData := by
  intro p s D N _ ι L M I _ σ Y w θ wθ k eZ eB Z B P _ _ hGO hRps hPm hpP productStatement₂ hInd _ _ hYr hθr hloc
    m L' A hLL' hfd hAr hU N' hN'
  have hQ := fun i => hC p P (σ i) hPm hpP
  have eCh := fun i => hCh p ι M _ θ wθ (hQ i).1 (hQ i).2.1 hθr (hloc i).2.1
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
    hB p s D N m L M I σ Y θ k eZ eB Z B A hGO hRps productStatement₂ hInd τ (galMono hMK hτK), ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · intro i t t' h h'
    exact (hloc i).2.2 t t'
      ((hKy3 (i, t) K (hKyK (i, t)) hKf _ _ (hcj i).1 (hcj i).2.1).2.2.1 h)
      ((hKy3 (i, t') K (hKyK (i, t')) hKf _ _ (hcj i).1 (hcj i).2.1).2.2.1 h')

end LocalFrobeniusWeights
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace SymPowerBlockForm
variable {p : ℕ} [Fact p.Prime]

theorem symMat_map {k : ℕ} (x : Matrix (Fin 2) (Fin 2) (Ol p)) (i j : Fin (k + 1)) :
    algebraMap (Ol p) (Ql p) (symMat k x i j) = symMat k (x.map (algebraMap (Ol p) (Ql p))) i j := by
  simp only [symMat, ← Polynomial.coeff_map, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_add,
    Polynomial.map_C, Polynomial.map_X, Matrix.map_apply]

theorem conj_mem {L M : Fld} {I : Type} {σ : I → G} (hGO : GalOver L M) (hR : IsCosetRepresentativeSystem L M σ) {g : G}
    (hg : g ∈ Gal M) (i : I) : (σ i)⁻¹ * g * σ i ∈ Gal M := by
  have := hGO.2 _ (inv_mem (hR.1 i)) g hg
  simpa using this

theorem off_mem {L M : Fld} {I : Type} {σ : I → G} (hGO : GalOver L M) (hR : IsCosetRepresentativeSystem L M σ) {g : G}
    (hg : g ∈ Gal M) {i i' : I} (h : i ≠ i') : (σ i)⁻¹ * g * σ i' ∉ Gal M := by
  intro hm
  have e : (σ i)⁻¹ * g * σ i' * ((σ i')⁻¹ * g * σ i')⁻¹ = (σ i)⁻¹ * σ i' := by group
  have h1 : (σ i)⁻¹ * σ i' ∈ Gal M := e ▸ mul_mem hm (inv_mem (conj_mem hGO hR hg i'))
  have h2 : (σ i')⁻¹ * σ i' ∈ Gal M := by rw [inv_mul_cancel]; exact one_mem _
  obtain ⟨j, -, hj⟩ := hR.2 (σ i') (hR.1 i')
  exact h ((hj i h1).trans (hj i' h2).symm)

theorem tn_val_apply {N m : ℕ} (B : Rep N (Ol p)) (A : Rep m (Ol p)) (g : G) (x x' : Fin (N * m)) :
    (gen (tn B A) g).val x x' = algebraMap (Ol p) (Ql p) ((B g).val (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x').1) *
      (gen A g).val (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x').2 := by
  simp [gen, tn, Matrix.GeneralLinearGroup.map]
  rfl

theorem tensorEqConjugateBlockMatrix₂ : LocalFrobeniusWeights.TensorEqConjugateBlockMatrix := by
  intro p s D N m _ L M I _ σ Y θ k eZ eB Z B A hGO hR productStatement₂ hInd g hg
  have hgL : g ∈ Gal L := LocalFrobeniusWeights.galMono hGO.1 hg
  ext x x'
  rw [tn_val_apply, hInd g hgL]
  simp only [GaloisPurity.symPowerSumTensorMatrix]
  congr 1
  by_cases hi : (eB (finProdFinEquiv.symm x).1).1 = (eB (finProdFinEquiv.symm x').1).1
  · rw [if_pos hi, ← hi, if_pos (conj_mem hGO hR hg _), productStatement₂ _ (conj_mem hGO hR hg _), map_mul, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [symMat_map]
    rfl
  · rw [if_neg hi, if_neg (off_mem hGO hR hg hi), map_zero]

end SymPowerBlockForm
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.F
namespace InertiaGeneratorConjugation

theorem smul_val (σ : G) (z : Zb) : ((σ • z : Zb) : Qb) = σ (z : Qb) := rfl

theorem stab {K : Fld} (hK : LocalFrobeniusWeights.IsGaloisOverRat K) (σ : G) {x : Qb} (hx : x ∈ K) : σ x ∈ K := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup K]
  refine (IntermediateField.mem_fixedField_iff _ _).2 fun h hh => ?_
  have h1 := hK σ⁻¹ h hh
  rw [inv_inv] at h1
  have h2 := (IntermediateField.mem_fixingSubgroup_iff _ _).1 h1 x hx
  have h3 := congrArg σ h2
  simpa [AlgEquiv.mul_apply, AlgEquiv.smul_def] using h3

theorem inv_app (σ : G) (x : Qb) : σ⁻¹ (σ x) = x := by
  rw [← AlgEquiv.mul_apply, inv_mul_cancel]; rfl

theorem app_inv (σ : G) (x : Qb) : σ (σ⁻¹ x) = x := by
  rw [← AlgEquiv.mul_apply, mul_inv_cancel]; rfl

def galoisRestrict {K : Fld} (hK : LocalFrobeniusWeights.IsGaloisOverRat K) (σ : G) : K ≃+* K where
  toFun x := ⟨σ x, stab hK σ x.2⟩
  invFun x := ⟨σ⁻¹ x, stab hK σ⁻¹ x.2⟩
  left_inv x := Subtype.ext (inv_app σ x)
  right_inv x := Subtype.ext (app_inv σ x)
  map_mul' x y := Subtype.ext (map_mul σ (x : Qb) y)
  map_add' x y := Subtype.ext (map_add σ (x : Qb) y)

def galoisRestrictIntegers {K : Fld} (hK : LocalFrobeniusWeights.IsGaloisOverRat K) (σ : G) : 𝓞 K ≃+* 𝓞 K := RingOfIntegers.mapRingEquiv (galoisRestrict hK σ)

theorem algebraMap_galoisRestrictIntegers {K : Fld} (hK : LocalFrobeniusWeights.IsGaloisOverRat K) (σ : G) (a : 𝓞 K) :
    algebraMap (𝓞 K) Zb (galoisRestrictIntegers hK σ a) = σ • algebraMap (𝓞 K) Zb a := by
  apply Subtype.ext
  rfl

theorem under_conj {K : Fld} (hK : LocalFrobeniusWeights.IsGaloisOverRat K) (σ : G) (P : Ideal Zb) :
    P.under (𝓞 K) = ((σ⁻¹ • P).under (𝓞 K)).map (galoisRestrictIntegers hK σ) := by
  rw [← Ideal.comap_symm]
  ext a
  rw [Ideal.mem_under, Ideal.mem_comap, Ideal.mem_under, Ideal.mem_inv_pointwise_smul_iff, ← algebraMap_galoisRestrictIntegers hK σ]
  simp

theorem qq_inv_smul {K : Fld} (hK : LocalFrobeniusWeights.IsGaloisOverRat K) (σ : G) (P : Ideal Zb) :
    GaloisComparison.qq K (σ⁻¹ • P) = GaloisComparison.qq K P :=
  Nat.card_congr (Ideal.quotientEquiv _ _ (galoisRestrictIntegers hK σ) (under_conj hK σ P)).toEquiv

theorem max_conj (σ : G) {P : Ideal Zb} (hP : P.IsMaximal) : (σ⁻¹ • P).IsMaximal := by
  rw [Ideal.pointwise_smul_eq_comap]
  exact Ideal.comap_isMaximal_of_surjective _ (RingEquiv.surjective _)

theorem nat_conj {p : ℕ} (σ : G) {P : Ideal Zb} (hp : (p : Zb) ∉ P) : (p : Zb) ∉ σ⁻¹ • P := by
  rw [Ideal.mem_inv_pointwise_smul_iff]
  have : σ • (p : Zb) = p := map_natCast (MulSemiringAction.toRingHom G Zb σ) p
  rwa [this]

theorem frob_conj {K : Fld} (hK : LocalFrobeniusWeights.IsGaloisOverRat K) (σ : G) {P : Ideal Zb} {φ : G} (h : IsFrob K P φ) :
    IsFrob K (σ⁻¹ • P) (σ⁻¹ * φ * σ) := by
  refine ⟨by simpa using hK σ⁻¹ φ h.1, fun x => ?_⟩
  have e : Nat.card (𝓞 K ⧸ (σ⁻¹ • P).under (𝓞 K)) = Nat.card (𝓞 K ⧸ P.under (𝓞 K)) := qq_inv_smul hK σ P
  rw [e, Ideal.mem_inv_pointwise_smul_iff, smul_sub, smul_pow', ← mul_smul, show σ * (σ⁻¹ * φ * σ) = φ * σ by group, mul_smul]
  exact h.2 (σ • x)

theorem conj_mem_inertia_inv_smul₂ (σ : G) {P : Ideal Zb} {h : G} (hh : h ∈ Ine P) : σ⁻¹ * h * σ ∈ Ine (σ⁻¹ • P) := by
  intro x
  show (σ⁻¹ * h * σ) • x - x ∈ σ⁻¹ • P
  rw [Ideal.mem_inv_pointwise_smul_iff, smul_sub, ← mul_smul, show σ * (σ⁻¹ * h * σ) = h * σ by group, mul_smul]
  exact hh (σ • x)

theorem conj_mem_inertia_of_mem_inv_smul (σ : G) {P : Ideal Zb} {g : G} (hg : g ∈ Ine (σ⁻¹ • P)) : σ * g * σ⁻¹ ∈ Ine P := by
  intro y
  have h1 : g • (σ⁻¹ • y) - σ⁻¹ • y ∈ σ⁻¹ • P := hg (σ⁻¹ • y)
  rw [Ideal.mem_inv_pointwise_smul_iff, smul_sub, smul_inv_smul] at h1
  show (σ * g * σ⁻¹) • y - y ∈ P
  rwa [mul_smul, mul_smul]

theorem gal_conj {K : Fld} (hK : LocalFrobeniusWeights.IsGaloisOverRat K) (σ : G) {x : G} (hx : x ∈ Gal K) : σ⁻¹ * x * σ ∈ Gal K := by
  simpa using hK σ⁻¹ x hx

theorem gal_map {N : Fld} (σ : G) {x : G} (hx : x ∈ Gal (N.map (σ : Qb →ₐ[ℚ] Qb))) : σ⁻¹ * x * σ ∈ Gal N := by
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun y hy => ?_
  have h1 := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hx (σ y) ((IntermediateField.mem_map N).2 ⟨y, hy, rfl⟩)
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, h1, inv_app]

theorem lGen_conj {l : ℕ} {K : Fld} (hK : LocalFrobeniusWeights.IsGaloisOverRat K) (σ : G) {P : Ideal Zb} {τ : G}
    (h : TameTaylorWilesSystems.GeneratesProLInertia l K P τ) : TameTaylorWilesSystems.GeneratesProLInertia l K (σ⁻¹ • P) (σ⁻¹ * τ * σ) := by
  have cm : ∀ x ∈ Ine P ⊓ Gal K, σ⁻¹ * x * σ ∈ Ine (σ⁻¹ • P) ⊓ Gal K := fun x hx =>
    ⟨conj_mem_inertia_inv_smul₂ σ hx.1, gal_conj hK σ hx.2⟩
  refine ⟨cm τ h.1, fun Q _ f hf hs ht g hg => ?_⟩
  have hg' : σ * g * σ⁻¹ ∈ Ine P ⊓ Gal K := ⟨conj_mem_inertia_of_mem_inv_smul σ hg.1, hK σ g hg.2⟩
  have key := h.2 Q (fun x => f (σ⁻¹ * x * σ)) (fun a ha b hb => by
      show f _ = f _ * f _
      rw [show σ⁻¹ * (a * b) * σ = (σ⁻¹ * a * σ) * (σ⁻¹ * b * σ) by group]
      exact hf _ (cm a ha) _ (cm b hb))
    (by
      obtain ⟨N, hN, hN1⟩ := hs
      exact ⟨N.map (σ : Qb →ₐ[ℚ] Qb),
        LinearEquiv.finiteDimensional (IntermediateField.equivMap N (σ : Qb →ₐ[ℚ] Qb)).toLinearEquiv,
        fun x hx hxN => hN1 _ (cm x hx) (gal_map σ hxN)⟩)
    (fun x hx => ht _ (cm x hx)) _ hg'
  simpa [mul_assoc] using key

theorem frobeniusConjugation₄ : LocalFrobeniusWeights.FrobeniusConjugation₃ := fun _ _ P σ hP hp =>
  ⟨max_conj σ hP, nat_conj σ hp, fun _ _ _ _ hK hφ hτ => ⟨frob_conj hK σ hφ, lGen_conj hK σ hτ, qq_inv_smul hK σ P⟩⟩

end InertiaGeneratorConjugation
end DeRhamReciprocity.F
end
end
section

noncomputable section
namespace DeRhamReciprocity.F
namespace GaloisWeightAssembly

theorem tensorEqConjugateBlockMatrix_holds : LocalFrobeniusWeights.TensorEqConjugateBlockMatrix := SymPowerBlockForm.tensorEqConjugateBlockMatrix₂

theorem frobeniusConjugation_holds : LocalFrobeniusWeights.FrobeniusConjugation₃ := InertiaGeneratorConjugation.frobeniusConjugation₄

theorem galoisLocalMatrixData_of_frobenius (hF : LocalFrobeniusWeights.ExistsFrobeniusInertiaGenerator) (hCh : LocalFrobeniusWeights.CharacterUnramifiedPure) (hA : LocalFrobeniusWeights.UpA) (hY : LocalFrobeniusWeights.UpY) :
    GaloisPurity.GaloisLocalMatrixData :=
  LocalFrobeniusWeights.galoisLocalMatrixData_of_block hF frobeniusConjugation_holds hCh hA hY tensorEqConjugateBlockMatrix_holds

end GaloisWeightAssembly
end DeRhamReciprocity.F

end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity.F
namespace GradedGeneralizedEigenspace
open AutomorphyLiftingStatement PureMonodromyGeneric
variable {p : ℕ} [Fact p.Prime] {d : ℕ}

theorem pow_shift (Φ X : Matrix (Fin d) (Fin d) (Ql p)) (α β s : Ql p)
    (h : (Φ - β • 1) * X = s • (X * (Φ - α • 1))) (k : ℕ) :
    (Φ - β • 1) ^ k * X = s ^ k • (X * (Φ - α • 1) ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, ih, Matrix.mul_smul, ← mul_assoc, h, smul_mul_assoc, smul_smul, ← pow_succ,
      mul_assoc, ← pow_succ']

theorem lin_pow (M : Matrix (Fin d) (Fin d) (Ql p)) (k : ℕ) (v : Fin d → Ql p) :
    ((Matrix.toLin' M) ^ k) v = (M ^ k) *ᵥ v := by
  induction k generalizing v with
  | zero => simp
  | succ k ih => rw [pow_succ, Module.End.mul_apply, ih, Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← pow_succ]

theorem mem_gen (Φ : Matrix (Fin d) (Fin d) (Ql p)) (α : Ql p) (v : Fin d → Ql p) :
    v ∈ Module.End.maxGenEigenspace (Matrix.toLin' Φ) α ↔ ∃ k : ℕ, ((Φ - α • 1) ^ k) *ᵥ v = 0 := by
  rw [Module.End.mem_maxGenEigenspace]
  have : Matrix.toLin' Φ - α • (1 : Module.End (Ql p) (Fin d → Ql p)) = Matrix.toLin' (Φ - α • 1) := by
    rw [map_sub, map_smul, Matrix.toLin'_one]
    rfl
  simp only [this, lin_pow]

theorem map_gen (Φ X : Matrix (Fin d) (Fin d) (Ql p)) (α β s : Ql p)
    (h : (Φ - β • 1) * X = s • (X * (Φ - α • 1))) (v : Fin d → Ql p)
    (hv : v ∈ Module.End.maxGenEigenspace (Matrix.toLin' Φ) α) :
    X *ᵥ v ∈ Module.End.maxGenEigenspace (Matrix.toLin' Φ) β := by
  obtain ⟨k, hk⟩ := (mem_gen Φ α v).1 hv
  refine (mem_gen Φ β _).2 ⟨k, ?_⟩
  rw [Matrix.mulVec_mulVec, pow_shift Φ X α β s h k, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hk,
    Matrix.mulVec_zero, smul_zero]

theorem mulVec_mem_grS_add (ι : Ql p ≃+* ℂ) (q : ℝ) (Φ X : Matrix (Fin d) (Fin d) (Ql p)) (a s : Ql p) (r e : ℝ)
    (h : ∀ α : Ql p, (Φ - (a * α) • 1) * X = s • (X * (Φ - α • 1)))
    (hn : ∀ α : Ql p, ∀ r : ℝ, ‖ι α‖ ^ 2 = q ^ r → ‖ι (a * α)‖ ^ 2 = q ^ (r + e))
    (v : Fin d → Ql p) (hv : v ∈ grS ι q Φ r) : X *ᵥ v ∈ grS ι q Φ (r + e) := by
  have hle : grS ι q Φ r ≤ (grS ι q Φ (r + e)).comap (Matrix.toLin' X) := by
    refine iSup₂_le fun α hα w hw => ?_
    rw [Submodule.mem_comap, Matrix.toLin'_apply]
    exact (le_iSup₂ (f := fun (β : Ql p) (_ : ‖ι β‖ ^ 2 = q ^ (r + e)) =>
      Module.End.maxGenEigenspace (Matrix.toLin' Φ) β) (a * α) (hn α r hα)) (map_gen Φ X α (a * α) s (h α) w hw)
  have := hle hv
  rwa [Submodule.mem_comap, Matrix.toLin'_apply] at this

end GradedGeneralizedEigenspace
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Classical

noncomputable section
namespace DeRhamReciprocity.F
namespace GradeCommutingOperators
open AutomorphyLiftingStatement PureMonodromyGeneric GradedGeneralizedEigenspace
variable {p : ℕ} [Fact p.Prime] {d : ℕ}

theorem comm_mulVec {A B : Matrix (Fin d) (Fin d) (Ql p)} (h : A * B = B * A) (v : Fin d → Ql p) :
    A *ᵥ (B *ᵥ v) = B *ᵥ (A *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec]

theorem norm_q (ι : Ql p ≃+* ℂ) (q : ℕ) : ‖ι (q : Ql p)‖ = q := by
  rw [map_natCast]; simp

theorem t_shift (ι : Ql p ≃+* ℂ) (q : ℕ) (hq : 1 < q) (Φ T : Matrix (Fin d) (Fin d) (Ql p))
    (hT : T * Φ = (q : Ql p) • (Φ * T)) (r : ℝ) (v : Fin d → Ql p) (hv : v ∈ grS ι q Φ r) :
    T *ᵥ v ∈ grS ι q Φ (r + -2) := by
  have hq0 : (q : Ql p) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hqr : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  refine mulVec_mem_grS_add ι q Φ T ((q : Ql p)⁻¹) ((q : Ql p)⁻¹) r (-2) (fun α => ?_) (fun α r hα => ?_) v hv
  · rw [sub_mul, mul_sub, hT]
    simp only [smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_sub, smul_smul, inv_mul_cancel₀ hq0, one_smul]
  · rw [map_mul, norm_mul, mul_pow, map_inv₀, norm_inv, norm_q, hα, Real.rpow_add hqr, Real.rpow_neg hqr.le,
      Real.rpow_two]
    ring

theorem n_shift (ι : Ql p ≃+* ℂ) (q : ℕ) (hq : 1 < q) (Φ Nm : Matrix (Fin d) (Fin d) (Ql p))
    (hN : Φ * Nm = (q : Ql p) • (Nm * Φ)) (r : ℝ) (v : Fin d → Ql p) (hv : v ∈ grS ι q Φ r) :
    Nm *ᵥ v ∈ grS ι q Φ (r + 2) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  refine mulVec_mem_grS_add ι q Φ Nm (q : Ql p) (q : Ql p) r 2 (fun α => ?_) (fun α r hα => ?_) v hv
  · rw [sub_mul, mul_sub, hN]
    simp only [smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_sub, smul_smul]
  · rw [map_mul, norm_mul, mul_pow, norm_q, hα, Real.rpow_add hqr, Real.rpow_two]
    ring

theorem n_pow_shift (ι : Ql p ≃+* ℂ) (q : ℕ) (hq : 1 < q) (Φ Nm : Matrix (Fin d) (Fin d) (Ql p))
    (hN : Φ * Nm = (q : Ql p) • (Nm * Φ)) (r : ℝ) (v : Fin d → Ql p) (hv : v ∈ grS ι q Φ r) (i : ℕ) :
    (Nm ^ i) *ᵥ v ∈ grS ι q Φ (r + 2 * i) := by
  induction i with
  | zero => simpa using hv
  | succ i ih =>
    have h := n_shift ι q hq Φ Nm hN _ _ ih
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    rwa [show r + 2 * (i : ℝ) + 2 = r + 2 * ((i + 1 : ℕ) : ℝ) by push_cast; ring] at h

theorem span_all (ι : Ql p ≃+* ℂ) (q : ℕ) (hq : 1 < q) (Φ : Matrix (Fin d) (Fin d) (Ql p)) (hΦ : IsUnit Φ)
    (v : Fin d → Ql p) : v ∈ ⨆ r, grS ι q Φ r := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq1 : (q : ℝ) ≠ 1 := by exact_mod_cast (show q ≠ 1 by omega)
  have hle : (⨆ μ, Module.End.maxGenEigenspace (Matrix.toLin' Φ) μ) ≤ ⨆ r, grS ι q Φ r := by
    refine iSup_le fun μ => ?_
    by_cases hμ : μ = 0
    · intro w hw
      obtain ⟨k, hk⟩ := (mem_gen Φ μ w).1 hw
      rw [hμ, zero_smul, sub_zero] at hk
      have hinj := Matrix.mulVec_injective_iff_isUnit.2 (hΦ.pow k)
      have : w = 0 := hinj (by rw [hk, Matrix.mulVec_zero])
      rw [this]; exact zero_mem _
    · have hpos : (0 : ℝ) < ‖ι μ‖ ^ 2 := pow_pos (norm_pos_iff.2 ((map_ne_zero ι).2 hμ)) 2
      have hc : ‖ι μ‖ ^ 2 = (q : ℝ) ^ Real.logb q (‖ι μ‖ ^ 2) := (Real.rpow_logb hqr hq1 hpos).symm
      refine le_trans ?_ (le_iSup (fun r => grS ι q Φ r) (Real.logb q (‖ι μ‖ ^ 2)))
      exact le_iSup₂ (f := fun (β : Ql p) (_ : ‖ι β‖ ^ 2 = (q : ℝ) ^ Real.logb q (‖ι μ‖ ^ 2)) =>
        Module.End.maxGenEigenspace (Matrix.toLin' Φ) β) μ hc
  rw [Module.End.iSup_maxGenEigenspace_eq_top] at hle
  exact hle Submodule.mem_top

theorem zero_of (ι : Ql p ≃+* ℂ) (q : ℕ) (Φ T : Matrix (Fin d) (Fin d) (Ql p))
    (h : ∀ r, ∀ v ∈ grS ι q Φ r, T *ᵥ v = 0) (hs : ∀ v, v ∈ ⨆ r, grS ι q Φ r) : T = 0 := by
  have hv : ∀ v, T *ᵥ v = 0 := fun v =>
    Submodule.iSup_induction (grS ι q Φ) (motive := fun v => T *ᵥ v = 0) (hs v) (fun r w hw => h r w hw)
      (by simp) (fun x y hx hy => by rw [Matrix.mulVec_add, hx, hy, add_zero])
  ext i j
  have := congrFun (hv (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using this

theorem grade_mem (ι : Ql p ≃+* ℂ) (q : ℕ) (hq : 1 < q) (Φ : Matrix (Fin d) (Fin d) (Ql p)) (r : ℝ)
    (h : grS ι q Φ r ≠ ⊥) :
    r ∈ (Φ.charpoly.roots.toFinset.image fun μ => Real.logb q (‖ι μ‖ ^ 2)) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq1 : (q : ℝ) ≠ 1 := by exact_mod_cast (show q ≠ 1 by omega)
  by_contra hr
  apply h
  refine iSup₂_eq_bot.2 fun μ hμ => ?_
  by_contra hne
  obtain ⟨v, hv, hv0⟩ := Submodule.ne_bot_iff _ |>.1 hne
  obtain ⟨k, hk⟩ := (mem_gen Φ μ v).1 hv
  have hdet : ((Φ - μ • 1) ^ k).det = 0 := Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv0, hk⟩
  rw [Matrix.det_pow] at hdet
  have hd : (Φ - μ • 1).det = 0 := by
    rcases k with _ | k
    · simp at hk; exact absurd hk hv0
    · exact (pow_eq_zero_iff (Nat.succ_ne_zero k)).1 hdet
  apply hr
  refine Finset.mem_image.2 ⟨μ, ?_, ?_⟩
  · rw [Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic Φ).ne_zero, Polynomial.IsRoot,
      Matrix.eval_charpoly]
    have : Matrix.scalar (Fin d) μ - Φ = -(Φ - μ • 1) := by
      rw [neg_sub, Matrix.smul_one_eq_diagonal]; rfl
    rw [this, Matrix.det_neg, hd, mul_zero]
  · rw [hμ, Real.logb_rpow hqr hq1]

theorem bot_bound (ι : Ql p ≃+* ℂ) (q : ℕ) (hq : 1 < q) (Φ : Matrix (Fin d) (Fin d) (Ql p)) (c : ℝ) :
    ∃ L : ℤ, ∀ j : ℤ, j < L → grS ι q Φ (c + j) = ⊥ := by
  set S := Φ.charpoly.roots.toFinset.image fun μ => Real.logb q (‖ι μ‖ ^ 2)
  have hfin : {j : ℤ | grS ι q Φ (c + j) ≠ ⊥}.Finite := by
    refine (S.finite_toSet.preimage (f := fun j : ℤ => c + (j : ℝ)) ?_).subset fun j hj => ?_
    · intro a _ b _ hab
      have : (a : ℝ) = b := add_left_cancel hab
      exact_mod_cast this
    · exact grade_mem ι q hq Φ _ hj
  obtain ⟨L, hL⟩ := hfin.bddBelow
  refine ⟨L, fun j hj => ?_⟩
  by_contra hne
  exact absurd (hL hne) (not_le.2 hj)

end GradeCommutingOperators
end DeRhamReciprocity.F
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity.F
namespace PureMonodromyInduction
open AutomorphyLiftingStatement PureMonodromyGeneric GradedGeneralizedEigenspace GradeCommutingOperators
variable {p : ℕ} [Fact p.Prime] {d : ℕ}

theorem step (ι : Ql p ≃+* ℂ) (q : ℕ) (hq : 1 < q) (c : ℝ) (Φ Nm T : Matrix (Fin d) (Fin d) (Ql p))
    (hN : Φ * Nm = (q : Ql p) • (Nm * Φ)) (hT : T * Φ = (q : Ql p) • (Φ * T)) (hTN : T * Nm = Nm * T)
    (hP : IsMonodromyPure ι q c Φ Nm) (j : ℤ) (ih : ∀ j' : ℤ, j' < j → ∀ v ∈ grS ι q Φ (c + j'), T *ᵥ v = 0)
    (v : Fin d → Ql p) (hv : v ∈ grS ι q Φ (c + j)) : T *ᵥ v = 0 := by
  have hcomm : ∀ i : ℕ, T * Nm ^ i = Nm ^ i * T := fun i => (Commute.pow_right hTN i).eq
  rcases le_or_gt j 0 with hj | hj
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = -(k : ℤ) := ⟨j.natAbs, by omega⟩
    have hw := n_pow_shift ι q hq Φ Nm hN _ v hv (k + 1)
    have hw' : (Nm ^ (k + 1)) *ᵥ v ∈ grS ι q Φ (c + ((k + 2 : ℕ) : ℝ)) := by
      rwa [show c + ((-(k : ℤ) : ℤ) : ℝ) + 2 * ((k + 1 : ℕ) : ℝ) = c + ((k + 2 : ℕ) : ℝ) by push_cast; ring] at hw
    obtain ⟨z, hz, hzw⟩ := (hP.2 (k + 2)).surjOn hw'
    have hzw' : (Nm ^ (k + 2)) *ᵥ z = (Nm ^ (k + 1)) *ᵥ v := hzw
    have hz' : z ∈ grS ι q Φ (c + ((-(k : ℤ) - 2 : ℤ) : ℝ)) := by
      rwa [show c - ((k + 2 : ℕ) : ℝ) = c + ((-(k : ℤ) - 2 : ℤ) : ℝ) by push_cast; ring] at hz
    have hTz : T *ᵥ z = 0 := ih _ (by omega) z hz'
    have hNz : Nm *ᵥ z ∈ grS ι q Φ (c + ((-(k : ℤ) : ℤ) : ℝ)) := by
      have := n_shift ι q hq Φ Nm hN _ z hz'
      rwa [show c + ((-(k : ℤ) - 2 : ℤ) : ℝ) + 2 = c + ((-(k : ℤ) : ℤ) : ℝ) by push_cast; ring] at this
    obtain ⟨x, hx⟩ : ∃ x, x = v - Nm *ᵥ z := ⟨_, rfl⟩
    have hxmem : x ∈ grS ι q Φ (c + ((-(k : ℤ) : ℤ) : ℝ)) := hx ▸ Submodule.sub_mem _ hv hNz
    have hpow : Nm ^ (k + 1) * Nm = Nm ^ (k + 2) := by rw [← pow_succ]
    have hNx : (Nm ^ (k + 1)) *ᵥ x = 0 := by
      rw [hx, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hpow, hzw', sub_self]
    have hTx' : T *ᵥ x ∈ grS ι q Φ (c - ((k + 2 : ℕ) : ℝ)) := by
      have := t_shift ι q hq Φ T hT _ x hxmem
      rwa [show c + ((-(k : ℤ) : ℤ) : ℝ) + -2 = c - ((k + 2 : ℕ) : ℝ) by push_cast; ring] at this
    have hTx : T *ᵥ x = 0 := by
      have h0 : (0 : Fin d → Ql p) ∈ grS ι q Φ (c - ((k + 2 : ℕ) : ℝ)) := zero_mem _
      apply (hP.2 (k + 2)).injOn hTx' h0
      show (Nm ^ (k + 2)) *ᵥ (T *ᵥ x) = (Nm ^ (k + 2)) *ᵥ 0
      rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← hcomm (k + 2), ← Matrix.mulVec_mulVec,
        show Nm ^ (k + 2) = Nm * Nm ^ (k + 1) from pow_succ' Nm (k + 1), ← Matrix.mulVec_mulVec, hNx,
        Matrix.mulVec_zero, Matrix.mulVec_zero]
    have hvx : v = x + Nm *ᵥ z := by rw [hx, sub_add_cancel]
    rw [hvx, Matrix.mulVec_add, hTx, zero_add, Matrix.mulVec_mulVec, hTN, ← Matrix.mulVec_mulVec, hTz,
      Matrix.mulVec_zero]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = (k : ℤ) := ⟨j.toNat, by omega⟩
    have hv' : v ∈ grS ι q Φ (c + ((k : ℕ) : ℝ)) := by
      rwa [show c + (((k : ℕ) : ℤ) : ℝ) = c + ((k : ℕ) : ℝ) by push_cast; ring] at hv
    obtain ⟨u, hu, rfl⟩ := (hP.2 k).surjOn hv'
    have hu' : u ∈ grS ι q Φ (c + ((-(k : ℤ) : ℤ) : ℝ)) := by
      rwa [show c - ((k : ℕ) : ℝ) = c + ((-(k : ℤ) : ℤ) : ℝ) by push_cast; ring] at hu
    have hTu := ih (-(k : ℤ)) (by omega) u hu'
    show T *ᵥ ((Nm ^ k) *ᵥ u) = 0
    rw [Matrix.mulVec_mulVec, hcomm k, ← Matrix.mulVec_mulVec, hTu, Matrix.mulVec_zero]

theorem ind (ι : Ql p ≃+* ℂ) (q : ℕ) (hq : 1 < q) (c : ℝ) (Φ Nm T : Matrix (Fin d) (Fin d) (Ql p))
    (hN : Φ * Nm = (q : Ql p) • (Nm * Φ)) (hT : T * Φ = (q : Ql p) • (Φ * T)) (hTN : T * Nm = Nm * T)
    (hP : IsMonodromyPure ι q c Φ Nm) (L : ℤ) (hL : ∀ j : ℤ, j < L → grS ι q Φ (c + j) = ⊥) (n : ℕ) :
    ∀ j : ℤ, j < L + n → ∀ v ∈ grS ι q Φ (c + j), T *ᵥ v = 0 := by
  induction n with
  | zero =>
    intro j hj v hv
    rw [hL j (by simpa using hj)] at hv
    rw [(Submodule.mem_bot _).1 hv, Matrix.mulVec_zero]
  | succ n ih =>
    intro j hj v hv
    exact step ι q hq c Φ Nm T hN hT hTN hP j (fun j' hj' => ih j' (by push_cast at hj; omega)) v hv

end PureMonodromyInduction

theorem PureMonodromyGeneric.pureLoweringOperatorVanishes_holds : PureMonodromyGeneric.PureLoweringOperatorVanishes := by
  intro p _ ι d q c Φ Nm T hq hΦ hN hT hTN hP
  obtain ⟨L, hL⟩ := GradeCommutingOperators.bot_bound ι q hq Φ c
  refine GradeCommutingOperators.zero_of ι q Φ T (fun r v hv => ?_) (GradeCommutingOperators.span_all ι q hq Φ hΦ)
  by_cases hr : PureMonodromyGeneric.grS ι q Φ r = ⊥
  · rw [hr] at hv
    rw [(Submodule.mem_bot _).1 hv, Matrix.mulVec_zero]
  · obtain ⟨j, rfl⟩ := hP.1 r hr
    exact PureMonodromyInduction.ind ι q hq c Φ Nm T hN hT hTN hP L hL (j - L + 1).toNat j (by omega) v hv

end DeRhamReciprocity.F
end
end
section

namespace DeRhamReciprocity.F

theorem genericityFromPurity_of_galPure (h : PureMonodromyGeneric.GalPure) : GenericityFromPurity := PureMonodromyGeneric.genericityFromPurity_of PureMonodromyGeneric.pureLoweringOperatorVanishes_holds h

end DeRhamReciprocity.F

end
