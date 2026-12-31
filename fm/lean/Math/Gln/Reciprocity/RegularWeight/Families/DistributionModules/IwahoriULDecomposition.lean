import Gln.Reciprocity.RegularWeight.LinearAlgebra.LUDecomposition.IwahoriLocalRing
import Gln.Reciprocity.RegularWeight.Families.DistributionModules.TorusConjugation
section

noncomputable section
namespace PhiModuleTheory.IwahoriULDecomposition
open ChangeOfWeight PhiModuleTheory.WeightedDegreeMembership PhiModuleTheory.WeightBoundEstimates ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.GoodLowerTriangular

theorem exists_ul_decomposition_iwahori {O : Type} [CommRing O] [IsLocalRing O] {m : ℕ} {ϖ : O}
    (hϖ : ϖ ∈ IsLocalRing.maximalIdeal O) {γ n₀ : Matrix (Fin m) (Fin m) O} (hγ : IsUnit γ.det)
    (hγb : ∀ i j, j < i → γ i j ∈ Ideal.span {ϖ}) (hn : n₀.IsUpperTriangular) (hn1 : ∀ i, n₀ i i = 1) :
    ∃ n₁ b₀ : Matrix (Fin m) (Fin m) O, n₁.IsUpperTriangular ∧ (∀ i, n₁ i i = 1) ∧
      b₀.IsLowerTriangular ∧ (∀ i, IsUnit (b₀ i i)) ∧ (∀ i j, j < i → b₀ i j ∈ Ideal.span {ϖ}) ∧
      γ * n₀ = n₁ * b₀ := by
  have hnu : ¬ IsUnit ϖ := (IsLocalRing.mem_maximalIdeal ϖ).mp hϖ
  obtain ⟨L, U, hL, hL0, hLb, hU, he⟩ := iwahori_LU hnu (isUni_antiTranspose (⟨hn, hn1⟩ : IsUni n₀))
    (by rw [det_antiTranspose]; exact hγ) (belowIn_antiTranspose (show BelowIn γ ϖ from hγb))
  have hU' := isUni_antiTranspose hU
  refine ⟨antiTranspose₂ U, antiTranspose₂ L, hU'.1, hU'.2, antiTranspose_isLowerTriangular hL, fun i => by rw [antiTranspose_apply]; exact hL0 _,
    belowIn_antiTranspose hLb, ?_⟩
  rw [← antiTranspose_mul₂, ← he, ← antiTranspose_mul₂, antiTranspose_antiTranspose]

section
variable {O : Type} [CommRing O] {m : ℕ}

def upperVariable (k j : Fin m) : MvPowerSeries (PositiveRoot m) O :=
  if h : k < j then MvPowerSeries.X ⟨(k, j), h⟩ else 0

theorem uSeq (ϖ : O) (s : ℕ) (k j : Fin m) :
    uS ϖ s (fun α => (MvPowerSeries.X α : MvPowerSeries (PositiveRoot m) O)) k j =
      if k = j then 1 else MvPowerSeries.C (ϖ ^ (s * ((j : ℕ) - k))) * upperVariable k j := by
  unfold uS upperVariable
  split_ifs <;> simp [MvPowerSeries.c_eq_algebraMap]

theorem varWt (ϖ : O) (c : ℕ) (k j : Fin m) :
    HasWeightedBound ϖ (fun a : PositiveRoot m => c * PositiveRoot.ht a) (c * ((j : ℕ) - k)) (upperVariable k j) := by
  unfold upperVariable
  split_ifs with h
  · exact weightBound_X ϖ (fun a : PositiveRoot m => c * PositiveRoot.ht a) ⟨(k, j), h⟩
  · exact weightBound_zero _ _ _

theorem varWt1 (ϖ : O) (k j : Fin m) : HasWeightedBound ϖ PositiveRoot.ht ((j : ℕ) - k) (upperVariable k j) := by
  simpa using varWt ϖ 1 k j

theorem varCc (k j : Fin m) : MvPowerSeries.constantCoeff (upperVariable k j : MvPowerSeries (PositiveRoot m) O) = 0 := by
  unfold upperVariable; split_ifs <;> simp

theorem weightBound_C_pow_mul {ι : Type} {ϖ : O} {w : ι → ℕ} {b c k : ℕ} {g : MvPowerSeries ι O} (hg : HasWeightedBound ϖ w b g)
    (h : b ≤ c + k) : HasWeightedBound ϖ w c (MvPowerSeries.C (ϖ ^ k) * g) := by
  simpa using keyEst (weightBound_C ϖ w 0 1) hg (by omega)

theorem weightBound_unipotent_entry (ϖ : O) {s : ℕ} (hs : 1 ≤ s) (k j : Fin m) :
    HasWeightedBound ϖ PositiveRoot.ht 0 (uS ϖ s (fun α => (MvPowerSeries.X α : MvPowerSeries (PositiveRoot m) O)) k j) ∧
    HasWeightedBound ϖ (fun a : PositiveRoot m => s * PositiveRoot.ht a) 0
      (uS ϖ s (fun α => (MvPowerSeries.X α : MvPowerSeries (PositiveRoot m) O)) k j) := by
  rw [uSeq]
  split_ifs
  · exact ⟨by simpa using weightBound_C ϖ PositiveRoot.ht 0 (1 : O), by simpa using weightBound_C ϖ (fun a : PositiveRoot m => s * PositiveRoot.ht a) 0 (1 : O)⟩
  · refine ⟨weightBound_C_pow_mul (varWt1 ϖ k j) ?_, weightBound_C_pow_mul (varWt ϖ s k j) (by omega)⟩
    have : (j : ℕ) - k ≤ s * ((j : ℕ) - k) := Nat.le_mul_of_pos_left _ hs
    omega

end

end PhiModuleTheory.IwahoriULDecomposition
end
end
section

noncomputable section
namespace PhiModuleTheory.CoordinateTermCoefficients
open ChangeOfWeight PhiModuleTheory.WeightedDegreeMembership PhiModuleTheory.WeightBoundEstimates PhiModuleTheory.MatrixClassSchur PhiModuleTheory.IwahoriULDecomposition

variable {O : Type} [CommRing O] {m : ℕ}

def iwahoriUpperWitnessTerm (ϖ : O) (s : ℕ) (b₀ : Matrix (Fin m) (Fin m) O) (i j k : Fin m) : MvPowerSeries (PositiveRoot m) O :=
  if k ≤ i ∧ k < j then MvPowerSeries.C (ϖ ^ (s * ((i : ℕ) - k))) * (MvPowerSeries.C (b₀ i k) * upperVariable k j) else 0

theorem termUp (ϖ : O) (s : ℕ) {b₀ : Matrix (Fin m) (Fin m) O} (hb : b₀.IsLowerTriangular) {i j : Fin m}
    (hij : i < j) (k : Fin m) :
    MvPowerSeries.C (b₀ i k) * uS ϖ s (fun α => (MvPowerSeries.X α : MvPowerSeries (PositiveRoot m) O)) k j =
      MvPowerSeries.C (ϖ ^ (s * ((j : ℕ) - i))) * iwahoriUpperWitnessTerm ϖ s b₀ i j k := by
  rw [uSeq, iwahoriUpperWitnessTerm]
  by_cases hk : k ≤ i
  · have hkj : k < j := lt_of_le_of_lt hk hij
    rw [if_neg hkj.ne, if_pos ⟨hk, hkj⟩]
    have h1 : (k : ℕ) ≤ i := hk
    have h2 : (i : ℕ) < j := hij
    have he : s * ((j : ℕ) - k) = s * ((j : ℕ) - i) + s * ((i : ℕ) - k) := by
      rw [← mul_add]; congr 1; omega
    rw [he, pow_add, map_mul]; ring
  · have h0 : b₀ i k = 0 := hb (lt_of_not_ge hk)
    rw [h0, if_neg (show ¬(k ≤ i ∧ k < j) from fun h => hk h.1)]; simp

theorem termDiag (ϖ : O) (s : ℕ) {b₀ : Matrix (Fin m) (Fin m) O} (hb : b₀.IsLowerTriangular) (i k : Fin m) :
    MvPowerSeries.C (b₀ i k) * uS ϖ s (fun α => (MvPowerSeries.X α : MvPowerSeries (PositiveRoot m) O)) k i =
      (if k = i then MvPowerSeries.C (b₀ i i) else 0) + iwahoriUpperWitnessTerm ϖ s b₀ i i k := by
  rw [uSeq, iwahoriUpperWitnessTerm]
  rcases lt_trichotomy k i with h | h | h
  · rw [if_neg h.ne, if_neg h.ne, if_pos ⟨h.le, h⟩]; ring
  · subst h; simp
  · have h0 : b₀ i k = 0 := hb h
    rw [h0, if_neg h.ne', if_neg h.ne', if_neg (show ¬(k ≤ i ∧ k < i) from fun hh => not_le.mpr h hh.1)]; simp

theorem termWt (ϖ : O) {s : ℕ} (hs : 1 ≤ s) (b₀ : Matrix (Fin m) (Fin m) O) {i j : Fin m} (hij : i ≤ j)
    (k : Fin m) : HasWeightedBound ϖ PositiveRoot.ht ((j : ℕ) - i) (iwahoriUpperWitnessTerm ϖ s b₀ i j k) := by
  rw [iwahoriUpperWitnessTerm]
  split_ifs with h
  · refine keyEst (weightBound_C ϖ PositiveRoot.ht 0 _) (varWt1 ϖ k j) ?_
    have h1 : (k : ℕ) ≤ i := h.1
    have h2 : (i : ℕ) ≤ j := hij
    have h3 : (i : ℕ) - k ≤ s * ((i : ℕ) - k) := Nat.le_mul_of_pos_left _ hs
    omega
  · exact weightBound_zero _ _ _

theorem termCc (ϖ : O) (s : ℕ) (b₀ : Matrix (Fin m) (Fin m) O) (i j k : Fin m) :
    MvPowerSeries.constantCoeff (iwahoriUpperWitnessTerm ϖ s b₀ i j k) = 0 := by
  rw [iwahoriUpperWitnessTerm]; split_ifs <;> simp [varCc]

theorem termCoef (ϖ : O) (s : ℕ) (b₀ : Matrix (Fin m) (Fin m) O) (i k : Fin m) :
    ∀ l, MvPowerSeries.coeff l (iwahoriUpperWitnessTerm ϖ s b₀ i i k) ∈ Ideal.span {ϖ ^ s} := by
  rw [iwahoriUpperWitnessTerm]
  split_ifs with h
  · have h1 : (k : ℕ) < i := h.2
    exact coeff_C_mul_mem₂ (powMem (by omega)) _
  · exact coefZero _

theorem clsInit (ϖ : O) {s : ℕ} (hs : 1 ≤ s) {b₀ : Matrix (Fin m) (Fin m) O} (hb : b₀.IsLowerTriangular)
    (hbd : ∀ i, IsUnit (b₀ i i)) :
    InCls ϖ PositiveRoot.ht s (b₀.map MvPowerSeries.C * uS ϖ s (fun α => (MvPowerSeries.X α : MvPowerSeries (PositiveRoot m) O))) := by
  refine ⟨fun i j => ∑ k, iwahoriUpperWitnessTerm ϖ s b₀ i j k, fun i => (hbd i).unit, fun i j => ?_⟩
  simp only [Matrix.mul_apply, Matrix.map_apply]
  refine ⟨fun hij => ⟨?_, weightBound_sum _ _ fun k _ => termWt ϖ hs b₀ hij.le k, by simp [map_sum, termCc]⟩,
    fun hij => ?_, fun _ => ?_, ?_⟩
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => termUp ϖ s hb hij k
  · subst hij
    refine ⟨?_, by simpa using weightBound_sum _ _ fun k _ => termWt ϖ hs b₀ (le_refl i) k,
      by simp [map_sum, termCc], coefSum _ _ fun k _ => termCoef ϖ s b₀ i k⟩
    rw [Finset.sum_congr rfl fun k _ => termDiag ϖ s hb i k, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  · exact weightBound_mono (Nat.zero_le _) (weightBound_sum _ _ fun k _ => weightBound_mul_of_bound_zero (weightBound_C _ _ _ _) (weightBound_unipotent_entry ϖ hs k j).1)
  · exact weightBound_sum _ _ fun k _ => weightBound_mul_of_bound_zero (weightBound_C _ _ _ _) (weightBound_unipotent_entry ϖ hs k j).2

end PhiModuleTheory.CoordinateTermCoefficients
end
end
section

noncomputable section
namespace PhiModuleTheory.IwahoriCoordinateMatrix
open ChangeOfWeight PhiModuleTheory.MatrixClassSchur PhiModuleTheory.UnitriangularExtension PhiModuleTheory.WeightBoundDecomposition PhiModuleTheory.IwahoriULDecomposition PhiModuleTheory.CoordinateTermCoefficients

theorem weightedDegree_const_mul {ι : Type} (c : ℕ) (w : ι → ℕ) (j : ι →₀ ℕ) : weightedDegree (fun a => c * w a) j = c * weightedDegree w j := by
  unfold weightedDegree; rw [Finsupp.mul_sum]; simp [mul_assoc]

theorem upEq {O : Type} [CommRing O] {m : ℕ} (ϖ : O) (s : ℕ) (Z : Fin m → Fin m → MvPowerSeries (PositiveRoot m) O) :
    uS ϖ s (fun α => MvPowerSeries.C 0 + Z α.1.1 α.1.2) = UpMat ϖ s Z := by
  refine Matrix.ext fun i j => ?_
  unfold uS UpMat
  split_ifs <;> simp [MvPowerSeries.c_eq_algebraMap]

theorem claimMat : ChangeOfWeight.T.ClaimMat := by
  intro O _ _ m ϖ s hA hϖ hs γ n₀ hγ hγb hn hn1
  obtain ⟨n₁, b₀, hn₁, hn₁1, hb, hbd, -, he⟩ := exists_ul_decomposition_iwahori hϖ hγ hγb hn hn1
  obtain ⟨Z, b, u, v, hZ, hbl, hbb, hv, hX⟩ := decomp (ι := PositiveRoot m) (w := PositiveRoot.ht) hA hs m _ (clsInit ϖ hs hb hbd)
  refine ⟨n₁, fun _ => 0, fun α => Z α.1.1 α.1.2, b, u, v, hn₁, hn₁1, fun α => hZ _ _ α.2, hbl, hbb,
    fun i => ⟨(hv i).1, fun j => ?_⟩, ?_⟩
  · have := (hv i).2 j
    rwa [weightedDegree_const_mul, Nat.sub_zero] at this
  · rw [← Matrix.map_mul, he, Matrix.map_mul, Matrix.mul_assoc, hX, upEq, Matrix.mul_assoc]

end PhiModuleTheory.IwahoriCoordinateMatrix

namespace ChangeOfWeight

theorem claimMatHolds : ChangeOfWeight.T.ClaimMat := PhiModuleTheory.IwahoriCoordinateMatrix.claimMat

theorem claimTHolds : ChangeOfWeight.T.ClaimT := PhiModuleTheory.TorusConjugation.claimT

end ChangeOfWeight
end
end
