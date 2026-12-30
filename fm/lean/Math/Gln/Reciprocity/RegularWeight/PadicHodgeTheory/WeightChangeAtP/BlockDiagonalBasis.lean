import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RefinementsAtP.LocalDataOverP
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.UnramifiedWeilDeligne
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.LefschetzShift
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.CrystallineCase
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.ResidueDegreeElements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.WeilDeligneStructure
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.NormalisedFrobeniusValue
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.ConjugateEmbeddings
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.PeriodMatrixLaws
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.BlockCompoundMatrix
section

open scoped TensorProduct Matrix Classical
open PadicHodge PadicHodge.W PhiModuleTheory.X.SemistablePolynomialExtension SemistableCompatibility.LocalCharacterContinuity

namespace SemistableCompatibility.OrderedBlockDiagonal
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n₀ m n : ℕ}

def bd {R : Type} [Zero R] (E : (Σ _ : Fin n₀, Fin m) ≃ Fin n) (M : Fin n₀ → Matrix (Fin m) (Fin m) R) :
    Matrix (Fin n) (Fin n) R :=
  (Matrix.blockDiagonal' M).submatrix E.symm E.symm

theorem bd_mul {R : Type} [CommRing R] (E : (Σ _ : Fin n₀, Fin m) ≃ Fin n) (M M' : Fin n₀ → Matrix (Fin m) (Fin m) R) :
    bd E M * bd E M' = bd E fun a => M a * M' a := by
  rw [bd, bd, bd, Matrix.submatrix_mul_equiv, Matrix.blockDiagonal'_mul]

theorem bd_one {R : Type} [CommRing R] (E : (Σ _ : Fin n₀, Fin m) ≃ Fin n) :
    bd E (fun _ => (1 : Matrix (Fin m) (Fin m) R)) = 1 := by
  have e : (fun _ : Fin n₀ => (1 : Matrix (Fin m) (Fin m) R)) = 1 := rfl
  rw [bd, e, Matrix.blockDiagonal'_one, Matrix.submatrix_one_equiv]

theorem bd_map {R S : Type} [Zero R] [Zero S] (E : (Σ _ : Fin n₀, Fin m) ≃ Fin n) (M : Fin n₀ → Matrix (Fin m) (Fin m) R)
    (F : R → S) (hF : F 0 = 0) : (bd E M).map F = bd E fun a => (M a).map F := by
  rw [bd, bd, ← Matrix.submatrix_map, Matrix.blockDiagonal'_map _ _ hF]

def OrderBasisEquiv (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m) : (Σ _ : Fin n₀, Fin m) ≃ Fin (n₀ * m) :=
  ((Equiv.sigmaEquivProd (Fin n₀) (Fin m)).trans finProdFinEquiv).trans (o.trans finProdFinEquiv).symm

theorem Eo_symm_apply_eq_mk (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m) (l : Fin (n₀ * m)) : (OrderBasisEquiv o).symm l = ⟨(o l).1, (o l).2⟩ := by
  simp [OrderBasisEquiv]

theorem sumCharTensorOrdered_val (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m) (χ : Fin n₀ → Γ p → (Qp p)ˣ) (C : Fin n₀ → LRep p m) (g : Γ p) :
    (sumCharTensorOrdered o χ C g).val = bd (OrderBasisEquiv o) fun a => (χ a g : Qp p) • (C a g).val := by
  ext i j
  simp [sumCharTensorOrdered, sumCharTensor, bd, OrderBasisEquiv, Matrix.blockDiagonal'_apply, Matrix.smul_eq_diagonal_mul]

end
end SemistableCompatibility.OrderedBlockDiagonal
end
section

open scoped TensorProduct Matrix Classical
open PadicHodge PadicHodge.W PhiModuleTheory.X.SemistablePolynomialExtension SemistableCompatibility.LocalCharacterContinuity SemistableCompatibility.OrderedBlockDiagonal

namespace SemistableCompatibility.BlockDiagonalWeilDeligne
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n₀ m n : ℕ}

abbrev SemistablePeriodTensor (p : ℕ) [Fact p.Prime] : Type := Qp p ⊗[ℤ_[p]] Bst p

theorem matrix_map_smul_ringHom₄ {T S : Type} [CommRing T] [CommRing S] (F : T →+* S) (c : T) (M : Matrix (Fin m) (Fin m) T) :
    (c • M).map F = F c • M.map F := by
  ext i j; simp

theorem map_NS_baseChange_inS_smul (c : Qp p ⊗[ℤ_[p]] Bcris p) (M : Matrix (Fin m) (Fin m) (SemistablePeriodTensor p)) :
    (inS c • M).map (BstMonodromy.baseChange (Qp p)) = inS c • M.map (BstMonodromy.baseChange (Qp p)) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  rw [SemistableCompatibility.MonodromyLeibnizDual.monodromy_baseChange_leibniz₂, monodromy_crisToSt_eq_zero, zero_mul, zero_add]

theorem smm {T : Type} [CommRing T] (a b : T) (A B : Matrix (Fin m) (Fin m) T) :
    (a • A) * (b • B) = (a * b) • (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem sma {T : Type} [CommRing T] (a : T) (A B : Matrix (Fin m) (Fin m) T) : a • (A * B) = (a • A) * B := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

def wb (u v : Qp p ⊗[ℤ_[p]] Bcris p) (huv : u * v = 1) (W : GL (Fin m) (SemistablePeriodTensor p)) : GL (Fin m) (SemistablePeriodTensor p) :=
  ⟨inS u • W.val, inS v • W⁻¹.val,
    by rw [smm, Units.mul_inv W, ← map_mul, huv, map_one, one_smul],
    by rw [smm, Units.inv_mul W, ← map_mul, mul_comm, huv, map_one, one_smul]⟩

def bdG {R : Type} [CommRing R] (E : (Σ _ : Fin n₀, Fin m) ≃ Fin n) (Wb : Fin n₀ → GL (Fin m) R) : GL (Fin n) R :=
  ⟨bd E fun a => (Wb a).val, bd E fun a => (Wb a)⁻¹.val,
    by rw [bd_mul, ← bd_one E]; congr 1; funext a; exact Units.mul_inv (Wb a),
    by rw [bd_mul, ← bd_one E]; congr 1; funext a; exact Units.inv_mul (Wb a)⟩

end
end SemistableCompatibility.BlockDiagonalWeilDeligne

namespace SemistableCompatibility.BlockDiagonalWeilDeligne
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n₀ m n : ℕ}
open scoped TensorProduct Matrix Classical
open PadicHodge PadicHodge.W PhiModuleTheory.X.SemistablePolynomialExtension SemistableCompatibility.LocalCharacterContinuity SemistableCompatibility.OrderedBlockDiagonal

theorem wd_bd {H H' : Subgroup (Γ p)} {f : ℕ} {χ : Fin n₀ → Γ p → (Qp p)ˣ} {b : Fin n₀ → Qp p}
    {e : Fin n₀ → Γ p → ℤ} {C : Fin n₀ → LRep p m} {r : Fin n₀ → Γ p → Matrix (Fin m) (Fin m) (Qp p)}
    {N : Fin n₀ → Matrix (Fin m) (Fin m) (Qp p)} (E : (Σ _ : Fin n₀, Fin m) ≃ Fin n) {ρ : LRep p n}
    (hle : H' ≤ H) (ho : IsOpen (H' : Set (Γ p))) (hf : PeriodModule.RDx H' f) (hχ : ∀ a, IsIntegralCrystallineCharacter H (χ a) (b a) (e a))
    (hW : ∀ a, IsWeilDeligneRepOf H' (C a) (r a) (N a))
    (hρ : ∀ g ∈ H', (ρ g).val = bd E fun a => (χ a g : Qp p) • (C a g).val) :
    IsWeilDeligneRepOf H' ρ (fun g => bd E fun a => b a ^ dz g • r a g) (bd E N) := by
  choose u v huv hinv hfr using fun a => chr_data (hχ a) hle ho hf
  have hrep : ∀ a, IsRepL H' (C a) := fun a => (hW a).1
  choose Ha Wa hHo hHle hWi hWn hWf using fun a => (hW a).2
  have hb : ∀ a, b a ≠ 0 := fun a => (hχ a).2.2.1
  have hcm := fun a => chr_mul (hχ a).1.1
  have hcc := fun a => chr_cont (hχ a).1.1
  have hHo' : IsOpen ((H' ⊓ ⨅ a, Ha a : Subgroup (Γ p)) : Set (Γ p)) := by
    rw [Subgroup.coe_inf, Subgroup.coe_iInf]; exact ho.inter (isOpen_iInter_of_finite hHo)
  have hact : ∀ g ∈ H', act σS ρ g (bdG E fun a => wb (u a) (v a) (huv a) (Wa a)).val =
      bd E fun a => inS (u a) • act σS (C a) g (Wa a).val := by
    intro g hg
    change (ρ g).val.map _ * (bd E fun a => inS (u a) • (Wa a).val).map _ = _
    rw [hρ g hg, bd_map _ _ _ (map_zero _), bd_map _ _ _ (map_zero _), bd_mul]
    congr 1; funext a
    rw [matrix_map_smul_ringHom₄ (algebraMap (Qp p) (SemistablePeriodTensor p)), show (inS (u a) • (Wa a).val).map (algClosureTensorMap (σS g)) =
      algClosureTensorMap (σS g) (inS (u a)) • (Wa a).val.map (algClosureTensorMap (σS g)) from matrix_map_smul_ringHom₄ (algClosureTensorMap (σS g)).toRingHom _ _, smm, act]
    congr 1
    change algebraMap (Qp p) (SemistablePeriodTensor p) _ * algClosureTensorMap (σS g) (inS (u a)) = inS (u a)
    rw [← inS_tmap_galois, ← AlgHom.commutes inS, ← map_mul, hinv a g hg]
  refine ⟨⟨ho, fun x hx y hy => Units.ext ?_, ?_⟩, H' ⊓ ⨅ a, Ha a, bdG E fun a => wb (u a) (v a) (huv a) (Wa a),
    hHo', inf_le_left, fun g hg => ?_, ?_, fun g hg a' b' hd => ?_⟩
  · rw [Units.val_mul, hρ _ (H'.mul_mem hx hy), hρ x hx, hρ y hy, bd_mul]
    congr 1; funext a
    rw [hcm a x (hle hx) y (hle hy), (hrep a).2.1 x hx y hy, Units.val_mul, smm]
  · refine ContinuousOn.congr (f := fun g => bd E fun a => (χ a g : Qp p) • (C a g).val) ?_ (fun g hg => hρ g hg)
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    simp only [bd, Matrix.submatrix_apply]
    generalize E.symm i = x
    generalize E.symm j = y
    rcases x with ⟨k, i'⟩
    rcases y with ⟨k', j'⟩
    simp only [Matrix.blockDiagonal'_apply]
    split_ifs with hk
    · subst hk
      simp only [cast_eq, Matrix.smul_apply, smul_eq_mul]
      exact ((hcc k).mono hle).mul (continuousOn_pi.1 (continuousOn_pi.1 (hrep k).2.2 i') j')
    · exact continuousOn_const
  · obtain ⟨hg1, hg2⟩ := Subgroup.mem_inf.1 hg
    rw [hact g hg1]
    change _ = bd E fun a => inS (u a) • (Wa a).val
    congr 1; funext a
    rw [hWi a g (Subgroup.mem_iInf.1 hg2 a)]
  · change (bd E fun a => inS (u a) • (Wa a).val).map _ = (bd E fun a => inS (u a) • (Wa a).val) * (bd E N).map _
    rw [bd_map _ _ _ (map_zero _), bd_map _ _ _ (map_zero _), bd_mul]
    congr 1; funext a
    rw [map_NS_baseChange_inS_smul, hWn a, sma]
  · rw [hact g hg]
    change (bd E _).map _ = (bd E fun a => inS (u a) • (Wa a).val).map _ * (bd E _).map _
    have z : ∀ k, (⇑(algClosureTensorMap (p := p) φS))^[k] (0 : SemistablePeriodTensor p) = 0 := fun k => Function.iterate_fixed (map_zero _) k
    rw [bd_map _ _ _ (z _), bd_map _ _ _ (z _), bd_map _ _ _ (map_zero _), bd_mul]
    congr 1; funext i
    have hit : ∀ k (x : SemistablePeriodTensor p) (M : Matrix (Fin m) (Fin m) (SemistablePeriodTensor p)),
        (x • M).map (⇑(algClosureTensorMap (p := p) φS))^[k] = (⇑(algClosureTensorMap (p := p) φS))^[k] x • M.map (⇑(algClosureTensorMap (p := p) φS))^[k] :=
      fun k x M => by rw [← AlgHom.coe_pow]; exact matrix_map_smul_ringHom₄ ((algClosureTensorMap (p := p) φS) ^ k).toRingHom x M
    simp only [hit]
    rw [hWf i g hg a' b' hd, matrix_map_smul_ringHom₄ (algebraMap (Qp p) (SemistablePeriodTensor p)), ← crisToSt_frobenius_iterate, ← crisToSt_frobenius_iterate,
      frob_z _ (hb i) (hfr i) (DegreeUniquenessResidue.dvd_deg hf hg hd), map_mul, AlgHom.commutes, degree_eq_sub_of_deg hd, smm]

end
end SemistableCompatibility.BlockDiagonalWeilDeligne
end
section

open scoped TensorProduct Matrix Classical
open PadicHodge SemistableCompatibility.LocalCharacterContinuity SemistableCompatibility.OrderedBlockDiagonal SemistableCompatibility.BlockDiagonalWeilDeligne

namespace SemistableCompatibility.TupleWeilDeligne
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ}

theorem bd_diag (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m) (c : Fin n₀ → Qp p) (d : Fin n₀ → Fin m → Qp p) :
    bd (OrderBasisEquiv o) (fun a => c a • Matrix.diagonal (d a)) = Matrix.diagonal fun l => c (o l).1 * d (o l).1 (o l).2 := by
  ext l l'
  simp only [bd, Matrix.submatrix_apply, Eo_symm_apply_eq_mk, Matrix.blockDiagonal'_apply, Matrix.diagonal_apply]
  by_cases h : l = l'
  · subst h; simp
  · rw [if_neg h]
    have h2 : ¬ ((o l).1 = (o l').1 ∧ (o l).2 = (o l').2) := fun ⟨h1, h2⟩ => h (o.injective (Prod.ext h1 h2))
    split_ifs with h1
    · simp only [cast_eq, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
      rw [if_neg fun h3 => h2 ⟨h1, h3⟩, mul_zero]
    · rfl

theorem sumCharTensorOrdered_wd {H H' : Subgroup (Γ p)} {f : ℕ} {C : Fin n₀ → LRep p m} {γ : Fin n₀ → Fin m → Qp p}
    {χ : Fin n₀ → Γ p → (Qp p)ˣ} {b : Fin n₀ → Qp p} {e : Fin n₀ → Γ p → ℤ} (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m)
    {r : Fin n₀ → Γ p → Matrix (Fin m) (Fin m) (Qp p)} {N : Fin n₀ → Matrix (Fin m) (Fin m) (Qp p)}
    {Y : Fin n₀ → GL (Fin m) (Qp p)} (hle : H' ≤ H) (ho : IsOpen (H' : Set (Γ p))) (hf : PeriodModule.RDx H' f)
    (hχ : ∀ a', IsIntegralCrystallineCharacter H (χ a') (b a') (e a')) (hW : ∀ a', IsWeilDeligneRepOf H' (C a') (r a') (N a'))
    (hY : ∀ a', ∀ g ∈ H', Deg g 0 f → (Y a')⁻¹.val * r a' g * (Y a').val = Matrix.diagonal fun j => γ a' j ^ f) :
    ∃ (r₀ : Γ p → Matrix (Fin (n₀ * m)) (Fin (n₀ * m)) (Qp p)) (N₀ : Matrix (Fin (n₀ * m)) (Fin (n₀ * m)) (Qp p))
      (Z : GL (Fin (n₀ * m)) (Qp p)), IsWeilDeligneRepOf H' (sumCharTensorOrdered o χ C) r₀ N₀ ∧
      (∀ g ∈ H', Deg g 0 f → Z⁻¹.val * r₀ g * Z.val = Matrix.diagonal fun l => (b (o l).1 * γ (o l).1 (o l).2) ^ f) ∧
      ∀ l' l, (Z⁻¹.val * N₀ * Z.val) l' l =
        if (o l').1 = (o l).1 then ((Y (o l).1)⁻¹.val * N (o l).1 * (Y (o l).1).val) (o l').2 (o l).2 else 0 := by
  refine ⟨_, _, bdG (OrderBasisEquiv o) Y, wd_bd (OrderBasisEquiv o) hle ho hf hχ hW fun g _ => sumCharTensorOrdered_val o χ C g, fun g hg hd => ?_, fun l' l => ?_⟩
  · change bd (OrderBasisEquiv o) (fun a => (Y a)⁻¹.val) * _ * bd (OrderBasisEquiv o) (fun a => (Y a).val) = _
    rw [bd_mul, bd_mul]
    have e1 : (fun a => (Y a)⁻¹.val * (b a ^ dz g • r a g) * (Y a).val) =
        fun a => b a ^ f • Matrix.diagonal fun j => γ a j ^ f := by
      funext a
      rw [Matrix.mul_smul, Matrix.smul_mul, hY a g hg hd, degree_eq_sub_of_deg hd, Nat.cast_zero, sub_zero, zpow_natCast]
    rw [e1, bd_diag]
    congr 1; funext l; rw [mul_pow]
  · change (bd (OrderBasisEquiv o) (fun a => (Y a)⁻¹.val) * bd (OrderBasisEquiv o) N * bd (OrderBasisEquiv o) (fun a => (Y a).val)) l' l = _
    rw [bd_mul, bd_mul]
    simp only [bd, Matrix.submatrix_apply, Eo_symm_apply_eq_mk, Matrix.blockDiagonal'_apply]
    split_ifs with h
    · simp only [cast_eq]; rw [h]
    · rfl

end
end SemistableCompatibility.TupleWeilDeligne
end
section

open scoped Matrix Classical
open PadicHodge

namespace SemistableCompatibility
namespace TupleSwapPath
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem prod_succ_lt {n : ℕ} (α : Fin n → Qp p) (j : Fin n) :
    (∏ l : Fin n, if l.val < j.val + 1 then α l else 1) = (∏ l : Fin n, if l.val < j.val then α l else 1) * α j := by
  have e : ∀ l : Fin n, (if l.val < j.val + 1 then α l else 1) =
      (if l.val < j.val then α l else 1) * (if l = j then α l else 1) := fun l => by
    by_cases h1 : l = j
    · subst h1; simp
    · have : l.val ≠ j.val := fun h => h1 (Fin.ext h)
      by_cases h2 : l.val < j.val
      · rw [if_pos (by omega), if_pos h2, if_neg h1, mul_one]
      · rw [if_neg (by omega), if_neg h2, if_neg h1, mul_one]
  rw [Finset.prod_congr rfl fun l _ => e l, Finset.prod_mul_distrib, Finset.prod_ite_eq']
  simp

theorem diag_eq {n : ℕ} (α d : Fin n → Qp p) (hd : ∀ j, d j ≠ 0)
    (h : ∀ j : Fin n, (∏ l : Fin n, if l.val < j.castSucc.val then α l else 1) * d j =
      ∏ l : Fin n, if l.val < j.succ.val then α l else 1) : α = d := by
  have key : ∀ k ≤ n, ∀ l : Fin n, l.val < k → α l = d l := by
    intro k
    induction k with
    | zero => intro _ l hl; omega
    | succ k ih =>
      intro hk l hl
      have ih' := ih (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | hl
      · exact ih' l hl
      · have hP : (∏ l' : Fin n, if l'.val < l.val then α l' else 1) ≠ 0 :=
          Finset.prod_ne_zero_iff.2 fun l' _ => by
            split_ifs with h'
            · rw [ih' l' (by omega)]; exact hd l'
            · exact one_ne_zero
        have := h l
        rw [Fin.val_succ, prod_succ_lt, Fin.val_castSucc] at this
        exact (mul_left_cancel₀ hP this).symm
  funext l
  exact key n le_rfl l l.isLt

theorem conj_inv_mul_conj {n : ℕ} (Z Y : GL (Fin n) (Qp p)) (A : Matrix (Fin n) (Fin n) (Qp p)) :
    (Z⁻¹ * Y)⁻¹.val * (Z⁻¹.val * A * Z.val) * (Z⁻¹ * Y).val = Y⁻¹.val * A * Y.val := by
  rw [mul_inv_rev, inv_inv, Units.val_mul, Units.val_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Z.val Z⁻¹.val, Units.mul_inv, Matrix.one_mul, ← Matrix.mul_assoc Z.val Z⁻¹.val,
    Units.mul_inv, Matrix.one_mul]

end
end TupleSwapPath
end SemistableCompatibility

namespace SemistableCompatibility
namespace TupleSwapPath
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open scoped Matrix Classical
open PadicHodge

theorem tupSwp_main {n₀ m : ℕ} : SemistableCompatibility.T.TupleSwapConnected (n₀ := n₀) (m := m) p := by
  intro H H' f C γ blk lev χ b a β o α hle ho hf hf0 hC hχ hG hγ hinj hord hadm
  choose r N Y hW hY hNz using fun a' => (hC a').2
  obtain ⟨r₀, N₀, Z, hWD, hdiag, hNe⟩ := TupleWeilDeligne.sumCharTensorOrdered_wd o hle ho hf hχ hW hY
  obtain ⟨g0, hg0, hd0⟩ := FrobeniusElementResidueDegree.frob_ex ho hf
  have hb : ∀ a', b a' ≠ 0 := fun a' => (hχ a').2.2.1
  set lam : Fin (n₀ * m) → Qp p := fun l => (b (o l).1 * γ (o l).1 (o l).2) ^ f with hlam
  have hlam0 : ∀ l, lam l ≠ 0 := by
    have hunit : IsUnit (r₀ g0) := (wd_str _ _ _ _ _ hWD).2.1 g0 hg0 ⟨0, f, hd0⟩
    have hu : IsUnit (Matrix.diagonal lam) := by
      rw [← hdiag g0 hg0 hd0]; exact ((Z⁻¹).isUnit.mul hunit).mul Z.isUnit
    intro l
    exact (Pi.isUnit_iff.1 (Matrix.isUnit_diagonal.1 hu) l).ne_zero
  have hβ0 : ∀ a' j, β (blk a' j) ≠ 0 := fun a' j h0 => by
    have := hlam0 (o.symm (a', j))
    simp only [hlam, Equiv.apply_symm_apply, hγ, h0, zero_mul, mul_zero] at this
    exact this (zero_pow hf0.ne')
  have hlamf : ∀ x, lam x = (b (o x).1 * (β (blk (o x).1 (o x).2) * (p : Qp p) ^ lev (o x).1 (o x).2)) ^ f :=
    fun x => by simp only [hlam, hγ]
  have hrat : ∀ x y (k0 : ℤ), lam x = (p : Qp p) ^ ((f : ℤ) * k0) * lam y → (o x).1 = (o y).1 ∧
      blk (o x).1 (o x).2 = blk (o y).1 (o y).2 ∧ (lev (o x).1 (o x).2 : ℤ) = k0 + lev (o y).1 (o y).2 :=
    fun x y k0 h => by
      rw [hlamf, hlamf] at h
      exact EigenvalueProductRelation.lam_rel hG hb hf0 (hβ0 _ _) (hβ0 _ _) h
  have hinjl : Function.Injective lam := fun x y h => by
    obtain ⟨h1, h2, h3⟩ := hrat x y 0 (by rw [mul_zero, zpow_zero, one_mul]; exact h)
    have h4 : (o x).2 = (o y).2 := by
      apply hinj (o x).1
      simp only [Prod.mk.injEq]
      refine ⟨h2.trans (by rw [h1]), ?_⟩
      have : lev (o x).1 (o x).2 = lev (o y).1 (o y).2 := by omega
      rw [this, h1]
    exact o.injective (Prod.ext h1 h4)
  obtain ⟨Y', hY'1, hY'2, hY'3⟩ := (hadm.2 r₀ N₀ hWD).2
  obtain ⟨hT, hTd⟩ := hY'1 g0 hg0 hd0
  have eD := conj_inv_mul_conj Z Y' (r₀ g0)
  rw [hdiag g0 hg0 hd0] at eD
  have eN := conj_inv_mul_conj Z Y' N₀
  obtain ⟨s, hs, hsM⟩ := FlagColumnPermutation.flag_perm lam hinjl (Z⁻¹.val * N₀ * Z.val) (Z⁻¹ * Y')
    (fun j => (Y'⁻¹.val * r₀ g0 * Y'.val) j j) (by rw [eD]; exact hT) (fun j => congrFun (congrFun eD j) j)
    (by rw [eN]; exact hY'2) (fun j => by rw [eN]; exact hY'3 j)
  have hα : α = lam ∘ s := by
    rw [← hs]
    refine diag_eq α _ (fun j => by
      have := congrFun hs j
      simp only [Function.comp] at this
      rw [this]; exact hlam0 _) fun j => ?_
    have := hTd j
    simpa using this
  let R : Fin (n₀ * m) → Fin (n₀ * m) → Prop := fun x y => (Z⁻¹.val * N₀ * Z.val) x y ≠ 0
  have hR : ∀ x y, R x y ↔ (o x).1 = (o y).1 ∧ blk (o y).1 (o y).2 = blk (o y).1 (o x).2 ∧
      lev (o y).1 (o y).2 = lev (o y).1 (o x).2 + 1 := fun x y => by
    change (Z⁻¹.val * N₀ * Z.val) x y ≠ 0 ↔ _
    rw [hNe x y]
    split_ifs with h
    · rw [hNz (o y).1 (o y).2 (o x).2]; exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
    · exact ⟨fun h' => absurd rfl h', fun h' => absurd h'.1 h⟩
  have hlev : ∀ x y, R x y → lam y = (p : Qp p) ^ ((f : ℤ) * 1) * lam x := fun x y hxy => by
    obtain ⟨h1, h2, h3⟩ := (hR x y).1 hxy
    rw [hlamf, hlamf, h2, h3, ← h1, mul_one, zpow_natCast, ← mul_pow]
    congr 1; rw [pow_succ]; ring
  have hs' : ∀ x y, Relation.TransGen R x y → s.symm x < s.symm y := by
    intro x y hxy
    induction hxy with
    | single h =>
      apply hsM
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact h
    | tail _ h ih =>
      refine lt_trans ih (hsM _ _ ?_)
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact h
  have ht' : ∀ x y, Relation.TransGen R x y → x < y := by
    intro x y hxy
    induction hxy with
    | single h =>
      obtain ⟨h1, h2, h3⟩ := (hR _ _).1 h
      exact hord _ _ h1 (by rw [h1]; exact h2.symm) (by rw [h1, h3]; omega)
    | tail _ h ih =>
      obtain ⟨h1, h2, h3⟩ := (hR _ _).1 h
      exact lt_trans ih (hord _ _ h1 (by rw [h1]; exact h2.symm) (by rw [h1, h3]; omega))
  have hq : ∀ x y, lam x = (p : Qp p) ^ f * lam y → R y x := fun x y h => by
    obtain ⟨h1, h2, h3⟩ := hrat x y 1 (by rw [mul_one, zpow_natCast]; exact h)
    refine (hR y x).2 ⟨h1.symm, ?_, ?_⟩
    · rw [h2, h1]
    · rw [h1] at h3 ⊢; omega
  have key := linExt (n₀ * m) R ((p : Qp p) ^ f) lam s 1
    (fun x y hxy h => by
      obtain ⟨-, -, h3⟩ := hrat x y 0 (by rw [mul_zero, zpow_zero, one_mul]; exact h)
      obtain ⟨h1, -, h4⟩ := (hR x y).1 hxy
      rw [h1] at h3; omega)
    (fun x y hne hxy hyx => ⟨fun h => hne (hinjl h), fun h => hyx (.single (hq x y h)),
      fun h => hxy (.single (hq y x h))⟩)
    (fun i j h => by simpa using hs' _ _ h) (fun i j h => by simpa using ht' _ _ h) hinjl
  rw [hα]
  simpa using key

end
end TupleSwapPath

theorem tupSwp {p : ℕ} [Fact p.Prime] {n₀ m : ℕ} : SemistableCompatibility.T.TupleSwapConnected (n₀ := n₀) (m := m) p := TupleSwapPath.tupSwp_main

end SemistableCompatibility
end
section

open scoped Matrix Classical Pointwise
open PadicHodge PadicHodge.Z

noncomputable section
namespace SemistableCompatibility
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ}
namespace T
variable (p)
def TupleTensorBasePointSingle : Prop := ∀ (H : Subgroup (Γ p)) (C : LRep p m) (J : Matrix (Fin m) (Fin m) ℤ) (G : ℕ)
  (γ : Fin m → Qp p) (χ : Fin n₀ → Γ p → (Qp p)ˣ) (b : Fin n₀ → Qp p) (a : Fin n₀ → Γ p → ℤ) (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m)
  (IsB : Γ p → Prop) (η : ℕ → Γ p → (Qp p)ˣ) (ew : ℕ → Γ p → ℤ) (g : ℕ) (kB : ℕ → Γ p → ℕ) (lo hi : Γ p → ℤ),
  IsRealisedByMonodromyDatum H C J G → HasGoodDatumOnOpenSubgroups H C J G γ → (∀ a', IsIntegralCrystallineCharacter H (χ a') (b a') (a a')) → OrdMono o → (∀ δ, IsB δ → OrdSort o (fun a' => a a' δ) G) →
  (∀ δ, ¬ IsB δ → Function.Injective fun l : Fin (n₀ * m) => a (o l).1 δ + (o l).2.val * G) →
  (∀ H' ≤ H, IsOpen (H' : Set (Γ p)) → ∀ f, PeriodModule.RDx H' f → IsStableFlagFrobeniusEigenvalues H' f (sumCharTensorOrdered o χ fun _ => C) fun l => (b (o l).1 * γ (o l).2) ^ f) →
  (∃ (β : ℕ → Qp p) (blk lev : Fin m → ℕ), IsGenericFrobeniusValues b β ∧ (∀ j, γ j = β (blk j) * (p : Qp p) ^ lev j) ∧ Monotone blk ∧
    ∀ j j', blk j = blk j' → j < j' → lev j < lev j') →
  (∀ i ≤ n₀ * m, IsIntegralCrystallineCharacter H (η i) (∏ l : Fin (n₀ * m), if l.val < i then b (o l).1 * γ (o l).2 else 1) (ew i)) →
  (∀ i δ, n₀ * m < i → ew i δ = 0) →
  (∀ δ, ∀ s ∈ H, (IsB (δ * s) ↔ IsB δ) ∧ (∀ a', a a' (δ * s) = a a' δ) ∧ ∀ i, ew i (δ * s) = ew i δ ∧ kB i (δ * s) = kB i δ) →
  (∀ i δ, 1 ≤ i → i ≤ n₀ * m → IsB δ → (kB i δ : ℤ) = g + PeriodModule.partialWeightSum (fun l => a (o l).1 δ + (o l).2.val * G) i - ew i δ) →
  (∀ i δ (S : Finset (Fin (n₀ * m))), 1 ≤ i → S.card = i → ew i δ ≤ g + ∑ l ∈ S, (a (o l).1 δ + (o l).2.val * G)) →
  (∀ i δ, ¬ IsB δ → kB i δ = 0) → (∀ δ, ¬ IsB δ → ∀ l, lo δ ≤ a (o l).1 δ + (o l).2.val * G ∧ a (o l).1 δ + (o l).2.val * G ≤ hi δ) →
  ∃ E₀ : PadicCoeffField p, FiniteDimensional ℚ_[p] E₀ ∧
  ∀ H' ≤ H, IsOpen (H' : Set (Γ p)) → ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E]
    (ρ : Γ p → GL (Fin (n₀ * m)) (OE E)) (η' : ℕ → Γ p → (OE E)ˣ), E₀ ≤ E → PeriodModule.Big H' E → (∀ h ∈ H', toL ρ h = sumCharTensorOrdered o χ (fun _ => C) h) →
    (∀ i ≤ n₀ * m, ∀ h ∈ H', (((η' i h : (OE E)ˣ) : OE E) : Qp p) = η i h) → (∀ i, n₀ * m < i → η' i = 1) →
    (∀ h ∈ H', ∀ x y, (p : OE E) ∣ ((ρ h).val - 1) x y) → (∀ h ∈ H', (p : ℤ_[p]) ∣ PadicHodge.chi h - 1) →
    PeriodModule.BasePointHypotheses H' (n₀ * m) g (fun σ => IsB (dOf σ)) (fun i σ => kB i (dOf σ)) (fun δ => ¬ IsB δ) lo hi ρ η'
      (fun δ l => a (o l).1 δ + (o l).2.val * G) ew
def TuplePeriodsTwistInvariantSingle : Prop := ∀ (H : Subgroup (Γ p)) (C : LRep p m) (J : Matrix (Fin m) (Fin m) ℤ) (G : ℕ) (χ θ : Fin n₀ → Γ p → (Qp p)ˣ) (b bθ : Fin n₀ → Qp p)
  (a dθ : Fin n₀ → Γ p → ℤ) (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m) (η : ℕ → Γ p → (Qp p)ˣ) (β : ℕ → Qp p)
  (γ : Fin m → Qp p) (blk lev : Fin m → ℕ) (g : ℕ) (kB : ℕ → Γ p → ℕ) (k : ℕ) (ew : ℕ → Γ p → ℤ),
  (∀ a', IsIntegralCrystallineCharacter H (χ a') (b a') (a a') ∧ IsIntegralCrystallineCharacter H (θ a') (bθ a') (dθ a')) → IsGenericFrobeniusValues b β →
  (∀ j, γ j = β (blk j) * (p : Qp p) ^ lev j) → IsRealisedByMonodromyDatum H C J G → HasGoodDatumOnOpenSubgroups H C J G γ →
  (∀ i ≤ n₀ * m, IsIntegralCrystallineCharacter H (η i) (∏ l : Fin (n₀ * m), if l.val < i then b (o l).1 * γ (o l).2 else 1) (ew i)) →
  ∀ H' ≤ H, IsOpen (H' : Set (Γ p)) → ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (ρ ρ' : Γ p → GL (Fin (n₀ * m)) (OE E))
    (η₀ η' : ℕ → Γ p → (OE E)ˣ), PeriodModule.Big H' E → (∀ h ∈ H', toL ρ h = sumCharTensorOrdered o χ (fun _ => C) h) →
    (∀ h ∈ H', toL ρ' h = sumCharTensorOrdered o (fun a' h => χ a' h * θ a' h ^ k) (fun _ => C) h) →
    (∀ i, ∀ h ∈ H', (((η₀ i h : (OE E)ˣ) : OE E) : Qp p) = η i h) →
    (∀ i, ∀ h ∈ H', (((η' i h : (OE E)ˣ) : OE E) : Qp p) =
      η i h * ∏ a', θ a' h ^ (k * (Finset.univ.filter fun l : Fin (n₀ * m) => l.val < i ∧ (o l).1 = a').card)) →
    ∀ i, 1 ≤ i → i ≤ n₀ * m → PeriodModule.HasPer H' (PeriodModule.twistedExteriorPower₂ i (fun h => (ρ h).val) (η₀ i)) (AlgHom.id ℤ_[p] (OE E)) g
      (fun σ => kB i (dOf σ)) →
    PeriodModule.HasPer H' (PeriodModule.twistedExteriorPower₂ i (fun h => (ρ' h).val) (η' i)) (AlgHom.id ℤ_[p] (OE E)) g (fun σ => kB i (dOf σ))
end T
end SemistableCompatibility
end
end
section

open scoped Matrix Classical
open PadicHodge PadicHodge.Z

namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ}

theorem tupAdm_of (hW : T.WeilDeligneLaws p) (_hN : T.SemistableRepLaws p) : T.TupleSortedAdmissible (n₀ := n₀) (m := m) p := by
  intro H H' f C γ blk lev χ b a o hle ho hRD hC hχ hord
  choose rC NC Y hwC hYd hYN using fun a' => (hC a').2
  obtain ⟨r₀, N₀, Z, hwd, hZ, hZN⟩ := TupleWeilDeligne.sumCharTensorOrdered_wd o hle ho hRD hχ hwC hYd
  have h0 := InertialStrictTriangular.inert_of hW hwd ho hRD Z _ hZ
  obtain ⟨t1, t2⟩ := InertialStrictTriangular.strict_tri (Z⁻¹.val * N₀ * Z.val) fun l' l hne => by
    rw [hZN] at hne
    split_ifs at hne with h1
    · have e := (hYN (o l).1 _ _).1 hne
      exact hord l' l h1 (by rw [h1]; exact e.1.symm) (by rw [h1]; omega)
    · exact absurd rfl hne
  exact InertialStrictTriangular.flag_of_model hW hwd h0 Z _ hZ t1 t2

theorem tupAdm (p : ℕ) [Fact p.Prime] {n₀ m : ℕ} : T.TupleSortedAdmissible (n₀ := n₀) (m := m) p :=
  tupAdm_of (A.weilDeligneLaws_holds p) (A.lawN p)

end
end SemistableCompatibility
end
section

open scoped Matrix Classical
open PadicHodge PadicHodge.Z

noncomputable section
namespace SemistableCompatibility
namespace TuplePeriodBlocks
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ}

theorem sumCharTensorOrdered_apply (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m) (χ : Fin n₀ → Γ p → (Qp p)ˣ)
    (C : Fin n₀ → LRep p m) (g : Γ p) (l l' : Fin (n₀ * m)) : (sumCharTensorOrdered o χ C g).val l l' =
      if (o l).1 = (o l').1 then (χ (o l).1 g : Qp p) * (C (o l).1 g).val (o l).2 (o l').2 else 0 := by
  simp [sumCharTensorOrdered, sumCharTensor, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.blockDiagonal'_apply]

section per
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A] {ι κ : Type} [Fintype ι]
  {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

theorem per_restr (H : Subgroup (Γ p)) (V : Γ p → Matrix ι ι A) (o : OE E →ₐ[ℤ_[p]] A) (g : ℕ) (k : Sg E → ℕ)
    (D : ι → κ) (c : κ) (hV : ∀ h ∈ H, ∀ s u, D s ≠ D u → V h s u = 0) (x : ι → BmaxPlusWithCoefficients p A)
    (hx : PeriodModule.Per H V o g k x) : PeriodModule.Per H V o g k (fun u => if D u = c then x u else 0) := by
  refine ⟨fun i => ?_, fun h hh => ?_, fun σ i => ?_⟩
  · dsimp only
    split_ifs
    · exact hx.1 i
    · simp
  · funext s
    have hs' := congrFun (hx.2.1 h hh) s
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hs' ⊢
    by_cases hs : D s = c
    · rw [if_pos hs, ← hs']
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : D u = c
      · rw [if_pos hu]
      · rw [if_neg hu, hV h hh s u (fun e => hu (e ▸ hs))]
        simp
    · rw [if_neg hs, mul_zero]
      refine Finset.sum_eq_zero fun u _ => ?_
      by_cases hu : D u = c
      · rw [hV h hh s u (fun e => hs (e ▸ hu))]
        simp
      · rw [if_neg hu]
        simp
  · dsimp only
    split_ifs
    · exact hx.2.2 σ i
    · simp [PeriodModule.DiagonalExactPeriod.iota_zero]

theorem per_trans (H : Subgroup (Γ p)) (V V' : Γ p → Matrix ι ι A) (o : OE E →ₐ[ℤ_[p]] A) (g : ℕ)
    (k : Sg E → ℕ) (Q : ι → Prop) (h1 : ∀ h ∈ H, ∀ s u, Q s → V' h s u = V h s u)
    (h2 : ∀ h ∈ H, ∀ s u, ¬ Q s → Q u → V' h s u = 0) (x : ι → BmaxPlusWithCoefficients p A) (hx0 : ∀ u, ¬ Q u → x u = 0)
    (hx : PeriodModule.Per H V o g k x) : PeriodModule.Per H V' o g k x := by
  refine ⟨hx.1, fun h hh => ?_, hx.2.2⟩
  funext s
  have hs' := congrFun (hx.2.1 h hh) s
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hs' ⊢
  by_cases hs : Q s
  · rw [← hs']
    exact Finset.sum_congr rfl fun u _ => by rw [h1 h hh s u hs]
  · rw [hx0 s hs, mul_zero]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases hu : Q u
    · rw [h2 h hh s u hs hu]
      simp
    · rw [hx0 u hu]
      simp
end per

section comb
def blockMultidegree {N : ℕ} {κ : Type} (bl : Fin N → κ) (t : Finset (Fin N)) (a : κ) : ℕ := (t.filter fun l => bl l = a).card

theorem prod_emb {M : Type} [CommMonoid M] {N i : ℕ} (s : PeriodModule.Sub N i) (F : Fin N → M) :
    ∏ r, F (s.1.orderEmbOfFin s.2 r) = ∏ l ∈ s.1, F l := by
  conv_rhs => rw [← Finset.map_orderEmbOfFin_univ s.1 s.2]
  rw [Finset.prod_map]
  rfl

theorem card_emb {N i : ℕ} (s : PeriodModule.Sub N i) (P : Fin N → Prop) [DecidablePred P] :
    (s.1.filter P).card = (Finset.univ.filter fun r => P (s.1.orderEmbOfFin s.2 r)).card := by
  conv_lhs => rw [← Finset.map_orderEmbOfFin_univ s.1 s.2]
  rw [Finset.filter_map, Finset.card_map]
  rfl

theorem cmp_blk {R : Type} [CommRing R] {N i : ℕ} {κ : Type} (bl : Fin N → κ) (M : Matrix (Fin N) (Fin N) R)
    (hM : ∀ l l', bl l ≠ bl l' → M l l' = 0) (s u : PeriodModule.Sub N i) (hsu : blockMultidegree bl s.1 ≠ blockMultidegree bl u.1) :
    PeriodModule.cmp i M s u = 0 := by
  unfold PeriodModule.cmp
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  by_cases hall : ∀ r, bl (s.1.orderEmbOfFin s.2 (σ r)) = bl (u.1.orderEmbOfFin u.2 r)
  · exfalso
    apply hsu
    funext a
    unfold blockMultidegree
    rw [card_emb s, card_emb u, ← Fintype.card_subtype, ← Fintype.card_subtype]
    refine Fintype.card_congr (Equiv.subtypeEquiv σ.symm fun r => ?_)
    rw [← hall (σ.symm r), Equiv.apply_symm_apply]
  · push Not at hall
    obtain ⟨r, hr⟩ := hall
    rw [Finset.prod_eq_zero (Finset.mem_univ r) (by simp only [Matrix.submatrix_apply]; exact hM _ _ hr), smul_zero]

theorem cmp_row {R : Type} [CommRing R] {N i : ℕ} (d : Fin N → R) (M M' : Matrix (Fin N) (Fin N) R)
    (h : ∀ l l', M' l l' = d l * M l l') (s u : PeriodModule.Sub N i) :
    PeriodModule.cmp i M' s u = (∏ l ∈ s.1, d l) * PeriodModule.cmp i M s u := by
  unfold PeriodModule.cmp
  rw [← prod_emb s d, ← Matrix.det_mul_column]
  congr 1
  ext r r'
  simp [Matrix.submatrix_apply, h]
end comb

end TuplePeriodBlocks
end SemistableCompatibility
end
end
section

open scoped Classical
open PadicHodge PadicHodge.Z

noncomputable section
namespace SemistableCompatibility
namespace GenericMultidegree
open TuplePeriodBlocks
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ}

theorem mdeg_eq_of_prod_pow_eq {N : ℕ} (bl : Fin N → Fin n₀) (jj : Fin N → Fin m) (b : Fin n₀ → Qp p)
    (β : ℕ → Qp p) (γ : Fin n₀ → Fin m → Qp p) (blk lev : Fin n₀ → Fin m → ℕ) (hG : IsGenericFrobeniusValues b β)
    (hγ : ∀ a j, γ a j = β (blk a j) * (p : Qp p) ^ lev a j) (hb : ∀ a, b a ≠ 0) (hn : ∀ l, γ (bl l) (jj l) ≠ 0)
    (s t : Finset (Fin N)) (f : ℕ) (hf : 0 < f)
    (h : (∏ l ∈ s, b (bl l) * γ (bl l) (jj l)) ^ f = (∏ l ∈ t, b (bl l) * γ (bl l) (jj l)) ^ f) :
    blockMultidegree bl s = blockMultidegree bl t := by
  have hp0 : (p : Qp p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let y : Fin N → ℕ := fun l => blk (bl l) (jj l)
  have hβ : ∀ l, β (y l) ≠ 0 := fun l hz => hn l (by rw [hγ]; simp only [y] at hz; rw [hz, zero_mul])
  have hsplit : ∀ u : Finset (Fin N), ∏ l ∈ u, b (bl l) * γ (bl l) (jj l) =
      (∏ a, b a ^ blockMultidegree bl u a) * (∏ l ∈ u, β (y l)) * (p : Qp p) ^ (∑ l ∈ u, lev (bl l) (jj l)) := by
    intro u
    have h1 : ∏ l ∈ u, b (bl l) = ∏ a, b a ^ blockMultidegree bl u a := by
      rw [← Finset.prod_fiberwise' u bl b]
      exact Finset.prod_congr rfl fun a _ => by rw [Finset.prod_const, blockMultidegree]; convert rfl
    simp only [hγ, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h1, y]
    ring
  set S : Finset ℕ := (s ∪ t).image y with hS
  let cnt : Finset (Fin N) → ℕ → ℕ := fun u x => (u.filter fun l => y l = x).card
  have hY : ∀ u ⊆ s ∪ t, ∏ l ∈ u, β (y l) = ∏ x ∈ S, β x ^ cnt u x := by
    intro u hu
    rw [← Finset.prod_fiberwise_of_maps_to' (g := y) (t := S) (fun l hl => Finset.mem_image_of_mem _ (hu hl)) β]
    exact Finset.prod_congr rfl fun x _ => by rw [Finset.prod_const]
  have hβS : ∀ x ∈ S, β x ≠ 0 := by
    intro x hx
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
    exact hβ l
  have hc0 : ∀ u ⊆ s ∪ t, ∀ x ∉ S, cnt u x = 0 := fun u hu x hx =>
    Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun l hl hyl => hx (Finset.mem_image.2 ⟨l, hu hl, hyl⟩))
  let e' : ℕ →₀ ℤ := Finsupp.onFinset S (fun x => (cnt s x : ℤ) - cnt t x) (by
    intro x hx
    by_contra hxS
    apply hx
    rw [hc0 s Finset.subset_union_left x hxS, hc0 t Finset.subset_union_right x hxS]
    simp)
  have key := hG (fun a => (blockMultidegree bl s a : ℤ) - blockMultidegree bl t a) e' f
    ((f : ℤ) * (((∑ l ∈ t, lev (bl l) (jj l) : ℕ) : ℤ) - ((∑ l ∈ s, lev (bl l) (jj l) : ℕ) : ℤ))) hf ?_
  · funext a
    have := congrFun key.1 a
    simp only [Pi.zero_apply] at this
    omega
  have hE : ∏ x ∈ e'.support, β x ^ (e' x * (f : ℤ)) = ∏ x ∈ S, β x ^ (e' x * (f : ℤ)) :=
    Finset.prod_subset Finsupp.support_onFinset_subset fun x _ hx => by
      rw [Finsupp.notMem_support_iff.1 hx, zero_mul, zpow_zero]
  rw [hE]
  simp only [e', Finsupp.onFinset_apply]
  have hA : ∏ a, b a ^ (((blockMultidegree bl s a : ℤ) - blockMultidegree bl t a) * (f : ℤ)) =
      (∏ a, b a ^ blockMultidegree bl s a) ^ f / (∏ a, b a ^ blockMultidegree bl t a) ^ f := by
    rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [sub_mul, zpow_sub₀ (hb a), zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast]
  have hB : ∏ x ∈ S, β x ^ (((cnt s x : ℤ) - cnt t x) * (f : ℤ)) =
      (∏ x ∈ S, β x ^ cnt s x) ^ f / (∏ x ∈ S, β x ^ cnt t x) ^ f := by
    rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun x hx => ?_
    rw [sub_mul, zpow_sub₀ (hβS x hx), zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast]
  have hP : (p : Qp p) ^ ((f : ℤ) * (((∑ l ∈ t, lev (bl l) (jj l) : ℕ) : ℤ) - ((∑ l ∈ s, lev (bl l) (jj l) : ℕ) : ℤ))) =
      ((p : Qp p) ^ (∑ l ∈ t, lev (bl l) (jj l))) ^ f / ((p : Qp p) ^ (∑ l ∈ s, lev (bl l) (jj l))) ^ f := by
    rw [mul_sub, zpow_sub₀ hp0, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, zpow_natCast]
    ring
  rw [hA, hB, hP, ← hY s Finset.subset_union_left, ← hY t Finset.subset_union_right]
  have hXt : (∏ a, b a ^ blockMultidegree bl t a) ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => pow_ne_zero _ (hb a)
  have hYt : ∏ l ∈ t, β (y l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hβ l
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hXt) (pow_ne_zero _ hYt))
    (pow_ne_zero _ (pow_ne_zero _ hp0))]
  have h' := h
  rw [hsplit, hsplit, mul_pow, mul_pow, mul_pow, mul_pow] at h'
  linear_combination h'

end GenericMultidegree
end SemistableCompatibility
end
end
