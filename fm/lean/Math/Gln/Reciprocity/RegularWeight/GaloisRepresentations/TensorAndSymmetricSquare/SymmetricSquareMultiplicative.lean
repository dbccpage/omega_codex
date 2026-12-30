import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.AllPlaces
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorAndSymmetricSquare.TensorIrreducible
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.NilpotentSkew
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorAndSymmetricSquare.GrothendieckMonodromy
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorAndSymmetricSquare.DualSemisimplePolarisation
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.Statement
import Gln.Reciprocity.RegularWeight.NumberFields.Places.QuadraticExtensions
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Semisimple.PowerSums
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Semisimple.FrattiniArgument
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Semisimple.IrreducibleSummands
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Semisimple.StableSubspaces
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Semisimple.CliffordTheory
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Polarisations.Basic
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorAndSymmetricSquare.RankTwoDeterminant
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.DeRhamCharacterPurity
section
open scoped Matrix
noncomputable section
namespace NonPolarizableAndCovers
namespace SymmetricAlternatingMatrices

variable {R : Type} [CommRing R] {n : ℕ}

theorem sum_index_le₂ (g : Fin n × Fin n → R) : ∑ b : ILe n, g b.1 = ∑ q, if q.1 ≤ q.2 then g q else 0 := by
  rw [← Finset.sum_filter]; exact (Finset.sum_subtype _ (by simp) g).symm

theorem sum_index_lt (g : Fin n × Fin n → R) : ∑ b : ILt n, g b.1 = ∑ q, if q.1 < q.2 then g q else 0 := by
  rw [← Finset.sum_filter]; exact (Finset.sum_subtype _ (by simp) g).symm

theorem sum_swap_lt (f : Fin n → Fin n → R) :
    ∑ q : Fin n × Fin n, (if q.1 < q.2 then f q.2 q.1 else 0) = ∑ q : Fin n × Fin n, if q.2 < q.1 then f q.1 q.2 else 0 := by
  rw [← (Equiv.prodComm (Fin n) (Fin n)).sum_comp]
  rfl

theorem sum_split (f : Fin n → Fin n → R) :
    ∑ x, ∑ y, f x y = ∑ b : ILe n, (f b.1.1 b.1.2 + if b.1.1 = b.1.2 then 0 else f b.1.2 b.1.1) := by
  rw [sum_index_le₂ (fun q => f q.1 q.2 + if q.1 = q.2 then 0 else f q.2 q.1)]
  have h2 : ∀ q : Fin n × Fin n, (if q.1 ≤ q.2 then f q.1 q.2 + (if q.1 = q.2 then 0 else f q.2 q.1) else 0) =
      (if q.1 ≤ q.2 then f q.1 q.2 else 0) + (if q.1 < q.2 then f q.2 q.1 else 0) := fun q => by
    by_cases h : q.1 = q.2
    · simp [h]
    · by_cases h' : q.1 ≤ q.2
      · simp [h, h', lt_of_le_of_ne h' h]
      · simp [h, h', not_lt_of_ge (le_of_not_ge h'), show ¬ q.1 < q.2 from fun x => h' x.le]
  simp only [h2, Finset.sum_add_distrib, sum_swap_lt, ← Fintype.sum_prod_type']
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h : q.1 ≤ q.2
  · simp [h, not_lt_of_ge h]
  · simp [h, lt_of_not_ge h]

theorem sum_split_alt (f : Fin n → Fin n → R) (h0 : ∀ x, f x x = 0) :
    ∑ x, ∑ y, f x y = ∑ b : ILt n, (f b.1.1 b.1.2 + f b.1.2 b.1.1) := by
  rw [sum_index_lt (fun q => f q.1 q.2 + f q.2 q.1)]
  have h2 : ∀ q : Fin n × Fin n, (if q.1 < q.2 then f q.1 q.2 + f q.2 q.1 else 0) =
      (if q.1 < q.2 then f q.1 q.2 else 0) + (if q.1 < q.2 then f q.2 q.1 else 0) := fun q => by
    split_ifs <;> simp
  simp only [h2, Finset.sum_add_distrib, sum_swap_lt, ← Fintype.sum_prod_type']
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rcases lt_trichotomy q.1 q.2 with h | h | h
  · simp [h, not_lt_of_gt h]
  · simp [h, h0]
  · simp [h, not_lt_of_gt h]

theorem symSquareMatrix_mulVec_of_symm (M : Matrix (Fin n) (Fin n) R) (Y : Fin n → Fin n → R) (hY : ∀ x y, Y x y = Y y x) (a : ILe n) :
    ∑ b : ILe n, symM M a b * Y b.1.1 b.1.2 = ∑ x, ∑ y, M a.1.1 x * M a.1.2 y * Y x y := by
  rw [sum_split]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [symM]
  split_ifs with h
  · rw [h]; ring
  · rw [hY b.1.2 b.1.1]; ring

theorem altSquareMatrix_mulVec_of_alternating (M : Matrix (Fin n) (Fin n) R) (Y : Fin n → Fin n → R) (hY : ∀ x y, Y x y = - Y y x)
    (h0 : ∀ x, Y x x = 0) (a : ILt n) :
    ∑ b : ILt n, altSquareMatrix M a b * Y b.1.1 b.1.2 = ∑ x, ∑ y, M a.1.1 x * M a.1.2 y * Y x y := by
  rw [sum_split_alt _ fun x => by rw [h0]; ring]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [altSquareMatrix]
  rw [hY b.1.2 b.1.1]; ring

theorem symSquareMatrix_mul (M N : Matrix (Fin n) (Fin n) R) : symM (M * N) = symM M * symM N := by
  ext a c
  rw [Matrix.mul_apply]
  refine Eq.trans ?_ (symSquareMatrix_mulVec_of_symm M (fun x y => N x c.1.1 * N y c.1.2 + if c.1.1 = c.1.2 then 0 else N x c.1.2 * N y c.1.1)
    (fun x y => by split_ifs with h <;> [rw [h]; skip] <;> ring) a).symm
  simp only [symM, Matrix.mul_apply]
  split_ifs
  · simp only [add_zero, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  · simp only [Finset.sum_mul_sum, mul_add, Finset.sum_add_distrib]
    congr 1 <;> exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

theorem altSquareMatrix_mul (M N : Matrix (Fin n) (Fin n) R) : altSquareMatrix (M * N) = altSquareMatrix M * altSquareMatrix N := by
  ext a c
  rw [Matrix.mul_apply]
  refine Eq.trans ?_ (altSquareMatrix_mulVec_of_alternating M (fun x y => N x c.1.1 * N y c.1.2 - N x c.1.2 * N y c.1.1)
    (fun x y => by ring) (fun x => by ring) a).symm
  simp only [altSquareMatrix, Matrix.mul_apply, Finset.sum_mul_sum, mul_sub, Finset.sum_sub_distrib]
  congr 1 <;> exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

theorem symSquareMatrix_diagonal (d : Fin n → R) : symM (Matrix.diagonal d) = Matrix.diagonal fun b : ILe n => d b.1.1 * d b.1.2 := by
  ext ⟨⟨a1, a2⟩, ha⟩ ⟨⟨b1, b2⟩, hb⟩
  simp only [symM, Matrix.diagonal_apply, Subtype.mk.injEq, Prod.mk.injEq]
  split_ifs <;> first | ring1 | (subst_vars; ring1) | (exfalso; simp only [Fin.ext_iff, Fin.le_iff_val_le_val,
    Fin.lt_iff_val_lt_val, Prod.mk.injEq, Subtype.mk.injEq, not_and] at *; omega)

theorem altSquareMatrix_diagonal (d : Fin n → R) : altSquareMatrix (Matrix.diagonal d) = Matrix.diagonal fun b : ILt n => d b.1.1 * d b.1.2 := by
  ext ⟨⟨a1, a2⟩, ha⟩ ⟨⟨b1, b2⟩, hb⟩
  simp only [altSquareMatrix, Matrix.diagonal_apply, Subtype.mk.injEq, Prod.mk.injEq]
  split_ifs <;> first | ring1 | (subst_vars; ring1) | (exfalso; simp only [Fin.ext_iff, Fin.le_iff_val_le_val,
    Fin.lt_iff_val_lt_val, Prod.mk.injEq, Subtype.mk.injEq, not_and] at *; omega)

theorem symSquareMatrix_one : symM (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  rw [← Matrix.diagonal_one, symSquareMatrix_diagonal]; simp

theorem altSquareMatrix_one : altSquareMatrix (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  rw [← Matrix.diagonal_one, altSquareMatrix_diagonal]; simp

theorem symSquareMatrix_map {S F : Type} [CommRing S] [FunLike F R S] [RingHomClass F R S] (f : F) (M : Matrix (Fin n) (Fin n) R) :
    symM (M.map f) = (symM M).map f := by
  ext a b; simp only [symM, Matrix.map_apply]; split_ifs <;> simp

theorem altSquareMatrix_map {S F : Type} [CommRing S] [FunLike F R S] [RingHomClass F R S] (f : F) (M : Matrix (Fin n) (Fin n) R) :
    altSquareMatrix (M.map f) = (altSquareMatrix M).map f := by
  ext a b; simp [altSquareMatrix]

theorem symSquareMatrix_smul (c : R) (M : Matrix (Fin n) (Fin n) R) : symM (c • M) = c ^ 2 • symM M := by
  ext a b; simp only [symM, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> ring

theorem altSquareMatrix_smul (c : R) (M : Matrix (Fin n) (Fin n) R) : altSquareMatrix (c • M) = c ^ 2 • altSquareMatrix M := by
  ext a b; simp only [altSquareMatrix, Matrix.smul_apply, smul_eq_mul]; ring

def symGramWeight (n : ℕ) : ILe n → R := fun b => if b.1.1 = b.1.2 then 1 else 2

theorem symSquareMatrix_transpose_mul_diagonal (M : Matrix (Fin n) (Fin n) R) :
    (symM M)ᵀ * Matrix.diagonal (symGramWeight n) = Matrix.diagonal (symGramWeight n) * symM Mᵀ := by
  ext ⟨⟨a1, a2⟩, ha⟩ ⟨⟨b1, b2⟩, hb⟩
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply, symM, symGramWeight]
  split_ifs <;> subst_vars <;> ring

theorem altSquareMatrix_transpose (M : Matrix (Fin n) (Fin n) R) : (altSquareMatrix M)ᵀ = altSquareMatrix Mᵀ := by
  ext a b; simp only [Matrix.transpose_apply, altSquareMatrix]; ring

end SymmetricAlternatingMatrices
end NonPolarizableAndCovers
end
end
section
open scoped Matrix
noncomputable section
namespace NonPolarizableAndCovers
namespace SymmetricAlternatingReps
open SymmetricAlternatingMatrices RegularReciprocity RegularReciprocity.St DworkFamily.St

section gen
variable {R : Type} [CommRing R] {n : ℕ}

theorem reindex_mul {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (M N : Matrix ι ι R) : Matrix.reindex e e (M * N) = Matrix.reindex e e M * Matrix.reindex e e N := by
  simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

def reG {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (M : GL ι R) : GL κ R :=
  ⟨Matrix.reindex e e M.val, Matrix.reindex e e M⁻¹.val, by rw [← reindex_mul, M.mul_inv]; simp,
    by rw [← reindex_mul, M.inv_mul]; simp⟩

theorem reindexGL_val {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (M : GL ι R) :
    (reG e M).val = Matrix.reindex e e M.val := rfl

def symSquareGL (M : GL (Fin n) R) : GL (ILe n) R :=
  ⟨symM M.val, symM M⁻¹.val, by rw [← symSquareMatrix_mul, M.mul_inv, symSquareMatrix_one], by rw [← symSquareMatrix_mul, M.inv_mul, symSquareMatrix_one]⟩

def altSquareGL (M : GL (Fin n) R) : GL (ILt n) R :=
  ⟨altSquareMatrix M.val, altSquareMatrix M⁻¹.val, by rw [← altSquareMatrix_mul, M.mul_inv, altSquareMatrix_one], by rw [← altSquareMatrix_mul, M.inv_mul, altSquareMatrix_one]⟩

theorem continuous_reindex_symSquareMatrix {κ : Type} [TopologicalSpace R] [IsTopologicalRing R] [Fintype κ] [DecidableEq κ] (e : ILe n ≃ κ) :
    Continuous fun M : Matrix (Fin n) (Fin n) R => Matrix.reindex e e (symM M) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, symM]
  split_ifs <;> fun_prop

theorem continuous_reindex_altSquareMatrix {κ : Type} [TopologicalSpace R] [IsTopologicalRing R] [Fintype κ] [DecidableEq κ] (e : ILt n ≃ κ) :
    Continuous fun M : Matrix (Fin n) (Fin n) R => Matrix.reindex e e (altSquareMatrix M) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, altSquareMatrix]
  fun_prop
end gen

variable {p n : ℕ} [Fact p.Prime]

def symSquareRep₂ (ρ : Rep p n) : Rep p (Fintype.card (ILe n)) := fun g => reG (Fintype.equivFin _) (symSquareGL (ρ g))
def altSquareRep (ρ : Rep p n) : Rep p (Fintype.card (ILt n)) := fun g => reG (Fintype.equivFin _) (altSquareGL (ρ g))

theorem symSquareRep_val (ρ : Rep p n) (g : AbsGaloisRat) :
    (symSquareRep₂ ρ g).val = Matrix.reindex (Fintype.equivFin _) (Fintype.equivFin _) (symM (ρ g).val) := rfl
theorem altSquareRep_val (ρ : Rep p n) (g : AbsGaloisRat) :
    (altSquareRep ρ g).val = Matrix.reindex (Fintype.equivFin _) (Fintype.equivFin _) (altSquareMatrix (ρ g).val) := rfl

theorem isSym_symSquareRep (H : Subgroup AbsGaloisRat) (ρ : Rep p n) : IsSym H ρ (symSquareRep₂ ρ) := ⟨Fintype.equivFin _, fun _ _ => rfl⟩
theorem isAlt_altSquareRep (H : Subgroup AbsGaloisRat) (ρ : Rep p n) : IsAlt H ρ (altSquareRep ρ) := ⟨Fintype.equivFin _, fun _ _ => rfl⟩

theorem isRep_symSquareRep {K : Fld} {ρ : Rep p n} (h : DworkFamily.St.IsRep K ρ) : DworkFamily.St.IsRep K (symSquareRep₂ ρ) := by
  refine ⟨fun a ha b hb => Units.ext ?_, ((continuous_reindex_symSquareMatrix _).comp_continuousOn h.2).congr fun g _ => symSquareRep_val ρ g⟩
  rw [Units.val_mul, symSquareRep_val, symSquareRep_val, symSquareRep_val, h.1 a ha b hb, Units.val_mul, symSquareMatrix_mul, reindex_mul]

theorem isRep_altSquareRep {K : Fld} {ρ : Rep p n} (h : DworkFamily.St.IsRep K ρ) : DworkFamily.St.IsRep K (altSquareRep ρ) := by
  refine ⟨fun a ha b hb => Units.ext ?_, ((continuous_reindex_altSquareMatrix _).comp_continuousOn h.2).congr fun g _ => altSquareRep_val ρ g⟩
  rw [Units.val_mul, altSquareRep_val, altSquareRep_val, altSquareRep_val, h.1 a ha b hb, Units.val_mul, altSquareMatrix_mul, reindex_mul]

end SymmetricAlternatingReps
end NonPolarizableAndCovers
end
end
section
open scoped Matrix Kronecker
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers
namespace TensorSquareSymAltSplitting
open SymmetricAlternatingMatrices SymmetricAlternatingReps RegularReciprocity RegularReciprocity.St DworkFamily.St

section gen
variable {K : Type} [Field K] [CharZero K] {n : ℕ}

def symCoords (Y : Fin n × Fin n → K) : ILe n → K := fun b => (Y (b.1.1, b.1.2) + Y (b.1.2, b.1.1)) / 2
def altCoords (Y : Fin n × Fin n → K) : ILt n → K := fun b => (Y (b.1.1, b.1.2) - Y (b.1.2, b.1.1)) / 2
def unC (s : ILe n → K) (t : ILt n → K) : Fin n × Fin n → K := fun q =>
  if h : q.1 < q.2 then s ⟨(q.1, q.2), h.le⟩ + t ⟨(q.1, q.2), h⟩
  else if h' : q.1 = q.2 then s ⟨(q.1, q.2), h'.le⟩
  else s ⟨(q.2, q.1), (lt_of_le_of_ne (not_lt.1 h) (Ne.symm h')).le⟩ - t ⟨(q.2, q.1), lt_of_le_of_ne (not_lt.1 h) (Ne.symm h')⟩

theorem unC_symC_altC (Y : Fin n × Fin n → K) : unC (symCoords Y) (altCoords Y) = Y := by
  funext ⟨i, j⟩
  simp only [unC, symCoords, altCoords]
  split_ifs with h h'
  · ring
  · subst h'; ring
  · ring

theorem symCoords_combine (s : ILe n → K) (t : ILt n → K) : symCoords (unC s t) = s := by
  funext ⟨⟨i, j⟩, hq⟩
  simp only [unC, symCoords]
  rcases lt_or_eq_of_le hq with h | h
  · have h2 : ¬ j < i := not_lt.2 h.le
    have h3 : ¬ j = i := fun e => h.ne e.symm
    simp only [h, h2, h3, dif_pos, dif_neg, not_false_eq_true]
    ring
  · obtain rfl : i = j := h
    simp only [lt_irrefl, dif_neg, not_false_eq_true, dif_pos]
    ring

theorem altCoords_combine (s : ILe n → K) (t : ILt n → K) : altCoords (unC s t) = t := by
  funext ⟨⟨i, j⟩, hq⟩
  simp only [unC, altCoords]
  have h2 : ¬ j < i := not_lt.2 hq.le
  have h3 : ¬ j = i := fun e => hq.ne e.symm
  simp only [hq, h2, h3, dif_pos, dif_neg, not_false_eq_true]
  ring

theorem kron_apply (M : Matrix (Fin n) (Fin n) K) (v : Fin (n * n) → K) (q : Fin n × Fin n) :
    (Matrix.reindex finProdFinEquiv finProdFinEquiv (M ⊗ₖ M) *ᵥ v) (finProdFinEquiv q) =
      ∑ x, ∑ y, M q.1 x * M q.2 y * v (finProdFinEquiv (x, y)) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.kroneckerMap_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]

theorem sym_act (M : Matrix (Fin n) (Fin n) K) (v : Fin (n * n) → K) (a : ILe n) :
    symCoords (fun q => (Matrix.reindex finProdFinEquiv finProdFinEquiv (M ⊗ₖ M) *ᵥ v) (finProdFinEquiv q)) a =
      ∑ b : ILe n, symM M a b * symCoords (fun q => v (finProdFinEquiv q)) b := by
  have := symSquareMatrix_mulVec_of_symm M (fun x y => (v (finProdFinEquiv (x, y)) + v (finProdFinEquiv (y, x))) / 2) (fun x y => by ring) a
  simp only [symCoords] at this ⊢
  rw [this, kron_apply, kron_apply]
  have e2 : ∑ x, ∑ y, M a.1.2 x * M a.1.1 y * v (finProdFinEquiv (x, y)) =
      ∑ x, ∑ y, M a.1.1 x * M a.1.2 y * v (finProdFinEquiv (y, x)) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [e2, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem alt_act (M : Matrix (Fin n) (Fin n) K) (v : Fin (n * n) → K) (a : ILt n) :
    altCoords (fun q => (Matrix.reindex finProdFinEquiv finProdFinEquiv (M ⊗ₖ M) *ᵥ v) (finProdFinEquiv q)) a =
      ∑ b : ILt n, altSquareMatrix M a b * altCoords (fun q => v (finProdFinEquiv q)) b := by
  have := altSquareMatrix_mulVec_of_alternating M (fun x y => (v (finProdFinEquiv (x, y)) - v (finProdFinEquiv (y, x))) / 2) (fun x y => by ring)
    (fun x => by ring) a
  simp only [altCoords] at this ⊢
  rw [this, kron_apply, kron_apply]
  have e2 : ∑ x, ∑ y, M a.1.2 x * M a.1.1 y * v (finProdFinEquiv (x, y)) =
      ∑ x, ∑ y, M a.1.1 x * M a.1.2 y * v (finProdFinEquiv (y, x)) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [e2, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun y _ => by ring

variable (K n) in
def sqE : (Fin (n * n) → K) ≃ₗ[K] ∀ x : Bool, Fin (cond x (Fintype.card (ILe n)) (Fintype.card (ILt n))) → K where
  toFun v x := match x with
    | true => fun i => symCoords (fun q => v (finProdFinEquiv q)) ((Fintype.equivFin _).symm i)
    | false => fun i => altCoords (fun q => v (finProdFinEquiv q)) ((Fintype.equivFin _).symm i)
  map_add' v w := by
    funext x; cases x <;> funext i <;> simp only [symCoords, altCoords, Pi.add_apply] <;> ring
  map_smul' c v := by
    funext x; cases x <;> funext i <;> simp only [symCoords, altCoords, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring
  invFun w k := unC (fun b => w true (Fintype.equivFin _ b)) (fun b => w false (Fintype.equivFin _ b))
    (finProdFinEquiv.symm k)
  left_inv v := by
    funext k
    simp only [Equiv.symm_apply_apply]
    rw [show (fun b => symCoords (fun q => v (finProdFinEquiv q)) b) = symCoords (fun q => v (finProdFinEquiv q)) from rfl,
      show (fun b => altCoords (fun q => v (finProdFinEquiv q)) b) = altCoords (fun q => v (finProdFinEquiv q)) from rfl,
      unC_symC_altC]
    exact congrArg v (finProdFinEquiv.apply_symm_apply k)
  right_inv w := by
    funext x; cases x <;> funext i
    · show altCoords (fun q => unC _ _ (finProdFinEquiv.symm (finProdFinEquiv q))) _ = _
      simp only [Equiv.symm_apply_apply]
      rw [altCoords_combine]; simp
    · show symCoords (fun q => unC _ _ (finProdFinEquiv.symm (finProdFinEquiv q))) _ = _
      simp only [Equiv.symm_apply_apply]
      rw [symCoords_combine]; simp
end gen

variable {p n : ℕ} [Fact p.Prime]

theorem isSum_sq {K : Fld} {ρ : Rep p n} {τ : Rep p (n * n)} (ht : IsTens (Gal K) ρ ρ τ) :
    IsSum (I := Bool) (d := fun x => cond x (Fintype.card (ILe n)) (Fintype.card (ILt n))) (Gal K) τ
      fun x => match x with | true => symSquareRep₂ ρ | false => altSquareRep ρ := by
  refine ⟨sqE _ n, fun g hg v x => ?_⟩
  rw [ht g hg]
  cases x <;> funext i
  · show altCoords (fun q => (Matrix.reindex finProdFinEquiv finProdFinEquiv ((ρ g).val ⊗ₖ (ρ g).val) *ᵥ v) (finProdFinEquiv q))
        ((Fintype.equivFin _).symm i) =
      ((altSquareRep ρ g).val *ᵥ fun j => altCoords (fun q => v (finProdFinEquiv q)) ((Fintype.equivFin _).symm j)) i
    rw [alt_act, altSquareRep_val, Matrix.mulVec, dotProduct, ← (Fintype.equivFin (ILt n)).sum_comp]
    simp [Matrix.reindex_apply]
  · show symCoords (fun q => (Matrix.reindex finProdFinEquiv finProdFinEquiv ((ρ g).val ⊗ₖ (ρ g).val) *ᵥ v) (finProdFinEquiv q))
        ((Fintype.equivFin _).symm i) =
      ((symSquareRep₂ ρ g).val *ᵥ fun j => symCoords (fun q => v (finProdFinEquiv q)) ((Fintype.equivFin _).symm j)) i
    rw [sym_act, symSquareRep_val, Matrix.mulVec, dotProduct, ← (Fintype.equivFin (ILe n)).sum_comp]
    simp [Matrix.reindex_apply]
end TensorSquareSymAltSplitting
end NonPolarizableAndCovers
end
end
section
open scoped Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers
namespace SquareWeightsDistinct
open SymmetricAlternatingMatrices SymmetricAlternatingReps RegularReciprocity RegularReciprocity.St DworkFamily.St

section gen
variable {R : Type} [CommRing R] {n m : ℕ}

theorem map_reindex {S : Type} [CommRing S] (f : R →+* S) (e : ILe n ≃ Fin m) (M : Matrix (ILe n) (ILe n) R) :
    (Matrix.reindex e e M).map f = Matrix.reindex e e (M.map f) := by
  ext i j; rfl

theorem map_reindex' {S : Type} [CommRing S] (f : R →+* S) (e : ILt n ≃ Fin m) (M : Matrix (ILt n) (ILt n) R) :
    (Matrix.reindex e e M).map f = Matrix.reindex e e (M.map f) := by
  ext i j; rfl

theorem diag_reindex {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι ≃ Fin m) (d : ι → R) :
    Matrix.diagonal (fun l => d (e.symm l)) = Matrix.reindex e e (Matrix.diagonal d) := by
  rw [Matrix.reindex_apply, Matrix.submatrix_diagonal_equiv]; rfl
end gen

section fld
variable {F : Type} [Field F] {n : ℕ}

theorem symSquareMatrix_diagonal_zpow (x : F) (hx : x ≠ 0) (a : Fin n → ℤ) :
    symM (Matrix.diagonal fun l => x ^ a l) = Matrix.diagonal fun b : ILe n => x ^ (a b.1.1 + a b.1.2) := by
  rw [symSquareMatrix_diagonal]; congr 1; funext b; rw [zpow_add₀ hx]

theorem altSquareMatrix_diagonal_zpow (x : F) (hx : x ≠ 0) (a : Fin n → ℤ) :
    altSquareMatrix (Matrix.diagonal fun l => x ^ a l) = Matrix.diagonal fun b : ILt n => x ^ (a b.1.1 + a b.1.2) := by
  rw [altSquareMatrix_diagonal]; congr 1; funext b; rw [zpow_add₀ hx]
end fld

section inj
variable {n : ℕ} {a : Fin n → ℤ}

theorem sum_inj (hi : Function.Injective a) (hd : ∀ w x y z, a w ≠ a x → a w - a x = a y - a z → a w = a y) :
    Function.Injective fun b : ILe n => a b.1.1 + a b.1.2 := by
  rintro ⟨⟨i, k⟩, h1⟩ ⟨⟨l, m⟩, h2⟩ he
  simp only at he h1 h2
  by_cases hil : a i = a l
  · obtain rfl := hi hil
    obtain rfl := hi (show a k = a m by linarith)
    rfl
  · obtain rfl := hi (hd i l m k hil (by linarith))
    obtain rfl := hi (show a k = a l by linarith)
    have e1 : k = i := le_antisymm h2 h1
    subst e1
    rfl

theorem sum_inj' (hi : Function.Injective a) (hd : ∀ w x y z, a w ≠ a x → a w - a x = a y - a z → a w = a y) :
    Function.Injective fun b : ILt n => a b.1.1 + a b.1.2 := by
  rintro ⟨⟨i, k⟩, h1⟩ ⟨⟨l, m⟩, h2⟩ he
  simp only at he h1 h2
  by_cases hil : a i = a l
  · obtain rfl := hi hil
    obtain rfl := hi (show a k = a m by linarith)
    rfl
  · obtain rfl := hi (hd i l m k hil (by linarith))
    obtain rfl := hi (show a k = a l by linarith)
    exact absurd (h1.trans h2) (lt_irrefl _)
end inj

section loc
variable {p : ℕ} [Fact p.Prime] {n m : ℕ}

theorem weightBound_symmetricSquare {H : Subgroup (Γ p)} {R : LocalGaloisMatrixFunction p n} {T : LocalGaloisMatrixFunction p m} (e : ILe n ≃ Fin m) (ho : IsOpen (H : Set (Γ p)))
    (hT : ∀ g ∈ H, (T g).val = Matrix.reindex e e (symM (R g).val)) {δ : Γ p} {a : Fin n → ℤ} (h : PadicHodge.W.HasWeightEigenbasis₂ R δ a) :
    PadicHodge.W.HasWeightEigenbasis₂ T δ fun i => a (e.symm i).1.1 + a (e.symm i).1.2 := by
  obtain ⟨U, A, hU, h⟩ := h
  refine ⟨H ⊓ U, reG e (symSquareGL A), ho.inter hU, fun g hg => ?_⟩
  have hs : (symSquareGL A).val = symM A.val := rfl
  beta_reduce
  rw [hT g hg.1, reindexGL_val, hs, map_reindex, map_reindex,
    diag_reindex e (fun b : ILe n => PadicHodge.G.eC g ^ (a b.1.1 + a b.1.2)), ← reindex_mul, ← reindex_mul, ← symSquareMatrix_map,
    ← symSquareMatrix_map, ← symSquareMatrix_diagonal_zpow _ (PadicHodge.G.cyclotomicCharacter_padicComplex_ne_zero g), ← symSquareMatrix_mul, ← symSquareMatrix_mul, h g hg.2]

theorem hodgeTateBasis_alt {H : Subgroup (Γ p)} {R : LocalGaloisMatrixFunction p n} {T : LocalGaloisMatrixFunction p m} (e : ILt n ≃ Fin m) (ho : IsOpen (H : Set (Γ p)))
    (hT : ∀ g ∈ H, (T g).val = Matrix.reindex e e (altSquareMatrix (R g).val)) {δ : Γ p} {a : Fin n → ℤ} (h : PadicHodge.W.HasWeightEigenbasis₂ R δ a) :
    PadicHodge.W.HasWeightEigenbasis₂ T δ fun i => a (e.symm i).1.1 + a (e.symm i).1.2 := by
  obtain ⟨U, A, hU, h⟩ := h
  refine ⟨H ⊓ U, reG e (altSquareGL A), ho.inter hU, fun g hg => ?_⟩
  have hs : (altSquareGL A).val = altSquareMatrix A.val := rfl
  beta_reduce
  rw [hT g hg.1, reindexGL_val, hs, map_reindex', map_reindex',
    diag_reindex e (fun b : ILt n => PadicHodge.G.eC g ^ (a b.1.1 + a b.1.2)), ← reindex_mul, ← reindex_mul, ← altSquareMatrix_map,
    ← altSquareMatrix_map, ← altSquareMatrix_diagonal_zpow _ (PadicHodge.G.cyclotomicCharacter_padicComplex_ne_zero g), ← altSquareMatrix_mul, ← altSquareMatrix_mul, h g hg.2]
end loc

section geo
variable {p n : ℕ} [Fact p.Prime]

theorem inj_of_dif {a : Fin n → ℤ} (hM : HasDistinctDifferences (Finset.univ.val.map a)) :
    Function.Injective a ∧ ∀ w x y z, a w ≠ a x → a w - a x = a y - a z → a w = a y := by
  have mem : ∀ w, a w ∈ Finset.univ.val.map a := fun w => Multiset.mem_map_of_mem a (Finset.mem_univ w)
  exact ⟨fun x y hxy => Multiset.inj_on_of_nodup_map hM.1 x (Finset.mem_val ▸ Finset.mem_univ x) y
    (Finset.mem_val ▸ Finset.mem_univ y) hxy,
    fun w x y z h1 h2 => hM.2 _ (mem w) _ (mem x) _ (mem y) _ (mem z) h1 h2⟩

theorem nodup_sym {K : Fld} {ρ : Rep p n} {μ ν : HTw p} (hμ : Geo .dR K μ ρ) (hd : ∀ j, HasDistinctDifferences (μ j))
    (hν : Geo .dR K ν (symSquareRep₂ ρ)) (j : Qb →+* Ql p) : (ν j).Nodup := by
  obtain ⟨P, hP, hp, hj⟩ := WeightsAtEmbedding.ind_ex' j
  obtain ⟨hD, hH⟩ := (hμ.loc P hP hp).2 j hj
  obtain ⟨hD', hH'⟩ := (hν.loc P hP hp).2 j hj
  obtain ⟨a, ha, hb⟩ := PadicHodge.W.exists_hodgeTateBasis_of_card_eq hD.1.1 hH (hμ.card j)
  have hb' := weightBound_symmetricSquare (Fintype.equivFin _) hD.1.1 (fun g _ => symSquareRep_val ρ (res j g)) hb
  rw [PadicHodge.W.hasHodgeTateWeights_unique hH' (hb'.has hD'.1)]
  have hM := hd j
  rw [← ha] at hM
  obtain ⟨hi, hdd⟩ := inj_of_dif hM
  exact Multiset.Nodup.map ((sum_inj hi hdd).comp (Fintype.equivFin _).symm.injective) Finset.univ.nodup

theorem nodup_alt {K : Fld} {ρ : Rep p n} {μ ν : HTw p} (hμ : Geo .dR K μ ρ) (hd : ∀ j, HasDistinctDifferences (μ j))
    (hν : Geo .dR K ν (altSquareRep ρ)) (j : Qb →+* Ql p) : (ν j).Nodup := by
  obtain ⟨P, hP, hp, hj⟩ := WeightsAtEmbedding.ind_ex' j
  obtain ⟨hD, hH⟩ := (hμ.loc P hP hp).2 j hj
  obtain ⟨hD', hH'⟩ := (hν.loc P hP hp).2 j hj
  obtain ⟨a, ha, hb⟩ := PadicHodge.W.exists_hodgeTateBasis_of_card_eq hD.1.1 hH (hμ.card j)
  have hb' := hodgeTateBasis_alt (Fintype.equivFin _) hD.1.1 (fun g _ => altSquareRep_val ρ (res j g)) hb
  rw [PadicHodge.W.hasHodgeTateWeights_unique hH' (hb'.has hD'.1)]
  have hM := hd j
  rw [← ha] at hM
  obtain ⟨hi, hdd⟩ := inj_of_dif hM
  exact Multiset.Nodup.map ((sum_inj' hi hdd).comp (Fintype.equivFin _).symm.injective) Finset.univ.nodup
end geo

end SquareWeightsDistinct
end NonPolarizableAndCovers
end
end
section
open scoped Matrix
noncomputable section
namespace NonPolarizableAndCovers
namespace BasicLawsAssembly
open RegularReciprocity RegularReciprocity.St DworkFamily.St

theorem basicE : Basic :=
  have o := aOps fGal fFrob fAb
  have i := aInd fGal fFrob fAb aBn
  ⟨fCm, fGal, fAb, fQuad, fFrob, fDense, frattiniAvoidField_of fGal fAb, aBn, aJh, aTw, o, i, aCliff fGal fAb aBn,
    aPol fCm fGal fAb aBn o i aJh, aMs⟩

theorem symP : PolarisedSymmetricMonodromy := by
  intro p _ n F ι w η ρ hF hρ hs hη polarization_condition c hc P hP hpP
  have B := basicE
  obtain ⟨hnf, hcm⟩ := hF
  have hN : Nice F := ⟨hnf, Or.inr hcm⟩
  have hfin := AlmostEverywhereUntwisting.nice_fin hN
  obtain ⟨τ, hd⟩ := (B.ops p n F ρ hfin hρ).2.1.1
  obtain ⟨X, hX⟩ := PolarisationCharacter.polIso B hN hρ hs hη polarization_condition hd hc
  haveI : FiniteDimensional ℚ F := hfin
  obtain ⟨L0, N0, t, hL0, hN0, hexp⟩ := GrothendieckMonodromy₂.grothendieck_monodromy_exp F P hP hpP ρ hρ
  obtain ⟨Y, hY⟩ := NilpotentSkewForm.nilpotent_conj_neg_transpose N0 hN0
  obtain ⟨Nη, hNη, -, hη1⟩ := hη.2.1
  have hG := B.gal.1
  have hfin2 : IsFiniteOverRat (F ⊔ L0) := (hG F L0).2.2.1 hfin hL0
  refine ⟨F ⊔ L0 ⊔ Nη, le_sup_left.trans le_sup_left, (hG _ Nη).2.2.1 hfin2 hNη, X * Y, fun g hg => ?_⟩
  obtain ⟨hgI, hgL⟩ := Subgroup.mem_inf.1 hg
  rw [(hG _ Nη).2.1, (hG F L0).2.1] at hgL
  obtain ⟨⟨hgF, hgL0⟩, hgN⟩ := hgL
  have heps : eps p g = 1 := (((B.frob F hfin).1 P hP).2.2.2.2.2.2 p hpP).2 g hgI
  have hχ : PolarisationCharacter.polarisationChar ι w η g = 1 := by
    apply Units.ext
    rw [PolarisationCharacter.polarisationChar_val B, heps, hη1 g hgN]
    simp
  have hτ : τ g = Y * ρ g * Y⁻¹ := by
    apply Units.ext
    rw [hd g hgF, Units.val_mul, Units.val_mul]
    exact GrothendieckMonodromy₂.dual_exp (ρ g) Y N0 (t g) hN0 (hexp g ⟨hgI, hgF⟩ hgL0) hY
  rw [hX g hgF, twRep, hχ, map_one, one_mul, hτ]
  group

end BasicLawsAssembly
end NonPolarizableAndCovers
end
end
section
namespace NonPolarizableAndCovers

theorem endWeightsOfSymmetricCase_holds : NonPolarizableAndCovers.EndWeightsOfSymmetricCase := EndomorphismWeights.endWeightsOfSymmetricCase_proof

theorem polarisedSymmetricMonodromy_holds : NonPolarizableAndCovers.PolarisedSymmetricMonodromy := BasicLawsAssembly.symP

end NonPolarizableAndCovers
end
section
open scoped Matrix
noncomputable section
namespace NonPolarizableAndCovers
namespace ConjugationSignDetermination
open RegularReciprocity RegularReciprocity.St DworkFamily.St

variable {p n : ℕ} [Fact p.Prime]

theorem semisimple_of_irreducible₂ {K : Fld} {ρ : Rep p n} (hi : Irr K ρ) : IsSemisimpleOver K ρ := by
  intro V hV
  rcases hi V hV with h | h
  · exact ⟨⊤, fun _ _ _ _ => Submodule.mem_top, h ▸ isCompl_bot_top⟩
  · exact ⟨⊥, fun g _ v hv => by rw [(Submodule.mem_bot _).1 hv, Matrix.mulVec_zero]; exact Submodule.zero_mem _,
      h ▸ isCompl_top_bot⟩

theorem complexConj_mem_galPlus {K : Fld} {c : AbsGaloisRat} (hc : IsComplexConjugationElement c) : c ∈ GalP K :=
  Subgroup.mem_sup_right (Subgroup.subset_closure hc)

theorem pair_ex (B : Basic) {K : Fld} (hK : Nice K) {ι : Ql p ≃+* ℂ} {w : ℤ} {η : AbsGaloisRat → ℂˣ} {ρ : Rep p n}
    (hr : IsRep K ρ) (hi : Irr K ρ) (hη : IsConstantSignCharacter K η) (polarization_condition : PolTr K ι w η ρ) {c : AbsGaloisRat} (hc : IsComplexConjugationElement c) :
    ∃ X : GL (Fin n) (Ql p), ∀ g ∈ Gal K, (ρ g).valᵀ * X.val * (ρ (c * g * c)).val =
      (eps p g ^ (-w) * ι.symm (η g)) • X.val := by
  obtain ⟨τ, hd⟩ := (B.ops p n K ρ (AlmostEverywhereUntwisting.nice_fin hK) hr).2.1.1
  obtain ⟨Y, hY⟩ := PolarisationCharacter.polIso B hK hr (semisimple_of_irreducible₂ hi) hη polarization_condition hd hc
  refine ⟨Y⁻¹, fun g hg => ?_⟩
  rw [hY g hg, ← PolarisationCharacter.polarisationChar_val B]
  have e : (twRep (PolarisationCharacter.polarisationChar ι w η) τ g).val = (PolarisationCharacter.polarisationChar ι w η g : Ql p) • (ρ g)⁻¹.valᵀ := by
    rw [twRep, Units.val_mul, hd g hg]
    simp [Matrix.GeneralLinearGroup.scalar, Matrix.smul_eq_diagonal_mul]
  rw [Units.val_mul, Units.val_mul, e]
  have hYY : Y⁻¹.val * Y.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hgg : (ρ g).valᵀ * (ρ g)⁻¹.valᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.transpose_one]
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Y⁻¹.val Y.val, hYY, Matrix.one_mul, ← Matrix.mul_assoc, hgg, Matrix.one_mul]

theorem eps_cc (B : Basic) {c : AbsGaloisRat} (hc : IsComplexConjugationElement c) : eps p c = -1 := B.cm.2.2.2.1 p c hc

theorem sgn_cc {K : Fld} {η : AbsGaloisRat → ℂˣ} (hη : IsConstantSignCharacter K η) {c c' : AbsGaloisRat} (hc : IsComplexConjugationElement c) (hc' : IsComplexConjugationElement c') (B : Basic) :
    η (c * c') = 1 := by
  rw [hη.1 c (complexConj_mem_galPlus hc) c' (complexConj_mem_galPlus hc'), ← hη.2.2 c c' hc hc', ← hη.1 c (complexConj_mem_galPlus hc) c (complexConj_mem_galPlus hc),
    (B.cm.2.1 c hc).1, AlmostEverywhereUntwisting.sgn_one hη]

theorem chi_cg (B : Basic) {K : Fld} (ι : Ql p ≃+* ℂ) (w : ℤ) {η : AbsGaloisRat → ℂˣ} (hη : IsConstantSignCharacter K η) {c : AbsGaloisRat} (hc : IsComplexConjugationElement c)
    {g : AbsGaloisRat} (hg : g ∈ Gal K) :
    eps p (c * g * c) ^ (-w) * ι.symm (η (c * g * c)) = eps p g ^ (-w) * ι.symm (η g) := by
  have hcg : c * g ∈ GalP K := mul_mem (complexConj_mem_galPlus hc) (AlmostEverywhereUntwisting.gal_le K hg)
  have e1 : eps p (c * g * c) = eps p g := by
    rw [AlmostEverywhereUntwisting.eps_mul B, AlmostEverywhereUntwisting.eps_mul B, eps_cc B hc]; ring
  have e2 : η (c * g * c) = η g := by
    rw [hη.1 _ hcg c (complexConj_mem_galPlus hc), hη.1 c (complexConj_mem_galPlus hc) g (AlmostEverywhereUntwisting.gal_le K hg), mul_comm (η c) (η g), mul_assoc,
      ← hη.1 c (complexConj_mem_galPlus hc) c (complexConj_mem_galPlus hc), (B.cm.2.1 c hc).1, AlmostEverywhereUntwisting.sgn_one hη, mul_one]
  rw [e1, e2]

theorem chi_cc (B : Basic) {K : Fld} (ι : Ql p ≃+* ℂ) (w : ℤ) {η : AbsGaloisRat → ℂˣ} (hη : IsConstantSignCharacter K η) {c c' : AbsGaloisRat}
    (hc : IsComplexConjugationElement c) (hc' : IsComplexConjugationElement c') : eps p (c * c') ^ (-w) * ι.symm (η (c * c')) = 1 := by
  rw [AlmostEverywhereUntwisting.eps_mul B, eps_cc B hc, eps_cc B hc', sgn_cc hη hc hc' B]
  simp

theorem signIndependentOfConjugation_proof : SignIndependentOfConjugation := by
  intro p _ n K ι w η ρ hK hr hi hη polarization_condition
  have B := BasicLawsAssembly.basicE
  obtain ⟨_, hcm⟩ := hK
  have hN : Nice K := ⟨inferInstance, Or.inr hcm⟩
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    exact ⟨1, Or.inl rfl, fun c _ => ⟨1, Subsingleton.elim _ _, fun g _ => Subsingleton.elim _ _⟩⟩
  obtain ⟨c₀, hc₀⟩ := B.cm.1
  obtain ⟨X₀, hX₀⟩ := pair_ex B hN hr hi hη polarization_condition hc₀
  obtain ⟨s, hs, hsX⟩ := SchurSignConjugation.sign_of B ι hN hn hi hc₀ (fun g hg => chi_cg B ι w hη hc₀ hg) X₀ hX₀
  exact ⟨s, hs, fun c hc => SchurSignConjugation.move_cc B hN hr hc₀ hc (χ := fun g => eps p g ^ (-w) * ι.symm (η g))
    (chi_cc B ι w hη hc₀ hc) s X₀ hsX hX₀⟩

end ConjugationSignDetermination
end NonPolarizableAndCovers
end
end
section
open DworkFamily.St NumberField
noncomputable section
namespace NonPolarizableAndCovers
open RegularReciprocity RegularReciprocity.St

theorem pureC2_holds : PureC2 := by
  intro p _ K ι a θ f g
  have : NumberField K := ⟨⟩
  have : Finite (DeRhamCharacterPurity.ExtendableEmbedding K p) := Subtype.finite
  let _ := Fintype.ofFinite (DeRhamCharacterPurity.ExtendableEmbedding K p)
  obtain ⟨b₀, w₀, h₀, e₀, hae⟩ := HeckeCharacterPurity.deRham_character_weights_frobenius_norm f g ι
  refine ⟨w₀, fun c ⟨φ, hφ⟩ j => ?_, hae⟩
  obtain ⟨ι', hι⟩ := AbelianSurfaceModularity.GaloisCharacterHeckeWeights.exIota j φ
  obtain ⟨b, w, h, e⟩ := HeckeCharacterWeights.exists_pure_weights_deRham_char f g ι'
  have k1 : a (j.comp (c : Qb →+* Qb)) + a j = w := by
    rw [e, e, add_comm, ← h (ι'.toRingHom.comp (j.comp (algebraMap K Qb)))]
    congr 2
    ext z
    simp [ComplexEmbedding.conjugate_coe_eq, hι, hφ]
  have n0 : (Fintype.card (DeRhamCharacterPurity.ExtendableEmbedding K p) : ℤ) ≠ 0 := by
    have : Nonempty (DeRhamCharacterPurity.ExtendableEmbedding K p) := ⟨⟨_, j, rfl⟩⟩
    exact_mod_cast Fintype.card_ne_zero
  have k2 : w = w₀ := mul_left_cancel₀ n0 ((DeRhamCharacterPurity.card_w ι' h e).trans (DeRhamCharacterPurity.card_w ι h₀ e₀).symm)
  omega

theorem signIndependentOfConjugation_holds : SignIndependentOfConjugation := ConjugationSignDetermination.signIndependentOfConjugation_proof

end NonPolarizableAndCovers
end
end
section
open scoped Matrix Kronecker
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers
namespace PolarisedTensorSquare
open SymmetricAlternatingMatrices SymmetricAlternatingReps RegularReciprocity RegularReciprocity.St DworkFamily.St

section gen
variable {K : Type} [Field K] [CharZero K] {n : ℕ}

theorem symGramWeight_ne_zero (b : ILe n) : (symGramWeight n b : K) ≠ 0 := by
  unfold symGramWeight; split_ifs <;> norm_num

def dG (n : ℕ) : GL (ILe n) K :=
  ⟨Matrix.diagonal (symGramWeight n), Matrix.diagonal fun b => (symGramWeight n b)⁻¹,
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext b; exact mul_inv_cancel₀ (symGramWeight_ne_zero b),
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext b; exact inv_mul_cancel₀ (symGramWeight_ne_zero b)⟩

theorem sq_one {s : K} (hs : s = 1 ∨ s = -1) : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num

theorem sym_pair (s x : K) (hs : s = 1 ∨ s = -1) (X M M' : Matrix (Fin n) (Fin n) K) (hX : Xᵀ = s • X)
    (h : Mᵀ * X * M' = x • X) :
    ((symM M)ᵀ * (Matrix.diagonal (symGramWeight n) * symM X) * symM M' = x ^ 2 • (Matrix.diagonal (symGramWeight n) * symM X)) ∧
    (Matrix.diagonal (symGramWeight n) * symM X)ᵀ = Matrix.diagonal (symGramWeight n) * symM X := by
  constructor
  · rw [← Matrix.mul_assoc, symSquareMatrix_transpose_mul_diagonal, Matrix.mul_assoc, Matrix.mul_assoc,
      ← symSquareMatrix_mul, ← symSquareMatrix_mul, ← Matrix.mul_assoc, h, symSquareMatrix_smul, Matrix.mul_smul]
  · rw [Matrix.transpose_mul, Matrix.diagonal_transpose, symSquareMatrix_transpose_mul_diagonal, hX, symSquareMatrix_smul, sq_one hs, one_smul]

theorem alt_pair (s x : K) (hs : s = 1 ∨ s = -1) (X M M' : Matrix (Fin n) (Fin n) K) (hX : Xᵀ = s • X)
    (h : Mᵀ * X * M' = x • X) :
    (altSquareMatrix M)ᵀ * altSquareMatrix X * altSquareMatrix M' = x ^ 2 • altSquareMatrix X ∧ (altSquareMatrix X)ᵀ = altSquareMatrix X := by
  constructor
  · rw [altSquareMatrix_transpose, ← altSquareMatrix_mul, ← altSquareMatrix_mul, h, altSquareMatrix_smul]
  · rw [altSquareMatrix_transpose, hX, altSquareMatrix_smul, sq_one hs, one_smul]

theorem reindex_tr {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (M : Matrix ι ι K) :
    (Matrix.reindex e e M)ᵀ = Matrix.reindex e e Mᵀ := by
  ext i j; rfl

theorem reindex_smul {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (x : K)
    (M : Matrix ι ι K) : Matrix.reindex e e (x • M) = x • Matrix.reindex e e M := by
  ext i j; rfl
theorem kron_pair {m : ℕ} (s x : K) (hs : s = 1 ∨ s = -1) (X M M' : Matrix (Fin n) (Fin n) K)
    (Y N N' : Matrix (Fin m) (Fin m) K) (hX : Xᵀ = s • X) (hY : Yᵀ = s • Y)
    (h1 : Mᵀ * X * M' = x • X) (h2 : Nᵀ * Y * N' = x • Y) :
    (M ⊗ₖ N)ᵀ * (X ⊗ₖ Y) * (M' ⊗ₖ N') = x ^ 2 • (X ⊗ₖ Y) ∧ (X ⊗ₖ Y)ᵀ = X ⊗ₖ Y := by
  constructor
  · rw [← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, h1, h2,
      Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, sq]
  · rw [← Matrix.kroneckerMap_transpose, hX, hY, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, ← sq,
      sq_one hs, one_smul]

def kroneckerGL₃ {m : ℕ} (X : GL (Fin n) K) (Y : GL (Fin m) K) : GL (Fin n × Fin m) K :=
  ⟨X.val ⊗ₖ Y.val, X⁻¹.val ⊗ₖ Y⁻¹.val, by rw [← Matrix.mul_kronecker_mul, X.mul_inv, Y.mul_inv, Matrix.one_kronecker_one],
    by rw [← Matrix.mul_kronecker_mul, X.inv_mul, Y.inv_mul, Matrix.one_kronecker_one]⟩
end gen

variable {p n : ℕ} [Fact p.Prime]

theorem isPolarisedOfSign_symSquareRep {K : Fld} {s : Ql p} {χ : AbsGaloisRat → Ql p} {ρ : Rep p n} (hs : s = 1 ∨ s = -1) (h : IsPolarisedOfSign K s χ ρ) :
    IsPolarisedOfSign K 1 (fun g => χ g ^ 2) (symSquareRep₂ ρ) := by
  intro c hc
  obtain ⟨X, hXt, hX⟩ := h c hc
  refine ⟨reG (Fintype.equivFin _) (dG n * symSquareGL X), ?_, fun g hg => ?_⟩
  · rw [reindexGL_val, reindex_tr, one_smul]
    exact congrArg _ (sym_pair s 1 hs X.val 1 1 hXt (by simp)).2
  · rw [reindexGL_val, symSquareRep_val, symSquareRep_val, reindex_tr, ← reindex_mul, ← reindex_mul, ← reindex_smul]
    exact congrArg _ (sym_pair s (χ g) hs X.val _ _ hXt (hX g hg)).1

theorem isPolarisedOfSign_altSquareRep {K : Fld} {s : Ql p} {χ : AbsGaloisRat → Ql p} {ρ : Rep p n} (hs : s = 1 ∨ s = -1) (h : IsPolarisedOfSign K s χ ρ) :
    IsPolarisedOfSign K 1 (fun g => χ g ^ 2) (altSquareRep ρ) := by
  intro c hc
  obtain ⟨X, hXt, hX⟩ := h c hc
  refine ⟨reG (Fintype.equivFin _) (altSquareGL X), ?_, fun g hg => ?_⟩
  · rw [reindexGL_val, reindex_tr, one_smul]
    exact congrArg _ (alt_pair s 1 hs X.val 1 1 hXt (by simp)).2
  · rw [reindexGL_val, altSquareRep_val, altSquareRep_val, reindex_tr, ← reindex_mul, ← reindex_mul, ← reindex_smul]
    exact congrArg _ (alt_pair s (χ g) hs X.val _ _ hXt (hX g hg)).1

theorem complexConj_mul_mul_complexConj_mem_gal {K : Fld} (hK : IsCMNumberField₂ K) {c g : AbsGaloisRat} (hc : IsComplexConjugationElement c) (hg : g ∈ Gal K) : c * g * c ∈ Gal K := by
  have B := BasicLawsAssembly.basicE
  obtain ⟨hnf, hcm⟩ := hK
  have hN : Nice K := ⟨hnf, Or.inr hcm⟩
  have hfin := AlmostEverywhereUntwisting.nice_fin hN
  have hmv := (((B.cm.2.2.2.2 K hfin).2.2.2 hN).2 c hc).1
  have hcc : c⁻¹ = c := inv_eq_of_mul_eq_one_right (B.cm.2.1 c hc).1
  have := (hmv g).1 hg
  rwa [hcc] at this

theorem isPolarisedOfSign_tensor {K : Fld} {m : ℕ} {s : Ql p} {χ : AbsGaloisRat → Ql p} {ρ : Rep p n} {σ : Rep p m} {τ : Rep p (n * m)}
    (hK : IsCMNumberField₂ K) (ht : IsTens (Gal K) ρ σ τ) (hs : s = 1 ∨ s = -1) (h1 : IsPolarisedOfSign K s χ ρ) (h2 : IsPolarisedOfSign K s χ σ) :
    IsPolarisedOfSign K 1 (fun g => χ g ^ 2) τ := by
  intro c hc
  obtain ⟨X, hXt, hX⟩ := h1 c hc
  obtain ⟨Y, hYt, hY⟩ := h2 c hc
  refine ⟨reG finProdFinEquiv (kroneckerGL₃ X Y), ?_, fun g hg => ?_⟩
  · rw [reindexGL_val, reindex_tr, one_smul]
    exact congrArg _ (kron_pair s 1 hs X.val 1 1 Y.val 1 1 hXt hYt (by simp) (by simp)).2
  · rw [reindexGL_val, ht g hg, ht _ (complexConj_mul_mul_complexConj_mem_gal hK hc hg), reindex_tr, ← reindex_mul, ← reindex_mul, ← reindex_smul]
    exact congrArg _ (kron_pair s (χ g) hs X.val _ _ Y.val _ _ hXt hYt (hX g hg) (hY g hg)).1

end PolarisedTensorSquare
end NonPolarizableAndCovers
end
end
section
noncomputable section
namespace NonPolarizableAndCovers
open SymmetricAlternatingReps PolarisedTensorSquare TensorSquareSymAltSplitting SquareWeightsDistinct

theorem symAltSquareProperties_holds : SqA := by
  intro p _ n K ρ hK hρ
  exact ⟨⟨_, _, symSquareRep₂ ρ, altSquareRep ρ, isSym_symSquareRep _ ρ, isAlt_altSquareRep _ ρ, isRep_symSquareRep hρ, isRep_altSquareRep hρ,
    fun τ ht => isSum_sq ht, fun s χ hs h => ⟨isPolarisedOfSign_symSquareRep hs h, isPolarisedOfSign_altSquareRep hs h⟩,
    fun μ ν ν' hμ hd hν hν' j => ⟨nodup_sym hμ hd hν j, nodup_alt hμ hd hν' j⟩⟩,
    fun m σ τ s χ ht hs h1 h2 => isPolarisedOfSign_tensor hK ht hs h1 h2⟩

end NonPolarizableAndCovers
end
end
