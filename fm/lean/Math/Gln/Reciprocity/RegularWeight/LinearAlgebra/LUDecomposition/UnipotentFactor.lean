import Gln.Reciprocity.RegularWeight.LinearAlgebra.LUDecomposition.LeadingMinors

noncomputable section
open Matrix

namespace ChangeOfWeight.IwahoriLUDecomposition
variable {F : Type*} [Field F] {m : ℕ}

def leadingColumnsWith (i j : Fin m) : Fin ((i : ℕ) + 1) → Fin m :=
  fun b => if hb : (b : ℕ) < i then ⟨b, lt_trans hb i.isLt⟩ else j

def up (g : Matrix (Fin m) (Fin m) F) : Matrix (Fin m) (Fin m) F :=
  Matrix.of fun i j =>
    if i < j then
      (g.submatrix (Fin.castLE (Nat.succ_le_of_lt i.isLt)) (leadingColumnsWith i j)).det /
        leadingPrincipalMinor g ((i : ℕ) + 1) (Nat.succ_le_of_lt i.isLt)
    else if i = j then 1 else 0

def low (g : Matrix (Fin m) (Fin m) F) : Matrix (Fin m) (Fin m) F := g * (up g)⁻¹

end ChangeOfWeight.IwahoriLUDecomposition

namespace ChangeOfWeight.LowerUpperIntegrality
open ChangeOfWeight.IwahoriLUDecomposition
variable {F : Type*} [Field F] {m : ℕ}

theorem rowsLow_of_low {L : Matrix (Fin m) (Fin m) F} (hL : L.IsLowerTriangular) (k : ℕ) :
    RowsLow L k := fun _ _ _ h => hL (OrderDual.toDual_lt_toDual.2 h)

theorem leadingPrincipalMinor_succ_rows {h : Matrix (Fin m) (Fin m) F} (kk : Fin m) (hr : RowsLow h kk) :
    leadingPrincipalMinor h ((kk : ℕ) + 1) (Nat.succ_le_of_lt kk.isLt) =
      leadingPrincipalMinor h kk (le_of_lt kk.isLt) * h kk kk := by
  have hlo : (lead h ((kk : ℕ) + 1) (Nat.succ_le_of_lt kk.isLt)).IsLowerTriangular := by
    intro a b hab
    have hab' : a < b := OrderDual.toDual_lt_toDual.1 hab
    have := b.isLt
    exact hr _ _ (by simp only [Fin.val_castLE]; rw [Fin.lt_def] at hab'; omega)
      ((castLE_lt_iff _ a b).2 hab')
  have hlo' : (lead h kk (le_of_lt kk.isLt)).IsLowerTriangular := by
    intro a b hab
    have hab' : a < b := OrderDual.toDual_lt_toDual.1 hab
    have := b.isLt
    exact hr _ _ (by simp only [Fin.val_castLE]; rw [Fin.lt_def] at hab'; omega)
      ((castLE_lt_iff _ a b).2 hab')
  rw [leadingPrincipalMinor, leadingPrincipalMinor, det_of_isLowerTriangular _ hlo, det_of_isLowerTriangular _ hlo',
    Fin.prod_univ_castSucc]
  rfl

theorem pivot_ne_zero_of_leadingPrincipalMinor {h : Matrix (Fin m) (Fin m) F} (kk : Fin m) (hr : RowsLow h kk)
    (hD : leadingPrincipalMinor h ((kk : ℕ) + 1) (Nat.succ_le_of_lt kk.isLt) ≠ 0) : h kk kk ≠ 0 := by
  rw [leadingPrincipalMinor_succ_rows kk hr] at hD
  exact right_ne_zero_of_mul hD

theorem leadingPrincipalMinor_ne_of_low {L : Matrix (Fin m) (Fin m) F} (hL : L.IsLowerTriangular)
    (h0 : ∀ i, L i i ≠ 0) (k : ℕ) (hk : k ≤ m) : leadingPrincipalMinor L k hk ≠ 0 := by
  rw [leadingPrincipalMinor_low hk hL]
  exact Finset.prod_ne_zero_iff.2 fun i _ => h0 _

theorem det_leadingColumnsWith_of_unitriangular {U : Matrix (Fin m) (Fin m) F} (hU : IsUni U) (i j : Fin m) :
    (U.submatrix (Fin.castLE (Nat.succ_le_of_lt i.isLt)) (leadingColumnsWith i j)).det = U i j := by
  have hup : (U.submatrix (Fin.castLE (Nat.succ_le_of_lt i.isLt)) (leadingColumnsWith i j)).IsUpperTriangular := by
    intro a b hab
    have hab' : b < a := hab
    have hb : (b : ℕ) < i := by have := a.isLt; rw [Fin.lt_def] at hab'; omega
    simp only [submatrix_apply, leadingColumnsWith, dif_pos hb]
    exact hU.1 (show id (⟨b, _⟩ : Fin m) < id (Fin.castLE _ a) from by
      simp only [id, Fin.lt_def, Fin.val_castLE]; rw [Fin.lt_def] at hab'; exact hab')
  rw [det_of_isUpperTriangular hup, Fin.prod_univ_castSucc]
  have h1 : ∀ a : Fin (i : ℕ), U.submatrix (Fin.castLE (Nat.succ_le_of_lt i.isLt)) (leadingColumnsWith i j)
      a.castSucc a.castSucc = 1 := by
    intro a
    simp only [submatrix_apply, leadingColumnsWith, Fin.val_castSucc, dif_pos a.isLt]
    rw [← hU.2 ⟨a, lt_trans a.isLt i.isLt⟩]
    rfl
  simp only [h1, Finset.prod_const_one, one_mul, submatrix_apply, leadingColumnsWith, Fin.val_last,
    lt_irrefl, dif_neg, not_false_eq_true]
  rfl

end ChangeOfWeight.LowerUpperIntegrality

namespace ChangeOfWeight.IwahoriLUDecomposition
open ChangeOfWeight.LowerUpperIntegrality
variable {F : Type*} [Field F] {m : ℕ}

theorem up_eq {g L U : Matrix (Fin m) (Fin m) F} (hL : L.IsLowerTriangular)
    (h0 : ∀ i, L i i ≠ 0) (hU : IsUni U) (hg : g = L * U) : up g = U := by
  ext i j
  simp only [up, of_apply]
  rcases lt_trichotomy i j with hij | hij | hij
  · rw [if_pos hij, hg, sub_mul_low _ _ hL, det_mul, det_leadingColumnsWith_of_unitriangular hU, leadingPrincipalMinor_low_mul _ hL,
      leadingPrincipalMinor_uni _ hU, mul_one]
    exact mul_div_cancel_left₀ _ (leadingPrincipalMinor_ne_of_low hL h0 ((i : ℕ) + 1) (Nat.succ_le_of_lt i.isLt))
  · subst hij; simp [hU.2]
  · rw [if_neg (not_lt_of_gt hij), if_neg (ne_of_gt hij), hU.1 (show id j < id i from hij)]

end ChangeOfWeight.IwahoriLUDecomposition
