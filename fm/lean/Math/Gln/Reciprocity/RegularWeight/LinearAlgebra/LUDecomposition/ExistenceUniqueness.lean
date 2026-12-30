import Gln.Reciprocity.RegularWeight.LinearAlgebra.LUDecomposition.UnipotentFactor

noncomputable section
open Matrix ChangeOfWeight.LowerUpperIntegrality

namespace ChangeOfWeight.IwahoriLUDecomposition
variable {F : Type*} [Field F] {m : ℕ}

def LeadingMinorsNeZero (g : Matrix (Fin m) (Fin m) F) : Prop := ∀ (k : ℕ) (hk : k ≤ m), leadingPrincipalMinor g k hk ≠ 0

theorem exists_LU {g : Matrix (Fin m) (Fin m) F} (hD : LeadingMinorsNeZero g) :
    ∃ L U : Matrix (Fin m) (Fin m) F, L.IsLowerTriangular ∧ (∀ i, L i i ≠ 0) ∧ IsUni U ∧
      g = L * U := by
  have hm : ∀ V : Matrix (Fin m) (Fin m) F, IsUni V → ∀ (k : ℕ) (hk : k ≤ m),
      leadingPrincipalMinor (g * V) k hk ≠ 0 := fun V hV k hk => by
    rw [leadingPrincipalMinor_mul_up _ hV.1, leadingPrincipalMinor_uni _ hV, mul_one]; exact hD k hk
  obtain ⟨V, hV, hlow⟩ := elim_exists g fun V hV kk hr =>
    isUnit_iff_ne_zero.2 (pivot_ne_zero_of_leadingPrincipalMinor kk hr (hm V hV _ _))
  refine ⟨g * V, V⁻¹, hlow, fun i => pivot_ne_zero_of_leadingPrincipalMinor i (rowsLow_of_low hlow i) (hm V hV _ _),
    uni_inv hV, ?_⟩
  rw [Matrix.mul_assoc, uni_mul_inv hV, Matrix.mul_one]

theorem low_eq {g L U : Matrix (Fin m) (Fin m) F} (hL : L.IsLowerTriangular)
    (h0 : ∀ i, L i i ≠ 0) (hU : IsUni U) (hg : g = L * U) : low g = L := by
  rw [low, up_eq hL h0 hU hg, hg, Matrix.mul_assoc, uni_mul_inv hU, Matrix.mul_one]

theorem up_uni {g : Matrix (Fin m) (Fin m) F} (hD : LeadingMinorsNeZero g) : IsUni (up g) := by
  obtain ⟨L, U, hL, h0, hU, hg⟩ := exists_LU hD
  rw [up_eq hL h0 hU hg]; exact hU

theorem low_lower {g : Matrix (Fin m) (Fin m) F} (hD : LeadingMinorsNeZero g) :
    (low g).IsLowerTriangular := by
  obtain ⟨L, U, hL, h0, hU, hg⟩ := exists_LU hD
  rw [low_eq hL h0 hU hg]; exact hL

theorem low_diag_ne {g : Matrix (Fin m) (Fin m) F} (hD : LeadingMinorsNeZero g) (i : Fin m) :
    low g i i ≠ 0 := by
  obtain ⟨L, U, hL, h0, hU, hg⟩ := exists_LU hD
  rw [low_eq hL h0 hU hg]; exact h0 i

theorem low_mul_up {g : Matrix (Fin m) (Fin m) F} (hD : LeadingMinorsNeZero g) : low g * up g = g := by
  rw [low, Matrix.mul_assoc, uni_inv_mul (up_uni hD), Matrix.mul_one]

theorem LU_factorization_unique {L U L' U' : Matrix (Fin m) (Fin m) F} (hL : L.IsLowerTriangular)
    (hd : L.det ≠ 0) (hU : IsUni U) (hL' : L'.IsLowerTriangular) (hd' : L'.det ≠ 0)
    (hU' : IsUni U') (he : L * U = L' * U') : L = L' ∧ U = U' := by
  rw [det_of_isLowerTriangular _ hL, Finset.prod_ne_zero_iff] at hd
  rw [det_of_isLowerTriangular _ hL', Finset.prod_ne_zero_iff] at hd'
  have h0 : ∀ i, L i i ≠ 0 := fun i => hd i (Finset.mem_univ i)
  have h0' : ∀ i, L' i i ≠ 0 := fun i => hd' i (Finset.mem_univ i)
  refine ⟨?_, ?_⟩
  · rw [← low_eq hL h0 hU rfl, ← low_eq hL' h0' hU' rfl, he]
  · rw [← up_eq hL h0 hU rfl, ← up_eq hL' h0' hU' rfl, he]

theorem low_diag {g : Matrix (Fin m) (Fin m) F} (hD : LeadingMinorsNeZero g) (i : Fin m) :
    low g i i = leadingPrincipalMinor g ((i : ℕ) + 1) (Nat.succ_le_of_lt i.isLt) / leadingPrincipalMinor g i (le_of_lt i.isLt) := by
  obtain ⟨L, U, hL, h0, hU, hg⟩ := exists_LU hD
  have hk : ∀ (k : ℕ) (hk : k ≤ m), leadingPrincipalMinor g k hk = leadingPrincipalMinor L k hk := fun k hk => by
    rw [hg, leadingPrincipalMinor_low_mul _ hL, leadingPrincipalMinor_uni _ hU, mul_one]
  rw [low_eq hL h0 hU hg, hk, hk, leadingPrincipalMinor_succ_rows i (rowsLow_of_low hL i)]
  exact (mul_div_cancel_left₀ _ (leadingPrincipalMinor_ne_of_low hL h0 _ _)).symm

theorem leadingMinorsNeZero_of_eq_lower_mul_upper {g L U : Matrix (Fin m) (Fin m) F} (hL : L.IsLowerTriangular)
    (h0 : ∀ i, L i i ≠ 0) (hU : IsUni U) (hg : g = L * U) : LeadingMinorsNeZero g := fun k hk => by
  rw [hg, leadingPrincipalMinor_low_mul _ hL, leadingPrincipalMinor_uni _ hU, mul_one]; exact leadingPrincipalMinor_ne_of_low hL h0 k hk

theorem cocycle {g h : Matrix (Fin m) (Fin m) F} (hg : LeadingMinorsNeZero g) (hh : LeadingMinorsNeZero (up g * h)) :
    LeadingMinorsNeZero (g * h) ∧ up (g * h) = up (up g * h) ∧ low (g * h) = low g * low (up g * h) := by
  have hL : (low g * low (up g * h)).IsLowerTriangular := (low_lower hg).mul (low_lower hh)
  have h0 : ∀ i, (low g * low (up g * h)) i i ≠ 0 := fun i => by
    rw [diag_mul_low (low_lower hg) (low_lower hh)]
    exact mul_ne_zero (low_diag_ne hg i) (low_diag_ne hh i)
  have he : g * h = (low g * low (up g * h)) * up (up g * h) := by
    rw [Matrix.mul_assoc, low_mul_up hh, ← Matrix.mul_assoc, low_mul_up hg]
  exact ⟨leadingMinorsNeZero_of_eq_lower_mul_upper hL h0 (up_uni hh) he, up_eq hL h0 (up_uni hh) he,
    low_eq hL h0 (up_uni hh) he⟩

theorem up_low_torus {n : Matrix (Fin m) (Fin m) F} (hn : IsUni n) {ϖ : F} (hϖ : ϖ ≠ 0)
    (a : Fin m → ℕ) :
    LeadingMinorsNeZero (n * diagonal fun i => ϖ ^ a i) ∧
    up (n * diagonal fun i => ϖ ^ a i) =
      diagonal (fun i => (ϖ ^ a i)⁻¹) * n * diagonal (fun i => ϖ ^ a i) ∧
    low (n * diagonal fun i => ϖ ^ a i) = diagonal fun i => ϖ ^ a i := by
  have ht : (diagonal fun i => ϖ ^ a i).IsLowerTriangular := fun i j h =>
    diagonal_apply_ne _ (ne_of_lt (OrderDual.toDual_lt_toDual.1 h))
  have h0 : ∀ i, (diagonal fun i => ϖ ^ a i) i i ≠ 0 := fun i => by
    rw [diagonal_apply_eq]; exact pow_ne_zero _ hϖ
  have hu : IsUni (diagonal (fun i => (ϖ ^ a i)⁻¹) * n * diagonal (fun i => ϖ ^ a i)) := by
    refine ⟨fun i j h => ?_, fun i => ?_⟩
    · simp only [mul_diagonal, diagonal_mul, hn.1 h, mul_zero, zero_mul]
    · simp only [mul_diagonal, diagonal_mul, hn.2 i, mul_one]
      exact inv_mul_cancel₀ (pow_ne_zero _ hϖ)
  have he : n * diagonal (fun i => ϖ ^ a i) = diagonal (fun i => ϖ ^ a i) *
      (diagonal (fun i => (ϖ ^ a i)⁻¹) * n * diagonal (fun i => ϖ ^ a i)) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, diagonal_mul_diagonal]
    have : (fun i => ϖ ^ a i * (ϖ ^ a i)⁻¹) = fun _ => (1 : F) := by
      funext i; exact mul_inv_cancel₀ (pow_ne_zero _ hϖ)
    rw [this, diagonal_one, Matrix.one_mul]
  exact ⟨leadingMinorsNeZero_of_eq_lower_mul_upper ht h0 hu he, up_eq ht h0 hu he, low_eq ht h0 hu he⟩

end ChangeOfWeight.IwahoriLUDecomposition
