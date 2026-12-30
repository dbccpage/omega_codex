import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination
section

noncomputable section
open Matrix

namespace ChangeOfWeight.IwahoriLUDecomposition
variable {R : Type*} [CommRing R] {m : ℕ}

def IsUni (M : Matrix (Fin m) (Fin m) R) : Prop := M.IsUpperTriangular ∧ ∀ i, M i i = 1

def lead (g : Matrix (Fin m) (Fin m) R) (k : ℕ) (hk : k ≤ m) : Matrix (Fin k) (Fin k) R :=
  g.submatrix (Fin.castLE hk) (Fin.castLE hk)

def leadingPrincipalMinor (g : Matrix (Fin m) (Fin m) R) (k : ℕ) (hk : k ≤ m) : R := (lead g k hk).det

end ChangeOfWeight.IwahoriLUDecomposition

namespace ChangeOfWeight.LowerUpperIntegrality
open ChangeOfWeight.IwahoriLUDecomposition
variable {R : Type*} [CommRing R] {m : ℕ}

theorem sum_castLE {k : ℕ} (hk : k ≤ m) (f : Fin m → R)
    (hf : ∀ x : Fin m, k ≤ (x : ℕ) → f x = 0) :
    ∑ x, f x = ∑ y : Fin k, f (Fin.castLE hk y) := by
  rw [show (∑ y : Fin k, f (Fin.castLE hk y)) = ∑ x ∈ Finset.univ.map (Fin.castLEEmb hk), f x from
    (Finset.sum_map Finset.univ (Fin.castLEEmb hk) f).symm]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  apply hf
  by_contra h
  exact hx (Finset.mem_map.2 ⟨⟨x, not_le.1 h⟩, Finset.mem_univ _, rfl⟩)

theorem castLE_lt {k : ℕ} (hk : k ≤ m) (a : Fin k) (x : Fin m) (hx : k ≤ (x : ℕ)) :
    Fin.castLE hk a < x := by
  have := a.isLt
  rw [Fin.lt_def]
  simp only [Fin.val_castLE]
  omega

theorem castLE_lt_iff {k : ℕ} (hk : k ≤ m) (a b : Fin k) :
    Fin.castLE hk a < Fin.castLE hk b ↔ a < b := by
  simp only [Fin.lt_def, Fin.val_castLE]

theorem sub_mul_low {k : ℕ} (hk : k ≤ m) {ι : Type*} (c : ι → Fin m)
    {L U : Matrix (Fin m) (Fin m) R} (hL : L.IsLowerTriangular) :
    (L * U).submatrix (Fin.castLE hk) c =
      L.submatrix (Fin.castLE hk) (Fin.castLE hk) * U.submatrix (Fin.castLE hk) c := by
  ext a b
  simp only [submatrix_apply, mul_apply]
  apply sum_castLE hk (fun x => L (Fin.castLE hk a) x * U x (c b))
  intro x hx
  rw [hL (OrderDual.toDual_lt_toDual.2 (castLE_lt hk a x hx)), zero_mul]

theorem mul_sub_up {k : ℕ} (hk : k ≤ m) {ι : Type*} (r : ι → Fin m)
    {h U : Matrix (Fin m) (Fin m) R} (hU : U.IsUpperTriangular) :
    (h * U).submatrix r (Fin.castLE hk) =
      h.submatrix r (Fin.castLE hk) * U.submatrix (Fin.castLE hk) (Fin.castLE hk) := by
  ext a b
  simp only [submatrix_apply, mul_apply]
  apply sum_castLE hk (fun x => h (r a) x * U x (Fin.castLE hk b))
  intro x hx
  rw [hU (show id (Fin.castLE hk b) < id x from castLE_lt hk b x hx), mul_zero]

theorem lead_up {k : ℕ} (hk : k ≤ m) {U : Matrix (Fin m) (Fin m) R} (hU : U.IsUpperTriangular) :
    (lead U k hk).IsUpperTriangular := fun i j h =>
  hU (show id (Fin.castLE hk j) < id (Fin.castLE hk i) from (castLE_lt_iff hk j i).2 h)

theorem lead_low {k : ℕ} (hk : k ≤ m) {L : Matrix (Fin m) (Fin m) R}
    (hL : L.IsLowerTriangular) : (lead L k hk).IsLowerTriangular := fun i j h =>
  hL (OrderDual.toDual_lt_toDual.2 ((castLE_lt_iff hk i j).2 (OrderDual.toDual_lt_toDual.1 h)))

theorem leadingPrincipalMinor_low {k : ℕ} (hk : k ≤ m) {L : Matrix (Fin m) (Fin m) R}
    (hL : L.IsLowerTriangular) :
    leadingPrincipalMinor L k hk = ∏ i : Fin k, L (Fin.castLE hk i) (Fin.castLE hk i) := by
  rw [leadingPrincipalMinor, det_of_isLowerTriangular _ (lead_low hk hL)]
  rfl

theorem leadingPrincipalMinor_up {k : ℕ} (hk : k ≤ m) {U : Matrix (Fin m) (Fin m) R}
    (hU : U.IsUpperTriangular) :
    leadingPrincipalMinor U k hk = ∏ i : Fin k, U (Fin.castLE hk i) (Fin.castLE hk i) := by
  rw [leadingPrincipalMinor, det_of_isUpperTriangular (lead_up hk hU)]
  rfl

theorem leadingPrincipalMinor_uni {k : ℕ} (hk : k ≤ m) {U : Matrix (Fin m) (Fin m) R} (hU : IsUni U) :
    leadingPrincipalMinor U k hk = 1 := by
  rw [leadingPrincipalMinor_up hk hU.1]
  simp [hU.2]

theorem leadingPrincipalMinor_low_mul {k : ℕ} (hk : k ≤ m) {L U : Matrix (Fin m) (Fin m) R}
    (hL : L.IsLowerTriangular) : leadingPrincipalMinor (L * U) k hk = leadingPrincipalMinor L k hk * leadingPrincipalMinor U k hk := by
  simp only [leadingPrincipalMinor, lead]
  rw [sub_mul_low hk _ hL, det_mul]

theorem leadingPrincipalMinor_mul_up {k : ℕ} (hk : k ≤ m) {h U : Matrix (Fin m) (Fin m) R}
    (hU : U.IsUpperTriangular) : leadingPrincipalMinor (h * U) k hk = leadingPrincipalMinor h k hk * leadingPrincipalMinor U k hk := by
  simp only [leadingPrincipalMinor, lead]
  rw [mul_sub_up hk _ hU, det_mul]

theorem det_uni {U : Matrix (Fin m) (Fin m) R} (hU : IsUni U) : U.det = 1 := by
  rw [det_of_isUpperTriangular hU.1]
  simp [hU.2]

theorem diag_mul_up {A B : Matrix (Fin m) (Fin m) R} (hA : A.IsUpperTriangular)
    (hB : B.IsUpperTriangular) (i : Fin m) : (A * B) i i = A i i * B i i := by
  rw [mul_apply, Finset.sum_eq_single i]
  · intro x _ hx
    rcases lt_or_gt_of_ne hx with h | h
    · rw [hA (show id x < id i from h), zero_mul]
    · rw [hB (show id i < id x from h), mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem diag_mul_low {A B : Matrix (Fin m) (Fin m) R} (hA : A.IsLowerTriangular)
    (hB : B.IsLowerTriangular) (i : Fin m) : (A * B) i i = A i i * B i i := by
  rw [mul_apply, Finset.sum_eq_single i]
  · intro x _ hx
    rcases lt_or_gt_of_ne hx with h | h
    · rw [hB (OrderDual.toDual_lt_toDual.2 h), mul_zero]
    · rw [hA (OrderDual.toDual_lt_toDual.2 h), zero_mul]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem uni_mul {U V : Matrix (Fin m) (Fin m) R} (hU : IsUni U) (hV : IsUni V) :
    IsUni (U * V) :=
  ⟨hU.1.mul hV.1, fun i => by rw [diag_mul_up hU.1 hV.1, hU.2, hV.2, one_mul]⟩

theorem uni_one : IsUni (1 : Matrix (Fin m) (Fin m) R) :=
  ⟨fun _ _ h => one_apply_ne (ne_of_gt h), fun i => one_apply_eq i⟩

theorem uni_inv {U : Matrix (Fin m) (Fin m) R} (hU : IsUni U) : IsUni U⁻¹ := by
  have hd : IsUnit U.det := by rw [det_uni hU]; exact isUnit_one
  let _ := invertibleOfIsUnitDet U hd
  have hi : U⁻¹.IsUpperTriangular := blockTriangular_inv_of_blockTriangular hU.1
  refine ⟨hi, fun i => ?_⟩
  have := congrFun (congrFun (nonsing_inv_mul U hd) i) i
  rw [diag_mul_up hi hU.1, hU.2, mul_one, one_apply_eq] at this
  exact this

theorem uni_inv_mul {U : Matrix (Fin m) (Fin m) R} (hU : IsUni U) : U⁻¹ * U = 1 :=
  nonsing_inv_mul U (by rw [det_uni hU]; exact isUnit_one)

theorem uni_mul_inv {U : Matrix (Fin m) (Fin m) R} (hU : IsUni U) : U * U⁻¹ = 1 :=
  mul_nonsing_inv U (by rw [det_uni hU]; exact isUnit_one)

end ChangeOfWeight.LowerUpperIntegrality
end
end
section

noncomputable section
open Matrix ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality

namespace ChangeOfWeight.GoodLowerTriangular
variable {R : Type*} [CommRing R] {m : ℕ}

def IsRegularLowerTriangular (L : Matrix (Fin m) (Fin m) R) : Prop :=
  L.IsLowerTriangular ∧ ∀ i, L i i ∈ nonZeroDivisors R

theorem isRegularLowerTriangular_mul {A B : Matrix (Fin m) (Fin m) R} (hA : IsRegularLowerTriangular A) (hB : IsRegularLowerTriangular B) :
    IsRegularLowerTriangular (A * B) :=
  ⟨hA.1.mul hB.1, fun i => by
    rw [diag_mul_low hA.1 hB.1]; exact Submonoid.mul_mem _ (hA.2 i) (hB.2 i)⟩

theorem isRegularLowerTriangular_one : IsRegularLowerTriangular (1 : Matrix (Fin m) (Fin m) R) :=
  ⟨fun i j h => Matrix.one_apply_ne (ne_of_lt (OrderDual.toDual_lt_toDual.1 h)),
    fun i => by rw [Matrix.one_apply_eq]; exact Submonoid.one_mem _⟩

theorem isRegularLowerTriangular_of_isUnit {L : Matrix (Fin m) (Fin m) R} (hL : L.IsLowerTriangular)
    (h0 : ∀ i, IsUnit (L i i)) : IsRegularLowerTriangular L :=
  ⟨hL, fun i => (h0 i).mem_nonZeroDivisors⟩

theorem uni_eq_one {V B : Matrix (Fin m) (Fin m) R} (hV : IsUni V) (hB : IsRegularLowerTriangular B)
    (hVB : (V * B).IsLowerTriangular) : V = 1 := by
  have key : ∀ d : ℕ, ∀ i j : Fin m, m - (j : ℕ) = d → i < j → V i j = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro i j hd hij
      have h0 : (V * B) i j = 0 := hVB (OrderDual.toDual_lt_toDual.2 hij)
      rw [mul_apply, Finset.sum_eq_single j] at h0
      · exact (mul_right_mem_nonZeroDivisors_eq_zero_iff (hB.2 j)).1 h0
      · intro x _ hx
        rcases lt_or_gt_of_ne hx with h | h
        · rw [hB.1 (OrderDual.toDual_lt_toDual.2 h), mul_zero]
        · have hlt : m - (x : ℕ) < d := by have := x.isLt; have : (j : ℕ) < x := h; omega
          rw [ih _ hlt i x rfl (lt_trans hij h), zero_mul]
      · intro h; exact absurd (Finset.mem_univ j) h
  ext i j
  rcases lt_trichotomy i j with h | h | h
  · rw [key _ i j rfl h, Matrix.one_apply_ne (ne_of_lt h)]
  · subst h; rw [hV.2, Matrix.one_apply_eq]
  · rw [hV.1 (show id j < id i from h), Matrix.one_apply_ne (ne_of_gt h)]

theorem upper_lower_factorization_unique {N B N' B' : Matrix (Fin m) (Fin m) R} (hN : IsUni N) (hN' : IsUni N')
    (hB : IsRegularLowerTriangular B) (hB' : B'.IsLowerTriangular) (h : N * B = N' * B') : N = N' ∧ B = B' := by
  have hX : IsUni (N'⁻¹ * N) := uni_mul (uni_inv hN') hN
  have he : N'⁻¹ * N * B = B' := by
    rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, uni_inv_mul hN', Matrix.one_mul]
  have h1 := uni_eq_one hX hB (he ▸ hB')
  have hNN : N = N' := by
    calc N = N' * (N'⁻¹ * N) := by rw [← Matrix.mul_assoc, uni_mul_inv hN', Matrix.one_mul]
      _ = N' := by rw [h1, Matrix.mul_one]
  refine ⟨hNN, ?_⟩
  subst hNN
  calc B = N⁻¹ * (N * B) := by rw [← Matrix.mul_assoc, uni_inv_mul hN, Matrix.one_mul]
    _ = B' := by rw [h, ← Matrix.mul_assoc, uni_inv_mul hN, Matrix.one_mul]

def DiagonalPow (ϖ : R) (e : Fin m → ℕ) : Matrix (Fin m) (Fin m) R := diagonal fun i => ϖ ^ e i

def upperPowerConj (ϖ : R) (e : Fin m → ℕ) (n : Matrix (Fin m) (Fin m) R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j => n i j * ϖ ^ (e i - e j)

def lowerPowerConj (ϖ : R) (e : Fin m → ℕ) (B : Matrix (Fin m) (Fin m) R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j => B i j * ϖ ^ (e j - e i)

variable {ϖ : R} {e : Fin m → ℕ}

theorem upperPowerConj_uni {n : Matrix (Fin m) (Fin m) R} (hn : IsUni n) : IsUni (upperPowerConj ϖ e n) :=
  ⟨fun i j h => by simp [upperPowerConj, hn.1 h], fun i => by simp [upperPowerConj, hn.2]⟩

theorem tconj_mul_diagonalPow (he : Antitone e) {n : Matrix (Fin m) (Fin m) R} (hn : IsUni n) :
    upperPowerConj ϖ e n * DiagonalPow ϖ e = DiagonalPow ϖ e * n := by
  ext i j
  simp only [upperPowerConj, DiagonalPow, mul_diagonal, diagonal_mul, of_apply]
  rcases le_or_gt i j with h | h
  · rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (he h), mul_comm]
  · rw [hn.1 (show id j < id i from h)]; ring

theorem diagonalPow_mul_lowerPowerConj (he : Antitone e) {B : Matrix (Fin m) (Fin m) R}
    (hB : B.IsLowerTriangular) : DiagonalPow ϖ e * lowerPowerConj ϖ e B = B * DiagonalPow ϖ e := by
  ext i j
  simp only [lowerPowerConj, DiagonalPow, mul_diagonal, diagonal_mul, of_apply]
  rcases le_or_gt j i with h | h
  · rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' (he h)]
  · rw [hB (OrderDual.toDual_lt_toDual.2 h)]; ring

theorem lowerPowerConj_lower {B : Matrix (Fin m) (Fin m) R} (hB : B.IsLowerTriangular) :
    (lowerPowerConj ϖ e B).IsLowerTriangular := fun i j h => by
  simp [lowerPowerConj, hB h]

theorem lowerPowerConj_diag (B : Matrix (Fin m) (Fin m) R) (i : Fin m) : lowerPowerConj ϖ e B i i = B i i := by
  simp [lowerPowerConj]

theorem isRegularLowerTriangular_lowerPowerConj {B : Matrix (Fin m) (Fin m) R} (hB : IsRegularLowerTriangular B) : IsRegularLowerTriangular (lowerPowerConj ϖ e B) :=
  ⟨lowerPowerConj_lower hB.1, fun i => by rw [lowerPowerConj_diag]; exact hB.2 i⟩

theorem isRegularLowerTriangular_diagonalPow (hϖ : ϖ ∈ nonZeroDivisors R) : IsRegularLowerTriangular (DiagonalPow ϖ e) :=
  ⟨fun i j h => diagonal_apply_ne _ (ne_of_lt (OrderDual.toDual_lt_toDual.1 h)),
    fun i => by rw [DiagonalPow, diagonal_apply_eq]; exact pow_mem hϖ _⟩

def scaledReverseExponent (m s : ℕ) : Fin m → ℕ := fun i => s * (m - 1 - i)

theorem scaledReverseExponent_antitone (s : ℕ) : Antitone (scaledReverseExponent m s) := fun i j h =>
  Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (show (i : ℕ) ≤ j from h) _)

theorem scaledReverseExponent_sub (s : ℕ) {i j : Fin m} (h : i ≤ j) : scaledReverseExponent m s i - scaledReverseExponent m s j = s * ((j : ℕ) - i) := by
  simp only [scaledReverseExponent]
  rw [← Nat.mul_sub]
  congr 1
  have := j.isLt; have : (i : ℕ) ≤ j := h
  omega

def InContractedUnipotent (ϖ : R) (s : ℕ) (v : Matrix (Fin m) (Fin m) R) : Prop :=
  IsUni v ∧ ∃ w, IsUni w ∧ v * DiagonalPow ϖ (scaledReverseExponent m s) = DiagonalPow ϖ (scaledReverseExponent m s) * w

theorem inContractedUnipotent_one (s : ℕ) : InContractedUnipotent ϖ s (1 : Matrix (Fin m) (Fin m) R) :=
  ⟨uni_one, 1, uni_one, by rw [Matrix.one_mul, Matrix.mul_one]⟩

theorem inContractedUnipotent_mul {s : ℕ} {v v' : Matrix (Fin m) (Fin m) R} (h : InContractedUnipotent ϖ s v) (h' : InContractedUnipotent ϖ s v') :
    InContractedUnipotent ϖ s (v * v') := by
  obtain ⟨hv, w, hw, he⟩ := h
  obtain ⟨hv', w', hw', he'⟩ := h'
  exact ⟨uni_mul hv hv', w * w', uni_mul hw hw', by
    rw [Matrix.mul_assoc, he', ← Matrix.mul_assoc, he, Matrix.mul_assoc]⟩

theorem inContractedUnipotent_inv {s : ℕ} {v : Matrix (Fin m) (Fin m) R} (h : InContractedUnipotent ϖ s v) : InContractedUnipotent ϖ s v⁻¹ := by
  obtain ⟨hv, w, hw, he⟩ := h
  refine ⟨uni_inv hv, w⁻¹, uni_inv hw, ?_⟩
  calc v⁻¹ * DiagonalPow ϖ (scaledReverseExponent m s) = v⁻¹ * (DiagonalPow ϖ (scaledReverseExponent m s) * w) * w⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, uni_mul_inv hw, Matrix.mul_one]
    _ = DiagonalPow ϖ (scaledReverseExponent m s) * w⁻¹ := by
        rw [← he, ← Matrix.mul_assoc, uni_inv_mul hv, Matrix.one_mul]

theorem inContractedUnipotent_upperPowerConj (s : ℕ) {w : Matrix (Fin m) (Fin m) R} (hw : IsUni w) :
    InContractedUnipotent ϖ s (upperPowerConj ϖ (scaledReverseExponent m s) w) :=
  ⟨upperPowerConj_uni hw, w, hw, tconj_mul_diagonalPow (scaledReverseExponent_antitone s) hw⟩

end ChangeOfWeight.GoodLowerTriangular
end
end
section

noncomputable section
open Matrix ChangeOfWeight.IwahoriLUDecomposition

namespace ChangeOfWeight.LowerUpperIntegrality
variable {R : Type*} [CommRing R] {m : ℕ}

def RowsLow (h : Matrix (Fin m) (Fin m) R) (k : ℕ) : Prop :=
  ∀ r j : Fin m, (r : ℕ) < k → r < j → h r j = 0

def rowEliminationMatrix (h : Matrix (Fin m) (Fin m) R) (kk : Fin m) (c : R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j => if i = kk ∧ kk < j then -(h kk j * c) else 0

theorem elim_uni (h : Matrix (Fin m) (Fin m) R) (kk : Fin m) (c : R) :
    IsUni (1 + rowEliminationMatrix h kk c) := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · have hij' : j < i := hij
    have : ¬ (i = kk ∧ kk < j) := fun ⟨h1, h2⟩ => by subst h1; exact lt_asymm hij' h2
    simp [rowEliminationMatrix, this, one_apply_ne (ne_of_gt hij')]
  · have : ¬ (i = kk ∧ kk < i) := fun ⟨h1, h2⟩ => by subst h1; exact lt_irrefl _ h2
    simp only [rowEliminationMatrix, Matrix.add_apply, one_apply_eq, of_apply, this, if_false, add_zero]

theorem elim_apply (h : Matrix (Fin m) (Fin m) R) (kk : Fin m) (c : R) (r j : Fin m) :
    (h * (1 + rowEliminationMatrix h kk c)) r j =
      h r j + h r kk * (if kk < j then -(h kk j * c) else 0) := by
  rw [mul_add, mul_one, Matrix.add_apply, mul_apply, Finset.sum_eq_single kk]
  · simp [rowEliminationMatrix]
  · intro x _ hx
    simp [rowEliminationMatrix, hx]
  · intro hk; exact absurd (Finset.mem_univ kk) hk

theorem elim_step (h : Matrix (Fin m) (Fin m) R) (kk : Fin m) (hr : RowsLow h kk)
    (hu : IsUnit (h kk kk)) :
    RowsLow (h * (1 + rowEliminationMatrix h kk (hu.unit⁻¹ : Rˣ))) ((kk : ℕ) + 1) := by
  intro r j hrk hrj
  rw [elim_apply]
  rcases Nat.lt_succ_iff_lt_or_eq.1 hrk with h1 | h1
  · have hk : r < kk := Fin.lt_def.2 h1
    rw [hr r j h1 hrj, hr r kk h1 hk]
    ring
  · have hk : r = kk := Fin.ext h1
    subst hk
    rw [if_pos hrj]
    have : h r r * (hu.unit⁻¹ : Rˣ) = 1 := hu.mul_val_inv
    linear_combination (-(h r j)) * this

theorem elim_exists (h : Matrix (Fin m) (Fin m) R)
    (hp : ∀ V : Matrix (Fin m) (Fin m) R, IsUni V → ∀ kk : Fin m, RowsLow (h * V) kk →
      IsUnit ((h * V) kk kk)) :
    ∃ V : Matrix (Fin m) (Fin m) R, IsUni V ∧ (h * V).IsLowerTriangular := by
  have key : ∀ k : ℕ, k ≤ m → ∃ V : Matrix (Fin m) (Fin m) R, IsUni V ∧ RowsLow (h * V) k := by
    intro k
    induction k with
    | zero => intro _; exact ⟨1, uni_one, fun r _ hr _ => absurd hr (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      obtain ⟨V, hV, hr⟩ := ih (Nat.le_of_succ_le hk)
      let kk : Fin m := ⟨k, hk⟩
      have hu := hp V hV kk hr
      refine ⟨V * (1 + rowEliminationMatrix (h * V) kk (hu.unit⁻¹ : Rˣ)), uni_mul hV (elim_uni _ _ _), ?_⟩
      rw [← Matrix.mul_assoc]
      exact elim_step (h * V) kk hr hu
  obtain ⟨V, hV, hr⟩ := key m le_rfl
  exact ⟨V, hV, fun i j hij => hr i j i.isLt (OrderDual.toDual_lt_toDual.1 hij)⟩

end ChangeOfWeight.LowerUpperIntegrality
end
end
