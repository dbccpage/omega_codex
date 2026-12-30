import Gln.Reciprocity.RegularWeight.LinearAlgebra.LUDecomposition.LeadingMinors
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.IwahoriMonoid
import Gln.Reciprocity.RegularWeight.Families.AnalyticFunctions.LowerFactorWeight
section

noncomputable section
open Matrix ChangeOfWeight.LowerUpperIntegrality

namespace ChangeOfWeight.IwahoriLUDecomposition
variable {O : Type*} [CommRing O] {m : ℕ}

def BelowIn (g : Matrix (Fin m) (Fin m) O) (ϖ : O) : Prop :=
  ∀ i j : Fin m, j < i → g i j ∈ Ideal.span {ϖ}

end ChangeOfWeight.IwahoriLUDecomposition

namespace ChangeOfWeight.LowerUpperIntegrality
open ChangeOfWeight.IwahoriLUDecomposition
variable {O : Type*} [CommRing O] {m : ℕ}

theorem below_mul_uni {h V : Matrix (Fin m) (Fin m) O} {ϖ : O} (hh : BelowIn h ϖ)
    (hV : V.IsUpperTriangular) : BelowIn (h * V) ϖ := by
  intro i j hij
  rw [mul_apply]
  refine sum_mem fun x _ => ?_
  rcases lt_or_ge x i with hx | hx
  · exact Ideal.mul_mem_right _ _ (hh i x hx)
  · rw [hV (show id j < id x from lt_of_lt_of_le hij hx), mul_zero]
    exact Ideal.zero_mem _

theorem uni_mul_below {n k : Matrix (Fin m) (Fin m) O} {ϖ : O} (hn : n.IsUpperTriangular)
    (hk : BelowIn k ϖ) : BelowIn (n * k) ϖ := by
  intro i j hij
  rw [mul_apply]
  refine sum_mem fun x _ => ?_
  rcases lt_or_ge x i with hx | hx
  · rw [hn (show id x < id i from hx), zero_mul]
    exact Ideal.zero_mem _
  · exact Ideal.mul_mem_left _ _ (hk x j (lt_of_lt_of_le hij hx))

theorem diag_unit [IsLocalRing O] {h : Matrix (Fin m) (Fin m) O} {ϖ : O} (hϖ : ¬ IsUnit ϖ)
    (hb : BelowIn h ϖ) (hd : IsUnit h.det) (i : Fin m) : IsUnit (h i i) := by
  let φ := IsLocalRing.residue O
  have hI : Ideal.span {ϖ} ≤ IsLocalRing.maximalIdeal O :=
    (Ideal.span_singleton_le_iff_mem _).2 ((IsLocalRing.mem_maximalIdeal ϖ).2 hϖ)
  have hup : (φ.mapMatrix h).IsUpperTriangular := fun a b hab => by
    simp only [RingHom.mapMatrix_apply, map_apply]
    exact (IsLocalRing.residue_eq_zero_iff _).2 (hI (hb a b hab))
  have hne : (φ.mapMatrix h).det ≠ 0 := by
    rw [← RingHom.map_det]; exact (hd.map φ).ne_zero
  rw [det_of_isUpperTriangular hup, Finset.prod_ne_zero_iff] at hne
  exact (IsLocalRing.residue_ne_zero_iff_isUnit _).1 (hne i (Finset.mem_univ i))

end ChangeOfWeight.LowerUpperIntegrality

namespace ChangeOfWeight.IwahoriLUDecomposition
variable {O : Type*} [CommRing O] {m : ℕ}

theorem iwahori_LU [IsLocalRing O] {n k : Matrix (Fin m) (Fin m) O} {ϖ : O} (hϖ : ¬ IsUnit ϖ)
    (hn : IsUni n) (hk : IsUnit k.det) (hkb : BelowIn k ϖ) :
    ∃ L U : Matrix (Fin m) (Fin m) O, L.IsLowerTriangular ∧ (∀ i, IsUnit (L i i)) ∧
      BelowIn L ϖ ∧ IsUni U ∧ n * k = L * U := by
  have hb : BelowIn (n * k) ϖ := uni_mul_below hn.1 hkb
  have hd : ∀ V : Matrix (Fin m) (Fin m) O, IsUni V → IsUnit (n * k * V).det := fun V hV => by
    rw [det_mul, det_mul, det_uni hn, det_uni hV, one_mul, mul_one]; exact hk
  obtain ⟨V, hV, hlow⟩ := elim_exists (n * k) fun V hV kk _ =>
    diag_unit hϖ (below_mul_uni hb hV.1) (hd V hV) kk
  refine ⟨n * k * V, V⁻¹, hlow, diag_unit hϖ (below_mul_uni hb hV.1) (hd V hV),
    below_mul_uni hb hV.1, uni_inv hV, ?_⟩
  rw [Matrix.mul_assoc (n * k), uni_mul_inv hV, Matrix.mul_one]

theorem iwahori_leadingPrincipalMinor [IsLocalRing O] {n k : Matrix (Fin m) (Fin m) O} {ϖ : O}
    (hϖ : ¬ IsUnit ϖ) (hn : IsUni n) (hk : IsUnit k.det) (hkb : BelowIn k ϖ) (j : ℕ)
    (hj : j ≤ m) : IsUnit (leadingPrincipalMinor (n * k) j hj) := by
  obtain ⟨L, U, hL, h0, _, hU, he⟩ := iwahori_LU hϖ hn hk hkb
  rw [he, leadingPrincipalMinor_low_mul _ hL, leadingPrincipalMinor_uni _ hU, mul_one, leadingPrincipalMinor_low _ hL]
  exact Finset.prod_induction _ IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one fun _ _ => h0 _

end ChangeOfWeight.IwahoriLUDecomposition
end
end
section

noncomputable section
open Matrix ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality

namespace ChangeOfWeight.GoodLowerTriangular
variable {R : Type*} [CommRing R] {m : ℕ}

theorem unit_of_mod {ϖ x : R} (hJ : ∀ y, IsUnit (ϖ * y + 1))
    (hx : IsUnit (Ideal.Quotient.mk (Ideal.span {ϖ}) x)) : IsUnit x := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : R ⧸ Ideal.span {ϖ})
  have h1 : Ideal.Quotient.mk (Ideal.span {ϖ}) (x * y) = Ideal.Quotient.mk (Ideal.span {ϖ}) 1 := by
    rw [map_mul, hy, ← hu, Units.mul_inv, map_one]
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 h1)
  have h2 : x * y = ϖ * z + 1 := by linear_combination -hz
  exact isUnit_of_mul_isUnit_left (h2 ▸ hJ z)

theorem diag_unit_jac {ϖ : R} (hJ : ∀ y, IsUnit (ϖ * y + 1)) {h : Matrix (Fin m) (Fin m) R}
    (hb : BelowIn h ϖ) (hd : IsUnit h.det) (i : Fin m) : IsUnit (h i i) := by
  let φ := Ideal.Quotient.mk (Ideal.span {ϖ})
  have hup : (φ.mapMatrix h).IsUpperTriangular := fun a b hab => by
    simp only [RingHom.mapMatrix_apply, map_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hb a b hab)
  have hne : IsUnit (φ.mapMatrix h).det := by rw [← RingHom.map_det]; exact hd.map φ
  rw [det_of_isUpperTriangular hup, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at hne
  exact unit_of_mod hJ (isUnit_of_mul_isUnit_left hne)

theorem iwahori_LU_jacobson {ϖ : R} (hJ : ∀ y, IsUnit (ϖ * y + 1)) {n k : Matrix (Fin m) (Fin m) R}
    (hn : IsUni n) (hk : IsUnit k.det) (hkb : BelowIn k ϖ) :
    ∃ L U : Matrix (Fin m) (Fin m) R, L.IsLowerTriangular ∧ (∀ i, IsUnit (L i i)) ∧
      BelowIn L ϖ ∧ IsUni U ∧ n * k = L * U := by
  have hb : BelowIn (n * k) ϖ := uni_mul_below hn.1 hkb
  have hd : ∀ V : Matrix (Fin m) (Fin m) R, IsUni V → IsUnit (n * k * V).det := fun V hV => by
    rw [det_mul, det_mul, det_uni hn, det_uni hV, one_mul, mul_one]; exact hk
  obtain ⟨V, hV, hlow⟩ := elim_exists (n * k) fun V hV kk _ =>
    diag_unit_jac hJ (below_mul_uni hb hV.1) (hd V hV) kk
  refine ⟨n * k * V, V⁻¹, hlow, diag_unit_jac hJ (below_mul_uni hb hV.1) (hd V hV),
    below_mul_uni hb hV.1, uni_inv hV, ?_⟩
  rw [Matrix.mul_assoc (n * k), uni_mul_inv hV, Matrix.mul_one]

def antiTranspose₂ (g : Matrix (Fin m) (Fin m) R) : Matrix (Fin m) (Fin m) R :=
  (g.submatrix Fin.revPerm Fin.revPerm)ᵀ

theorem antiTranspose_apply (g : Matrix (Fin m) (Fin m) R) (i j : Fin m) : antiTranspose₂ g i j = g j.rev i.rev := by
  simp [antiTranspose₂]

theorem antiTranspose_mul₂ (A B : Matrix (Fin m) (Fin m) R) : antiTranspose₂ (A * B) = antiTranspose₂ B * antiTranspose₂ A := by
  rw [antiTranspose₂, antiTranspose₂, antiTranspose₂, ← transpose_mul, submatrix_mul_equiv]

theorem antiTranspose_antiTranspose (g : Matrix (Fin m) (Fin m) R) : antiTranspose₂ (antiTranspose₂ g) = g := by
  ext i j; simp [antiTranspose_apply]

theorem det_antiTranspose (g : Matrix (Fin m) (Fin m) R) : (antiTranspose₂ g).det = g.det := by
  rw [antiTranspose₂, det_transpose, det_submatrix_equiv_self]

theorem antiTranspose_isUpperTriangular {g : Matrix (Fin m) (Fin m) R} (hg : g.IsUpperTriangular) :
    (antiTranspose₂ g).IsUpperTriangular := fun i j h => by
  rw [antiTranspose_apply]; exact hg (show id i.rev < id j.rev from Fin.rev_lt_rev.2 h)

theorem antiTranspose_isLowerTriangular {g : Matrix (Fin m) (Fin m) R} (hg : g.IsLowerTriangular) :
    (antiTranspose₂ g).IsLowerTriangular := fun i j h => by
  rw [antiTranspose_apply]
  exact hg (OrderDual.toDual_lt_toDual.2 (Fin.rev_lt_rev.2 (OrderDual.toDual_lt_toDual.1 h)))

theorem isUni_antiTranspose {g : Matrix (Fin m) (Fin m) R} (hg : IsUni g) : IsUni (antiTranspose₂ g) :=
  ⟨antiTranspose_isUpperTriangular hg.1, fun i => by rw [antiTranspose_apply, hg.2]⟩

theorem belowIn_antiTranspose {g : Matrix (Fin m) (Fin m) R} {ϖ : R} (hg : BelowIn g ϖ) : BelowIn (antiTranspose₂ g) ϖ :=
  fun i j h => by rw [antiTranspose_apply]; exact hg _ _ (Fin.rev_lt_rev.2 h)

theorem iwahori_UL_jacobson {ϖ : R} (hJ : ∀ y, IsUnit (ϖ * y + 1)) {g : Matrix (Fin m) (Fin m) R}
    (hg : IsUnit g.det) (hgb : BelowIn g ϖ) :
    ∃ N B : Matrix (Fin m) (Fin m) R, IsUni N ∧ B.IsLowerTriangular ∧ (∀ i, IsUnit (B i i)) ∧
      BelowIn B ϖ ∧ g = N * B := by
  obtain ⟨L, U, hL, hL0, hLb, hU, he⟩ :=
    iwahori_LU_jacobson hJ (n := 1) (k := antiTranspose₂ g) uni_one (by rw [det_antiTranspose]; exact hg) (belowIn_antiTranspose hgb)
  refine ⟨antiTranspose₂ U, antiTranspose₂ L, isUni_antiTranspose hU, antiTranspose_isLowerTriangular hL, fun i => by rw [antiTranspose_apply]; exact hL0 _,
    belowIn_antiTranspose hLb, ?_⟩
  rw [← antiTranspose_mul₂, ← he, Matrix.one_mul, antiTranspose_antiTranspose]

end ChangeOfWeight.GoodLowerTriangular
end
end
section

noncomputable section
open Matrix ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality

namespace ChangeOfWeight.GoodLowerTriangular
variable {R : Type*} [CommRing R] {m : ℕ}

def IsGoodLowerTriangular (ϖ : R) (B : Matrix (Fin m) (Fin m) R) : Prop :=
  B.IsLowerTriangular ∧ ∀ i, ∃ k : ℕ, B i i ∣ ϖ ^ k

theorem isGoodLowerTriangular_one (ϖ : R) : IsGoodLowerTriangular ϖ (1 : Matrix (Fin m) (Fin m) R) :=
  ⟨isRegularLowerTriangular_one.1, fun i => ⟨0, by rw [Matrix.one_apply_eq, pow_zero]⟩⟩

theorem isGoodLowerTriangular_mul {ϖ : R} {A B : Matrix (Fin m) (Fin m) R} (hA : IsGoodLowerTriangular ϖ A) (hB : IsGoodLowerTriangular ϖ B) :
    IsGoodLowerTriangular ϖ (A * B) :=
  ⟨hA.1.mul hB.1, fun i => by
    obtain ⟨k, hk⟩ := hA.2 i
    obtain ⟨k', hk'⟩ := hB.2 i
    exact ⟨k + k', by rw [diag_mul_low hA.1 hB.1, pow_add]; exact mul_dvd_mul hk hk'⟩⟩

theorem isGoodLowerTriangular_of_isUnit {ϖ : R} {B : Matrix (Fin m) (Fin m) R} (hB : B.IsLowerTriangular)
    (h0 : ∀ i, IsUnit (B i i)) : IsGoodLowerTriangular ϖ B :=
  ⟨hB, fun i => ⟨0, (h0 i).dvd⟩⟩

theorem isGoodLowerTriangular_diagonalPow (ϖ : R) (a : Fin m → ℕ) : IsGoodLowerTriangular ϖ (DiagonalPow ϖ a) :=
  ⟨fun i j h => diagonal_apply_ne _ (ne_of_lt (OrderDual.toDual_lt_toDual.1 h)), fun i => ⟨a i, by
    rw [DiagonalPow, diagonal_apply_eq]⟩⟩

theorem mem_nonZeroDivisors_of_dvd_pow {ϖ x : R} (hϖ : ϖ ∈ nonZeroDivisors R) {k : ℕ} (h : x ∣ ϖ ^ k) :
    x ∈ nonZeroDivisors R := by
  obtain ⟨c, hc⟩ := h
  refine mem_nonZeroDivisors_iff_right.2 fun y hy => ?_
  have : y * ϖ ^ k = 0 := by rw [hc, ← mul_assoc, hy, zero_mul]
  exact (mul_right_mem_nonZeroDivisors_eq_zero_iff (pow_mem hϖ k)).1 this

theorem isRegularLowerTriangular_of_isGoodLowerTriangular {ϖ : R} (hϖ : ϖ ∈ nonZeroDivisors R) {B : Matrix (Fin m) (Fin m) R}
    (hB : IsGoodLowerTriangular ϖ B) : IsRegularLowerTriangular B :=
  ⟨hB.1, fun i => by
    obtain ⟨k, hk⟩ := hB.2 i
    exact mem_nonZeroDivisors_of_dvd_pow hϖ hk⟩

theorem isGoodLowerTriangular_mapMatrix {S : Type*} [CommRing S] (f : R →+* S) {ϖ : R} {B : Matrix (Fin m) (Fin m) R}
    (hB : IsGoodLowerTriangular ϖ B) : IsGoodLowerTriangular (f ϖ) (f.mapMatrix B) :=
  ⟨fun i j h => by simp [hB.1 h], fun i => by
    obtain ⟨k, hk⟩ := hB.2 i
    exact ⟨k, by simpa using map_dvd f hk⟩⟩

def HasUpperLowerFactorization (ϖ : R) (s : ℕ) (g : Matrix (Fin m) (Fin m) R) : Prop :=
  ∀ n, IsUni n → ∃ N B, IsUni N ∧ IsGoodLowerTriangular ϖ B ∧ g * n = N * B ∧
    ∀ w, IsUni w → ∃ w' B', IsUni w' ∧ IsGoodLowerTriangular ϖ B' ∧
      g * n * DiagonalPow ϖ (scaledReverseExponent m s) * w = N * DiagonalPow ϖ (scaledReverseExponent m s) * w' * B'

theorem hasUpperLowerFactorization_one (ϖ : R) (s : ℕ) : HasUpperLowerFactorization ϖ s (1 : Matrix (Fin m) (Fin m) R) := fun n hn =>
  ⟨n, 1, hn, isGoodLowerTriangular_one ϖ, by rw [Matrix.one_mul, Matrix.mul_one], fun w hw =>
    ⟨w, 1, hw, isGoodLowerTriangular_one ϖ, by rw [Matrix.one_mul, Matrix.mul_one]⟩⟩

theorem hasUpperLowerFactorization_mul {ϖ : R} {s : ℕ} {g h : Matrix (Fin m) (Fin m) R} (hg : HasUpperLowerFactorization ϖ s g)
    (hh : HasUpperLowerFactorization ϖ s h) : HasUpperLowerFactorization ϖ s (g * h) := fun n hn => by
  obtain ⟨N1, B1, hN1, hB1, he1, hw1⟩ := hh n hn
  obtain ⟨N2, B2, hN2, hB2, he2, hw2⟩ := hg N1 hN1
  refine ⟨N2, B2 * B1, hN2, isGoodLowerTriangular_mul hB2 hB1, ?_, fun w hw => ?_⟩
  · rw [Matrix.mul_assoc, he1, ← Matrix.mul_assoc, he2, Matrix.mul_assoc]
  · obtain ⟨w1, C1, hw1', hC1, hx1⟩ := hw1 w hw
    obtain ⟨w2, C2, hw2', hC2, hx2⟩ := hw2 w1 hw1'
    refine ⟨w2, C2 * C1, hw2', isGoodLowerTriangular_mul hC2 hC1, ?_⟩
    calc g * h * n * DiagonalPow ϖ (scaledReverseExponent m s) * w = g * (h * n * DiagonalPow ϖ (scaledReverseExponent m s) * w) := by
          simp only [Matrix.mul_assoc]
      _ = g * N1 * DiagonalPow ϖ (scaledReverseExponent m s) * w1 * C1 := by rw [hx1]; simp only [Matrix.mul_assoc]
      _ = N2 * DiagonalPow ϖ (scaledReverseExponent m s) * w2 * (C2 * C1) := by rw [hx2]; simp only [Matrix.mul_assoc]

theorem det_lower_unit {B : Matrix (Fin m) (Fin m) R} (hB : B.IsLowerTriangular)
    (h0 : ∀ i, IsUnit (B i i)) : IsUnit B.det := by
  rw [det_of_isLowerTriangular _ hB]
  exact Finset.prod_induction _ IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one fun _ _ => h0 _

theorem hasUpperLowerFactorization_of_iwahori {ϖ : R} (hJ : ∀ y, IsUnit (ϖ * y + 1)) (s : ℕ) {k : Matrix (Fin m) (Fin m) R}
    (hk : IsUnit k.det) (hkb : BelowIn k ϖ) : HasUpperLowerFactorization ϖ s k := fun n hn => by
  have hd : IsUnit (k * n).det := by rw [det_mul, det_uni hn, mul_one]; exact hk
  obtain ⟨N, B, hN, hB, hB0, hBb, he⟩ := iwahori_UL_jacobson hJ hd (below_mul_uni hkb hn.1)
  refine ⟨N, B, hN, isGoodLowerTriangular_of_isUnit hB hB0, he, fun w hw => ?_⟩
  have hd' : IsUnit (lowerPowerConj ϖ (scaledReverseExponent m s) B * w).det := by
    rw [det_mul, det_uni hw, mul_one]
    exact det_lower_unit (lowerPowerConj_lower hB) fun i => by rw [lowerPowerConj_diag]; exact hB0 i
  have hb' : BelowIn (lowerPowerConj ϖ (scaledReverseExponent m s) B * w) ϖ := by
    refine below_mul_uni (fun i j hij => ?_) hw.1
    simp only [lowerPowerConj, of_apply]
    exact Ideal.mul_mem_right _ _ (hBb i j hij)
  obtain ⟨w', B', hw', hB', hB0', -, he'⟩ := iwahori_UL_jacobson hJ hd' hb'
  refine ⟨w', B', hw', isGoodLowerTriangular_of_isUnit hB' hB0', ?_⟩
  calc k * n * DiagonalPow ϖ (scaledReverseExponent m s) * w = N * (B * DiagonalPow ϖ (scaledReverseExponent m s)) * w := by
        rw [he, Matrix.mul_assoc N]
    _ = N * DiagonalPow ϖ (scaledReverseExponent m s) * (lowerPowerConj ϖ (scaledReverseExponent m s) B * w) := by
        rw [← diagonalPow_mul_lowerPowerConj (scaledReverseExponent_antitone s) hB]; simp only [Matrix.mul_assoc]
    _ = N * DiagonalPow ϖ (scaledReverseExponent m s) * w' * B' := by rw [he']; simp only [Matrix.mul_assoc]

theorem diagonalPow_comm (ϖ : R) (a e : Fin m → ℕ) : DiagonalPow ϖ a * DiagonalPow ϖ e = DiagonalPow ϖ e * DiagonalPow ϖ a := by
  rw [DiagonalPow, DiagonalPow, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1; funext i; ring

theorem hasUpperLowerFactorization_diagonalPow (ϖ : R) (s : ℕ) {a : Fin m → ℕ}
    (ha : Antitone a) : HasUpperLowerFactorization ϖ s (DiagonalPow ϖ a) := fun n hn =>
  ⟨upperPowerConj ϖ a n, DiagonalPow ϖ a, upperPowerConj_uni hn, isGoodLowerTriangular_diagonalPow ϖ a, (tconj_mul_diagonalPow ha hn).symm, fun w hw =>
    ⟨upperPowerConj ϖ a w, DiagonalPow ϖ a, upperPowerConj_uni hw, isGoodLowerTriangular_diagonalPow ϖ a, by
      calc DiagonalPow ϖ a * n * DiagonalPow ϖ (scaledReverseExponent m s) * w = upperPowerConj ϖ a n * (DiagonalPow ϖ a * DiagonalPow ϖ (scaledReverseExponent m s)) * w := by
            rw [← tconj_mul_diagonalPow ha hn]; simp only [Matrix.mul_assoc]
        _ = upperPowerConj ϖ a n * DiagonalPow ϖ (scaledReverseExponent m s) * (DiagonalPow ϖ a * w) := by
            rw [diagonalPow_comm]; simp only [Matrix.mul_assoc]
        _ = upperPowerConj ϖ a n * DiagonalPow ϖ (scaledReverseExponent m s) * upperPowerConj ϖ a w * DiagonalPow ϖ a := by
            rw [← tconj_mul_diagonalPow ha hw]; simp only [Matrix.mul_assoc]⟩⟩

def diagonalQuotient (d : Fin m → R) (hd : ∀ i j : Fin m, i ≤ j → d j ∣ d i) (i j : Fin m) : R :=
  if h : i < j then (hd i j (le_of_lt h)).choose else 1

theorem diagonalQuotient_spec (d : Fin m → R) (hd : ∀ i j : Fin m, i ≤ j → d j ∣ d i) {i j : Fin m} (h : i ≤ j) :
    d i = d j * diagonalQuotient d hd i j := by
  unfold diagonalQuotient
  rcases lt_or_eq_of_le h with h' | h'
  · rw [dif_pos h']; exact (hd i j h).choose_spec
  · subst h'; rw [dif_neg (lt_irrefl _), mul_one]

def diagonalConj (d : Fin m → R) (hd : ∀ i j : Fin m, i ≤ j → d j ∣ d i) (n : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j => n i j * diagonalQuotient d hd i j

theorem diagonalConj_uni (d : Fin m → R) (hd : ∀ i j : Fin m, i ≤ j → d j ∣ d i) {n : Matrix (Fin m) (Fin m) R}
    (hn : IsUni n) : IsUni (diagonalConj d hd n) :=
  ⟨fun i j h => by simp [diagonalConj, hn.1 h], fun i => by simp [diagonalConj, hn.2, diagonalQuotient]⟩

theorem diagonal_mul_eq_qconj_mul_diagonal (d : Fin m → R) (hd : ∀ i j : Fin m, i ≤ j → d j ∣ d i) {n : Matrix (Fin m) (Fin m) R}
    (hn : n.IsUpperTriangular) : diagonal d * n = diagonalConj d hd n * diagonal d := by
  ext i j
  rw [diagonal_mul, mul_diagonal]
  simp only [diagonalConj, of_apply]
  by_cases h : i ≤ j
  · rw [diagonalQuotient_spec d hd h]; ring
  · rw [hn (lt_of_not_ge h)]; ring

theorem hasUpperLowerFactorization_diagonal (ϖ : R) (s : ℕ) (d : Fin m → R) (hd : ∀ i j : Fin m, i ≤ j → d j ∣ d i)
    (hk : ∀ i, ∃ k : ℕ, d i ∣ ϖ ^ k) : HasUpperLowerFactorization ϖ s (diagonal d) := fun n hn =>
  ⟨diagonalConj d hd n, diagonal d, diagonalConj_uni d hd hn,
    ⟨fun i j h => diagonal_apply_ne _ (ne_of_lt (OrderDual.toDual_lt_toDual.1 h)),
      fun i => by rw [diagonal_apply_eq]; exact hk i⟩,
    diagonal_mul_eq_qconj_mul_diagonal d hd hn.1, fun w hw =>
    ⟨diagonalConj d hd w, diagonal d, diagonalConj_uni d hd hw,
      ⟨fun i j h => diagonal_apply_ne _ (ne_of_lt (OrderDual.toDual_lt_toDual.1 h)),
        fun i => by rw [diagonal_apply_eq]; exact hk i⟩, by
      calc diagonal d * n * DiagonalPow ϖ (scaledReverseExponent m s) * w
          = diagonalConj d hd n * (diagonal d * DiagonalPow ϖ (scaledReverseExponent m s)) * w := by
            rw [diagonal_mul_eq_qconj_mul_diagonal d hd hn.1]; simp only [Matrix.mul_assoc]
        _ = diagonalConj d hd n * DiagonalPow ϖ (scaledReverseExponent m s) * (diagonal d * w) := by
            have hc : diagonal d * DiagonalPow ϖ (scaledReverseExponent m s) = DiagonalPow ϖ (scaledReverseExponent m s) * diagonal d := by
              rw [DiagonalPow, diagonal_mul_diagonal, diagonal_mul_diagonal]
              congr 1; funext i; ring
            rw [hc]; simp only [Matrix.mul_assoc]
        _ = diagonalConj d hd n * DiagonalPow ϖ (scaledReverseExponent m s) * diagonalConj d hd w * diagonal d := by
            rw [diagonal_mul_eq_qconj_mul_diagonal d hd hw.1]; simp only [Matrix.mul_assoc]⟩⟩

end ChangeOfWeight.GoodLowerTriangular
end
end
section

noncomputable section
open Matrix ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality

namespace ChangeOfWeight.GoodLowerTriangular
variable {R : Type*} [CommRing R] {m : ℕ}

open scoped Classical in
def upperUnitriangularFactor (g : Matrix (Fin m) (Fin m) R) : Matrix (Fin m) (Fin m) R :=
  if h : ∃ N B : Matrix (Fin m) (Fin m) R, IsUni N ∧ IsRegularLowerTriangular B ∧ g = N * B then h.choose else 1

open scoped Classical in
def lowerTriangularFactor (g : Matrix (Fin m) (Fin m) R) : Matrix (Fin m) (Fin m) R :=
  if h : ∃ N B : Matrix (Fin m) (Fin m) R, IsUni N ∧ IsRegularLowerTriangular B ∧ g = N * B then
    h.choose_spec.choose else 1

theorem isUni_upperUnitriangularFactor (g : Matrix (Fin m) (Fin m) R) : IsUni (upperUnitriangularFactor g) := by
  unfold upperUnitriangularFactor
  split_ifs with h
  · exact h.choose_spec.choose_spec.1
  · exact uni_one

theorem upper_lower_factors_eq_of_eq_mul {g N B : Matrix (Fin m) (Fin m) R} (hN : IsUni N) (hB : IsRegularLowerTriangular B)
    (h : g = N * B) : upperUnitriangularFactor g = N ∧ lowerTriangularFactor g = B := by
  have hex : ∃ N B : Matrix (Fin m) (Fin m) R, IsUni N ∧ IsRegularLowerTriangular B ∧ g = N * B :=
    ⟨N, B, hN, hB, h⟩
  have hs := hex.choose_spec.choose_spec
  have := upper_lower_factorization_unique hs.1 hN hs.2.1 hB.1 (hs.2.2.symm.trans h)
  simp only [upperUnitriangularFactor, lowerTriangularFactor, dif_pos hex]
  exact this

theorem hasUpperLowerFactorization_mapMatrix_of_mem_Dl {O : Type} [CommRing O] (L : ChangeOfWeight.LocalDataAtP O) (f : L.Op →+* R)
    (hJ : ∀ y, IsUnit (f L.ϖp * y + 1)) (s : ℕ) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) :
    HasUpperLowerFactorization (f L.ϖp) s (f.mapMatrix γ) := by
  induction hγ using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨d, k, hd, hk, rfl⟩
    · refine hasUpperLowerFactorization_of_iwahori hJ s ?_ ?_
      · rw [← RingHom.map_det]; exact hx.1.map f
      · intro i j h
        simp only [RingHom.mapMatrix_apply, map_apply]
        exact Ideal.mem_span_singleton.2 (map_dvd f (Ideal.mem_span_singleton.1 (hx.2 i j h)))
    · have : f.mapMatrix (diagonal d) = diagonal fun i => f (d i) := by
        rw [RingHom.mapMatrix_apply, diagonal_map (map_zero f)]
      rw [this]
      exact hasUpperLowerFactorization_diagonal _ s _ (fun i j h => map_dvd f (hd i j h))
        (fun i => ⟨k, by rw [← map_pow]; exact map_dvd f (hk i)⟩)
  | one => rw [map_one]; exact hasUpperLowerFactorization_one _ s
  | mul x y _ _ hx hy => rw [map_mul]; exact hasUpperLowerFactorization_mul hx hy

theorem hasUpperLowerFactorization_of_mem_Dl {O : Type} [CommRing O] (L : ChangeOfWeight.LocalDataAtP O)
    (hJ : ∀ y, IsUnit (L.ϖp * y + 1)) (s : ℕ) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) :
    HasUpperLowerFactorization L.ϖp s γ := by
  have := hasUpperLowerFactorization_mapMatrix_of_mem_Dl L (RingHom.id L.Op) hJ s hγ
  simpa using this

end ChangeOfWeight.GoodLowerTriangular

namespace ChangeOfWeight.UnipotentCoordinates
open ChangeOfWeight.GoodLowerTriangular

def PositiveRoot (m : ℕ) : Type := {p : Fin m × Fin m // p.1 < p.2}

def PositiveRoot.ht {m : ℕ} (p : PositiveRoot m) : ℕ := (p.1.2 : ℕ) - p.1.1

section
variable {O : Type} [CommRing O] (L : LocalDataAtP O)

def N0 : Set L.IntegralMatrix₂ := {n | IsUni n}

def ContractedUnipotent (s : ℕ) : Set L.IntegralMatrix₂ :=
  {v | IsUni v ∧ ∀ i j : Fin L.m, i < j → v i j ∈ Ideal.span {L.ϖp ^ (s * ((j : ℕ) - i))}}

def cosSetoid (s : ℕ) : Setoid {n : L.IntegralMatrix₂ // IsUni n} where
  r n n' := InContractedUnipotent L.ϖp s (n.1⁻¹ * n'.1)
  iseqv := by
    refine ⟨fun n => ?_, fun {n n'} h => ?_, fun {n n' n''} h h' => ?_⟩
    · rw [uni_inv_mul n.2]; exact inContractedUnipotent_one s
    · have := inContractedUnipotent_inv h
      rwa [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _
        (by rw [det_uni n.2]; exact isUnit_one)] at this
    · have := inContractedUnipotent_mul h h'
      rwa [Matrix.mul_assoc, ← Matrix.mul_assoc n'.1, uni_mul_inv n'.2,
        Matrix.one_mul] at this

def Cos (s : ℕ) : Type := Quotient (cosSetoid L s)

variable {L}

def Cos.rep {s : ℕ} (c : Cos L s) : L.IntegralMatrix₂ := (Quotient.out c : {n : L.IntegralMatrix₂ // IsUni n}).1

theorem Cos.rep_uni {s : ℕ} (c : Cos L s) : IsUni c.rep := (Quotient.out c).2

theorem Cos.mk_rep {s : ℕ} (c : Cos L s) :
    (Quotient.mk (cosSetoid L s) ⟨c.rep, c.rep_uni⟩ : Cos L s) = c := Quotient.out_eq c

variable (L)

def cosAct (s : ℕ) (γ : L.IntegralMatrix₂) (c : Cos L s) : Cos L s :=
  Quotient.mk (cosSetoid L s) ⟨upperUnitriangularFactor (γ * c.rep), isUni_upperUnitriangularFactor _⟩

end
end ChangeOfWeight.UnipotentCoordinates
end
end
section

noncomputable section
open Matrix ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.GoodLowerTriangular

namespace ChangeOfWeight.UnipotentCoordinates
variable {O : Type} [CommRing O] {L : LocalDataAtP O}

theorem exists_eq_upperUnitriangularFactor_mul (hJ : ∀ y, IsUnit (L.ϖp * y + 1)) (hϖ : L.ϖp ∈ nonZeroDivisors L.Op)
    {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) {n : L.IntegralMatrix₂} (hn : IsUni n) :
    ∃ B, IsGoodLowerTriangular L.ϖp B ∧ γ * n = upperUnitriangularFactor (γ * n) * B := by
  obtain ⟨N, B, hN, hB, he, -⟩ := hasUpperLowerFactorization_of_mem_Dl L hJ 0 hγ n hn
  refine ⟨B, hB, ?_⟩
  rw [(upper_lower_factors_eq_of_eq_mul hN (isRegularLowerTriangular_of_isGoodLowerTriangular hϖ hB) he).1]; exact he

theorem upperUnitriangularFactor_mul_mul (hJ : ∀ y, IsUnit (L.ϖp * y + 1)) (hϖ : L.ϖp ∈ nonZeroDivisors L.Op)
    {γ γ' : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (hγ' : γ' ∈ L.IwahoriTorusMonoid) {n : L.IntegralMatrix₂} (hn : IsUni n) :
    upperUnitriangularFactor (γ * γ' * n) = upperUnitriangularFactor (γ * upperUnitriangularFactor (γ' * n)) := by
  obtain ⟨B1, hB1, he1⟩ := exists_eq_upperUnitriangularFactor_mul hJ hϖ hγ' hn
  obtain ⟨B2, hB2, he2⟩ := exists_eq_upperUnitriangularFactor_mul hJ hϖ hγ (isUni_upperUnitriangularFactor (γ' * n))
  refine (upper_lower_factors_eq_of_eq_mul (isUni_upperUnitriangularFactor _) (isRegularLowerTriangular_of_isGoodLowerTriangular hϖ (isGoodLowerTriangular_mul hB2 hB1)) ?_).1
  calc γ * γ' * n = γ * (γ' * n) := Matrix.mul_assoc _ _ _
    _ = γ * (upperUnitriangularFactor (γ' * n) * B1) := congrArg (γ * ·) he1
    _ = γ * upperUnitriangularFactor (γ' * n) * B1 := (Matrix.mul_assoc _ _ _).symm
    _ = upperUnitriangularFactor (γ * upperUnitriangularFactor (γ' * n)) * B2 * B1 := by rw [← he2]
    _ = upperUnitriangularFactor (γ * upperUnitriangularFactor (γ' * n)) * (B2 * B1) := Matrix.mul_assoc _ _ _

theorem cosAct_rel (hJ : ∀ y, IsUnit (L.ϖp * y + 1)) (hϖ : L.ϖp ∈ nonZeroDivisors L.Op)
    (s : ℕ) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) {n n' : L.IntegralMatrix₂} (hn : IsUni n) (hn' : IsUni n')
    (h : InContractedUnipotent L.ϖp s (n⁻¹ * n')) : InContractedUnipotent L.ϖp s ((upperUnitriangularFactor (γ * n))⁻¹ * upperUnitriangularFactor (γ * n')) := by
  obtain ⟨-, w, hw, hvw⟩ := h
  obtain ⟨N, B, hN, hB, he, hx⟩ := hasUpperLowerFactorization_of_mem_Dl L hJ s hγ n hn
  obtain ⟨w', B', hw', hB', hx'⟩ := hx w hw
  obtain ⟨N2, B2, hN2, hB2, he2, -⟩ := hasUpperLowerFactorization_of_mem_Dl L hJ s hγ n' hn'
  rw [(upper_lower_factors_eq_of_eq_mul hN (isRegularLowerTriangular_of_isGoodLowerTriangular hϖ hB) he).1, (upper_lower_factors_eq_of_eq_mul hN2 (isRegularLowerTriangular_of_isGoodLowerTriangular hϖ hB2) he2).1]
  have key : N2 * (DiagonalPow L.ϖp (scaledReverseExponent L.m s) * lowerPowerConj L.ϖp (scaledReverseExponent L.m s) B2) =
      (N * upperPowerConj L.ϖp (scaledReverseExponent L.m s) w') * (DiagonalPow L.ϖp (scaledReverseExponent L.m s) * B') := by
    calc N2 * (DiagonalPow L.ϖp (scaledReverseExponent L.m s) * lowerPowerConj L.ϖp (scaledReverseExponent L.m s) B2)
        = N2 * B2 * DiagonalPow L.ϖp (scaledReverseExponent L.m s) := by
          rw [diagonalPow_mul_lowerPowerConj (scaledReverseExponent_antitone s) hB2.1, Matrix.mul_assoc]
      _ = γ * n' * DiagonalPow L.ϖp (scaledReverseExponent L.m s) := by rw [he2]
      _ = γ * n * (n⁻¹ * n' * DiagonalPow L.ϖp (scaledReverseExponent L.m s)) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc n n⁻¹, uni_mul_inv hn, Matrix.one_mul]
      _ = γ * n * DiagonalPow L.ϖp (scaledReverseExponent L.m s) * w := by rw [hvw]; simp only [Matrix.mul_assoc]
      _ = N * DiagonalPow L.ϖp (scaledReverseExponent L.m s) * w' * B' := hx'
      _ = (N * upperPowerConj L.ϖp (scaledReverseExponent L.m s) w') * (DiagonalPow L.ϖp (scaledReverseExponent L.m s) * B') := by
          rw [Matrix.mul_assoc N, ← tconj_mul_diagonalPow (scaledReverseExponent_antitone s) hw']
          simp only [Matrix.mul_assoc]
  have hgood : IsRegularLowerTriangular (DiagonalPow L.ϖp (scaledReverseExponent L.m s) * lowerPowerConj L.ϖp (scaledReverseExponent L.m s) B2) :=
    isRegularLowerTriangular_mul (isRegularLowerTriangular_diagonalPow hϖ) (isRegularLowerTriangular_lowerPowerConj (isRegularLowerTriangular_of_isGoodLowerTriangular hϖ hB2))
  have := (upper_lower_factorization_unique hN2 (uni_mul hN (upperPowerConj_uni hw')) hgood
    ((isRegularLowerTriangular_diagonalPow hϖ).1.mul hB'.1) key).1
  rw [this, ← Matrix.mul_assoc, uni_inv_mul hN, Matrix.one_mul]
  exact inContractedUnipotent_upperPowerConj s hw'

theorem cosAct_mk (hJ : ∀ y, IsUnit (L.ϖp * y + 1)) (hϖ : L.ϖp ∈ nonZeroDivisors L.Op)
    {s : ℕ} {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (n : {n : L.IntegralMatrix₂ // IsUni n}) :
    cosAct L s γ (Quotient.mk (cosSetoid L s) n) =
      Quotient.mk (cosSetoid L s) ⟨upperUnitriangularFactor (γ * n.1), isUni_upperUnitriangularFactor _⟩ := by
  unfold cosAct
  apply Quotient.sound
  have h0 := Quotient.mk_out (s := cosSetoid L s) n
  exact cosAct_rel hJ hϖ s hγ (Cos.rep_uni _) n.2 h0

theorem cosAct_one {s : ℕ} (c : Cos L s) : cosAct L s 1 c = c := by
  have h : upperUnitriangularFactor (1 * c.rep) = c.rep := by
    rw [Matrix.one_mul]; exact (upper_lower_factors_eq_of_eq_mul c.rep_uni isRegularLowerTriangular_one (Matrix.mul_one _).symm).1
  exact (congrArg (Quotient.mk (cosSetoid L s)) (Subtype.ext h)).trans c.mk_rep

theorem cosAct_mul (hJ : ∀ y, IsUnit (L.ϖp * y + 1)) (hϖ : L.ϖp ∈ nonZeroDivisors L.Op)
    {s : ℕ} {γ γ' : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (hγ' : γ' ∈ L.IwahoriTorusMonoid) (c : Cos L s) :
    cosAct L s (γ * γ') c = cosAct L s γ (cosAct L s γ' c) := by
  rw [show cosAct L s γ' c = Quotient.mk (cosSetoid L s) ⟨upperUnitriangularFactor (γ' * c.rep), isUni_upperUnitriangularFactor _⟩ from rfl,
    cosAct_mk hJ hϖ hγ]
  exact congrArg (Quotient.mk (cosSetoid L s)) (Subtype.ext (upperUnitriangularFactor_mul_mul hJ hϖ hγ hγ' c.rep_uni))

theorem isGoodLowerTriangular_diagonal {R : Type*} [CommRing R] {m : ℕ} (ϖ : R) {d : Fin m → R}
    (hk : ∀ i, ∃ k : ℕ, d i ∣ ϖ ^ k) : IsGoodLowerTriangular ϖ (diagonal d) :=
  ⟨fun i j h => diagonal_apply_ne _ (ne_of_lt (OrderDual.toDual_lt_toDual.1 h)),
    fun i => by rw [diagonal_apply_eq]; exact hk i⟩

theorem cosAct_tor (hϖ : L.ϖp ∈ nonZeroDivisors L.Op) {s : ℕ} {d : Fin L.m → L.Op}
    (hd : ∀ i j : Fin L.m, i ≤ j → d j ∣ d i) (hk : ∀ i, ∃ k : ℕ, d i ∣ L.ϖp ^ k) (c : Cos L s) :
    cosAct L s (diagonal d) c =
      Quotient.mk (cosSetoid L s) ⟨diagonalConj d hd c.rep, diagonalConj_uni d hd c.rep_uni⟩ :=
  congrArg (Quotient.mk (cosSetoid L s)) (Subtype.ext
    (upper_lower_factors_eq_of_eq_mul (diagonalConj_uni d hd c.rep_uni) (isRegularLowerTriangular_of_isGoodLowerTriangular hϖ (isGoodLowerTriangular_diagonal L.ϖp hk))
      (diagonal_mul_eq_qconj_mul_diagonal d hd c.rep_uni.1)).1)

end ChangeOfWeight.UnipotentCoordinates
end
end
section

noncomputable section
open Matrix ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality

namespace ChangeOfWeight.GoodLowerTriangular
variable {R S : Type*} [CommRing R] [CommRing S] {m : ℕ}

theorem uni_map' (f : R →+* S) {U : Matrix (Fin m) (Fin m) R} (hU : IsUni U) :
    IsUni (f.mapMatrix U) := ⟨fun _ _ h => by simp [hU.1 h], fun i => by simp [hU.2]⟩

theorem mapMatrix_diagonalPow (f : R →+* S) (ϖ : R) (e : Fin m → ℕ) : f.mapMatrix (DiagonalPow ϖ e) = DiagonalPow (f ϖ) e := by
  rw [RingHom.mapMatrix_apply, DiagonalPow, diagonal_map (map_zero f)]; simp [DiagonalPow]

theorem upperPowerConj_map (f : R →+* S) (ϖ : R) (e : Fin m → ℕ) (n : Matrix (Fin m) (Fin m) R) :
    f.mapMatrix (upperPowerConj ϖ e n) = upperPowerConj (f ϖ) e (f.mapMatrix n) := by
  ext i j; simp [upperPowerConj]

theorem inContractedUnipotent_map (f : R →+* S) {ϖ : R} {s : ℕ} {v : Matrix (Fin m) (Fin m) R}
    (h : InContractedUnipotent ϖ s v) : InContractedUnipotent (f ϖ) s (f.mapMatrix v) := by
  obtain ⟨hv, w, hw, he⟩ := h
  refine ⟨uni_map' f hv, f.mapMatrix w, uni_map' f hw, ?_⟩
  rw [← mapMatrix_diagonalPow, ← map_mul, he, map_mul]

theorem mul_diagonalPow_right_cancel [IsDomain R] {ϖ : R} (hϖ : ϖ ≠ 0) {e : Fin m → ℕ}
    {A A' : Matrix (Fin m) (Fin m) R} (h : A * DiagonalPow ϖ e = A' * DiagonalPow ϖ e) : A = A' := by
  ext i j
  have := congrFun (congrFun h i) j
  simp only [DiagonalPow, mul_diagonal] at this
  exact mul_right_cancel₀ (pow_ne_zero _ hϖ) this

theorem jac_of_local [IsLocalRing R] {ϖ : R} (hϖ : ¬ IsUnit ϖ) (y : R) : IsUnit (ϖ * y + 1) := by
  by_contra h
  have h1 : ϖ * y + 1 ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal _).2 h
  have h2 : ϖ * y ∈ IsLocalRing.maximalIdeal R :=
    Ideal.mul_mem_right _ _ ((IsLocalRing.mem_maximalIdeal _).2 hϖ)
  have h3 := Ideal.sub_mem _ h1 h2
  rw [add_sub_cancel_left] at h3
  exact (IsLocalRing.mem_maximalIdeal _).1 h3 isUnit_one

theorem upper_lower_factors_of_mul_diagonal {F : Type*} [Field F] {g N C : Matrix (Fin m) (Fin m) F} {d : Fin m → F}
    (hd : ∀ i, d i ≠ 0) (hN : IsUni N) (hC : IsRegularLowerTriangular C) (h : g * diagonal d = N * C) :
    IsRegularLowerTriangular (C * diagonal d⁻¹) ∧ g = N * (C * diagonal d⁻¹) ∧ upperUnitriangularFactor g = N ∧
      lowerTriangularFactor g = C * diagonal d⁻¹ := by
  have hg : IsRegularLowerTriangular (C * diagonal d⁻¹) := ⟨hC.1.mul (fun i j hij => diagonal_apply_ne _
      (ne_of_lt (OrderDual.toDual_lt_toDual.1 hij))), fun i => by
    rw [mul_diagonal]
    exact mem_nonZeroDivisors_of_ne_zero (mul_ne_zero (nonZeroDivisors.ne_zero (hC.2 i))
      (by simpa using hd i))⟩
  have he : g = N * (C * diagonal d⁻¹) := by
    rw [← Matrix.mul_assoc, ← h, Matrix.mul_assoc, diagonal_mul_diagonal]
    have : (fun i => d i * d⁻¹ i) = fun _ => (1 : F) := by
      funext i; simp [hd i]
    rw [this, diagonal_one, Matrix.mul_one]
  exact ⟨hg, he, upper_lower_factors_eq_of_eq_mul hN hg he⟩

theorem eq_upperFactor_mul_lowerTriangularFactor {g : Matrix (Fin m) (Fin m) R}
    (h : ∃ N B : Matrix (Fin m) (Fin m) R, IsUni N ∧ IsRegularLowerTriangular B ∧ g = N * B) :
    g = upperUnitriangularFactor g * lowerTriangularFactor g ∧ IsRegularLowerTriangular (lowerTriangularFactor g) := by
  obtain ⟨N, B, hN, hB, he⟩ := h
  rw [(upper_lower_factors_eq_of_eq_mul hN hB he).1, (upper_lower_factors_eq_of_eq_mul hN hB he).2]; exact ⟨he, hB⟩

end ChangeOfWeight.GoodLowerTriangular

namespace ChangeOfWeight.UnipotentCoordinates
open ChangeOfWeight.GoodLowerTriangular
variable {R : Type*} [CommRing R] {m : ℕ}

def UnitriangularOfCoords (y : PositiveRoot m → R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j => if h : i < j then y ⟨(i, j), h⟩ else if i = j then 1 else 0

def ScaledUnipotentMatrix (ϖ : R) (s : ℕ) (y : PositiveRoot m → R) : Matrix (Fin m) (Fin m) R :=
  upperPowerConj ϖ (scaledReverseExponent m s) (UnitriangularOfCoords y)

theorem isUni_unitriangularOfCoords (y : PositiveRoot m → R) : IsUni (UnitriangularOfCoords y) :=
  ⟨fun i j h => by
    have h1 : ¬ i < j := not_lt.2 (le_of_lt h)
    have h2 : i ≠ j := ne_of_gt h
    simp [UnitriangularOfCoords, h1, h2], fun i => by simp [UnitriangularOfCoords]⟩

theorem of_uni {w : Matrix (Fin m) (Fin m) R} (hw : IsUni w) :
    UnitriangularOfCoords (fun q : PositiveRoot m => w q.1.1 q.1.2) = w := by
  ext i j
  simp only [UnitriangularOfCoords, of_apply]
  split_ifs with h h'
  · rfl
  · subst h'; rw [hw.2]
  · rw [hw.1 (show id j < id i from lt_of_le_of_ne (not_lt.1 h) (Ne.symm h'))]

theorem umat_apply_of_lt (ϖ : R) (s : ℕ) (y : PositiveRoot m → R) {i j : Fin m} (h : i < j) :
    ScaledUnipotentMatrix ϖ s y i j = y ⟨(i, j), h⟩ * ϖ ^ (s * ((j : ℕ) - i)) := by
  simp [ScaledUnipotentMatrix, upperPowerConj, UnitriangularOfCoords, h, scaledReverseExponent_sub s (le_of_lt h)]

theorem isUni_umat (ϖ : R) (s : ℕ) (y : PositiveRoot m → R) : IsUni (ScaledUnipotentMatrix ϖ s y) := upperPowerConj_uni (isUni_unitriangularOfCoords y)

end ChangeOfWeight.UnipotentCoordinates
end
end
section

noncomputable section
open Matrix ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.GoodLowerTriangular

namespace ChangeOfWeight.UnipotentCoordinates
variable {F : Type} [Field F] {O : Subring F}

def omap (O : Subring F) (m : ℕ) : Matrix (Fin m) (Fin m) O →+* Matrix (Fin m) (Fin m) F :=
  O.subtype.mapMatrix

theorem omap_diagonalPow {m : ℕ} (ϖ : O) (e : Fin m → ℕ) :
    omap O m (DiagonalPow ϖ e) = diagonal fun i => (ϖ : F) ^ e i := by
  rw [omap, mapMatrix_diagonalPow]; rfl

theorem mapIntegers_inj {m : ℕ} {A A' : Matrix (Fin m) (Fin m) O} (h : omap O m A = omap O m A') :
    A = A' := Matrix.map_injective Subtype.val_injective h

theorem fac_F {m s : ℕ} {ϖ : O} (hϖ : ϖ ≠ 0) {X N w B : Matrix (Fin m) (Fin m) O}
    (hN : IsUni N) (hw : IsUni w) (hB : IsGoodLowerTriangular ϖ B)
    (h : X * DiagonalPow ϖ (scaledReverseExponent m s) = N * DiagonalPow ϖ (scaledReverseExponent m s) * w * B) :
    upperUnitriangularFactor (omap O m X) = omap O m (N * upperPowerConj ϖ (scaledReverseExponent m s) w) ∧
      omap O m X = omap O m (N * upperPowerConj ϖ (scaledReverseExponent m s) w) * lowerTriangularFactor (omap O m X) ∧
      IsRegularLowerTriangular (lowerTriangularFactor (omap O m X)) ∧ ∀ i, lowerTriangularFactor (omap O m X) i i = (B i i : F) := by
  have hϖF : (ϖ : F) ≠ 0 := fun h0 => hϖ (Subtype.ext h0)
  have h2 : omap O m X * diagonal (fun i => (ϖ : F) ^ scaledReverseExponent m s i) =
      omap O m (N * upperPowerConj ϖ (scaledReverseExponent m s) w) * omap O m (DiagonalPow ϖ (scaledReverseExponent m s) * B) := by
    rw [← omap_diagonalPow, ← map_mul, ← map_mul, h, Matrix.mul_assoc N (upperPowerConj _ _ w),
      ← Matrix.mul_assoc (upperPowerConj _ _ w), tconj_mul_diagonalPow (scaledReverseExponent_antitone s) hw]
    simp only [Matrix.mul_assoc]
  have hC : IsRegularLowerTriangular (omap O m (DiagonalPow ϖ (scaledReverseExponent m s) * B)) :=
    isRegularLowerTriangular_of_isGoodLowerTriangular (mem_nonZeroDivisors_of_ne_zero hϖF)
      (isGoodLowerTriangular_mapMatrix O.subtype (isGoodLowerTriangular_mul (isGoodLowerTriangular_diagonalPow ϖ _) hB))
  obtain ⟨hg, he, h1, h3⟩ := upper_lower_factors_of_mul_diagonal (fun i => pow_ne_zero _ hϖF)
    (uni_map' _ (uni_mul hN (upperPowerConj_uni hw))) hC h2
  rw [h1, h3]
  refine ⟨rfl, he, hg, fun i => ?_⟩
  simp only [omap, RingHom.mapMatrix_apply, map_apply, mul_diagonal, DiagonalPow, diagonal_mul,
    Subring.coe_subtype, Subring.coe_mul, Subring.coe_pow, Pi.inv_apply]
  field_simp

section
variable (L : LocalDataAtP O)

def Pt (s : ℕ) (S : Finset L.Emb) : Type := Cos L s × (S → PositiveRoot L.m → O)

variable {L}

def embeddedMatrix (γ : L.IntegralMatrix₂) (e : L.Emb) : Matrix (Fin L.m) (Fin L.m) F :=
  omap O L.m ((L.τ e).mapMatrix γ)

def PointMatrix {s : ℕ} {S : Finset L.Emb} (p : Pt L s S) (e : S) : Matrix (Fin L.m) (Fin L.m) F :=
  omap O L.m ((L.τ e).mapMatrix p.1.rep * ScaledUnipotentMatrix (L.τ e L.ϖp) s (p.2 e))

open scoped Classical in
def xNew {s : ℕ} {S : Finset L.Emb} (γ : L.IntegralMatrix₂) (p : Pt L s S) (e : S) : PositiveRoot L.m → O :=
  fun q => if h : ((omap O L.m ((L.τ e).mapMatrix (cosAct L s γ p.1).rep))⁻¹ *
      upperUnitriangularFactor (embeddedMatrix γ e * PointMatrix p e)) q.1.1 q.1.2 / ((L.τ e L.ϖp : O) : F) ^ (s * q.ht) ∈ O then
    ⟨_, h⟩ else 0

def ptAct {s : ℕ} {S : Finset L.Emb} (γ : L.IntegralMatrix₂) (p : Pt L s S) : Pt L s S :=
  (cosAct L s γ p.1, xNew γ p)

def lowB {s : ℕ} {S : Finset L.Emb} (γ : L.IntegralMatrix₂) (p : Pt L s S) (e : S) :
    Matrix (Fin L.m) (Fin L.m) F := lowerTriangularFactor (embeddedMatrix γ e * PointMatrix p e)

end
end ChangeOfWeight.UnipotentCoordinates
end
end
section

noncomputable section
open Matrix ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.GoodLowerTriangular

namespace ChangeOfWeight.UnipotentCoordinates
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O}

theorem embeddedMatrix_mul_pointMatrix_factorization (hJ : ∀ y, IsUnit (L.ϖp * y + 1)) (hϖ : L.ϖp ∈ nonZeroDivisors L.Op)
    [IsLocalRing O] (hτ : ∀ e, L.τ e L.ϖp ≠ 0) (hτu : ∀ e, ¬ IsUnit (L.τ e L.ϖp))
    {s : ℕ} {S : Finset L.Emb} {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (p : Pt L s S) (e : S) :
    ∃ w, IsUni w ∧ upperUnitriangularFactor (embeddedMatrix γ e * PointMatrix p e) = omap O L.m ((L.τ e).mapMatrix
        (cosAct L s γ p.1).rep * upperPowerConj (L.τ e L.ϖp) (scaledReverseExponent L.m s) w) ∧
      embeddedMatrix γ e * PointMatrix p e = upperUnitriangularFactor (embeddedMatrix γ e * PointMatrix p e) * lowB γ p e ∧ IsRegularLowerTriangular (lowB γ p e) ∧
      ∀ i, ∃ b : O, ∃ k : ℕ, b ∣ (L.τ e L.ϖp) ^ k ∧ lowB γ p e i i = (b : F) := by
  set f : L.Op →+* O := L.τ (e : L.Emb) with hf
  have hJO : ∀ y, IsUnit (f L.ϖp * y + 1) := jac_of_local (hτu e)
  have hn := p.1.rep_uni
  obtain ⟨N, B, hN, hB, he, hx⟩ := hasUpperLowerFactorization_mapMatrix_of_mem_Dl L f hJO s hγ (f.mapMatrix p.1.rep) (uni_map' f hn)
  obtain ⟨w', B', hw', hB', hx'⟩ := hx (UnitriangularOfCoords (p.2 e)) (isUni_unitriangularOfCoords _)
  obtain ⟨w'', B'', hw'', hB'', hx''⟩ := hx 1 uni_one
  obtain ⟨N1, B1, hN1, hB1, he1, hx1⟩ := hasUpperLowerFactorization_of_mem_Dl L hJ s hγ p.1.rep hn
  obtain ⟨w1, C1, hw1, hC1, hx1'⟩ := hx1 1 uni_one
  have hupperFactorEq : upperUnitriangularFactor (γ * p.1.rep) = N1 := (upper_lower_factors_eq_of_eq_mul hN1 (isRegularLowerTriangular_of_isGoodLowerTriangular hϖ hB1) he1).1
  have hi := fac_F (hτ e) hN hw' hB'
    (X := f.mapMatrix γ * (f.mapMatrix p.1.rep * ScaledUnipotentMatrix (f L.ϖp) s (p.2 e))) (by
      rw [← hx', ScaledUnipotentMatrix]; simp only [Matrix.mul_assoc]; rw [tconj_mul_diagonalPow (scaledReverseExponent_antitone s) (isUni_unitriangularOfCoords _)])
  have hii := fac_F (hτ e) hN hw'' hB'' (X := f.mapMatrix γ * f.mapMatrix p.1.rep)
    (by rw [← hx'', Matrix.mul_one])
  have hiii := fac_F (hτ e) (uni_map' f hN1) (uni_map' f hw1) (isGoodLowerTriangular_mapMatrix f hC1)
    (X := f.mapMatrix γ * f.mapMatrix p.1.rep) (by
      rw [Matrix.mul_one] at hx1'
      have := congrArg f.mapMatrix hx1'
      simp only [map_mul, mapMatrix_diagonalPow] at this
      exact this)
  have hNN : N * upperPowerConj (f L.ϖp) (scaledReverseExponent L.m s) w'' =
      f.mapMatrix N1 * upperPowerConj (f L.ϖp) (scaledReverseExponent L.m s) (f.mapMatrix w1) :=
    mapIntegers_inj (hii.1.symm.trans hiii.1)
  have hr : InContractedUnipotent L.ϖp s ((cosAct L s γ p.1).rep⁻¹ * upperUnitriangularFactor (γ * p.1.rep)) :=
    Quotient.mk_out (s := cosSetoid L s) ⟨_, isUni_upperUnitriangularFactor _⟩
  rw [hupperFactorEq] at hr
  set r := (cosAct L s γ p.1).rep with hrdef
  have hru : IsUni r := Cos.rep_uni _
  set V := f.mapMatrix (r⁻¹ * N1) * upperPowerConj (f L.ϖp) (scaledReverseExponent L.m s) (f.mapMatrix w1) *
    (upperPowerConj (f L.ϖp) (scaledReverseExponent L.m s) w'')⁻¹ * upperPowerConj (f L.ϖp) (scaledReverseExponent L.m s) w' with hVdef
  have hV : InContractedUnipotent (f L.ϖp) s V := inContractedUnipotent_mul (inContractedUnipotent_mul (inContractedUnipotent_mul (inContractedUnipotent_map f hr)
    (inContractedUnipotent_upperPowerConj s (uni_map' f hw1))) (inContractedUnipotent_inv (inContractedUnipotent_upperPowerConj s hw''))) (inContractedUnipotent_upperPowerConj s hw')
  have h1 : f.mapMatrix r * f.mapMatrix (r⁻¹ * N1) = f.mapMatrix N1 := by
    rw [← map_mul, ← Matrix.mul_assoc, uni_mul_inv hru, Matrix.one_mul]
  have hVe : N * upperPowerConj (f L.ϖp) (scaledReverseExponent L.m s) w' = f.mapMatrix r * V := by
    calc N * upperPowerConj (f L.ϖp) (scaledReverseExponent L.m s) w'
        = N * upperPowerConj (f L.ϖp) (scaledReverseExponent L.m s) w'' * (upperPowerConj (f L.ϖp) (scaledReverseExponent L.m s) w'')⁻¹ *
            upperPowerConj (f L.ϖp) (scaledReverseExponent L.m s) w' := by
          rw [Matrix.mul_assoc N, uni_mul_inv (upperPowerConj_uni hw''), Matrix.mul_one]
      _ = f.mapMatrix N1 * upperPowerConj (f L.ϖp) (scaledReverseExponent L.m s) (f.mapMatrix w1) *
            (upperPowerConj (f L.ϖp) (scaledReverseExponent L.m s) w'')⁻¹ * upperPowerConj (f L.ϖp) (scaledReverseExponent L.m s) w' := by rw [hNN]
      _ = f.mapMatrix r * V := by rw [hVdef, ← h1]; simp only [Matrix.mul_assoc]
  obtain ⟨-, w, hw, hVw⟩ := hV
  have hVt : V = upperPowerConj (f L.ϖp) (scaledReverseExponent L.m s) w :=
    mul_diagonalPow_right_cancel (hτ e) (hVw.trans (tconj_mul_diagonalPow (scaledReverseExponent_antitone s) hw).symm)
  have hX : embeddedMatrix γ e * PointMatrix p e = omap O L.m
      (f.mapMatrix γ * (f.mapMatrix p.1.rep * ScaledUnipotentMatrix (f L.ϖp) s (p.2 e))) := (map_mul _ _ _).symm
  refine ⟨w, hw, ?_, ?_⟩
  · rw [hX, hi.1, hVe, hVt]
  · rw [lowB, hX, hi.1]
    refine ⟨hi.2.1, hi.2.2.1, fun i => ?_⟩
    obtain ⟨k, hk⟩ := hB'.2 i
    exact ⟨B' i i, k, hk, hi.2.2.2 i⟩

end ChangeOfWeight.UnipotentCoordinates
end
end
section

noncomputable section
open Matrix ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.GoodLowerTriangular

namespace ChangeOfWeight.UnipotentCoordinates
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O}

theorem xNew_of (hτ : ∀ e, L.τ e L.ϖp ≠ 0) {s : ℕ} {S : Finset L.Emb} {γ : L.IntegralMatrix₂}
    (p : Pt L s S) (e : S) {w : Matrix (Fin L.m) (Fin L.m) O}
    (hM : upperUnitriangularFactor (embeddedMatrix γ e * PointMatrix p e) = omap O L.m ((L.τ e).mapMatrix
        (cosAct L s γ p.1).rep * upperPowerConj (L.τ e L.ϖp) (scaledReverseExponent L.m s) w)) :
    xNew γ p e = fun q => w q.1.1 q.1.2 := by
  have hϖF : ((L.τ e L.ϖp : O) : F) ≠ 0 := fun h0 => hτ e (Subtype.ext h0)
  funext q
  have hq : ((omap O L.m ((L.τ e).mapMatrix (cosAct L s γ p.1).rep))⁻¹ *
      upperUnitriangularFactor (embeddedMatrix γ e * PointMatrix p e)) q.1.1 q.1.2 / ((L.τ e L.ϖp : O) : F) ^ (s * q.ht) =
      (w q.1.1 q.1.2 : F) := by
    rw [hM, map_mul, ← Matrix.mul_assoc,
      uni_inv_mul (show IsUni (omap O L.m ((L.τ e).mapMatrix (cosAct L s γ p.1).rep)) from
        uni_map' _ (uni_map' _ (Cos.rep_uni _))), Matrix.one_mul]
    simp only [omap, RingHom.mapMatrix_apply, map_apply, upperPowerConj, of_apply, Subring.coe_subtype,
      Subring.coe_mul, Subring.coe_pow]
    rw [scaledReverseExponent_sub s (le_of_lt q.2)]
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ hϖF)
  unfold xNew
  rw [dif_pos (hq ▸ (w q.1.1 q.1.2).2)]
  exact Subtype.ext hq

theorem isUni_pointMatrix {s : ℕ} {S : Finset L.Emb} (p : Pt L s S) (e : S) : IsUni (PointMatrix p e) :=
  uni_map' _ (uni_mul (uni_map' _ p.1.rep_uni) (isUni_umat _ _ _))

theorem pointMatrix_key (hJ : ∀ y, IsUnit (L.ϖp * y + 1)) (hϖ : L.ϖp ∈ nonZeroDivisors L.Op)
    [IsLocalRing O] (hτ : ∀ e, L.τ e L.ϖp ≠ 0) (hτu : ∀ e, ¬ IsUnit (L.τ e L.ϖp))
    {s : ℕ} {S : Finset L.Emb} {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (p : Pt L s S) (e : S) :
    embeddedMatrix γ e * PointMatrix p e = PointMatrix (ptAct γ p) e * lowB γ p e ∧ IsRegularLowerTriangular (lowB γ p e) ∧
      PointMatrix (ptAct γ p) e = upperUnitriangularFactor (embeddedMatrix γ e * PointMatrix p e) := by
  obtain ⟨w, hw, hM, he, hg, -⟩ := embeddedMatrix_mul_pointMatrix_factorization hJ hϖ hτ hτu hγ p e
  have hP : PointMatrix (ptAct γ p) e = upperUnitriangularFactor (embeddedMatrix γ e * PointMatrix p e) := by
    rw [hM]
    show omap O L.m ((L.τ e).mapMatrix (cosAct L s γ p.1).rep *
      ScaledUnipotentMatrix (L.τ e L.ϖp) s (xNew γ p e)) = _
    rw [xNew_of hτ p e hM, ScaledUnipotentMatrix, of_uni hw]
  exact ⟨hP ▸ he, hg, hP⟩

theorem pt_ext (hτ : ∀ e, L.τ e L.ϖp ≠ 0) {s : ℕ} {S : Finset L.Emb} {p p' : Pt L s S}
    (h1 : p.1 = p'.1) (h2 : ∀ e, PointMatrix p e = PointMatrix p' e) : p = p' := by
  obtain ⟨c, x⟩ := p
  obtain ⟨c', y⟩ := p'
  simp only at h1
  subst h1
  refine Prod.ext rfl (funext fun e => funext fun q => ?_)
  have h := mapIntegers_inj (h2 e)
  have hu := uni_map' (L.τ e) c.rep_uni
  have hU : ScaledUnipotentMatrix (L.τ e L.ϖp) s (x e) = ScaledUnipotentMatrix (L.τ e L.ϖp) s (y e) := by
    calc ScaledUnipotentMatrix (L.τ e L.ϖp) s (x e)
        = ((L.τ e).mapMatrix c.rep)⁻¹ * ((L.τ e).mapMatrix c.rep * ScaledUnipotentMatrix (L.τ e L.ϖp) s (x e)) := by
          rw [← Matrix.mul_assoc, uni_inv_mul hu, Matrix.one_mul]
      _ = ScaledUnipotentMatrix (L.τ e L.ϖp) s (y e) := by
          rw [h, ← Matrix.mul_assoc, uni_inv_mul hu, Matrix.one_mul]
  have := congrFun (congrFun hU q.1.1) q.1.2
  rw [umat_apply_of_lt _ _ _ q.2, umat_apply_of_lt _ _ _ q.2] at this
  exact mul_right_cancel₀ (pow_ne_zero _ (hτ e)) this

theorem gam_one (e : L.Emb) : (embeddedMatrix 1 e : Matrix (Fin L.m) (Fin L.m) F) = 1 := by
  simp [embeddedMatrix]

theorem gam_mul (γ γ' : L.IntegralMatrix₂) (e : L.Emb) :
    (embeddedMatrix (γ * γ') e : Matrix (Fin L.m) (Fin L.m) F) = embeddedMatrix γ e * embeddedMatrix γ' e := by
  simp [embeddedMatrix, map_mul]

theorem ptAct_one (hJ : ∀ y, IsUnit (L.ϖp * y + 1)) (hϖ : L.ϖp ∈ nonZeroDivisors L.Op)
    [IsLocalRing O] (hτ : ∀ e, L.τ e L.ϖp ≠ 0) (hτu : ∀ e, ¬ IsUnit (L.τ e L.ϖp))
    {s : ℕ} {S : Finset L.Emb} (p : Pt L s S) : ptAct 1 p = p := by
  refine pt_ext hτ (cosAct_one p.1) fun e => ?_
  rw [(pointMatrix_key hJ hϖ hτ hτu L.IwahoriTorusMonoid.one_mem p e).2.2, gam_one, Matrix.one_mul]
  exact (upper_lower_factors_eq_of_eq_mul (isUni_pointMatrix p e) isRegularLowerTriangular_one (Matrix.mul_one _).symm).1

theorem ptAct_mul (hJ : ∀ y, IsUnit (L.ϖp * y + 1)) (hϖ : L.ϖp ∈ nonZeroDivisors L.Op)
    [IsLocalRing O] (hτ : ∀ e, L.τ e L.ϖp ≠ 0) (hτu : ∀ e, ¬ IsUnit (L.τ e L.ϖp))
    {s : ℕ} {S : Finset L.Emb} {γ γ' : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (hγ' : γ' ∈ L.IwahoriTorusMonoid)
    (p : Pt L s S) :
    ptAct (γ * γ') p = ptAct γ (ptAct γ' p) ∧
      ∀ e, lowB (γ * γ') p e = lowB γ (ptAct γ' p) e * lowB γ' p e := by
  have key : ∀ e : S, upperUnitriangularFactor (embeddedMatrix (γ * γ') e * PointMatrix p e) = PointMatrix (ptAct γ (ptAct γ' p)) e ∧
      lowerTriangularFactor (embeddedMatrix (γ * γ') e * PointMatrix p e) = lowB γ (ptAct γ' p) e * lowB γ' p e := fun e => by
    obtain ⟨h1, g1, -⟩ := pointMatrix_key hJ hϖ hτ hτu hγ' p e
    obtain ⟨h2, g2, -⟩ := pointMatrix_key hJ hϖ hτ hτu hγ (ptAct γ' p) e
    refine upper_lower_factors_eq_of_eq_mul (isUni_pointMatrix _ e) (isRegularLowerTriangular_mul g2 g1) ?_
    rw [gam_mul, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, h2, Matrix.mul_assoc]
  refine ⟨pt_ext hτ (cosAct_mul hJ hϖ hγ hγ' p.1) fun e => ?_, fun e => (key e).2⟩
  rw [(pointMatrix_key hJ hϖ hτ hτu (L.IwahoriTorusMonoid.mul_mem hγ hγ') p e).2.2]
  exact (key e).1

end ChangeOfWeight.UnipotentCoordinates
end
end
section

noncomputable section
open Matrix ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.GoodLowerTriangular

namespace ChangeOfWeight.GoodLowerTriangular
variable {R : Type*} [CommRing R] {m : ℕ}

theorem inContractedUnipotent_iff {ϖ : R} (hϖ : ϖ ∈ nonZeroDivisors R) (s : ℕ) (v : Matrix (Fin m) (Fin m) R) :
    InContractedUnipotent ϖ s v ↔
      IsUni v ∧ ∀ i j : Fin m, i < j → v i j ∈ Ideal.span {ϖ ^ (s * ((j : ℕ) - i))} := by
  constructor
  · rintro ⟨hv, w, hw, he⟩
    refine ⟨hv, fun i j hij => Ideal.mem_span_singleton'.2 ⟨w i j, ?_⟩⟩
    have h1 := congrFun (congrFun he i) j
    simp only [DiagonalPow, mul_diagonal, diagonal_mul] at h1
    have h2 : scaledReverseExponent m s i = s * ((j : ℕ) - i) + scaledReverseExponent m s j := by
      have := scaledReverseExponent_sub (m := m) s (le_of_lt hij)
      have := scaledReverseExponent_antitone (m := m) s (le_of_lt hij)
      omega
    rw [h2, pow_add] at h1
    have h3 : (v i j - w i j * ϖ ^ (s * ((j : ℕ) - i))) * ϖ ^ scaledReverseExponent m s j = 0 := by
      rw [sub_mul, h1]; ring
    exact (sub_eq_zero.1 ((mul_right_mem_nonZeroDivisors_eq_zero_iff (pow_mem hϖ _)).1 h3)).symm
  · rintro ⟨hv, hs⟩
    have hch : ∀ q : ChangeOfWeight.UnipotentCoordinates.PositiveRoot m, ∃ a, a * ϖ ^ (s * ((q.1.2 : ℕ) - q.1.1)) = v q.1.1 q.1.2 :=
      fun q => Ideal.mem_span_singleton'.1 (hs _ _ q.2)
    have hvt : v = ChangeOfWeight.UnipotentCoordinates.ScaledUnipotentMatrix ϖ s (fun q => (hch q).choose) := by
      ext i j
      rcases lt_trichotomy i j with h | h | h
      · rw [ChangeOfWeight.UnipotentCoordinates.umat_apply_of_lt _ _ _ h]; exact ((hch ⟨(i, j), h⟩).choose_spec).symm
      · subst h; rw [hv.2, (ChangeOfWeight.UnipotentCoordinates.isUni_umat _ _ _).2]
      · rw [hv.1 (show id j < id i from h), (ChangeOfWeight.UnipotentCoordinates.isUni_umat _ _ _).1 (show id j < id i from h)]
    rw [hvt]; exact inContractedUnipotent_upperPowerConj s (ChangeOfWeight.UnipotentCoordinates.isUni_unitriangularOfCoords _)

theorem tconj_umat_eq_umat_scale (ϖ : R) (s : ℕ) (a : Fin m → ℕ) (y : ChangeOfWeight.UnipotentCoordinates.PositiveRoot m → R) :
    upperPowerConj ϖ a (ChangeOfWeight.UnipotentCoordinates.ScaledUnipotentMatrix ϖ s y) =
      ChangeOfWeight.UnipotentCoordinates.ScaledUnipotentMatrix ϖ s (fun q => y q * ϖ ^ (a q.1.1 - a q.1.2)) := by
  ext i j
  simp only [ChangeOfWeight.UnipotentCoordinates.ScaledUnipotentMatrix, upperPowerConj, ChangeOfWeight.UnipotentCoordinates.UnitriangularOfCoords, of_apply]
  split_ifs with h h'
  · ring
  · subst h'; simp
  · simp

def entrywiseScale (q : Fin m → Fin m → R) (n : Matrix (Fin m) (Fin m) R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j => n i j * q i j

theorem diagonal_mul_eq_entrywiseScale_mul {d : Fin m → R} {q : Fin m → Fin m → R} (hq : ∀ i j, i ≤ j → d i = d j * q i j)
    {n : Matrix (Fin m) (Fin m) R} (hn : n.IsUpperTriangular) :
    diagonal d * n = entrywiseScale q n * diagonal d := by
  ext i j
  rw [diagonal_mul, mul_diagonal]
  simp only [entrywiseScale, of_apply]
  by_cases h : i ≤ j
  · rw [hq i j h]; ring
  · rw [hn (lt_of_not_ge h)]; ring

theorem entrywiseScale_umat (ϖ : R) (s : ℕ) {q : Fin m → Fin m → R} (hq1 : ∀ i, q i i = 1)
    (y : ChangeOfWeight.UnipotentCoordinates.PositiveRoot m → R) :
    entrywiseScale q (ChangeOfWeight.UnipotentCoordinates.ScaledUnipotentMatrix ϖ s y) = ChangeOfWeight.UnipotentCoordinates.ScaledUnipotentMatrix ϖ s (fun α => y α * q α.1.1 α.1.2) := by
  ext i j
  rcases lt_trichotomy i j with h | h | h
  · simp only [entrywiseScale, of_apply]
    rw [ChangeOfWeight.UnipotentCoordinates.umat_apply_of_lt _ _ _ h, ChangeOfWeight.UnipotentCoordinates.umat_apply_of_lt _ _ _ h]; ring
  · subst h
    simp only [entrywiseScale, of_apply]
    rw [(ChangeOfWeight.UnipotentCoordinates.isUni_umat _ _ _).2, (ChangeOfWeight.UnipotentCoordinates.isUni_umat _ _ _).2, hq1, mul_one]
  · simp only [entrywiseScale, of_apply]
    rw [(ChangeOfWeight.UnipotentCoordinates.isUni_umat _ _ _).1 h, (ChangeOfWeight.UnipotentCoordinates.isUni_umat _ _ _).1 h, zero_mul]

end ChangeOfWeight.GoodLowerTriangular

namespace ChangeOfWeight.UnipotentCoordinates
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O}

theorem ptAct_tor (hJ : ∀ y, IsUnit (L.ϖp * y + 1)) (hϖ : L.ϖp ∈ nonZeroDivisors L.Op)
    [IsLocalRing O] (hτ : ∀ e, L.τ e L.ϖp ≠ 0) (hτu : ∀ e, ¬ IsUnit (L.τ e L.ϖp))
    {s : ℕ} {S : Finset L.Emb} {d : Fin L.m → L.Op} {k : ℕ} (hd : ∀ i j : Fin L.m, i ≤ j → d j ∣ d i)
    (hk : ∀ i, d i ∣ L.ϖp ^ k) (p : Pt L s S) (e : S) :
    (ptAct (diagonal d) p).1 =
        Quotient.mk (cosSetoid L s) ⟨diagonalConj d hd p.1.rep, diagonalConj_uni d hd p.1.rep_uni⟩ ∧
      lowB (diagonal d) p e = embeddedMatrix (diagonal d) e ∧
      PointMatrix (ptAct (diagonal d) p) e = omap O L.m ((L.τ e).mapMatrix (diagonalConj d hd p.1.rep) *
        ScaledUnipotentMatrix (L.τ e L.ϖp) s (fun q => p.2 e q * L.τ e (diagonalQuotient d hd q.1.1 q.1.2))) := by
  have hmem : diagonal d ∈ L.IwahoriTorusMonoid := Submonoid.subset_closure (Or.inr ⟨d, k, hd, hk, rfl⟩)
  set f : L.Op →+* O := L.τ (e : L.Emb) with hf
  have hq : ∀ i j : Fin L.m, i ≤ j → f (d i) = f (d j) * f (diagonalQuotient d hd i j) :=
    fun i j h => by rw [← map_mul, ← diagonalQuotient_spec d hd h]
  have hq1 : ∀ i, f (diagonalQuotient d hd i i) = 1 := fun i => by simp [diagonalQuotient]
  have hdm : f.mapMatrix (diagonal d) = diagonal fun i => f (d i) := by
    rw [RingHom.mapMatrix_apply, diagonal_map (map_zero f)]
  have hqr : entrywiseScale (fun i j => f (diagonalQuotient d hd i j)) (f.mapMatrix p.1.rep) =
      f.mapMatrix (diagonalConj d hd p.1.rep) := by
    ext i j; simp [entrywiseScale, diagonalConj]
  have hO : f.mapMatrix (diagonal d) * (f.mapMatrix p.1.rep * ScaledUnipotentMatrix (f L.ϖp) s (p.2 e)) =
      (f.mapMatrix (diagonalConj d hd p.1.rep) *
        ScaledUnipotentMatrix (f L.ϖp) s (fun q => p.2 e q * f (diagonalQuotient d hd q.1.1 q.1.2))) *
        diagonal (fun i => f (d i)) := by
    rw [hdm, ← Matrix.mul_assoc, diagonal_mul_eq_entrywiseScale_mul hq (uni_map' f p.1.rep_uni).1, Matrix.mul_assoc,
      diagonal_mul_eq_entrywiseScale_mul hq (isUni_umat _ _ _).1, entrywiseScale_umat _ _ hq1, hqr]
    simp only [Matrix.mul_assoc]
  have hF : embeddedMatrix (diagonal d) e * PointMatrix p e = omap O L.m (f.mapMatrix (diagonalConj d hd p.1.rep) *
      ScaledUnipotentMatrix (f L.ϖp) s (fun q => p.2 e q * f (diagonalQuotient d hd q.1.1 q.1.2))) *
        omap O L.m (diagonal fun i => f (d i)) := by
    rw [← map_mul, ← hO, map_mul]; rfl
  have hg : IsRegularLowerTriangular (omap O L.m (diagonal fun i => f (d i))) := by
    have h1 : IsGoodLowerTriangular (f L.ϖp) (diagonal fun i => f (d i)) :=
      isGoodLowerTriangular_diagonal _ fun i => ⟨k, by rw [← map_pow]; exact map_dvd f (hk i)⟩
    have h2 := isGoodLowerTriangular_mapMatrix O.subtype h1
    have hϖF : ((f L.ϖp : O) : F) ≠ 0 := fun h0 => hτ e (Subtype.ext h0)
    exact isRegularLowerTriangular_of_isGoodLowerTriangular (mem_nonZeroDivisors_of_ne_zero hϖF) h2
  have hu := uni_map' O.subtype (uni_mul (uni_map' f (diagonalConj_uni d hd p.1.rep_uni))
    (isUni_umat (f L.ϖp) s (fun q => p.2 e q * f (diagonalQuotient d hd q.1.1 q.1.2))))
  obtain ⟨h1, h2⟩ := upper_lower_factors_eq_of_eq_mul hu hg hF
  refine ⟨cosAct_tor hϖ hd (fun i => ⟨k, hk i⟩) p.1, ?_, ?_⟩
  · rw [lowB, h2, embeddedMatrix, hdm]
  · rw [(pointMatrix_key hJ hϖ hτ hτu hmem p e).2.2, h1]; rfl

theorem lowB_diag_dvd_pow (hJ : ∀ y, IsUnit (L.ϖp * y + 1)) (hϖ : L.ϖp ∈ nonZeroDivisors L.Op)
    [IsLocalRing O] (hτ : ∀ e, L.τ e L.ϖp ≠ 0) (hτu : ∀ e, ¬ IsUnit (L.τ e L.ϖp))
    {s : ℕ} {S : Finset L.Emb} {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (p : Pt L s S) (e : S)
    (i : Fin L.m) :
    ∃ b : O, ∃ k : ℕ, b ∣ (L.τ e L.ϖp) ^ k ∧ lowB γ p e i i = (b : F) := by
  obtain ⟨-, -, -, -, -, hd⟩ := embeddedMatrix_mul_pointMatrix_factorization hJ hϖ hτ hτu hγ p e
  exact hd i

theorem monoid_action_lower_cocycle (hJ : ∀ y, IsUnit (L.ϖp * y + 1)) (hϖ : L.ϖp ∈ nonZeroDivisors L.Op)
    [IsLocalRing O] (hτ : ∀ e, L.τ e L.ϖp ≠ 0) (hτu : ∀ e, ¬ IsUnit (L.τ e L.ϖp))
    {s : ℕ} {S : Finset L.Emb} :
    (∀ p : Pt L s S, ptAct 1 p = p) ∧
    (∀ γ ∈ L.IwahoriTorusMonoid, ∀ γ' ∈ L.IwahoriTorusMonoid, ∀ p : Pt L s S, ptAct (γ * γ') p = ptAct γ (ptAct γ' p) ∧
      ∀ e : S, lowB (γ * γ') p e = lowB γ (ptAct γ' p) e * lowB γ' p e ∧
        ∀ i, lowB (γ * γ') p e i i = lowB γ (ptAct γ' p) e i i * lowB γ' p e i i) ∧
    (∀ γ ∈ L.IwahoriTorusMonoid, ∀ p : Pt L s S, ∀ e : S,
      embeddedMatrix γ e * PointMatrix p e = PointMatrix (ptAct γ p) e * lowB γ p e ∧ IsRegularLowerTriangular (lowB γ p e)) := by
  refine ⟨ptAct_one hJ hϖ hτ hτu, fun γ hγ γ' hγ' p => ?_, fun γ hγ p e =>
    ⟨(pointMatrix_key hJ hϖ hτ hτu hγ p e).1, (pointMatrix_key hJ hϖ hτ hτu hγ p e).2.1⟩⟩
  obtain ⟨h1, h2⟩ := ptAct_mul hJ hϖ hτ hτu hγ hγ' p
  refine ⟨h1, fun e => ⟨h2 e, fun i => ?_⟩⟩
  rw [h2 e, diag_mul_low (pointMatrix_key hJ hϖ hτ hτu hγ (ptAct γ' p) e).2.1.1
    (pointMatrix_key hJ hϖ hτ hτu hγ' p e).2.1.1]

end ChangeOfWeight.UnipotentCoordinates
end
end
section

noncomputable section
open ChangeOfWeight.UnipotentCoordinates

namespace ChangeOfWeight.LoFn

variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {A : Type} [CommRing A]

abbrev PointFunctionSpace (L : LocalDataAtP O) (s : ℕ) (S : Finset L.Emb) (A : Type) : Type := Pt L s S → A

def lowerDiagonalUnits {s : ℕ} {S : Finset L.Emb} (γ : L.IntegralMatrix₂) (p : Pt L s S) : S × Fin L.m → Oˣ :=
  fun q => upart (L.τ q.1 L.ϖp) (lowB γ p q.1 q.2 q.2)

open scoped Classical in
def wtFac {s : ℕ} {S : Finset L.Emb} (H : Subgroup (S × Fin L.m → Oˣ)) (κ : H →* Aˣ) (γ : L.IntegralMatrix₂)
    (p : Pt L s S) : Aˣ :=
  if h : lowerDiagonalUnits γ p ∈ H then κ ⟨_, h⟩ else 1

def actF {s : ℕ} {S : Finset L.Emb} (H : Subgroup (S × Fin L.m → Oˣ)) (κ : H →* Aˣ) (γ : L.IntegralMatrix₂)
    (f : PointFunctionSpace L s S A) : PointFunctionSpace L s S A :=
  fun p => (wtFac H κ γ p : A) * f (ptAct γ p)

def LowUp (L : LocalDataAtP O) (s : ℕ) (S : Finset L.Emb) : Prop :=
  ∀ γ ∈ L.IwahoriTorusMonoid, ∀ (p : Pt L s S) (e : S) (i : Fin L.m), UpForm (L.τ e L.ϖp) (lowB γ p e i i)

def LowerDiagonalUnitsMem (L : LocalDataAtP O) (s : ℕ) (S : Finset L.Emb) (H : Subgroup (S × Fin L.m → Oˣ)) : Prop :=
  ∀ γ ∈ L.IwahoriTorusMonoid, ∀ p : Pt L s S, lowerDiagonalUnits γ p ∈ H

section
variable (hJ : ∀ y, IsUnit (L.ϖp * y + 1)) (hϖ : L.ϖp ∈ nonZeroDivisors L.Op)
    [IsLocalRing O] (hτ : ∀ e, L.τ e L.ϖp ≠ 0) (hτu : ∀ e, ¬ IsUnit (L.τ e L.ϖp))
include hJ hϖ hτ hτu

theorem lowerDiagonalUnits_mul {s : ℕ} {S : Finset L.Emb} (hU : LowUp L s S) {γ γ' : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid)
    (hγ' : γ' ∈ L.IwahoriTorusMonoid)
    (p : Pt L s S) : lowerDiagonalUnits (γ * γ') p = lowerDiagonalUnits γ (ptAct γ' p) * lowerDiagonalUnits γ' p := by
  have hc := ((monoid_action_lower_cocycle hJ hϖ hτ hτu (S := S)).2.1 γ hγ γ' hγ' p).2
  funext q
  have hϖF : ((L.τ q.1 L.ϖp : O) : F) ≠ 0 := fun h0 => hτ q.1 (Subtype.ext h0)
  simp only [lowerDiagonalUnits, Pi.mul_apply]
  rw [(hc q.1).2 q.2, upart_mul hϖF (hτu q.1) (hU γ hγ _ q.1 q.2) (hU γ' hγ' p q.1 q.2)]

theorem lowB_one_diag {s : ℕ} {S : Finset L.Emb} (p : Pt L s S) (e : S) (i : Fin L.m) :
    lowB 1 p e i i = 1 := by
  have h1 := (((monoid_action_lower_cocycle hJ hϖ hτ hτu (S := S)).2.1 1 L.IwahoriTorusMonoid.one_mem 1 L.IwahoriTorusMonoid.one_mem p).2 e).2 i
  rw [mul_one, (monoid_action_lower_cocycle hJ hϖ hτ hτu (S := S)).1 p] at h1
  have h0 : lowB 1 p e i i ≠ 0 :=
    nonZeroDivisors.ne_zero (((monoid_action_lower_cocycle hJ hϖ hτ hτu (S := S)).2.2 1 L.IwahoriTorusMonoid.one_mem p e).2.2 i)
  have h2 : lowB 1 p e i i * (lowB 1 p e i i - 1) = 0 := by
    rw [mul_sub, mul_one, ← h1, sub_self]
  rcases mul_eq_zero.1 h2 with h | h
  · exact absurd h h0
  · exact sub_eq_zero.1 h

theorem lowerDiagonalUnits_one {s : ℕ} {S : Finset L.Emb} (p : Pt L s S) : lowerDiagonalUnits 1 p = 1 := by
  funext q
  have hϖF : ((L.τ q.1 L.ϖp : O) : F) ≠ 0 := fun h0 => hτ q.1 (Subtype.ext h0)
  simp only [lowerDiagonalUnits, Pi.one_apply]
  rw [lowB_one_diag hJ hϖ hτ hτu p q.1 q.2, upart_one hϖF (hτu q.1)]

theorem actF_one_and_actF_mul {s : ℕ} {S : Finset L.Emb} (H : Subgroup (S × Fin L.m → Oˣ)) (κ : H →* Aˣ)
    (hU : LowUp L s S) (hW : LowerDiagonalUnitsMem L s S H) :
    (∀ f : PointFunctionSpace L s S A, actF H κ 1 f = f) ∧
    (∀ γ ∈ L.IwahoriTorusMonoid, ∀ γ' ∈ L.IwahoriTorusMonoid, ∀ f : PointFunctionSpace L s S A,
      actF H κ γ' (actF H κ γ f) = actF H κ (γ * γ') f) := by
  refine ⟨fun f => funext fun p => ?_, fun γ hγ γ' hγ' f => funext fun p => ?_⟩
  · simp only [actF, wtFac]
    rw [dif_pos (hW 1 L.IwahoriTorusMonoid.one_mem p), (monoid_action_lower_cocycle hJ hϖ hτ hτu (S := S)).1 p]
    have : (⟨lowerDiagonalUnits 1 p, hW 1 L.IwahoriTorusMonoid.one_mem p⟩ : H) = 1 := Subtype.ext (lowerDiagonalUnits_one hJ hϖ hτ hτu p)
    rw [this, map_one, Units.val_one, one_mul]
  · simp only [actF, wtFac]
    rw [dif_pos (hW _ hγ' p), dif_pos (hW _ hγ (ptAct γ' p)), dif_pos (hW _ (L.IwahoriTorusMonoid.mul_mem hγ hγ') p),
      ((monoid_action_lower_cocycle hJ hϖ hτ hτu (S := S)).2.1 γ hγ γ' hγ' p).1]
    have : (⟨lowerDiagonalUnits (γ * γ') p, hW _ (L.IwahoriTorusMonoid.mul_mem hγ hγ') p⟩ : H) =
        ⟨lowerDiagonalUnits γ (ptAct γ' p), hW _ hγ (ptAct γ' p)⟩ * ⟨lowerDiagonalUnits γ' p, hW _ hγ' p⟩ :=
      Subtype.ext (lowerDiagonalUnits_mul hJ hϖ hτ hτu hU hγ hγ' p)
    rw [this, map_mul, Units.val_mul]
    ring

end
end ChangeOfWeight.LoFn
end
end
