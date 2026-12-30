import Gln.Reciprocity.RegularWeight.LinearAlgebra.LUDecomposition.IwahoriLocalRing
section

noncomputable section
open Matrix ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.UnipotentCoordinates

namespace ChangeOfWeight.LoFn
variable {R : Type} [CommRing R] {m : ℕ}

theorem tconj_mul {ϖ : R} {e : Fin m → ℕ} (he : Antitone e) {A B : Matrix (Fin m) (Fin m) R}
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) :
    upperPowerConj ϖ e (A * B) = upperPowerConj ϖ e A * upperPowerConj ϖ e B := by
  ext i j
  simp only [upperPowerConj, of_apply, mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hik : k < i
  · rw [hA hik]; ring
  by_cases hkj : j < k
  · rw [hB hkj]; ring
  rw [not_lt] at hik hkj
  have h1 := he hik
  have h2 := he hkj
  have : e i - e j = (e i - e k) + (e k - e j) := by omega
  rw [this, pow_add]; ring

theorem tconj_inj {ϖ : R} (hϖ : ϖ ∈ nonZeroDivisors R) (e : Fin m → ℕ) {A B : Matrix (Fin m) (Fin m) R}
    (h : upperPowerConj ϖ e A = upperPowerConj ϖ e B) : A = B := by
  ext i j
  have h1 := congrFun (congrFun h i) j
  simp only [upperPowerConj, of_apply] at h1
  have h2 : (A i j - B i j) * ϖ ^ (e i - e j) = 0 := by rw [sub_mul, h1, sub_self]
  exact sub_eq_zero.1 ((mul_right_mem_nonZeroDivisors_eq_zero_iff (pow_mem hϖ _)).1 h2)

theorem umat_mul_umat_eq_tconj {ϖ : R} (s : ℕ) (y y' : PositiveRoot m → R) :
    ScaledUnipotentMatrix ϖ s y * ScaledUnipotentMatrix ϖ s y' = upperPowerConj ϖ (scaledReverseExponent m s) (UnitriangularOfCoords y * UnitriangularOfCoords y') :=
  (tconj_mul (scaledReverseExponent_antitone s) (isUni_unitriangularOfCoords y).1 (isUni_unitriangularOfCoords y').1).symm

theorem exists_eq_umat_of_contractedUnipotent {ϖ : R} (hϖ : ϖ ∈ nonZeroDivisors R) {s : ℕ} {v : Matrix (Fin m) (Fin m) R}
    (h : InContractedUnipotent ϖ s v) : ∃ b : PositiveRoot m → R, v = ScaledUnipotentMatrix ϖ s b := by
  obtain ⟨hv, hs⟩ := (inContractedUnipotent_iff hϖ s v).1 h
  have hch : ∀ q : PositiveRoot m, ∃ a, a * ϖ ^ (s * ((q.1.2 : ℕ) - q.1.1)) = v q.1.1 q.1.2 :=
    fun q => Ideal.mem_span_singleton'.1 (hs _ _ q.2)
  refine ⟨fun q => (hch q).choose, ?_⟩
  ext i j
  rcases lt_trichotomy i j with h | h | h
  · rw [umat_apply_of_lt _ _ _ h]; exact ((hch ⟨(i, j), h⟩).choose_spec).symm
  · subst h; rw [hv.2, (isUni_umat _ _ _).2]
  · rw [hv.1 (show id j < id i from h), (isUni_umat _ _ _).1 (show id j < id i from h)]

theorem exists_eq_umat_of_mul_umat_eq {ϖ : R} (hϖ : ϖ ∈ nonZeroDivisors R) {s : ℕ} {W : Matrix (Fin m) (Fin m) R}
    {y x : PositiveRoot m → R} (h : W * ScaledUnipotentMatrix ϖ s y = ScaledUnipotentMatrix ϖ s x) : ∃ b : PositiveRoot m → R, W = ScaledUnipotentMatrix ϖ s b := by
  have hW : W = ScaledUnipotentMatrix ϖ s x * (ScaledUnipotentMatrix ϖ s y)⁻¹ := by
    rw [← h, Matrix.mul_assoc, uni_mul_inv (isUni_umat _ _ _), Matrix.mul_one]
  apply exists_eq_umat_of_contractedUnipotent hϖ
  rw [hW]
  exact inContractedUnipotent_mul (inContractedUnipotent_upperPowerConj s (isUni_unitriangularOfCoords x)) (inContractedUnipotent_inv (inContractedUnipotent_upperPowerConj s (isUni_unitriangularOfCoords y)))

theorem coord_of_mul {ϖ : R} (hϖ : ϖ ∈ nonZeroDivisors R) {s : ℕ} {b y x : PositiveRoot m → R}
    (h : ScaledUnipotentMatrix ϖ s b * ScaledUnipotentMatrix ϖ s y = ScaledUnipotentMatrix ϖ s x) (q : PositiveRoot m) :
    x q = (UnitriangularOfCoords b * UnitriangularOfCoords y) q.1.1 q.1.2 := by
  rw [umat_mul_umat_eq_tconj] at h
  have h2 := tconj_inj hϖ _ h
  rw [h2]
  simp [UnitriangularOfCoords, q.2]
  rfl

end ChangeOfWeight.LoFn
end
end
section

noncomputable section
open Matrix ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.UnipotentCoordinates

namespace ChangeOfWeight.LoLb
variable {O : Type} [CommRing O]

theorem inContractedUnipotent_of (L : LocalDataAtP O) (s M : ℕ) (hM : ∀ i, scaledReverseExponent L.m s i ≤ M) {n n' : L.IntegralMatrix₂} (hn : IsUni n)
    (hn' : IsUni n') (h : ∀ i j, L.ϖp ^ M ∣ n' i j - n i j) : InContractedUnipotent L.ϖp s (n⁻¹ * n') := by
  choose c hc using h
  let C : L.IntegralMatrix₂ := Matrix.of c
  have hX : n' = n + L.ϖp ^ M • C := by
    ext i j
    simp only [C, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ← hc i j]
    ring
  let Y := n⁻¹ * C
  have hv : n⁻¹ * n' = 1 + L.ϖp ^ M • Y := by
    rw [hX, Matrix.mul_add, uni_inv_mul hn, Matrix.mul_smul]
  have hvu : IsUni (n⁻¹ * n') := uni_mul (uni_inv hn) hn'
  refine ⟨hvu, Matrix.of fun i j => if i < j then
    L.ϖp ^ (M + scaledReverseExponent L.m s j - scaledReverseExponent L.m s i) * Y i j else (n⁻¹ * n') i j, ⟨?_, ?_⟩, ?_⟩
  · intro i j hij
    have h2 : ¬ i < j := fun h => lt_asymm h hij
    simp only [Matrix.of_apply, if_neg h2]
    exact hvu.1 hij
  · intro i
    simp [hvu.2 i]
  · ext i j
    simp only [DiagonalPow, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
    split_ifs with hij
    · rw [hv]
      simp only [Matrix.add_apply, Matrix.one_apply_ne (ne_of_lt hij), Matrix.smul_apply, smul_eq_mul,
        zero_add]
      have hpow : L.ϖp ^ scaledReverseExponent L.m s i * L.ϖp ^ (M + scaledReverseExponent L.m s j - scaledReverseExponent L.m s i) =
          L.ϖp ^ M * L.ϖp ^ scaledReverseExponent L.m s j := by
        rw [← pow_add, ← pow_add]
        congr 1
        have := hM i
        omega
      rw [← mul_assoc, hpow]
      ring
    · by_cases hji : i = j
      · subst hji
        ring
      · have hlt : j < i := lt_of_le_of_ne (not_lt.1 hij) (Ne.symm hji)
        rw [hvu.1 hlt]
        ring

theorem cos_fin (L : LocalDataAtP O) (s M : ℕ) (hM : ∀ i, scaledReverseExponent L.m s i ≤ M) {T : Type} [Finite T]
    (r : L.Op → T) (hr : ∀ x y, r x = r y → L.ϖp ^ M ∣ x - y) : Finite (Cos L s) := by
  let f : Cos L s → (Fin L.m → Fin L.m → T) := fun c i j =>
    r ((Quotient.out (s := cosSetoid L s) c).1 i j)
  refine Finite.of_injective f fun c c' h => ?_
  rw [← Quotient.out_eq (s := cosSetoid L s) c, ← Quotient.out_eq (s := cosSetoid L s) c']
  apply Quotient.sound
  change InContractedUnipotent L.ϖp s ((Quotient.out (s := cosSetoid L s) c).1⁻¹ * (Quotient.out (s := cosSetoid L s) c').1)
  exact inContractedUnipotent_of L s M hM (Quotient.out c).2 (Quotient.out c').2 fun i j =>
    hr _ _ (congrFun (congrFun h i) j).symm

end ChangeOfWeight.LoLb
end
end
