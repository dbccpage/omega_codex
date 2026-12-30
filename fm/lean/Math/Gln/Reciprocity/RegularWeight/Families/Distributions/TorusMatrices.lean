import Gln.Reciprocity.RegularWeight.LinearAlgebra.LUDecomposition.IwahoriLocalRing
section

noncomputable section
open Matrix ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.GoodLowerTriangular

namespace PhiModuleTheory.D.TorusPolydiscMatrices

theorem sum_positiveRoot_eq_sum_sum {R : Type} [AddCommMonoid R] {m : ℕ} (g : ChangeOfWeight.UnipotentCoordinates.PositiveRoot m → R) :
    ∑ᶠ β, g β = ∑ k : Fin m, ∑ l : Fin m, if h : k < l then g ⟨(k, l), h⟩ else 0 := by
  have : Fintype (ChangeOfWeight.UnipotentCoordinates.PositiveRoot m) := inferInstanceAs (Fintype {p : Fin m × Fin m // p.1 < p.2})
  rw [finsum_eq_sum_of_fintype,
    ← Fintype.sum_prod_type' (f := fun k l => if h : k < l then g ⟨(k, l), h⟩ else 0)]
  have h1 : ∀ x : Fin m × Fin m, (if h : x.1 < x.2 then g ⟨(x.1, x.2), h⟩ else 0) =
      if x.1 < x.2 then (if h : x.1 < x.2 then g ⟨(x.1, x.2), h⟩ else 0) else 0 := by
    intro x; split_ifs <;> rfl
  rw [Finset.sum_congr rfl fun x _ => h1 x, ← Finset.sum_filter,
    Finset.sum_subtype (p := fun x : Fin m × Fin m => x.1 < x.2) _ (by simp)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [dif_pos β.2]
  rfl

theorem diagonalPow_mul_left_cancel {R : Type} [CommRing R] [IsDomain R] {m : ℕ} {ϖ : R} (hϖ : ϖ ≠ 0)
    {e : Fin m → ℕ} {A A' : Matrix (Fin m) (Fin m) R} (h : DiagonalPow ϖ e * A = DiagonalPow ϖ e * A') :
    A = A' := by
  ext i j
  have := congrFun (congrFun h i) j
  simp only [DiagonalPow, diagonal_mul] at this
  exact mul_left_cancel₀ (pow_ne_zero _ hϖ) this

theorem mul_unitriangularOfCoords_apply {R : Type} [CommRing R] {m : ℕ} (W : Matrix (Fin m) (Fin m) R)
    (x : ChangeOfWeight.UnipotentCoordinates.PositiveRoot m → R) (i j : Fin m) :
    (W * ChangeOfWeight.UnipotentCoordinates.UnitriangularOfCoords x) i j = W i j + ∑ k : Fin m, if h : k < j then W i k * x ⟨(k, j), h⟩ else 0 := by
  rw [Matrix.mul_apply]
  have hk : ∀ k, W i k * ChangeOfWeight.UnipotentCoordinates.UnitriangularOfCoords x k j =
      (if j = k then W i k else 0) + (if h : k < j then W i k * x ⟨(k, j), h⟩ else 0) := by
    intro k
    simp only [ChangeOfWeight.UnipotentCoordinates.UnitriangularOfCoords, of_apply]
    by_cases h : k < j
    · have : j ≠ k := ne_of_gt h
      simp [h, this]
    · by_cases h' : k = j
      · subst h'; simp
      · have : j ≠ k := Ne.symm h'
        simp [h, h', this]
  rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp

theorem unitriangularOfCoords_eq_mul {R : Type} [CommRing R] [IsDomain R] {m s : ℕ} {ϖ : R} (hϖ : ϖ ≠ 0)
    {N' N V W : Matrix (Fin m) (Fin m) R} {z x : ChangeOfWeight.UnipotentCoordinates.PositiveRoot m → R} (hN' : IsUni N')
    (hN : N = N' * V) (hVW : V * DiagonalPow ϖ (scaledReverseExponent m s) = DiagonalPow ϖ (scaledReverseExponent m s) * W)
    (h : N' * ChangeOfWeight.UnipotentCoordinates.ScaledUnipotentMatrix ϖ s z = N * ChangeOfWeight.UnipotentCoordinates.ScaledUnipotentMatrix ϖ s x) :
    ChangeOfWeight.UnipotentCoordinates.UnitriangularOfCoords z = W * ChangeOfWeight.UnipotentCoordinates.UnitriangularOfCoords x := by
  have h1 : ChangeOfWeight.UnipotentCoordinates.ScaledUnipotentMatrix ϖ s z = V * ChangeOfWeight.UnipotentCoordinates.ScaledUnipotentMatrix ϖ s x := by
    have h0 := congrArg (fun X => N'⁻¹ * X) h
    simp only [hN, ← Matrix.mul_assoc, uni_inv_mul hN', Matrix.one_mul] at h0
    exact h0
  have h2 : ChangeOfWeight.UnipotentCoordinates.ScaledUnipotentMatrix ϖ s z * DiagonalPow ϖ (scaledReverseExponent m s) =
      V * ChangeOfWeight.UnipotentCoordinates.ScaledUnipotentMatrix ϖ s x * DiagonalPow ϖ (scaledReverseExponent m s) := by rw [h1]
  rw [ChangeOfWeight.UnipotentCoordinates.ScaledUnipotentMatrix, ChangeOfWeight.UnipotentCoordinates.ScaledUnipotentMatrix, tconj_mul_diagonalPow (scaledReverseExponent_antitone s) (ChangeOfWeight.UnipotentCoordinates.isUni_unitriangularOfCoords z), Matrix.mul_assoc,
    tconj_mul_diagonalPow (scaledReverseExponent_antitone s) (ChangeOfWeight.UnipotentCoordinates.isUni_unitriangularOfCoords x), ← Matrix.mul_assoc, hVW, Matrix.mul_assoc] at h2
  exact diagonalPow_mul_left_cancel hϖ h2

end PhiModuleTheory.D.TorusPolydiscMatrices
end
end
section

namespace PhiModuleTheory.O.UnipotentInverseDerivation
open Matrix ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.GoodLowerTriangular

section
variable {R : Type*} [CommRing R] {m : ℕ}

theorem uni_inv_adj {U : Matrix (Fin m) (Fin m) R} (hU : IsUni U) : U⁻¹ = adjugate U := by
  rw [inv_def, det_uni hU, Ring.inverse_one, one_smul]

theorem map_inv_uni {S : Type*} [CommRing S] (f : R →+* S) {U : Matrix (Fin m) (Fin m) R} (hU : IsUni U) :
    f.mapMatrix U⁻¹ = (f.mapMatrix U)⁻¹ := by
  rw [uni_inv_adj hU, uni_inv_adj (uni_map' f hU), RingHom.map_adjugate]

theorem tconj_mul {ϖ : R} {e : Fin m → ℕ} (he : Antitone e) {n n' : Matrix (Fin m) (Fin m) R}
    (hn : n.IsUpperTriangular) (hn' : n'.IsUpperTriangular) :
    upperPowerConj ϖ e (n * n') = upperPowerConj ϖ e n * upperPowerConj ϖ e n' := by
  ext i j
  simp only [upperPowerConj, mul_apply, of_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases lt_or_ge k i with h1 | h1
  · rw [hn h1]; ring
  rcases lt_or_ge j k with h2 | h2
  · rw [hn' h2]; ring
  have : e i - e j = (e i - e k) + (e k - e j) := by
    have := he h1; have := he h2; omega
  rw [this, pow_add]; ring

theorem tconj_one {ϖ : R} {e : Fin m → ℕ} : upperPowerConj ϖ e (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [upperPowerConj]
  · simp [upperPowerConj, one_apply_ne h]

theorem tconj_inv {ϖ : R} {e : Fin m → ℕ} (he : Antitone e) {n : Matrix (Fin m) (Fin m) R} (hn : IsUni n) :
    (upperPowerConj ϖ e n)⁻¹ = upperPowerConj ϖ e n⁻¹ := by
  apply inv_eq_right_inv
  rw [← tconj_mul he hn.1 (uni_inv hn).1, uni_mul_inv hn, tconj_one]

def dmap {A : Type*} [CommRing A] [Algebra R A] (D : Derivation R A A) (P : Matrix (Fin m) (Fin m) A) :
    Matrix (Fin m) (Fin m) A := P.map D

theorem dmap_mul_leibniz {A : Type*} [CommRing A] [Algebra R A] (D : Derivation R A A)
    (P Q : Matrix (Fin m) (Fin m) A) : dmap D (P * Q) = dmap D P * Q + P * dmap D Q := by
  ext i j
  simp only [dmap, map_apply, mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz, smul_eq_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem dmap_add_matrix {A : Type*} [CommRing A] [Algebra R A] (D : Derivation R A A)
    (P Q : Matrix (Fin m) (Fin m) A) : dmap D (P + Q) = dmap D P + dmap D Q := by
  ext i j; simp [dmap]
end

section
variable {K : Type*} [CommRing K] {m : ℕ}

theorem sum_low {b Ay : Matrix (Fin m) (Fin m) K} (hb : ∀ k j, k < j → b k j = 0) (i j : Fin m)
    (hz : ∀ k, j < k → Ay i k = 0) : ∑ k, Ay i k * b k j = Ay i j * b j j := by
  refine Finset.sum_eq_single j (fun k _ hk => ?_) (fun h => absurd (Finset.mem_univ j) h)
  rcases lt_or_gt_of_ne hk with h | h
  · rw [hb k j h, mul_zero]
  · rw [hz k h, zero_mul]

theorem tri_zero [IsDomain K] {b Ay : Matrix (Fin m) (Fin m) K} (hb : ∀ k j, k < j → b k j = 0) (hd : ∀ j, b j j ≠ 0)
    (i : Fin m) (P : Fin m → Prop) (hP : ∀ j k, P j → j < k → P k)
    (hR : ∀ j, P j → ∑ k, Ay i k * b k j = 0) : ∀ j, P j → Ay i j = 0 := by
  intro j
  induction j using WellFoundedGT.induction with
  | _ j ih =>
    intro hj
    have h1 := hR j hj
    rw [sum_low hb i j fun k hk => ih k hk (hP j k hj hk)] at h1
    exact (mul_eq_zero.mp h1).resolve_right (hd j)
end

end PhiModuleTheory.O.UnipotentInverseDerivation
end
section

namespace PhiModuleTheory.O.UnipotentInverseDerivation
open Matrix

section
variable {K : Type*} [CommRing K] [IsDomain K] {m : ℕ}

theorem tri_off {b Ay Ex : Matrix (Fin m) (Fin m) K} (hb : ∀ k j, k < j → b k j = 0) (hd : ∀ j, b j j ≠ 0)
    (hrow : ∀ i j, i < j → ∑ k, Ay i k * b k j = ∑ k, b i k * Ex k j) (hE : Ex = 0) :
    ∀ i j, i < j → Ay i j = 0 := fun i =>
  tri_zero hb hd i (fun j => i < j) (fun _ _ h1 h2 => lt_trans h1 h2) fun j hj => by
    rw [hrow i j hj, hE]; simp

theorem tri_on {b Ay Ex : Matrix (Fin m) (Fin m) K} (hb : ∀ k j, k < j → b k j = 0) (hd : ∀ j, b j j ≠ 0)
    (hrow : ∀ i j, i < j → ∑ k, Ay i k * b k j = ∑ k, b i k * Ex k j) {a c : Fin m} (hac : a < c)
    (hE : ∀ k j, Ex k j ≠ 0 → k = a ∧ j = c) :
    (∀ i j : Fin m, i < j → (c : ℕ) - a ≤ (j : ℕ) - i → (i, j) ≠ (a, c) → Ay i j = 0) ∧
      Ay a c * b c c = b a a * Ex a c := by
  have h1 : ∀ i j : Fin m, i < j → (c : ℕ) - a ≤ (j : ℕ) - i → (i, j) ≠ (a, c) → Ay i j = 0 := by
    intro i
    suffices h0 : ∀ j, (i < j ∧ (c : ℕ) - a ≤ (j : ℕ) - i ∧ (i, j) ≠ (a, c)) → Ay i j = 0 from
      fun j h h' h'' => h0 j ⟨h, h', h''⟩
    refine tri_zero hb hd i (fun j => i < j ∧ (c : ℕ) - a ≤ (j : ℕ) - i ∧ (i, j) ≠ (a, c)) ?_ ?_
    · rintro j k ⟨h1, h2, _⟩ hjk
      refine ⟨lt_trans h1 hjk, ?_, ?_⟩
      · have : (j : ℕ) < k := hjk
        omega
      · intro h
        simp only [Prod.mk.injEq] at h
        obtain ⟨hi, hk⟩ := h
        have : (j : ℕ) < k := hjk
        have : (i : ℕ) < j := h1
        have e1 : (i : ℕ) = a := congrArg Fin.val hi
        have e2 : (k : ℕ) = c := congrArg Fin.val hk
        omega
    · rintro j ⟨h1, h2, h3⟩
      rw [hrow i j h1]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hz : Ex k j = 0
      · rw [hz, mul_zero]
      · obtain ⟨rfl, rfl⟩ := hE k j hz
        rcases lt_or_ge i k with hik | hik
        · rw [hb i k hik, zero_mul]
        · exfalso
          rcases eq_or_lt_of_le hik with h | h
          · exact h3 (by rw [h])
          · have : (k : ℕ) < i := h
            have : (i : ℕ) < j := h1
            omega
  refine ⟨fun i j h h' h'' => h1 i j h h' h'', ?_⟩
  have h2 := hrow a c hac
  rw [sum_low hb a c fun k hk => h1 a k (lt_trans hac hk) (by have : (c : ℕ) < k := hk; omega)
    (by intro h; simp only [Prod.mk.injEq] at h; exact absurd h.2 (ne_of_gt hk))] at h2
  rw [h2]
  refine Finset.sum_eq_single a (fun k _ hk => ?_) (fun h => absurd (Finset.mem_univ a) h)
  by_cases hz : Ex k c = 0
  · rw [hz, mul_zero]
  · exact absurd (hE k c hz).1 hk
end

end PhiModuleTheory.O.UnipotentInverseDerivation
end
