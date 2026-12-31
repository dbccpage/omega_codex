import Mathlib

open Matrix

namespace PeriodRingTheory

variable {B : Type} [CommRing B] {d : ℕ} (a : Fin d → ℕ)

def TriSplit (W : Matrix (Fin d) (Fin d) B) : Prop :=
  ∃ P : Matrix (Fin d) (Fin d) B, P.BlockTriangular a ∧ IsUnit P.det ∧
    ∀ (g : B →+* B) (U : Matrix (Fin d) (Fin d) B), U.BlockTriangular a →
      U * W.map g = W → U * P.map g = P

variable {a} {W : Matrix (Fin d) (Fin d) B}

theorem TriSplit.of_lower (h : ∀ j i, a i ≤ a j → W i j = (1 : Matrix _ _ B) i j) :
    TriSplit a W := by
  refine ⟨1, blockTriangular_one, by simp, fun g U hU e => ?_⟩
  rw [Matrix.map_one _ g.map_zero g.map_one, mul_one]
  ext i j
  induction j using (measure fun j => Finset.univ.sup a - a j).wf.induction with
  | _ j ih =>
    rcases lt_or_ge (a j) (a i) with hi | hi
    · rw [hU hi, one_apply_ne (by rintro rfl; omega)]
    rw [← h j i hi, ← e, mul_apply, Finset.sum_eq_single j (fun l _ hl => ?_) (by simp)]
    · simp [h j j le_rfl]
    rcases le_or_gt (a l) (a j) with h1 | h1
    · simp [h j l h1, hl]
    · have := Finset.le_sup (f := a) (Finset.mem_univ l)
      rw [ih l (show Finset.univ.sup a - a l < Finset.univ.sup a - a j by omega), one_apply_ne (by rintro rfl; omega), zero_mul]

theorem TriSplit.of_perm (σ : Equiv.Perm (Fin d)) (h : TriSplit a (W.submatrix id σ)) :
    TriSplit a W := by
  obtain ⟨P, h1, h2, h3⟩ := h
  refine ⟨P, h1, h2, fun g U hU e => h3 g U hU ?_⟩
  ext i j
  exact congrFun (congrFun e i) (σ j)

theorem TriSplit.of_mul {E : Matrix (Fin d) (Fin d) B} (hE : E.BlockTriangular a)
    (hu : IsUnit E.det) (h : TriSplit a (E * W)) : TriSplit a W := by
  obtain ⟨P, h1, h2, h3⟩ := h
  have := invertibleOfIsUnitDet E hu
  have hi := blockTriangular_inv_of_blockTriangular hE
  refine ⟨E⁻¹ * P, hi.mul h1, by simpa using ⟨hu, h2⟩, fun g U hU e => ?_⟩
  have key := h3 g (E * U * E⁻¹.map g) ((hE.mul hU).mul fun i j hij => by simp [hi hij]) (by
    rw [mul_assoc, ← Matrix.map_mul, inv_mul_cancel_left_of_invertible, mul_assoc, e])
  rw [Matrix.map_mul]
  nth_rewrite 2 [← key]
  simp only [mul_assoc, inv_mul_cancel_left_of_invertible]

theorem triSplit_of_cleared [IsLocalRing B] (T : Finset (Fin d)) :
    ∀ W : Matrix (Fin d) (Fin d) B, IsUnit W.det → (∀ j ∉ T, ∀ i ∈ T, a i ≤ a j) →
      (∀ j ∉ T, ∀ i, a i ≤ a j → W i j = (1 : Matrix _ _ B) i j) → TriSplit a W := by
  induction T using Finset.induction_on_max_value a with
  | empty => exact fun W _ _ h => .of_lower fun j => h j (by simp)
  | insert k T hk hmax ih =>
    intro W hW hT h
    have row : ∀ j ∉ insert k T, W k j = 0 := fun j hj => by
      rw [h j hj k (hT j hj k (by simp)), one_apply_ne (by rintro rfl; simp at hj)]
    obtain ⟨l, -, hl⟩ : ∃ l ∈ Finset.univ, IsUnit (W k l * W⁻¹ l k) :=
      IsLocalRing.exists_of_isUnit_sum (by rw [← mul_apply, mul_nonsing_inv _ hW]; simp)
    obtain ⟨u, hu⟩ := isUnit_of_mul_isUnit_left hl
    have hlT : l ∈ insert k T := by
      by_contra hl'
      exact u.ne_zero (hu.trans (row l hl'))
    have sw : ∀ j ∉ insert k T, Equiv.swap k l j = j := fun j hj =>
      Equiv.swap_apply_of_ne_of_ne (by rintro rfl; simp at hj) (by rintro rfl; exact hj hlT)
    let w : Fin d → B := fun i =>
      if a i ≤ a k then ((1 : Matrix _ _ B) i k - W i l) * ↑u⁻¹ else 0
    let E : Matrix (Fin d) (Fin d) B := updateCol 1 k fun i => (1 : Matrix _ _ B) i k + w i
    have hE : ∀ i j, E i j = (1 : Matrix _ _ B) i j + if j = k then w i else 0 := fun i j => by
      by_cases hj : j = k
      · subst hj
        simp [E]
      · simp [E, hj]
    have hdet : IsUnit E.det := by
      rw [← cramer_apply, cramer_one]
      simp [w, ← hu, sub_mul]
    have hmul : ∀ i j, (E * W.submatrix id (Equiv.swap k l)) i j =
        W i (Equiv.swap k l j) + w i * W k (Equiv.swap k l j) := fun i j => by
      simp [mul_apply, hE, add_mul, Finset.sum_add_distrib, one_apply]
    refine .of_perm (Equiv.swap k l) (.of_mul (E := E) (fun i j hij => ?_) hdet
      (ih _ ?_ (fun j hj i hi => ?_) fun j hj i hi => ?_))
    · rw [hE, one_apply_ne (by rintro rfl; omega)]
      split_ifs with hj
      · simp [w, hj ▸ hij.not_ge]
      · simp
    · rw [det_mul, det_permute']
      exact hdet.mul (.mul (by simpa using (Units.isUnit _).map (Int.castRingHom B)) hW)
    · by_cases hj' : j = k
      · exact hj' ▸ hmax i hi
      · exact hT j (by simp [hj, hj']) i (by simp [hi])
    · by_cases hj' : j = k
      · subst hj'
        simp [hmul, w, hi, ← hu, mul_assoc]
      · have hj'' : j ∉ insert k T := by simp [hj, hj']
        simp [hmul, sw j hj'', row j hj'', h j hj'' i hi]

theorem exists_blockTriangular [IsLocalRing B] (a : Fin d → ℕ)
    (W : Matrix (Fin d) (Fin d) B) (hW : IsUnit W.det) :
    ∃ P : Matrix (Fin d) (Fin d) B, P.BlockTriangular a ∧ IsUnit P.det ∧
      ∀ (g : B →+* B) (U : Matrix (Fin d) (Fin d) B), U.BlockTriangular a →
        U * W.map g = W → U * P.map g = P :=
  triSplit_of_cleared Finset.univ W hW (by simp) (by simp)

end PeriodRingTheory
