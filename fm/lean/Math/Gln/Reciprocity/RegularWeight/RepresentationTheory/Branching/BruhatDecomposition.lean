import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Fin.Tuple.Sort
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace BruhatDecompositionField
open Matrix
variable {K : Type} [Field K] {n : ℕ}
abbrev Mx (K : Type) (n : ℕ) := Matrix (Fin n) (Fin n) K
def Uni (M : Mx K n) : Prop := ∀ i j, j ≤ i → M i j = (1 : Mx K n) i j
abbrev Up (M : Mx K n) : Prop := M.BlockTriangular id
variable {u u' v v' s M : Mx K n}
theorem Uni.up (h : Uni u) : Up u := fun i j e => (h i j (le_of_lt e)).trans (one_apply_ne (ne_of_gt e))
theorem Uni.dg (h : Uni u) (i) : u i i = 1 := (h i i le_rfl).trans (one_apply_eq i)
theorem uni_of (h : Up u) (h' : ∀ i, u i i = 1) : Uni u := fun i j e => by
  rcases e.eq_or_lt with rfl | e
  · simp [h']
  · rw [h e, one_apply_ne e.ne']
theorem upperTriangular_mul_diag₃ (h : Up u) (h' : Up v) (i) : (u * v) i i = u i i * v i i := by
  rw [mul_apply, Finset.sum_eq_single i (fun b _ e => ?_) (by simp)]
  rcases lt_or_gt_of_ne e with e | e
  · rw [h e, zero_mul]
  · rw [h' e, mul_zero]
theorem uni_one : Uni (1 : Mx K n) := fun _ _ _ => rfl
theorem Uni.mul (h : Uni u) (h' : Uni v) : Uni (u * v) :=
  uni_of (h.up.mul h'.up) fun i => by rw [upperTriangular_mul_diag₃ h.up h'.up, h.dg, h'.dg, one_mul]
theorem Uni.det (h : Uni u) : IsUnit u.det := by rw [det_of_isUpperTriangular h.up]; simp [h.dg]
theorem up_inv (h : Up u) (e : IsUnit u.det) : Up u⁻¹ := by
  have := invertibleOfIsUnitDet u e; exact blockTriangular_inv_of_blockTriangular h
theorem Uni.inv (h : Uni u) : Uni u⁻¹ := uni_of (up_inv h.up h.det) fun i => by
  have := upperTriangular_mul_diag₃ (up_inv h.up h.det) h.up i
  rwa [nonsing_inv_mul _ h.det, h.dg, mul_one, one_apply_eq, eq_comm] at this
theorem row_ne (h : IsUnit M.det) (a) : ∃ c, M a c ≠ 0 := by
  by_contra! H; exact h.ne_zero (det_eq_zero_of_row_eq_zero a H)
def Mon (s : Mx K n) (σ : Equiv.Perm (Fin n)) : Prop := (∀ a b, b ≠ σ a → s a b = 0) ∧ ∀ a, s a (σ a) ≠ 0
theorem bruhat (h : IsUnit M.det) : ∃ u s u' σ, Uni u ∧ Uni u' ∧ Mon s σ ∧ M = u * s * u' := by
  have key : ∀ k : ℕ, ∃ u s u' : Mx K n, Uni u ∧ Uni u' ∧ M = u * s * u' ∧ ∀ a : Fin n, n ≤ a + k →
      ∃ c, (∀ c' ≠ c, s a c' = 0) ∧ ∀ a' ≠ a, s a' c = 0 := fun k => by
    induction k with
    | zero => exact ⟨1, M, 1, uni_one, uni_one, by simp, fun a e => absurd a.2 (by omega)⟩
    | succ k ih =>
      obtain ⟨u, s, u', h1, h2, h3, h4⟩ := ih
      by_cases hk : n ≤ k
      · exact ⟨u, s, u', h1, h2, h3, fun a _ => h4 a (by omega)⟩
      let j : Fin n := ⟨n - (k + 1), by omega⟩
      have hs : IsUnit s.det := by
        rw [h3, det_mul, det_mul] at h; exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left h)
      obtain ⟨c, hc, cm⟩ := (wellFounded_lt (α := Fin n)).has_min {c | s j c ≠ 0} (row_ne hs j)
      have hc : s j c ≠ 0 := hc
      let r : Fin n → K := fun c' => if c < c' then s j c' / s j c else 0
      let q : Fin n → K := fun a => if a < j then s a c / s j c else 0
      have rc : r c = 0 := if_neg (lt_irrefl _)
      have qj : q j = 0 := if_neg (lt_irrefl _)
      let s1 : Mx K n := of fun a b => s a b - s a c * r b
      let s2 : Mx K n := of fun a b => s1 a b - q a * s1 j b
      have r1 : ∀ b ≠ c, s1 j b = 0 := fun b e => by
        rcases lt_or_gt_of_ne e with e | e
        · have : s j b = 0 := by_contra fun o => cm b o e
          simp [s1, r, this]
        · simp [s1, r, e]; field_simp; ring
      refine ⟨u * (1 + vecMulVec q (Pi.single j 1)), s2, (1 + vecMulVec (Pi.single c 1) r) * u', h1.mul fun a b e => ?_,
        Uni.mul (fun a b e => ?_) h2, ?_, fun a e => ?_⟩
      · by_cases o : b = j
        · subst o; simp [vecMulVec_apply, q, not_lt.2 e]
        · simp [vecMulVec_apply, o]
      · by_cases o : a = c
        · subst o; simp [vecMulVec_apply, r, not_lt.2 e]
        · simp [vecMulVec_apply, o]
      · have e1 : (1 + vecMulVec q (Pi.single j 1)) * s2 = s1 := by
          ext a b; simp [add_mul, vecMulVec_mul, vecMulVec_apply, s2, qj]
        have e2 : s1 * (1 + vecMulVec (Pi.single c 1) r) = s := by
          ext a b; simp [mul_add, mul_vecMulVec, vecMulVec_apply, s1, rc]
        rw [h3, ← e2, ← e1]; simp only [Matrix.mul_assoc]
      have old : ∀ a : Fin n, n ≤ a + k → s a c = 0 := fun a e => by
        obtain ⟨c', p1, p2⟩ := h4 a e
        exact p1 c fun o => hc (o ▸ p2 j fun o => by simp [← o, j] at e; omega)
      by_cases o : a = j
      · subst o
        refine ⟨c, fun b e => by simp [s2, r1 b e], fun a e => ?_⟩
        rcases lt_or_gt_of_ne e with e | e
        · simp [s2, s1, rc, q, e, hc]
        · simp [s2, s1, rc, q, not_lt.2 e.le, old a (by simp only [j, gt_iff_lt, Fin.lt_def] at e; omega)]
      · have e' : n ≤ a + k := by
          have : (a : ℕ) ≠ n - (k + 1) := fun x => o (Fin.ext x)
          omega
        obtain ⟨c', p1, p2⟩ := h4 a e'
        have z := p2 j (Ne.symm o)
        have qa : q a = 0 := if_neg (by simp only [j, Fin.lt_def]; omega)
        exact ⟨c', fun b e => by simp [s2, s1, qa, old a e', p1 b e], fun b e => by simp [s2, s1, r, z, p2 b e]⟩
  obtain ⟨u, s, u', h1, h2, h3, h4⟩ := key n
  choose c c1 c2 using fun a => h4 a (Nat.le_add_left _ _)
  have hs : IsUnit s.det := by
    rw [h3, det_mul, det_mul] at h; exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left h)
  have c0 : ∀ a, s a (c a) ≠ 0 := fun a => by
    obtain ⟨b, hb⟩ := row_ne hs a
    rwa [← show b = c a from by_contra fun o => hb (c1 a b o)]
  have inj : Function.Injective c := fun a b e => by_contra fun o => c0 a (e ▸ c2 b a o)
  exact ⟨u, s, u', .ofBijective c (Finite.injective_iff_bijective.1 inj), h1, h2, ⟨c1, c0⟩, h3⟩

section gen
variable {R : Type} [CommRing R]
def PermutationMatrixOf (π : Equiv.Perm (Fin n)) : Mx R n := Matrix.of fun i j => if i = π j then 1 else 0

theorem permutationMatrixOf_mul_eq_submatrix (π : Equiv.Perm (Fin n)) (X : Mx R n) : PermutationMatrixOf π * X = X.submatrix π.symm id := by
  ext i j
  rw [mul_apply, Finset.sum_eq_single (π.symm i)]
  · simp [PermutationMatrixOf]
  · intro k _ hk
    simp only [PermutationMatrixOf, of_apply]
    rw [if_neg, zero_mul]
    intro e; exact hk (by rw [e]; simp)
  · simp

theorem mul_permutationMatrixOf_eq_submatrix (π : Equiv.Perm (Fin n)) (X : Mx R n) : X * PermutationMatrixOf π = X.submatrix id π := by
  ext i j
  rw [mul_apply, Finset.sum_eq_single (π j)]
  · simp [PermutationMatrixOf]
  · intro k _ hk
    simp only [PermutationMatrixOf, of_apply]
    rw [if_neg hk, mul_zero]
  · simp

theorem permutationMatrixOf_mul_permutationMatrixOf (α β : Equiv.Perm (Fin n)) : (PermutationMatrixOf α : Mx R n) * PermutationMatrixOf β = PermutationMatrixOf (α * β) := by
  rw [permutationMatrixOf_mul_eq_submatrix]; ext i j; by_cases e : i = α (β j) <;> simp [PermutationMatrixOf, Equiv.symm_apply_eq, e]

theorem pm_one : (PermutationMatrixOf 1 : Mx R n) = 1 := by
  ext i j; by_cases e : i = j <;> simp [PermutationMatrixOf, one_apply, e]

end gen

theorem mon_eq {s : Mx K n} {σ : Equiv.Perm (Fin n)} (h : Mon s σ) :
    s = PermutationMatrixOf σ.symm * diagonal (fun j => s (σ.symm j) j) := by
  ext a b
  rw [mul_diagonal]
  simp only [PermutationMatrixOf, of_apply]
  by_cases e : b = σ a
  · subst e; simp
  · rw [h.1 a b e, if_neg (fun e' => e (by rw [e']; simp)), zero_mul]

theorem bruhatB (o : Fin n → ℕ) (M : Mx K n) (h : IsUnit M.det) : ∃ (π : Equiv.Perm (Fin n)) (b q : Mx K n),
    (∀ i j, o j < o i → b i j = 0) ∧ q.BlockTriangular id ∧ IsUnit q.det ∧ M = b * PermutationMatrixOf π * q := by
  set τ := Tuple.sort o
  have hτ : Monotone (o ∘ τ) := Tuple.monotone_sort o
  have hM : IsUnit (M.submatrix τ id).det := by
    rw [det_permute]
    exact (((Equiv.Perm.sign τ).isUnit.map (Int.castRingHom K)) : IsUnit ((Equiv.Perm.sign τ : ℤ) : K)).mul h
  obtain ⟨u, s, u', σ, h1, h2, h3, h4⟩ := bruhat hM
  refine ⟨τ * σ.symm, u.submatrix τ.symm τ.symm, diagonal (fun j => s (σ.symm j) j) * u', fun i j hij => ?_, ?_, ?_, ?_⟩
  · simp only [submatrix_apply]
    refine h1.up ?_
    by_contra hc
    have := hτ (not_lt.1 hc)
    simp only [Function.comp_apply, id, Equiv.apply_symm_apply] at this
    omega
  · exact (blockTriangular_diagonal _).mul h2.up
  · rw [det_mul, det_diagonal]
    refine (IsUnit.mk0 _ ?_).mul h2.det
    rw [Finset.prod_ne_zero_iff]; intro j _
    have := h3.2 (σ.symm j); simpa using this
  · have e1 : M = PermutationMatrixOf τ * (M.submatrix τ id) := by rw [permutationMatrixOf_mul_eq_submatrix]; ext i j; simp
    have e4 := mon_eq h3
    set D := diagonal (fun j => s (σ.symm j) j) with hD
    rw [e1, h4, e4]
    have e2 : u.submatrix τ.symm τ.symm = PermutationMatrixOf τ * u * PermutationMatrixOf τ.symm := by rw [permutationMatrixOf_mul_eq_submatrix, mul_permutationMatrixOf_eq_submatrix]; rfl
    rw [e2, ← permutationMatrixOf_mul_permutationMatrixOf τ σ.symm]
    have e3 : (PermutationMatrixOf τ.symm : Mx K n) * PermutationMatrixOf τ = 1 := by rw [permutationMatrixOf_mul_permutationMatrixOf, ← Equiv.Perm.inv_def, inv_mul_cancel, pm_one]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (PermutationMatrixOf τ.symm) (PermutationMatrixOf τ), e3, Matrix.one_mul]

end BruhatDecompositionField
end NonPolarizableAndCovers.J
