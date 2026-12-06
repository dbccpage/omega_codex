import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Complex.Basic
import MUB.IsolatedLocus
import MUB.CenterLocus

/-!
# Modular Minor Rank-Lifting, Rank–Nullity & Locus Bridges

Discharges the characteristic-zero linear-algebraic `Terms` of `MUB.IsolatedLocus` and
`MUB.CenterLocus` (and provides the modular invertibility bridge for `IsolatedWallGlobal`):
1. **General ring-hom minor rank lifting**: `det_submatrix_ne_zero_of_map_det_ne_zero`,
   `rank_ge_of_map_submatrix_det_ne_zero`, and `isUnit_of_map_det_ne_zero`.
2. **Modular `ℤ → ZMod p` specialization** into `ℚ`, `ℂ`, and arbitrary `[Field K] [CharZero K]`,
   including cleared-denominator rational matrices (`rank_rat_ge_of_scaled_zmod_minor_ne_zero`).
3. **Rank–nullity and exact-sequence bounds**: `finrank_ker_mulVecLin_le_of_rank_ge`,
   `finrank_ker_mulVecLin_eq_of_full_row_rank`, and `finrank_exact_step`.
4. **Connections to `MUB.IsolatedLocus` and `MUB.CenterLocus`**:
   `isolated_equality_count_eq_72_of_minor_witnesses`,
   `isolated_equality_count_eq_72_of_exact_sequence`,
   `center_jet_kernel_finrank_eq_916`, `center_cubic_vanishing_finrank_eq_20`,
   and `center_quartic_vanishing_finrank_eq_90`.
-/

namespace MUBFullBridge.RankLift

open Matrix

-- ============================================================================
-- Section 1: General Ring-Hom Minor Rank Lifting & Invertibility
-- ============================================================================

section GeneralRingHom

/-- If a `k × k` minor of `M : Matrix m n R` is nonzero after mapping via `φ : R →+* F`,
then its image under any injective ring homomorphism `ι : R →+* K` into a field `K`
also has nonzero determinant. -/
theorem det_submatrix_ne_zero_of_map_det_ne_zero
    {R F K m n : Type*} {k : ℕ}
    [CommRing R] [CommRing F] [Field K]
    (φ : R →+* F) (ι : R →+* K) (hι : Function.Injective ι)
    (M : Matrix m n R) (r : Fin k → m) (c : Fin k → n)
    (h : ((M.submatrix r c).map φ).det ≠ 0) :
    ((M.map ι).submatrix r c).det ≠ 0 := by
  intro h0
  apply h
  have hsub_ι : (M.map ι).submatrix r c = ι.mapMatrix (M.submatrix r c) := rfl
  rw [hsub_ι, ← RingHom.map_det ι] at h0
  have hdet0 : (M.submatrix r c).det = 0 :=
    hι (by simpa [map_zero] using h0)
  change (φ.mapMatrix (M.submatrix r c)).det = 0
  rw [← RingHom.map_det φ, hdet0, map_zero]

/-- If a `k × k` minor of `M : Matrix m n R` is nonzero under `φ : R →+* F`,
then `M.map ι` has rank at least `k` over any field `K` receiving an injective `ι : R →+* K`. -/
theorem rank_ge_of_map_submatrix_det_ne_zero
    {R F K m n : Type*} {k : ℕ}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [CommRing R] [CommRing F] [Field K]
    (φ : R →+* F) (ι : R →+* K) (hι : Function.Injective ι)
    (M : Matrix m n R) (r : Fin k → m) (c : Fin k → n)
    (h : ((M.submatrix r c).map φ).det ≠ 0) :
    k ≤ (M.map ι).rank := by
  have hdet : ((M.map ι).submatrix r c).det ≠ 0 :=
    det_submatrix_ne_zero_of_map_det_ne_zero φ ι hι M r c h
  calc
    k = Fintype.card (Fin k) := (Fintype.card_fin k).symm
    _ = ((M.map ι).submatrix r c).rank := (Matrix.rank_of_det_ne_zero hdet).symm
    _ ≤ (M.map ι).rank := Matrix.rank_submatrix_le _ r c

/-- A square matrix `M : Matrix m m R` whose image under `φ : R →+* F` has nonzero determinant
becomes a unit (`IsUnit (M.map ι)`) over any field `K` with injective `ι : R →+* K`. -/
theorem isUnit_of_map_det_ne_zero
    {R F K m : Type*}
    [Fintype m] [DecidableEq m]
    [CommRing R] [CommRing F] [Field K]
    (φ : R →+* F) (ι : R →+* K) (hι : Function.Injective ι)
    (M : Matrix m m R)
    (h : (M.map φ).det ≠ 0) :
    IsUnit (M.map ι) := by
  have hdet : (M.map ι).det ≠ 0 := by
    intro h0
    apply h
    change (ι.mapMatrix M).det = 0 at h0
    rw [← RingHom.map_det ι] at h0
    have hdet0 : M.det = 0 := hι (by simpa [map_zero] using h0)
    change (φ.mapMatrix M).det = 0
    rw [← RingHom.map_det φ, hdet0, map_zero]
  exact (Matrix.isUnit_iff_isUnit_det (M.map ι)).mpr (isUnit_iff_ne_zero.mpr hdet)

end GeneralRingHom

-- ============================================================================
-- Section 2: Specialization to `ℤ → ZMod p`, `ℚ`, `ℂ`, and Scaled Rational Matrices
-- ============================================================================

section ZModSpecialization

/-- Lifting a `k × k` nonzero determinant modulo `p` from `ℤ` to any `[Field K] [CharZero K]`. -/
theorem det_submatrix_ne_zero_of_zmod_det_ne_zero
    {K m n : Type*} {k : ℕ}
    [Field K] [CharZero K]
    (p : ℕ) (M : Matrix m n ℤ) (r : Fin k → m) (c : Fin k → n)
    (h : ((M.submatrix r c).map (Int.castRingHom (ZMod p))).det ≠ 0) :
    ((M.map (Int.castRingHom K)).submatrix r c).det ≠ 0 :=
  det_submatrix_ne_zero_of_map_det_ne_zero
    (Int.castRingHom (ZMod p)) (Int.castRingHom K) Int.cast_injective M r c h

/-- Modular minor rank lower bound over any characteristic-zero field `K`. -/
theorem rank_charZero_ge_of_zmod_minor_ne_zero
    {K m n : Type*} {k : ℕ}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [Field K] [CharZero K]
    (p : ℕ) (M : Matrix m n ℤ) (r : Fin k → m) (c : Fin k → n)
    (h : ((M.submatrix r c).map (Int.castRingHom (ZMod p))).det ≠ 0) :
    k ≤ (M.map (Int.castRingHom K)).rank :=
  rank_ge_of_map_submatrix_det_ne_zero
    (Int.castRingHom (ZMod p)) (Int.castRingHom K) Int.cast_injective M r c h

/-- Modular minor rank lower bound over `ℚ`. -/
theorem rank_rat_ge_of_zmod_minor_ne_zero
    {m n : Type*} {k : ℕ}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (p : ℕ) (M : Matrix m n ℤ) (r : Fin k → m) (c : Fin k → n)
    (h : ((M.submatrix r c).map (Int.castRingHom (ZMod p))).det ≠ 0) :
    k ≤ (M.map (Int.castRingHom ℚ)).rank :=
  rank_charZero_ge_of_zmod_minor_ne_zero (K := ℚ) p M r c h

/-- Modular minor rank lower bound over `ℂ`. -/
theorem rank_complex_ge_of_zmod_minor_ne_zero
    {m n : Type*} {k : ℕ}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (p : ℕ) (M : Matrix m n ℤ) (r : Fin k → m) (c : Fin k → n)
    (h : ((M.submatrix r c).map (Int.castRingHom (ZMod p))).det ≠ 0) :
    k ≤ (M.map (Int.castRingHom ℂ)).rank :=
  rank_charZero_ge_of_zmod_minor_ne_zero (K := ℂ) p M r c h

/-- Cleared-denominator rank lifting: if `(D : K) • A = M_int.map Int.castRingHom` for
`D : ℤ` with `(D : ZMod p) ≠ 0`, and a `k × k` minor of `M_int` is nonzero mod `p`, then
`k ≤ A.rank` over any characteristic-zero field `K` (including `ℚ`, `ℝ`, `ℂ`). -/
theorem rank_field_ge_of_scaled_zmod_minor_ne_zero
    {K m n : Type*} {k : ℕ}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [Field K] [CharZero K]
    (p : ℕ) (A : Matrix m n K) (D : ℤ) (M_int : Matrix m n ℤ)
    (_hD : (D : ZMod p) ≠ 0)
    (hscale : ∀ i j, (D : K) * A i j = (M_int i j : K))
    (r : Fin k → m) (c : Fin k → n)
    (h : ((M_int.submatrix r c).map (Int.castRingHom (ZMod p))).det ≠ 0) :
    k ≤ A.rank := by
  have hsub_eq : (M_int.map (Int.castRingHom K)).submatrix r c = (D : K) • (A.submatrix r c) := by
    ext i j
    simp [hscale (r i) (c j)]
  have hdet_int : ((M_int.map (Int.castRingHom K)).submatrix r c).det ≠ 0 :=
    det_submatrix_ne_zero_of_zmod_det_ne_zero p M_int r c h
  rw [hsub_eq, Matrix.det_smul, Fintype.card_fin] at hdet_int
  have hdetA : (A.submatrix r c).det ≠ 0 := right_ne_zero_of_mul hdet_int
  calc
    k = Fintype.card (Fin k) := (Fintype.card_fin k).symm
    _ = (A.submatrix r c).rank := (Matrix.rank_of_det_ne_zero hdetA).symm
    _ ≤ A.rank := Matrix.rank_submatrix_le A r c

/-- Cleared-denominator rational matrix rank lifting from a `ZMod p` minor. -/
theorem rank_rat_ge_of_scaled_zmod_minor_ne_zero
    {m n : Type*} {k : ℕ}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (p : ℕ) (A : Matrix m n ℚ) (D : ℤ) (M_int : Matrix m n ℤ)
    (hD : (D : ZMod p) ≠ 0)
    (hscale : ∀ i j, (D : ℚ) * A i j = (M_int i j : ℚ))
    (r : Fin k → m) (c : Fin k → n)
    (h : ((M_int.submatrix r c).map (Int.castRingHom (ZMod p))).det ≠ 0) :
    k ≤ A.rank :=
  rank_field_ge_of_scaled_zmod_minor_ne_zero p A D M_int hD hscale r c h

/-- A square integer matrix `M` with `(M.map (Int.castRingHom (ZMod p))).det ≠ 0`
maps to an invertible matrix (`IsUnit`) over any characteristic-zero field `K` (e.g., `ℝ`, `ℚ`, `ℂ`). -/
theorem isUnit_of_zmod_det_ne_zero
    {K m : Type*}
    [Fintype m] [DecidableEq m]
    [Field K] [CharZero K]
    (p : ℕ) (M : Matrix m m ℤ)
    (h : (M.map (Int.castRingHom (ZMod p))).det ≠ 0) :
    IsUnit (M.map (Int.castRingHom K)) :=
  isUnit_of_map_det_ne_zero (Int.castRingHom (ZMod p)) (Int.castRingHom K) Int.cast_injective M h

/-- Cleared-denominator square invertibility: if `(D : K) * A i j = M_int i j` and
`det(M_int mod p) ≠ 0`, then `A` is invertible (`IsUnit A`) over `K`. -/
theorem isUnit_of_scaled_zmod_det_ne_zero
    {K m : Type*}
    [Fintype m] [DecidableEq m]
    [Field K] [CharZero K]
    (p : ℕ) (A : Matrix m m K) (D : ℤ) (M_int : Matrix m m ℤ)
    (_hD : (D : ZMod p) ≠ 0)
    (hscale : ∀ i j, (D : K) * A i j = (M_int i j : K))
    (h : (M_int.map (Int.castRingHom (ZMod p))).det ≠ 0) :
    IsUnit A := by
  have hmat_eq : M_int.map (Int.castRingHom K) = (D : K) • A := by
    ext i j
    simp [hscale i j]
  have hunit_int : IsUnit (M_int.map (Int.castRingHom K)) :=
    isUnit_of_zmod_det_ne_zero p M_int h
  have hdet_int : (M_int.map (Int.castRingHom K)).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hunit_int).ne_zero
  rw [hmat_eq, Matrix.det_smul] at hdet_int
  exact (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hdet_int))

end ZModSpecialization

-- ============================================================================
-- Section 3: Rank–Nullity & Exact-Sequence Dimension Bounds
-- ============================================================================

section RankNullity

/-- Rank–nullity kernel upper bound: if `k ≤ A.rank`, then `finrank K (ker A.mulVecLin) ≤ n - k`. -/
theorem finrank_ker_mulVecLin_le_of_rank_ge
    {K : Type*} [Field K] {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (hrank : k ≤ A.rank) :
    Module.finrank K (LinearMap.ker A.mulVecLin) ≤ n - k := by
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fin_fun] at h
  change A.rank + Module.finrank K (LinearMap.ker A.mulVecLin) = n at h
  omega

/-- Full row rank (`m ≤ A.rank`) forces `finrank K (ker A.mulVecLin) = n - m`. -/
theorem finrank_ker_mulVecLin_eq_of_full_row_rank
    {K : Type*} [Field K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (hfull : m ≤ A.rank) :
    Module.finrank K (LinearMap.ker A.mulVecLin) = n - m := by
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fin_fun] at h
  change A.rank + Module.finrank K (LinearMap.ker A.mulVecLin) = n at h
  have hle : A.rank ≤ m := by
    calc
      A.rank = Module.finrank K (LinearMap.range A.mulVecLin) := rfl
      _ ≤ Module.finrank K (Fin m → K) := Submodule.finrank_le _
      _ = m := Module.finrank_fin_fun K
  omega

/-- Kernel dimension upper bound directly from a `k × k` nonzero minor under `φ : R →+* F`. -/
theorem finrank_ker_mulVecLin_le_of_map_minor
    {R F K : Type*} {m n k : ℕ}
    [CommRing R] [CommRing F] [Field K]
    (φ : R →+* F) (ι : R →+* K) (hι : Function.Injective ι)
    (M : Matrix (Fin m) (Fin n) R) (r : Fin k → Fin m) (c : Fin k → Fin n)
    (h : ((M.submatrix r c).map φ).det ≠ 0) :
    Module.finrank K (LinearMap.ker (M.map ι).mulVecLin) ≤ n - k :=
  finrank_ker_mulVecLin_le_of_rank_ge (M.map ι)
    (rank_ge_of_map_submatrix_det_ne_zero φ ι hι M r c h)

/-- Kernel dimension upper bound directly from a `k × k` nonzero minor modulo `p`. -/
theorem finrank_ker_mulVecLin_le_of_zmod_minor
    {K : Type*} {m n k : ℕ}
    [Field K] [CharZero K]
    (p : ℕ) (M : Matrix (Fin m) (Fin n) ℤ) (r : Fin k → Fin m) (c : Fin k → Fin n)
    (h : ((M.submatrix r c).map (Int.castRingHom (ZMod p))).det ≠ 0) :
    Module.finrank K (LinearMap.ker (M.map (Int.castRingHom K)).mulVecLin) ≤ n - k :=
  finrank_ker_mulVecLin_le_of_rank_ge (M.map (Int.castRingHom K))
    (rank_charZero_ge_of_zmod_minor_ne_zero p M r c h)

/-- Full row rank from an `m × m` minor nonzero under `φ : R →+* F` yields exact kernel dimension
`n - m`. -/
theorem finrank_ker_mulVecLin_eq_of_map_full_row_minor
    {R F K : Type*} {m n : ℕ}
    [CommRing R] [CommRing F] [Field K]
    (φ : R →+* F) (ι : R →+* K) (hι : Function.Injective ι)
    (M : Matrix (Fin m) (Fin n) R) (c : Fin m → Fin n)
    (h : ((M.submatrix id c).map φ).det ≠ 0) :
    Module.finrank K (LinearMap.ker (M.map ι).mulVecLin) = n - m :=
  finrank_ker_mulVecLin_eq_of_full_row_rank (M.map ι)
    (rank_ge_of_map_submatrix_det_ne_zero φ ι hι M id c h)

/-- Exact-sequence dimension step: given `π : V →ₗ[K] W`, an isomorphism `K_prev ≃ₗ[K] ker π`,
and `range π ≤ N`, we have `finrank K V ≤ finrank K K_prev + finrank K N`. -/
theorem finrank_exact_step
    {K V W K_prev : Type*}
    [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W]
    [AddCommGroup K_prev] [Module K K_prev]
    (π : V →ₗ[K] W) (N : Submodule K W) [Module.Finite K N]
    (hker : K_prev ≃ₗ[K] LinearMap.ker π)
    (hrange : LinearMap.range π ≤ N) :
    Module.finrank K V ≤ Module.finrank K K_prev + Module.finrank K N := by
  have h := LinearMap.finrank_range_add_finrank_ker π
  have h1 : Module.finrank K (LinearMap.range π) ≤ Module.finrank K N :=
    Submodule.finrank_mono hrange
  have h2 : Module.finrank K (LinearMap.ker π) = Module.finrank K K_prev :=
    hker.symm.finrank_eq
  omega

end RankNullity

-- ============================================================================
-- Section 4: Connections to `MUB.IsolatedLocus` & `MUB.CenterLocus`
-- ============================================================================

section LocusConnections

/-- Discharges `h_rank32` and `h_vanish` in `MUB.IsolatedLocus.isolated_equality_count_eq_72`
from explicit `(3,2)` (`1104 × 1104` minor in `1176` columns) and `(4,2)|_{x0=0}` (`1470 × 1470`
minor in `1470` columns) Macaulay minor witnesses modulo `p`. -/
theorem isolated_equality_count_eq_72_of_minor_witnesses
    {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (dimM dimN : ℕ → ℕ)
    (p : ℕ) {r₃₂ r₄₂ : ℕ}
    (M₃₂ : Matrix (Fin r₃₂) (Fin 1176) ℤ)
    (row₃₂ : Fin 1104 → Fin r₃₂) (col₃₂ : Fin 1104 → Fin 1176)
    (h₃₂ : ((M₃₂.submatrix row₃₂ col₃₂).map (Int.castRingHom (ZMod p))).det ≠ 0)
    (M₄₂ : Matrix (Fin r₄₂) (Fin 1470) ℤ)
    (row₄₂ : Fin 1470 → Fin r₄₂) (col₄₂ : Fin 1470 → Fin 1470)
    (h₄₂ : ((M₄₂.submatrix row₄₂ col₄₂).map (Int.castRingHom (ZMod p))).det ≠ 0)
    (h_dimM3 : dimM 3 ≤ Module.finrank K (LinearMap.ker (M₃₂.map (Int.castRingHom K)).mulVecLin))
    (h_dimN4 : ∀ d, 4 ≤ d →
      dimN d ≤ Module.finrank K (LinearMap.ker (M₄₂.map (Int.castRingHom K)).mulVecLin))
    (h_step : ∀ d, 4 ≤ d → dimM d ≤ dimM (d - 1) + dimN d)
    (h_eval : n ≤ dimM (max 3 (n - 1)))
    (h_lower : 72 ≤ n) :
    n = 72 := by
  have hker₃₂ :
      Module.finrank K (LinearMap.ker (M₃₂.map (Int.castRingHom K)).mulVecLin) ≤ 1176 - 1104 :=
    finrank_ker_mulVecLin_le_of_zmod_minor p M₃₂ row₃₂ col₃₂ h₃₂
  have hker₄₂ :
      Module.finrank K (LinearMap.ker (M₄₂.map (Int.castRingHom K)).mulVecLin) ≤ 1470 - 1470 :=
    finrank_ker_mulVecLin_le_of_zmod_minor p M₄₂ row₄₂ col₄₂ h₄₂
  exact MUB.IsolatedLocus.isolated_equality_count_eq_72 n dimM dimN
    (h_dimM3.trans hker₃₂)
    (fun d hd => (h_dimN4 d hd).trans hker₄₂)
    h_step h_eval h_lower

/-- Exact-sequence version of `isolated_equality_count_eq_72_of_minor_witnesses` where `dimM` and
`dimN` are the `finrank`s of graded vector spaces linked by `finrank_exact_step`. -/
theorem isolated_equality_count_eq_72_of_exact_sequence
    {K : Type*} [Field K] [CharZero K]
    (n : ℕ)
    (M_space : ℕ → Type*)
    [∀ d, AddCommGroup (M_space d)] [∀ d, Module K (M_space d)]
    [∀ d, Module.Finite K (M_space d)]
    (W_space : ℕ → Type*)
    [∀ d, AddCommGroup (W_space d)] [∀ d, Module K (W_space d)]
    (N_sub : ∀ d, Submodule K (W_space d))
    [∀ d, Module.Finite K (N_sub d)]
    (π : ∀ d, M_space d →ₗ[K] W_space d)
    (hker_exact : ∀ d, 4 ≤ d → M_space (d - 1) ≃ₗ[K] LinearMap.ker (π d))
    (hrange_exact : ∀ d, 4 ≤ d → LinearMap.range (π d) ≤ N_sub d)
    (p : ℕ) {r₃₂ r₄₂ : ℕ}
    (M₃₂ : Matrix (Fin r₃₂) (Fin 1176) ℤ)
    (row₃₂ : Fin 1104 → Fin r₃₂) (col₃₂ : Fin 1104 → Fin 1176)
    (h₃₂ : ((M₃₂.submatrix row₃₂ col₃₂).map (Int.castRingHom (ZMod p))).det ≠ 0)
    (M₄₂ : Matrix (Fin r₄₂) (Fin 1470) ℤ)
    (row₄₂ : Fin 1470 → Fin r₄₂) (col₄₂ : Fin 1470 → Fin 1470)
    (h₄₂ : ((M₄₂.submatrix row₄₂ col₄₂).map (Int.castRingHom (ZMod p))).det ≠ 0)
    (h_dimM3 : Module.finrank K (M_space 3) ≤
      Module.finrank K (LinearMap.ker (M₃₂.map (Int.castRingHom K)).mulVecLin))
    (h_dimN4 : ∀ d, 4 ≤ d → Module.finrank K (N_sub d) ≤
      Module.finrank K (LinearMap.ker (M₄₂.map (Int.castRingHom K)).mulVecLin))
    (h_eval : n ≤ Module.finrank K (M_space (max 3 (n - 1))))
    (h_lower : 72 ≤ n) :
    n = 72 := by
  refine isolated_equality_count_eq_72_of_minor_witnesses (K := K) n
    (fun d => Module.finrank K (M_space d))
    (fun d => Module.finrank K (N_sub d))
    p M₃₂ row₃₂ col₃₂ h₃₂ M₄₂ row₄₂ col₄₂ h₄₂ h_dimM3 h_dimN4 ?_ h_eval h_lower
  intro d hd
  exact finrank_exact_step (π d) (N_sub d) (hker_exact d hd) (hrange_exact d hd)

/-- Center-triple jet kernel dimension `1048 - 132 = 916` from an integer `132 × 132` minor
witness modulo `p`, connecting to `MUB.CenterLocus.center_jet_kernel_dimension`. -/
theorem center_jet_kernel_finrank_eq_916
    {K : Type*} [Field K] [CharZero K]
    (p : ℕ) (M : Matrix (Fin 132) (Fin 1048) ℤ) (c : Fin 132 → Fin 1048)
    (h : ((M.submatrix id c).map (Int.castRingHom (ZMod p))).det ≠ 0) :
    Module.finrank K (LinearMap.ker (M.map (Int.castRingHom K)).mulVecLin) = 916 := by
  have hker := finrank_ker_mulVecLin_eq_of_map_full_row_minor
    (Int.castRingHom (ZMod p)) (Int.castRingHom K) Int.cast_injective M c h
  exact hker.trans MUB.CenterLocus.center_jet_kernel_dimension

/-- Center-triple jet kernel dimension `916` for an arbitrary base ring `R` (e.g., `ℤ[ζ_24, √δ]`)
with ring hom `φ : R →+* ZMod p` and injective `ι : R →+* K`. -/
theorem center_jet_kernel_finrank_eq_916_of_map_minor
    {R K : Type*} [CommRing R] [Field K]
    (p : ℕ) (φ : R →+* ZMod p) (ι : R →+* K) (hι : Function.Injective ι)
    (M : Matrix (Fin 132) (Fin 1048) R) (c : Fin 132 → Fin 1048)
    (h : ((M.submatrix id c).map φ).det ≠ 0) :
    Module.finrank K (LinearMap.ker (M.map ι).mulVecLin) = 916 := by
  have hker := finrank_ker_mulVecLin_eq_of_map_full_row_minor φ ι hι M c h
  exact hker.trans MUB.CenterLocus.center_jet_kernel_dimension

/-- Center-triple cubic vanishing kernel dimension `56 - 36 = 20` from an integer `36 × 36`
minor witness modulo `p`, connecting to `MUB.CenterLocus.center_cubic_vanishing_dimension`. -/
theorem center_cubic_vanishing_finrank_eq_20
    {K : Type*} [Field K] [CharZero K]
    (p : ℕ) (M : Matrix (Fin 36) (Fin 56) ℤ) (c : Fin 36 → Fin 56)
    (h : ((M.submatrix id c).map (Int.castRingHom (ZMod p))).det ≠ 0) :
    Module.finrank K (LinearMap.ker (M.map (Int.castRingHom K)).mulVecLin) = 20 := by
  have hker := finrank_ker_mulVecLin_eq_of_map_full_row_minor
    (Int.castRingHom (ZMod p)) (Int.castRingHom K) Int.cast_injective M c h
  exact hker.trans MUB.CenterLocus.center_cubic_vanishing_dimension

/-- Center-triple cubic vanishing kernel dimension `20` for an arbitrary base ring `R` with
`φ : R →+* ZMod p` and injective `ι : R →+* K`. -/
theorem center_cubic_vanishing_finrank_eq_20_of_map_minor
    {R K : Type*} [CommRing R] [Field K]
    (p : ℕ) (φ : R →+* ZMod p) (ι : R →+* K) (hι : Function.Injective ι)
    (M : Matrix (Fin 36) (Fin 56) R) (c : Fin 36 → Fin 56)
    (h : ((M.submatrix id c).map φ).det ≠ 0) :
    Module.finrank K (LinearMap.ker (M.map ι).mulVecLin) = 20 := by
  have hker := finrank_ker_mulVecLin_eq_of_map_full_row_minor φ ι hι M c h
  exact hker.trans MUB.CenterLocus.center_cubic_vanishing_dimension

/-- Center-triple quartic vanishing kernel dimension `126 - 36 = 90` from an integer `36 × 36`
minor witness modulo `p`, connecting to `MUB.CenterLocus.center_quartic_vanishing_dimension`. -/
theorem center_quartic_vanishing_finrank_eq_90
    {K : Type*} [Field K] [CharZero K]
    (p : ℕ) (M : Matrix (Fin 36) (Fin 126) ℤ) (c : Fin 36 → Fin 126)
    (h : ((M.submatrix id c).map (Int.castRingHom (ZMod p))).det ≠ 0) :
    Module.finrank K (LinearMap.ker (M.map (Int.castRingHom K)).mulVecLin) = 90 := by
  have hker := finrank_ker_mulVecLin_eq_of_map_full_row_minor
    (Int.castRingHom (ZMod p)) (Int.castRingHom K) Int.cast_injective M c h
  exact hker.trans MUB.CenterLocus.center_quartic_vanishing_dimension

/-- Center-triple quartic vanishing kernel dimension `90` for an arbitrary base ring `R` with
`φ : R →+* ZMod p` and injective `ι : R →+* K`. -/
theorem center_quartic_vanishing_finrank_eq_90_of_map_minor
    {R K : Type*} [CommRing R] [Field K]
    (p : ℕ) (φ : R →+* ZMod p) (ι : R →+* K) (hι : Function.Injective ι)
    (M : Matrix (Fin 36) (Fin 126) R) (c : Fin 36 → Fin 126)
    (h : ((M.submatrix id c).map φ).det ≠ 0) :
    Module.finrank K (LinearMap.ker (M.map ι).mulVecLin) = 90 := by
  have hker := finrank_ker_mulVecLin_eq_of_map_full_row_minor φ ι hι M c h
  exact hker.trans MUB.CenterLocus.center_quartic_vanishing_dimension

end LocusConnections

-- ============================================================================
-- Axiom Census for Every Public Theorem in `MUBFullBridge.RankLift`
-- ============================================================================

#print axioms det_submatrix_ne_zero_of_map_det_ne_zero
#print axioms rank_ge_of_map_submatrix_det_ne_zero
#print axioms isUnit_of_map_det_ne_zero
#print axioms det_submatrix_ne_zero_of_zmod_det_ne_zero
#print axioms rank_charZero_ge_of_zmod_minor_ne_zero
#print axioms rank_rat_ge_of_zmod_minor_ne_zero
#print axioms rank_complex_ge_of_zmod_minor_ne_zero
#print axioms rank_field_ge_of_scaled_zmod_minor_ne_zero
#print axioms rank_rat_ge_of_scaled_zmod_minor_ne_zero
#print axioms isUnit_of_zmod_det_ne_zero
#print axioms isUnit_of_scaled_zmod_det_ne_zero
#print axioms finrank_ker_mulVecLin_le_of_rank_ge
#print axioms finrank_ker_mulVecLin_eq_of_full_row_rank
#print axioms finrank_ker_mulVecLin_le_of_map_minor
#print axioms finrank_ker_mulVecLin_le_of_zmod_minor
#print axioms finrank_ker_mulVecLin_eq_of_map_full_row_minor
#print axioms finrank_exact_step
#print axioms isolated_equality_count_eq_72_of_minor_witnesses
#print axioms isolated_equality_count_eq_72_of_exact_sequence
#print axioms center_jet_kernel_finrank_eq_916
#print axioms center_jet_kernel_finrank_eq_916_of_map_minor
#print axioms center_cubic_vanishing_finrank_eq_20
#print axioms center_cubic_vanishing_finrank_eq_20_of_map_minor
#print axioms center_quartic_vanishing_finrank_eq_90
#print axioms center_quartic_vanishing_finrank_eq_90_of_map_minor

end MUBFullBridge.RankLift
