import Gln.Reciprocity.FontaineMazur.Local.Periods.Matrix

noncomputable section

open Matrix
open scoped Kronecker

namespace FontaineMazurTheory.Local.Periods

variable {k K R L n : Type} [Field k] [Field K] [Field L] [CommRing R] [IsDomain R] [Algebra k K] [Algebra k R] [Algebra k L]
  [Fintype n] [DecidableEq n]

variable (k K R) in
structure Calculus where
  c : K →ₐ[k] R
  φ : R →ₐ[k] R
  d : R →ₗ[k] R
  leibniz : ∀ x y, d (x * y) = d x * y + x * d y
  φ_c : ∀ x, φ (c x) = c x
  d_c : ∀ x, d (c x) = 0

namespace Calculus

variable (F : Calculus k K R) (A A' Y : Matrix n n R) (Z Φ N : Matrix n n K)

def mat : Matrix n n K →ₐ[k] Matrix n n R := F.c.mapMatrix

theorem mat_apply (i j) : F.mat Z i j = F.c (Z i j) := rfl

theorem mat_transpose : (F.mat Z)ᵀ = F.mat Zᵀ := rfl

theorem mat_injective : Function.Injective (F.mat (n := n)) := Matrix.map_injective F.c.injective

theorem map_φ_mul : (A * Y).map F.φ = A.map F.φ * Y.map F.φ := map_mul F.φ.mapMatrix A Y

theorem map_d_mul : (A * Y).map F.d = A.map F.d * Y + A * Y.map F.d := by
  ext; simp [mul_apply, F.leibniz, Finset.sum_add_distrib]

theorem mat_φ : (F.mat Z).map F.φ = F.mat Z := Matrix.ext fun _ _ => F.φ_c _

theorem mat_d : (F.mat Z).map F.d = 0 := Matrix.ext fun _ _ => F.d_c _

structure IsModule : Prop where
  frobenius : A.map F.φ = A * F.mat Φ
  monodromy : A.map F.d = A * F.mat N

variable {F A A' Y Z Φ N} {G Φ' N' : Matrix n n K} {t : R} {q : k}

theorem isUnit_of_mul_eq (det : A.det ≠ 0) (det' : A'.det ≠ 0) (h : A'ᵀ * A = t • F.mat G) : IsUnit G := by
  refine (isUnit_iff_isUnit_det _).2 (Ne.isUnit fun zero => mul_ne_zero det' det ?_)
  rw [← det_transpose A', ← det_mul, h, det_smul, mat, ← AlgHom.map_det, zero, map_zero, mul_zero]

theorem exists_eq_mul (det : A.det ≠ 0) (det' : A'.det ≠ 0) (h : A'ᵀ * A = t • F.mat G) (hY : A'ᵀ * Y = t • F.mat Z) :
    ∃ Z, Y = A * F.mat Z := by
  obtain ⟨Z, rfl⟩ := (isUnit_of_mul_eq det det' h).dvd (a := Z)
  exact ⟨Z, mul_left_cancel_of_det (A := A'ᵀ) (by rwa [det_transpose]) (by rw [hY, ← mul_assoc, h, map_mul, smul_mul_assoc])⟩

namespace IsModule

variable (h : F.IsModule A Φ N)
include h

theorem mul_eq (det : A.det ≠ 0) (comm : ∀ x, F.d (F.φ x) = q • F.φ (F.d x)) : N * Φ = q • (Φ * N) := by
  have : (A.map F.φ).map F.d = q • (A.map F.d).map F.φ := Matrix.ext fun _ _ => comm _
  simp only [h.frobenius, h.monodromy, map_d_mul, map_φ_mul, mat_d, mat_φ, mul_zero, add_zero] at this
  exact F.mat_injective (mul_left_cancel_of_det det (by simpa only [map_mul, map_smul, mul_smul_comm, mul_assoc] using this))

theorem twist (hφ : F.φ t = q • t) (hd : F.d t = 0) : F.IsModule (t • A) (q • Φ) N := by
  constructor
  · rw [map_smul, mul_smul_comm, smul_mul_assoc, ← h.frobenius]; ext; simp [hφ]
  · rw [smul_mul_assoc, ← h.monodromy]; ext; simp [F.leibniz, hd]

theorem square : F.IsModule (A ⊗ₖ A) (Φ ⊗ₖ Φ) (N ⊗ₖ 1 + 1 ⊗ₖ N) := by
  have e (X Y : Matrix n n K) : F.mat (X ⊗ₖ Y) = F.mat X ⊗ₖ F.mat Y := Matrix.ext fun _ _ => map_mul F.c ..
  constructor
  · rw [e, ← mul_kronecker_mul, ← h.frobenius]; exact Matrix.ext fun _ _ => map_mul F.φ ..
  · simp only [map_add, mul_add, e, ← mul_kronecker_mul, ← h.monodromy, map_one, mul_one]
    exact Matrix.ext fun _ _ => F.leibniz ..

theorem dual (h' : F.IsModule A' Φ' N') (ne : t ≠ 0) (hφ : F.φ t = q • t) (hd : F.d t = 0) (eq : Aᵀ * A' = t • F.mat G) :
    Φᵀ * G * Φ' = q • G ∧ G * N' = -Nᵀ * G := by
  have inj {X Y : Matrix n n K} (h : t • F.mat X = t • F.mat Y) : X = Y :=
    F.mat_injective (Matrix.ext fun i j => mul_left_cancel₀ ne (congrFun₂ h i j))
  have a : (Aᵀ * A').map F.φ = t • F.mat (q • G) := by rw [eq]; ext; simp [mat_apply, hφ, F.φ_c]
  have b : (Aᵀ * A').map F.d = t • F.mat 0 := by rw [eq]; ext; simp [mat_apply, hd, F.leibniz, F.d_c]
  rw [map_φ_mul, transpose_map, h.frobenius, h'.frobenius, transpose_mul, mul_assoc, ← mul_assoc Aᵀ, eq] at a
  rw [map_d_mul, transpose_map, h.monodromy, h'.monodromy, transpose_mul, mul_assoc, ← mul_assoc Aᵀ, eq] at b
  simp only [mat_transpose, smul_mul_assoc, mul_smul_comm, ← map_mul, ← smul_add, ← map_add] at a b
  exact ⟨(mul_assoc ..).trans (inj a), by rw [neg_mul]; exact eq_neg_of_add_eq_zero_right (inj b)⟩

theorem exists_form (det : A.det ≠ 0) (ι : K →ₐ[k] L) {v : n → L} {α : L} (ne : v ≠ 0) (eigen : Φ.map ι *ᵥ v = α • v)
    (zero : N.map ι *ᵥ v = 0) : ∃ D : (n → L) →ₗ[k] R, (∃ x, D x ≠ 0) ∧ (∀ x, F.φ (D x) = D (α • x)) ∧ (∀ x, F.d (D x) = 0) ∧
      ∀ (σ : R →ₐ[k] R) (ρ ρ' : Matrix n n k) (χ χ' : k), (∀ x, σ (F.c x) = F.c x) → Moves σ ρ χ A → χ' • (ρ'ᵀ * ρ) = 1 →
        ∀ x, σ (D x) = (χ * χ') • D (ρ'.map (algebraMap k L) *ᵥ x) := by
  algebraize [ι.toRingHom]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 ne
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero K hj
  let U (x : n → L) : Matrix n n K := .of fun j i => l (x i * v j)
  have mul (Z : Matrix n n K) (β : L) (e : Z.map ι *ᵥ v = β • v) (x) : Z * U x = U (β • x) := Matrix.ext fun j i => by
    have : ∑ c, Z j c • v c = β * v j := congrFun e j
    simp only [U, of_apply, Pi.smul_apply, smul_eq_mul, mul_comm β, mul_assoc]
    rw [mul_comm (v j), ← this]
    simp [mul_apply, Finset.mul_sum]
  obtain ⟨D, hD⟩ : ∃ D : (n → L) →ₗ[k] R, ∀ x, D x = (A * F.mat (U x)).trace :=
    ⟨traceLinearMap n k R ∘ₗ .mulLeft k A ∘ₗ F.mat.toLinearMap ∘ₗ ⟨⟨U, fun _ _ => by ext; simp [U, add_mul]⟩, fun _ _ => by ext; simp [U]⟩,
      fun _ => rfl⟩
  refine ⟨D, ?_, fun x => ?_, fun x => ?_, fun σ ρ ρ' χ χ' fixed moves inv x => ?_⟩
  · by_contra! all
    refine hl ((map_eq_zero F.c).1 (congrFun (eq_zero_of_mulVec_eq_zero det (v := fun j => F.c (l (v j))) (funext fun i => ?_)) j))
    have := all (Pi.single i 1)
    rw [hD, trace, Fintype.sum_eq_single i fun i' ne => by simp [mul_apply, mat_apply, U, ne]] at this
    simpa [mul_apply, mat_apply, U, mulVec, dotProduct] using this
  · rw [hD, hD, AddMonoidHom.map_trace, map_φ_mul, mat_φ, h.frobenius, mul_assoc, ← map_mul, mul _ _ eigen]
  · rw [hD, AddMonoidHom.map_trace, map_d_mul, mat_d, mul_zero, add_zero, h.monodromy, mul_assoc, ← map_mul,
      mul N 0 (by simpa using zero), ← hD, zero_smul, map_zero]
  have one : χ' • (ρ'ᵀ.map (algebraMap k R) * ρ.map (algebraMap k R)) = 1 := by
    simpa only [map_smul, map_mul, map_one] using! congrArg (Algebra.ofId k R).mapMatrix inv
  have e : F.mat (U (ρ'.map (algebraMap k L) *ᵥ x)) = F.mat (U x) * ρ'ᵀ.map (algebraMap k R) := by
    ext; simp [mat_apply, U, mulVec, dotProduct, mul_apply, ← Algebra.smul_def, Finset.sum_mul, ← Algebra.commutes]
  have s : (A * F.mat (U x)).map σ = 1 * A.map σ * F.mat (U x) := by rw [one_mul]; ext; simp [mul_apply, mat_apply, fixed]
  rw [hD, hD, AddMonoidHom.map_trace, s, ← one, smul_mul_assoc, mul_assoc, moves, e, ← mul_assoc, trace_mul_cycle A]
  simp only [mul_smul_comm, smul_mul_assoc, trace_smul, smul_smul, mul_comm χ]

end IsModule

end Calculus

theorem Moves.square {σ : R →ₐ[k] R} {ρ : Matrix n n k} {c : k} {A : Matrix n n R} (h : Moves σ ρ c A) :
    Moves σ (ρ ⊗ₖ ρ) (c * c) (A ⊗ₖ A) := moves_iff.2 fun a j => by
  simp only [kroneckerMap_apply, map_mul, ← smul_mul_smul_comm, Fintype.sum_prod_type, ← Finset.sum_mul_sum, moves_iff.1 h]

end FontaineMazurTheory.Local.Periods
