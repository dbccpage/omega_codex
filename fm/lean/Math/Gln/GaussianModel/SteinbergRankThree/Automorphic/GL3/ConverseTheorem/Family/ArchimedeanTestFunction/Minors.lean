import Mathlib

noncomputable section
namespace AutomorphicGLn.Family.Ground
open Matrix

variable {n : ℕ} {R R' ι : Type*} [CommRing R] [CommRing R'] [Fintype ι] [DecidableEq ι]

theorem det_mul_sum (A : Matrix ι (Fin n) R) (B : Matrix (Fin n) ι R) :
    (A * B).det = ∑ f : ι → Fin n, (∏ i, A i (f i)) * (B.submatrix f id).det := by
  have h (M : Matrix ι ι R) : M.det = ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i, M i (σ i) := by
    rw [← det_transpose, det_apply']; rfl
  simp only [h, mul_apply, Fintype.prod_sum, Finset.mul_sum, Finset.prod_mul_distrib, submatrix_apply, id]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun σ _ => by ring

theorem binet (A : Matrix ι (Fin n) R) (B : Matrix (Fin n) ι R) :
    ∑ f : ι → Fin n, (A.submatrix id f).det * (B.submatrix f id).det = Fintype.card (Equiv.Perm ι) * (A * B).det := by
  have h (σ : Equiv.Perm ι) : ∑ f : ι → Fin n, ((Equiv.Perm.sign σ : ℤ) : R) * (∏ i, A (σ i) (f i)) * (B.submatrix f id).det
      = (A * B).det := by
    have := det_mul_sum (A.submatrix σ id) B
    rw [show A.submatrix σ id * B = (A * B).submatrix σ id from rfl, det_permute] at this
    simp only [submatrix_apply, id] at this
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [← this, ← mul_assoc, ← Int.cast_mul]; simp
  simp only [det_apply' (A.submatrix id _), Finset.sum_mul, submatrix_apply, id]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun σ _ => h σ]; simp

theorem norm_det_le (A : Matrix ι (Fin n) ℂ) (h : A * Aᴴ = 1) : ‖(A * Aᵀ).det‖ ≤ 1 := by
  have h1 := binet A Aᴴ
  have h2 := binet A Aᵀ
  simp only [← conjTranspose_submatrix, det_conjTranspose, h, det_one, mul_one, Complex.star_def, Complex.mul_conj'] at h1
  simp only [← transpose_submatrix, det_transpose] at h2
  have h3 := norm_sum_le Finset.univ fun f : ι → Fin n => (A.submatrix id f).det * (A.submatrix id f).det
  have h4 : ∑ f : ι → Fin n, ‖(A.submatrix id f).det‖ ^ 2 = Fintype.card (Equiv.Perm ι) := by exact_mod_cast h1
  rw [h2] at h3
  simp only [norm_mul, ← sq, norm_pow, h4, Complex.norm_natCast] at h3
  exact (mul_le_iff_le_one_right (by exact_mod_cast Fintype.card_pos)).1 h3

def rows (i : Fin n) (g : Matrix (Fin n) (Fin n) R) : Matrix {j // i ≤ j} (Fin n) R := g.submatrix Subtype.val id

def top (g : Matrix (Fin n) (Fin n) R) : R := ∏ i, (rows i g * (rows i g)ᵀ).det

theorem rows_mul (i : Fin n) (g h : Matrix (Fin n) (Fin n) R) : rows i (g * h) = rows i g * h := rfl

theorem map_top (f : R →+* R') (g : Matrix (Fin n) (Fin n) R) : f (top g) = top (g.map f) := by
  simp only [top, map_prod, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul]; rfl

theorem top_mul_orthogonal (g : Matrix (Fin n) (Fin n) R) {o : Matrix (Fin n) (Fin n) R} (h : o * oᵀ = 1) :
    top (g * o) = top g := by
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [rows_mul, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc o, h, Matrix.one_mul]

@[simp] theorem top_one : top (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  refine Finset.prod_eq_one fun i _ => ?_
  change (((1 : Matrix (Fin n) (Fin n) R) * 1ᵀ).submatrix (Subtype.val (p := (i ≤ ·))) Subtype.val).det = 1
  rw [transpose_one, mul_one, submatrix_one _ Subtype.val_injective, det_one]

theorem top_upper_mul {b : Matrix (Fin n) (Fin n) R} (hb : b.BlockTriangular id) (g : Matrix (Fin n) (Fin n) R) :
    top (b * g) = (∏ j, b j j ^ (2 * (j.1 + 1))) * top g := by
  have h (i : Fin n) : rows i (b * g) = b.submatrix (Subtype.val (p := (i ≤ ·))) (Subtype.val (p := (i ≤ ·))) * rows i g := by
    ext j l
    simp only [rows, submatrix_apply, mul_apply, id]
    refine (Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun x hx => ?_) fun _ => rfl).symm
    rw [hb (lt_of_lt_of_le (by simpa using hx) j.2), zero_mul]
  have d (i : Fin n) : (b.submatrix (Subtype.val (p := (i ≤ ·))) Subtype.val).det = ∏ j ∈ Finset.Ici i, b j j := by
    rw [det_of_isUpperTriangular (by exact fun _ _ h => hb h), Finset.prod_subtype (Finset.Ici i) (p := (i ≤ ·)) (by simp)]; rfl
  have e : ∏ j, b j j ^ (2 * (j.1 + 1)) = ∏ i : Fin n, (∏ j ∈ Finset.Ici i, b j j) ^ 2 := by
    simp only [← Finset.prod_pow]
    rw [Finset.prod_comm' (t' := Finset.univ) (s' := Finset.Iic) (by simp)]
    simp [pow_mul]
  rw [e, top, top, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [h, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (rows i g), det_mul, det_mul, det_transpose, d]; ring

theorem norm_top_le {κ : Matrix (Fin n) (Fin n) ℂ} (h : κ ∈ unitaryGroup (Fin n) ℂ) : ‖top κ‖ ≤ 1 := by
  rw [top, norm_prod]
  refine Finset.prod_induction _ (fun x : ℝ => 0 ≤ x ∧ x ≤ 1) (fun a b ha hb => ⟨mul_nonneg ha.1 hb.1, by nlinarith⟩)
    (by simp) (fun i _ => ⟨norm_nonneg _, norm_det_le _ ?_⟩) |>.2
  change (κ * star κ).submatrix (Subtype.val (p := (i ≤ ·))) Subtype.val = 1
  rw [h.2, submatrix_one _ Subtype.val_injective]

end AutomorphicGLn.Family.Ground
