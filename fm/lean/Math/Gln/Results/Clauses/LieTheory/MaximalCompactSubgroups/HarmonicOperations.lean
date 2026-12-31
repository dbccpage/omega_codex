import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.Defs

set_option autoImplicit false

noncomputable section

open Matrix NormedSpace
open scoped Kronecker

namespace MainClauses.ArithmeticGeometry.SatoTateMaximalCompact

namespace Ops

variable {ι n m : Type} [Fintype ι] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

set_option backward.isDefEq.respectTransparency false in
theorem map_exp' (φ : Matrix n n ℂ →+* Matrix m m ℂ) (hφ : Continuous φ) (X : Matrix n n ℂ) : φ (exp X) = exp (φ X) :=
  open scoped Norms.Operator in map_exp φ hφ X

set_option backward.isDefEq.respectTransparency false in
theorem exp_pi {o : Type} [Fintype o] {p : o → Type} [∀ i, Fintype (p i)] [∀ i, DecidableEq (p i)] (X : ∀ i, Matrix (p i) (p i) ℂ) :
    exp X = fun i => exp (X i) :=
  open scoped Norms.Operator in Pi.exp_def X

def left (n m : Type) [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] : Matrix n n ℂ →+* Matrix (n × m) (n × m) ℂ where
  toFun X := X ⊗ₖ (1 : Matrix m m ℂ)
  map_one' := one_kronecker_one
  map_mul' X Y := by rw [← mul_kronecker_mul, mul_one]
  map_zero' := zero_kronecker _
  map_add' X Y := add_kronecker _ _ _

def right (n m : Type) [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] : Matrix m m ℂ →+* Matrix (n × m) (n × m) ℂ where
  toFun X := (1 : Matrix n n ℂ) ⊗ₖ X
  map_one' := one_kronecker_one
  map_mul' X Y := by rw [← mul_kronecker_mul, mul_one]
  map_zero' := kronecker_zero _
  map_add' X Y := kronecker_add _ _ _

theorem left_mul_right (X : Matrix n n ℂ) (Y : Matrix m m ℂ) : left n m X * right n m Y = X ⊗ₖ Y := by
  change X ⊗ₖ (1 : Matrix m m ℂ) * (1 : Matrix n n ℂ) ⊗ₖ Y = _
  rw [← mul_kronecker_mul, mul_one, one_mul]

theorem right_mul_left (X : Matrix n n ℂ) (Y : Matrix m m ℂ) : right n m Y * left n m X = X ⊗ₖ Y := by
  change (1 : Matrix n n ℂ) ⊗ₖ Y * X ⊗ₖ (1 : Matrix m m ℂ) = _
  rw [← mul_kronecker_mul, mul_one, one_mul]

theorem exp_kron (X : Matrix n n ℂ) (Y : Matrix m m ℂ) : exp (left n m X + right n m Y) = exp X ⊗ₖ exp Y := by
  have hl : Continuous (left n m) := continuous_matrix fun i j => (continuous_id.matrix_elem i.1 j.1).mul continuous_const
  have hr : Continuous (right n m) := continuous_matrix fun i j => continuous_const.mul (continuous_id.matrix_elem i.2 j.2)
  rw [Matrix.exp_add_of_commute _ _ ((left_mul_right X Y).trans (right_mul_left X Y).symm), ← map_exp' _ hl, ← map_exp' _ hr,
    left_mul_right]

theorem herm_kron {X : Matrix n n ℂ} {Y : Matrix m m ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (left n m X + right n m Y).IsHermitian := by
  refine IsHermitian.add ?_ ?_
  · change (X ⊗ₖ (1 : Matrix m m ℂ))ᴴ = X ⊗ₖ (1 : Matrix m m ℂ)
    rw [conjTranspose_kronecker, hX.eq, conjTranspose_one]
  · change ((1 : Matrix n n ℂ) ⊗ₖ Y)ᴴ = (1 : Matrix n n ℂ) ⊗ₖ Y
    rw [conjTranspose_kronecker, hY.eq, conjTranspose_one]

theorem one : IsHarmonic (fun _ : ι => (1 : Matrix n n ℂ)) fun _ => 1 :=
  ⟨fun _ => mul_one _, 0, 0, fun _ => ⟨isHermitian_zero, isHermitian_zero, by simp, by simp⟩, by simp⟩

theorem kron {h h' : ι → Matrix n n ℂ} {k k' : ι → Matrix m m ℂ} (H : IsHarmonic h h') (K : IsHarmonic k k') :
    IsHarmonic (fun i => h i ⊗ₖ k i) fun i => h' i ⊗ₖ k' i := by
  obtain ⟨h1, X, Y, h2, h3⟩ := H
  obtain ⟨k1, X', Y', k2, k3⟩ := K
  refine ⟨fun i => ?_, fun i => left n m (X i) + right n m (X' i), fun i => left n m (Y i) + right n m (Y' i),
    fun i => ⟨herm_kron (h2 i).1 (k2 i).1, herm_kron (h2 i).2.1 (k2 i).2.1, ?_, ?_⟩, ?_⟩
  · simp only [← mul_kronecker_mul, h1, k1, one_kronecker_one]
  · simp only [exp_kron, conjTranspose_kronecker, ← mul_kronecker_mul, (h2 i).2.2.1, (k2 i).2.2.1]
  · simp only [exp_kron, conjTranspose_kronecker, ← mul_kronecker_mul, (h2 i).2.2.2, (k2 i).2.2.2]
  · have : ∀ i, left n m (X i) + right n m (X' i) + (left n m (Y i) + right n m (Y' i)) =
        left n m (X i + Y i) + right n m (X' i + Y' i) := fun i => by
      rw [map_add, map_add]; abel
    simp only [this]
    rw [Finset.sum_add_distrib, ← map_sum, ← map_sum, h3, k3, map_zero, map_zero, add_zero]

def blk (n m : Type) [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] :
    Matrix n n ℂ × Matrix m m ℂ →+* Matrix (n ⊕ m) (n ⊕ m) ℂ where
  toFun X := fromBlocks X.1 0 0 X.2
  map_one' := fromBlocks_one
  map_mul' X Y := by simp [fromBlocks_multiply]
  map_zero' := fromBlocks_zero
  map_add' X Y := by simp [fromBlocks_add]

set_option backward.isDefEq.respectTransparency false in
theorem exp_blk (X : Matrix n n ℂ) (Y : Matrix m m ℂ) : exp (fromBlocks X 0 0 Y) = fromBlocks (exp X) 0 0 (exp Y) := by
  have hc : Continuous (blk n m) := continuous_fst.matrix_fromBlocks continuous_const continuous_const continuous_snd
  have h1 : blk n m (exp (X, Y)) = exp (blk n m (X, Y)) := open scoped Norms.Operator in map_exp (blk n m) hc (X, Y)
  have h2 : (exp (X, Y)).1 = exp X := open scoped Norms.Operator in Prod.fst_exp (X, Y)
  have h3 : (exp (X, Y)).2 = exp Y := open scoped Norms.Operator in Prod.snd_exp (X, Y)
  rw [← h2, ← h3]
  exact h1.symm

theorem sum {h h' : ι → Matrix n n ℂ} {k k' : ι → Matrix m m ℂ} (H : IsHarmonic h h') (K : IsHarmonic k k') :
    IsHarmonic (fun i => fromBlocks (h i) 0 0 (k i)) fun i => fromBlocks (h' i) 0 0 (k' i) := by
  obtain ⟨h1, X, Y, h2, h3⟩ := H
  obtain ⟨k1, X', Y', k2, k3⟩ := K
  refine ⟨fun i => ?_, fun i => fromBlocks (X i) 0 0 (X' i), fun i => fromBlocks (Y i) 0 0 (Y' i),
    fun i => ⟨(h2 i).1.fromBlocks (by simp) (k2 i).1, (h2 i).2.1.fromBlocks (by simp) (k2 i).2.1, ?_, ?_⟩, ?_⟩
  · simp [fromBlocks_multiply, h1, k1]
  · simp [exp_blk, fromBlocks_conjTranspose, fromBlocks_multiply, (h2 i).2.2.1, (k2 i).2.2.1]
  · simp [exp_blk, fromBlocks_conjTranspose, fromBlocks_multiply, (h2 i).2.2.2, (k2 i).2.2.2]
  · have : ∀ i, fromBlocks (X i) 0 0 (X' i) + fromBlocks (Y i) 0 0 (Y' i) = blk n m (X i + Y i, X' i + Y' i) := fun i =>
      (map_add (blk n m) (X i, X' i) (Y i, Y' i)).symm
    simp only [this]
    rw [← map_sum, ← prod_mk_sum, h3, k3]
    exact map_zero _

theorem submatrix {h h' : ι → Matrix n n ℂ} (e : m ≃ n) (H : IsHarmonic h h') :
    IsHarmonic (fun i => (h i).submatrix e e) fun i => (h' i).submatrix e e := by
  obtain ⟨h1, X, Y, h2, h3⟩ := H
  let φ : Matrix n n ℂ →+* Matrix m m ℂ :=
    { toFun := fun x => x.submatrix e e
      map_one' := submatrix_one_equiv e
      map_mul' := fun x y => (submatrix_mul_equiv x y e e e).symm
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hc : Continuous φ := continuous_id.matrix_submatrix e e
  have he : ∀ x : Matrix n n ℂ, exp (x.submatrix e e) = (exp x).submatrix e e := fun x => (map_exp' φ hc x).symm
  refine ⟨fun i => ?_, fun i => (X i).submatrix e e, fun i => (Y i).submatrix e e,
    fun i => ⟨(h2 i).1.submatrix e, (h2 i).2.1.submatrix e, ?_, ?_⟩, ?_⟩
  · simp only [submatrix_mul_equiv, h1, submatrix_one_equiv]
  · simp only [he, conjTranspose_submatrix, submatrix_mul_equiv, (h2 i).2.2.1]
  · simp only [he, conjTranspose_submatrix, submatrix_mul_equiv, (h2 i).2.2.2]
  · change ∑ i, φ (X i + Y i) = 0
    rw [← map_sum, h3, map_zero]

omit [Fintype n] in
theorem matrixTensorPower_zero (M : Matrix n n ℂ) : matrixTensorPower 0 M = 1 := by
  ext i j
  obtain rfl : i = j := Subsingleton.elim i j
  rw [one_apply_eq]
  exact Fin.prod_univ_zero fun s => M (i s) (i s)

omit [Fintype n] [DecidableEq n] in
theorem matrixTensorPower_succ (a : ℕ) (M : Matrix n n ℂ) :
    matrixTensorPower (a + 1) M = (M ⊗ₖ matrixTensorPower a M).submatrix (Fin.consEquiv fun _ => n).symm (Fin.consEquiv fun _ => n).symm := by
  ext i j
  exact Fin.prod_univ_succ _

theorem pow {h h' : ι → Matrix n n ℂ} (a : ℕ) (H : IsHarmonic h h') : IsHarmonic (fun i => matrixTensorPower a (h i)) fun i => matrixTensorPower a (h' i) := by
  induction a with
  | zero => simp only [matrixTensorPower_zero]; exact one
  | succ a ih => simp only [matrixTensorPower_succ]; exact submatrix _ (kron H ih)

theorem blockDiag {o : Type} [Fintype o] [DecidableEq o] {p : o → Type} [∀ j, Fintype (p j)] [∀ j, DecidableEq (p j)]
    {h h' : ∀ j, ι → Matrix (p j) (p j) ℂ} (H : ∀ j, IsHarmonic (h j) (h' j)) :
    IsHarmonic (fun i => blockDiagonal' fun j => h j i) fun i => blockDiagonal' fun j => h' j i := by
  choose h1 X Y h2 h3 using H
  refine ⟨fun i => ?_, fun i => blockDiagonal' fun j => X j i, fun i => blockDiagonal' fun j => Y j i,
    fun i => ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [← blockDiagonal'_mul, h1]
    exact blockDiagonal'_one
  · simp only [IsHermitian, blockDiagonal'_conjTranspose, fun j => (h2 j i).1.eq]
  · simp only [IsHermitian, blockDiagonal'_conjTranspose, fun j => (h2 j i).2.1.eq]
  · simp only [exp_blockDiagonal', exp_pi, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul, fun j => (h2 j i).2.2.1]
  · simp only [exp_blockDiagonal', exp_pi, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul, fun j => (h2 j i).2.2.2]
  · have : ∀ i, (blockDiagonal' fun j => X j i) + (blockDiagonal' fun j => Y j i) =
        blockDiagonal'RingHom p ℂ fun j => X j i + Y j i := fun i => (blockDiagonal'_add _ _).symm
    simp only [this]
    have h0 : (∑ i, fun j => X j i + Y j i) = 0 := by
      funext j
      rw [Finset.sum_apply, h3]; rfl
    rw [← map_sum, h0, map_zero]

section Stack

variable {o : Type} [Fintype o] [DecidableEq o] {p : o → Type} [∀ j, Fintype (p j)] [∀ j, DecidableEq (p j)]

def rows (Q : ∀ j, Matrix (p j) n ℂ) : Matrix (Σ j, p j) n ℂ := Matrix.of fun a b => Q a.1 a.2 b

def cols (J : ∀ j, Matrix n (p j) ℂ) : Matrix n (Σ j, p j) ℂ := Matrix.of fun a b => J b.1 a b.2

omit [Fintype n] [DecidableEq n] [DecidableEq o] [∀ j, DecidableEq (p j)] in
theorem cols_mul_rows (Q : ∀ j, Matrix (p j) n ℂ) (J : ∀ j, Matrix n (p j) ℂ) : cols J * rows Q = ∑ j, J j * Q j := by
  ext a b
  simp only [mul_apply, Matrix.sum_apply, Fintype.sum_sigma, rows, cols, of_apply]

omit [DecidableEq n] [Fintype o] [∀ j, Fintype (p j)] [∀ j, DecidableEq (p j)] in
theorem rows_mul_cols (Q : ∀ j, Matrix (p j) n ℂ) (J : ∀ j, Matrix n (p j) ℂ) (x : Matrix n n ℂ)
    (hx : ∀ i j, i ≠ j → Q i * x * J j = 0) : rows Q * x * cols J = blockDiagonal' fun j => Q j * x * J j := by
  ext ⟨i, a⟩ ⟨j, b⟩
  change (Q i * x * J j) a b = _
  obtain rfl | hij := eq_or_ne i j
  · rw [blockDiagonal'_apply_eq]
  · rw [blockDiagonal'_apply_ne _ _ _ hij, hx i j hij]; rfl

end Stack

end Ops

open Ops in
theorem st_ops : St_Tens → St_Ops := fun _ => ⟨fun _ _ _ _ _ => Ops.one, Ops.kron, Ops.sum, Ops.pow⟩

open Ops in
theorem st_harmonicSum : St_Harmonic → St_HarmonicSum := by
  intro hH κ ι n _ _ _ _ h d Q J hB
  classical
  have c1 : ∀ i k, J i * Q i * (h k).val = (h k).val * (J i * Q i) := fun i k => hB.comm i _ ⟨k, rfl⟩
  have c2 : ∀ i k, J i * Q i * (h k)⁻¹.val = (h k)⁻¹.val * (J i * Q i) := fun i k =>
    (Commute.units_inv_right (c1 i k)).eq
  have off : ∀ x : Matrix n n ℂ, (∀ i, J i * Q i * x = x * (J i * Q i)) → ∀ i j, i ≠ j → Q i * x * J j = 0 := fun x hx i j hij => by
    calc Q i * x * J j = Q i * (x * (J j * Q j)) * J j := by simp only [Matrix.mul_assoc, hB.same, Matrix.mul_one]
      _ = Q i * J j * (Q j * x * J j) := by rw [← hx]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hB.other i j hij, Matrix.zero_mul]
  have mul : ∀ (i) (x y : Matrix n n ℂ), J i * Q i * y = y * (J i * Q i) → x * y = 1 → Q i * x * J i * (Q i * y * J i) = 1 :=
    fun i x y hy hxy => by
    calc Q i * x * J i * (Q i * y * J i) = Q i * x * (J i * Q i * y) * J i := by simp only [Matrix.mul_assoc]
      _ = Q i * (x * y) * J i * (Q i * J i) := by rw [hy]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hxy, Matrix.mul_one, hB.same, Matrix.mul_one]
  let u : ∀ i, κ → GL (Fin (d i + 1)) ℂ := fun i k =>
    ⟨Q i * (h k).val * J i, Q i * (h k)⁻¹.val * J i, mul i _ _ (c2 i k) (h k).mul_inv, mul i _ _ (c1 i k) (h k).inv_mul⟩
  have hu : ∀ i, Submodule.span ℂ (Set.range fun k => (u i k).val) = ⊤ := fun i => by
    have := hB.full i
    rw [← Set.range_comp] at this
    exact this
  choose g hg using fun i => hH κ (d i) (u i) (hu i)
  have QJ : rows Q * cols J = 1 := by
    have := rows_mul_cols Q J 1 (off 1 fun i => by rw [mul_one, one_mul])
    simp only [Matrix.mul_one, hB.same] at this
    exact this.trans blockDiagonal'_one
  have JQ : cols J * rows Q = 1 := (cols_mul_rows Q J).trans hB.total
  let e : n ≃ Σ i, Fin (d i + 1) := by
    refine Fintype.equivOfCardEq ?_
    have := trace_mul_comm (cols J) (rows Q)
    rw [QJ, JQ, trace_one, trace_one] at this
    exact_mod_cast this
  let A : Matrix n n ℂ := ((blockDiagonal' fun i => (g i).val) * rows Q).submatrix e id
  let B : Matrix n n ℂ := (cols J * blockDiagonal' fun i => (g i)⁻¹.val).submatrix id e
  have key : ∀ x : Matrix n n ℂ, (∀ i, J i * Q i * x = x * (J i * Q i)) →
      A * x * B = (blockDiagonal' fun i => (g i).val * (Q i * x * J i) * (g i)⁻¹.val).submatrix e e := fun x hx => by
    rw [blockDiagonal'_mul, blockDiagonal'_mul, ← rows_mul_cols Q J x (off x hx)]
    have : (blockDiagonal' fun i => (g i).val) * (rows Q * x * cols J) * (blockDiagonal' fun i => (g i)⁻¹.val) =
        (blockDiagonal' fun i => (g i).val) * rows Q * x * (cols J * blockDiagonal' fun i => (g i)⁻¹.val) := by
      simp only [Matrix.mul_assoc]
    rw [this]
    rfl
  have AB : A * B = 1 := by
    have := key 1 fun i => by rw [mul_one, one_mul]
    simp only [Matrix.mul_one, hB.same, Units.mul_inv] at this
    rw [this]
    exact (congrArg (fun x => Matrix.submatrix x e e) blockDiagonal'_one).trans (submatrix_one_equiv e)
  let G : GL n ℂ := ⟨A, B, AB, mul_eq_one_comm.mp AB⟩
  refine ⟨G, ?_⟩
  have e1 : (fun k => (G * h k * G⁻¹).val) = fun k => (blockDiagonal' fun i => (g i * u i k * (g i)⁻¹).val).submatrix e e :=
    funext fun k => key _ fun i => c1 i k
  have e2 : (fun k => (G * h k * G⁻¹)⁻¹.val) = fun k => (blockDiagonal' fun i => (g i * u i k * (g i)⁻¹)⁻¹.val).submatrix e e :=
    funext fun k => by
      simp only [_root_.conj_inv]
      exact key _ fun i => c2 i k
  rw [e1, e2]
  exact Ops.submatrix e (blockDiag hg)

end MainClauses.ArithmeticGeometry.SatoTateMaximalCompact
