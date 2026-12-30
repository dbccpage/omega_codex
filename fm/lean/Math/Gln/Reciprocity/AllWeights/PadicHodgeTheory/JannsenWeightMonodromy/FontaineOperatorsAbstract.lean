import Mathlib

set_option maxHeartbeats 200000

noncomputable section

open Matrix TensorProduct Polynomial

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Operators

section Matrices

variable {K T n : Type} [Field K] [CommRing T] [Algebra K T] [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
theorem map_const (f : T →ₐ[K] T) (A : Matrix n n K) :
    (A.map (algebraMap K T)).map f = A.map (algebraMap K T) := by
  ext i j; simp

omit [DecidableEq n] in
theorem lin_left (N : T →ₗ[K] T) (A : Matrix n n K) (W : Matrix n n T) :
    (A.map (algebraMap K T) * W).map N = A.map (algebraMap K T) * W.map N := by
  ext i j; simp [Matrix.mul_apply, map_sum, ← Algebra.smul_def]

omit [DecidableEq n] in
theorem lin_right (N : T →ₗ[K] T) (A : Matrix n n K) (W : Matrix n n T) :
    (W * A.map (algebraMap K T)).map N = W.map N * A.map (algebraMap K T) := by
  ext i j; simp [Matrix.mul_apply, map_sum, mul_comm _ (algebraMap K T _), ← Algebra.smul_def]

theorem cancel [Nontrivial T] (f : T →ₐ[K] T) (W : GL n T) {A B : Matrix n n K}
    (h : W.val.map f * A.map (algebraMap K T) = W.val.map f * B.map (algebraMap K T)) : A = B := by
  have e : W⁻¹.val.map f * W.val.map f = 1 := by
    rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero f) (map_one f)]
  have h' := congrArg (W⁻¹.val.map f * ·) h
  simp only [← Matrix.mul_assoc, e, Matrix.one_mul] at h'
  ext i j
  exact (algebraMap K T).injective (congrFun (congrFun h' i) j)

omit [Fintype n] [DecidableEq n] in
theorem map_comm {f g : T → T} (h : ∀ x, f (g x) = g (f x)) (W : Matrix n n T) :
    (W.map g).map f = (W.map f).map g := by
  ext i j; exact h _

theorem pow_comm {σ φ : T →ₐ[K] T} (h : ∀ x, σ (φ x) = φ (σ x)) (a : ℕ) (x : T) :
    σ ((φ ^ a) x) = (φ ^ a) (σ x) := by
  rw [AlgHom.coe_pow]
  exact (Function.Commute.iterate_right h a) x

omit [Fintype n] [DecidableEq n] in
theorem map_pow_add (φ : T →ₐ[K] T) (a b : ℕ) (W : Matrix n n T) :
    W.map (φ ^ (a + b)) = (W.map (φ ^ b)).map (φ ^ a) := by
  ext i j; simp only [Matrix.map_apply, pow_add, AlgHom.mul_apply]

theorem der_pow {φ : T →ₐ[K] T} {N : T →ₗ[K] T} {c : K} (h : ∀ x, N (φ x) = c • φ (N x)) (a : ℕ) (x : T) :
    N ((φ ^ a) x) = c ^ a • (φ ^ a) (N x) := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ', AlgHom.mul_apply, h, ih, map_smul, smul_smul, pow_succ' c, AlgHom.mul_apply]

omit [Fintype n] [DecidableEq n] in
theorem map_der_pow {φ : T →ₐ[K] T} {N : T →ₗ[K] T} {c : K} (h : ∀ x, N (φ x) = c • φ (N x)) (a : ℕ)
    (W : Matrix n n T) : (W.map (φ ^ a)).map N = c ^ a • (W.map N).map (φ ^ a) := by
  ext i j; exact der_pow h a _

theorem mul_abs [Nontrivial T] {σ σ' σ'' φ : T →ₐ[K] T} (hm : ∀ x, σ'' x = σ (σ' x))
    (hc : ∀ x, σ (φ x) = φ (σ x)) (W : GL n T) {A A' D D' D'' : Matrix n n K} {a b c d : ℕ}
    (e : (A.map (algebraMap K T) * W.val.map σ).map φ^[b] = W.val.map φ^[a] * D.map (algebraMap K T))
    (e' : (A'.map (algebraMap K T) * W.val.map σ').map φ^[d] = W.val.map φ^[c] * D'.map (algebraMap K T))
    (e'' : ((A * A').map (algebraMap K T) * W.val.map σ'').map φ^[b + d] =
      W.val.map φ^[a + c] * D''.map (algebraMap K T)) : D'' = D * D' := by
  simp only [← AlgHom.coe_pow] at e e' e''
  refine cancel (φ ^ (a + c)) W ?_
  have s : (A * A').map (algebraMap K T) * W.val.map σ'' =
      A.map (algebraMap K T) * (A'.map (algebraMap K T) * W.val.map σ').map σ := by
    have : W.val.map σ'' = (W.val.map σ').map σ := by ext i j; exact hm _
    rw [Matrix.map_mul, Matrix.map_mul, map_const, this, Matrix.mul_assoc]
  have t : (A.map (algebraMap K T) * (A'.map (algebraMap K T) * W.val.map σ').map σ).map (φ ^ d) =
      (A.map (algebraMap K T) * W.val.map σ).map (φ ^ c) * D'.map (algebraMap K T) := by
    rw [Matrix.map_mul, map_const, ← map_comm (pow_comm hc d), e', Matrix.map_mul, map_const,
      map_comm (pow_comm hc c), Matrix.map_mul, map_const, Matrix.mul_assoc]
  rw [← e'', s, map_pow_add, t, Matrix.map_mul (f := φ ^ b), map_const, ← map_pow_add, add_comm b c, map_pow_add, e,
    Matrix.map_mul, map_const, ← map_pow_add, add_comm c a, Matrix.map_mul, Matrix.mul_assoc]

theorem one_abs [Nontrivial T] (W : GL n T) {D : Matrix n n K} (e : W.val = W.val * D.map (algebraMap K T)) :
    D = 1 := by
  refine cancel (AlgHom.id K T) W ?_
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
  exact e.symm

theorem rel_abs [Nontrivial T] {σ φ : T →ₐ[K] T} {N : T →ₗ[K] T} {q : K} (hφ : ∀ x, N (φ x) = q • φ (N x))
    (hσ : ∀ x, N (σ x) = σ (N x)) (W : GL n T) {A D M : Matrix n n K} {a b : ℕ}
    (eN : W.val.map N = W.val * M.map (algebraMap K T))
    (e : (A.map (algebraMap K T) * W.val.map σ).map φ^[b] = W.val.map φ^[a] * D.map (algebraMap K T)) :
    q ^ b • (D * M) = q ^ a • (M * D) := by
  simp only [← AlgHom.coe_pow] at e
  refine cancel (φ ^ a) W ?_
  have sm : ∀ (c : K) (X : Matrix n n K), (c • X).map (algebraMap K T) = c • X.map (algebraMap K T) := by
    intro c X; ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, _root_.map_mul, Algebra.smul_def c (_ : T)]
  have h := congrArg (·.map N) e
  rw [map_der_pow hφ, lin_left, lin_right, map_der_pow hφ, map_comm hσ, eN, Matrix.map_mul (f := σ), map_const,
    ← Matrix.mul_assoc, Matrix.map_mul (f := φ ^ b), map_const, e, Matrix.map_mul (f := φ ^ a), map_const] at h
  rw [sm, sm, Matrix.map_mul, Matrix.map_mul, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc, h,
    Matrix.smul_mul, Matrix.mul_assoc]

omit [DecidableEq n] in
theorem der_mul {N : T →ₗ[K] T} (h : ∀ x y, N (x * y) = x * N y + N x * y) (X Y : Matrix n n T) :
    (X * Y).map N = X * Y.map N + X.map N * Y := by
  ext i j; simp [Matrix.mul_apply, map_sum, h, Finset.sum_add_distrib]

theorem der_inv {N : T →ₗ[K] T} (h : ∀ x y, N (x * y) = x * N y + N x * y) (τ : GL n T) (e : τ.val.map N = 0) :
    τ⁻¹.val.map N = 0 := by
  have := der_mul h τ.val (τ⁻¹.val * τ.val)
  rw [der_mul h τ⁻¹.val, Units.inv_mul, Matrix.mul_one, e] at this
  simpa using this.symm

theorem fix_inv {φ : T →ₐ[K] T} (τ : GL n T) (e : τ.val.map φ = τ.val) : τ⁻¹.val.map φ = τ⁻¹.val := by
  have : τ⁻¹.val.map φ * τ.val = 1 := by
    rw [← e, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero φ) (map_one φ)]
  exact (Units.inv_eq_of_mul_eq_one_left this).symm

theorem comm_inv {σ : T →ₐ[K] T} (τ : GL n T) {A A' : Matrix n n T} (e : A * τ.val.map σ = τ.val * A') :
    A' * τ⁻¹.val.map σ = τ⁻¹.val * A := by
  have u : τ.val.map σ * τ⁻¹.val.map σ = 1 := by
    rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero σ) (map_one σ)]
  rw [← Matrix.mul_one A, ← u, ← Matrix.mul_assoc A, e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul,
    Matrix.one_mul]

omit [DecidableEq n] in
theorem move_act {σ : T →ₐ[K] T} {τ A A' : Matrix n n T} (e : A * τ.map σ = τ * A') (W : Matrix n n T) :
    A * (τ * W).map σ = τ * (A' * W.map σ) := by
  rw [Matrix.map_mul, ← Matrix.mul_assoc, e, Matrix.mul_assoc]

omit [DecidableEq n] in
theorem move_frob {φ : T →ₐ[K] T} {τ : Matrix n n T} (e : τ.map φ = τ) (a : ℕ) (W : Matrix n n T) :
    (τ * W).map φ^[a] = τ * W.map φ^[a] := by
  have : τ.map φ^[a] = τ := by
    ext i j; exact Function.iterate_fixed (congrFun (congrFun e i) j) a
  rw [← AlgHom.coe_pow] at this ⊢
  rw [Matrix.map_mul, this]

omit [DecidableEq n] in
theorem move_der {N : T →ₗ[K] T} (h : ∀ x y, N (x * y) = x * N y + N x * y) {τ : Matrix n n T} (e : τ.map N = 0)
    (W : Matrix n n T) : (τ * W).map N = τ * W.map N := by
  rw [der_mul h, e, Matrix.zero_mul, add_zero]

end Matrices

section Rings

variable {R K B : Type} [CommRing R] [CommRing K] [CommRing B] [Algebra R K] [Algebra R B]

theorem leibniz_baseChange {d : B →ₗ[R] B} (h : ∀ x y, d (x * y) = x * d y + d x * y) (x y : K ⊗[R] B) :
    d.baseChange K (x * y) = x * d.baseChange K y + d.baseChange K x * y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => rw [add_mul, map_add, hx, hx', map_add]; ring
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => rw [mul_add, map_add, hy, hy', map_add]; ring
    | tmul a' b' => simp [h, TensorProduct.tmul_add]

theorem frob_baseChange {d : B →ₗ[R] B} {φ : B →ₐ[R] B} {q : ℕ} (h : ∀ x, d (φ x) = q • φ (d x)) (x : K ⊗[R] B) :
    d.baseChange K (Algebra.TensorProduct.map (AlgHom.id K K) φ x) =
      (q : K) • Algebra.TensorProduct.map (AlgHom.id K K) φ (d.baseChange K x) := by
  rw [Nat.cast_smul_eq_nsmul]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, hx, hx', smul_add]
  | tmul a b =>
    rw [Algebra.TensorProduct.map_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
      Algebra.TensorProduct.map_tmul, h]
    exact map_nsmul (TensorProduct.mk R K B a) q _

theorem derivative_frob {φ : B[X] →ₐ[R] B[X]} {ψ : B → B} {q : ℕ} (hC : ∀ x, φ (C x) = C (ψ x))
    (hX : φ X = (q : B[X]) * X) (f : B[X]) : derivative (φ f) = q • φ (derivative f) := by
  induction f using Polynomial.induction_on with
  | C a => simp [hC]
  | add f g hf hg => simp only [map_add, hf, hg, smul_add]
  | monomial m a ih =>
    rw [pow_succ, ← mul_assoc]
    generalize C a * X ^ m = f at ih
    simp only [_root_.map_mul, map_add, hX, ih, derivative_mul, derivative_X, derivative_natCast, map_one,
      nsmul_eq_mul]
    ring

end Rings

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Operators
