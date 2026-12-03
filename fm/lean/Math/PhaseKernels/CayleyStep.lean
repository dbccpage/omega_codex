/-!
# Euler step against Cayley step (milestone 5.6)

Core-only Lean 4.33 (imports only `Init`), standalone.

Terms (what must hold for the result to count):
* `A` is a ring with one, not assumed commutative, with an involution `star` that adds,
  reverses products and fixes one (the `StarAlg` fields), and an element `i` that commutes
  with everything, has `i i = −1` and `star i = −i`. Square matrices over `Q(i)` with the
  conjugate transpose are the intended model (not built here); `F9Model` below is a finite
  commutative model, checked field by field.
* `h` is self-adjoint: `star h = h`. A time step `τ` with `star τ = τ` that commutes with
  `H` is folded in as `h = τ H` (Euler) or `h = (τ/2) H` (Cayley).
* For the Cayley step: the stated inverse `b⁻¹` of `b = 1 + i h` (both sides), a further
  term; over `Q(i)` its existence is not proved here.
* For the S-matrix identity: two cancels (`u + u = v + v → u = v`).

Results.
* `euler_defect`: `star(1 − i h) (1 − i h) = 1 + h h`, so `U* U − 1 = τ² H²` for
  `U = 1 − iτH`; `euler_not_unitary`: the Euler step keeps mass only if `h h = 0`.
* `cayley_unitary`: `U = b⁻¹ a` with `a = 1 − i h` has `U* U = 1` and `U U* = 1`
  (from `pair_unitary`); `cayley_conserves`: `U* h U = h`, so every expectation of `h` is kept.
* `smatrix_unitary`: `S = (1 + iK)(1 − iK)⁻¹` is unitary; `smatrix_defect`: with `S = 1 + D`,
  `D* D + D + D* = 0`; `smatrix_identity` and `smatrix_from_K`: for `S = 1 + 2i T`,
  `T − T* = 2i T* T`.
* `F9Model`: every field of `StarAlg` holds in `F₉ = (Z/3)[i]` (by `decide`), so the terms can
  be met; there the Euler step at `h = 1` has `U* U = 2` and the Cayley step keeps mass.
* `GI2` (2 × 2 matrices over the Gaussian integers, by `decide`): for `H = (3/2) Z + 2 X`,
  the Cayley step at `τ = 4/5` and the spectral form `Σ (−i)^(2 l s) P_l` at `s = 1/5` both
  give `U = −i(3Z + 4X)/5`, with flip weight `16/25` and `U* H U = H`; the Euler step at the
  same `τ` has `U* U = 5 I`.
-/

namespace CayleyStep

structure StarAlg (A : Type) where
  zero : A
  one : A
  add : A → A → A
  mul : A → A → A
  neg : A → A
  star : A → A
  iu : A
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  star_add : ∀ a b, star (add a b) = add (star a) (star b)
  star_mul : ∀ a b, star (mul a b) = mul (star b) (star a)
  star_star : ∀ a, star (star a) = a
  star_one : star one = one
  iu_central : ∀ a, mul iu a = mul a iu
  iu_sq : mul iu iu = neg one
  star_iu : star iu = neg iu

variable {A : Type} (S : StarAlg A)

/-! ## Ring lemmas from the fields -/

theorem zero_add (a : A) : S.add S.zero a = a := by rw [S.add_comm, S.add_zero]

theorem add_left_cancel {a b c : A} (h : S.add a b = S.add a c) : b = c := by
  have := congrArg (S.add (S.neg a)) h
  rw [← S.add_assoc, ← S.add_assoc, S.add_comm (S.neg a) a, S.add_neg, zero_add, zero_add]
    at this
  exact this

theorem neg_unique {a b : A} (h : S.add a b = S.zero) : b = S.neg a := by
  have h2 : S.add a b = S.add a (S.neg a) := by rw [h, S.add_neg]
  exact add_left_cancel S h2

theorem mul_zero (a : A) : S.mul a S.zero = S.zero := by
  have h : S.add (S.mul a S.zero) (S.mul a S.zero) = S.add (S.mul a S.zero) S.zero := by
    rw [← S.left_distrib, S.add_zero, S.add_zero]
  exact add_left_cancel S h

theorem zero_mul (a : A) : S.mul S.zero a = S.zero := by
  have h : S.add (S.mul S.zero a) (S.mul S.zero a) = S.add (S.mul S.zero a) S.zero := by
    rw [← S.right_distrib, S.add_zero, S.add_zero]
  exact add_left_cancel S h

theorem mul_neg (a b : A) : S.mul a (S.neg b) = S.neg (S.mul a b) := by
  apply neg_unique
  rw [← S.left_distrib, S.add_neg, mul_zero]

theorem neg_mul (a b : A) : S.mul (S.neg a) b = S.neg (S.mul a b) := by
  apply neg_unique
  rw [← S.right_distrib, S.add_neg, zero_mul]

theorem neg_neg (a : A) : S.neg (S.neg a) = a := by
  have : S.add (S.neg a) a = S.zero := by rw [S.add_comm, S.add_neg]
  exact (neg_unique S this).symm

theorem neg_add (a b : A) : S.neg (S.add a b) = S.add (S.neg a) (S.neg b) := by
  apply Eq.symm
  apply neg_unique
  rw [S.add_assoc, S.add_comm (S.neg a) (S.neg b), ← S.add_assoc b, S.add_neg, zero_add,
    S.add_neg]

theorem star_zero : S.star S.zero = S.zero := by
  have h : S.add (S.star S.zero) (S.star S.zero) = S.add (S.star S.zero) S.zero := by
    rw [← S.star_add, S.add_zero, S.add_zero]
  exact add_left_cancel S h

theorem star_neg (a : A) : S.star (S.neg a) = S.neg (S.star a) := by
  apply neg_unique
  rw [← S.star_add, S.add_neg, star_zero]

/-- `star (i h) = − i h` for self-adjoint `h`. -/
theorem star_ih (h : A) (hh : S.star h = h) : S.star (S.mul S.iu h) = S.neg (S.mul S.iu h) := by
  rw [S.star_mul, hh, S.star_iu, mul_neg, ← S.iu_central]

/-- `(i h)(i h) = − h h`. -/
theorem ih_sq (h : A) : S.mul (S.mul S.iu h) (S.mul S.iu h) = S.neg (S.mul h h) := by
  rw [S.mul_assoc, ← S.mul_assoc h, ← S.iu_central h, S.mul_assoc, ← S.mul_assoc S.iu,
    S.iu_sq, neg_mul, S.one_mul]

/-- `(1 + x)(1 − x) = 1 − x x`. -/
theorem one_add_mul_one_sub (x : A) :
    S.mul (S.add S.one x) (S.add S.one (S.neg x)) = S.add S.one (S.neg (S.mul x x)) := by
  rw [S.right_distrib, S.one_mul, S.left_distrib, S.mul_one, mul_neg, S.add_assoc,
    ← S.add_assoc (S.neg x), S.add_comm (S.neg x) x, S.add_neg, zero_add]

/-- `(1 − x)(1 + x) = 1 − x x`. -/
theorem one_sub_mul_one_add (x : A) :
    S.mul (S.add S.one (S.neg x)) (S.add S.one x) = S.add S.one (S.neg (S.mul x x)) := by
  rw [S.right_distrib, S.one_mul, S.left_distrib, S.mul_one, neg_mul, S.add_assoc,
    ← S.add_assoc x, S.add_neg, zero_add]

/-! ## The Euler step -/

/-- Euler step `U = 1 − i h`: `U* U = 1 + h h`. With `h = τ H`: `U* U − 1 = τ² H²`. -/
theorem euler_defect (h : A) (hh : S.star h = h) :
    S.mul (S.star (S.add S.one (S.neg (S.mul S.iu h)))) (S.add S.one (S.neg (S.mul S.iu h)))
      = S.add S.one (S.mul h h) := by
  rw [S.star_add, S.star_one, star_neg, star_ih S h hh, neg_neg, one_add_mul_one_sub, ih_sq,
    neg_neg]

/-- The Euler step keeps mass (`U* U = 1`) only when `h h = 0`. -/
theorem euler_not_unitary (h : A) (hh : S.star h = h)
    (hu : S.mul (S.star (S.add S.one (S.neg (S.mul S.iu h))))
      (S.add S.one (S.neg (S.mul S.iu h))) = S.one) : S.mul h h = S.zero := by
  rw [euler_defect S h hh] at hu
  have : S.add S.one (S.mul h h) = S.add S.one S.zero := by rw [hu, S.add_zero]
  exact add_left_cancel S this

/-! ## The Cayley step -/

/-- An inverse that commutes with what `b` commutes with. -/
theorem inv_comm (b binv c : A) (h1 : S.mul b binv = S.one) (h2 : S.mul binv b = S.one)
    (hc : S.mul c b = S.mul b c) : S.mul binv c = S.mul c binv := by
  calc S.mul binv c = S.mul (S.mul binv c) (S.mul b binv) := by rw [h1, S.mul_one]
    _ = S.mul binv (S.mul (S.mul c b) binv) := by simp only [S.mul_assoc]
    _ = S.mul binv (S.mul (S.mul b c) binv) := by rw [hc]
    _ = S.mul (S.mul binv b) (S.mul c binv) := by simp only [S.mul_assoc]
    _ = S.mul c binv := by rw [h2, S.one_mul]

/-- `U = b⁻¹ a` is unitary when `star a = b`, `a b = b a` and `b⁻¹` is a two-sided inverse. -/
theorem pair_unitary (a b binv : A) (hsa : S.star a = b) (hab : S.mul a b = S.mul b a)
    (h1 : S.mul b binv = S.one) (h2 : S.mul binv b = S.one) :
    S.mul (S.star (S.mul binv a)) (S.mul binv a) = S.one ∧
      S.mul (S.mul binv a) (S.star (S.mul binv a)) = S.one := by
  have hsb : S.star b = a := by rw [← hsa, S.star_star]
  -- star b⁻¹ is a two-sided inverse of a
  have k1 : S.mul (S.star binv) a = S.one := by
    rw [← hsb, ← S.star_mul, h1, S.star_one]
  have k2 : S.mul a (S.star binv) = S.one := by
    rw [← hsb, ← S.star_mul, h2, S.star_one]
  have hc : S.mul binv a = S.mul a binv := inv_comm S b binv a h1 h2 hab
  rw [S.star_mul, hsa]
  constructor
  · calc S.mul (S.mul b (S.star binv)) (S.mul binv a)
        = S.mul (S.mul b (S.star binv)) (S.mul a binv) := by rw [hc]
      _ = S.mul b (S.mul (S.mul (S.star binv) a) binv) := by simp only [S.mul_assoc]
      _ = S.one := by rw [k1, S.one_mul, h1]
  · calc S.mul (S.mul binv a) (S.mul b (S.star binv))
        = S.mul binv (S.mul (S.mul a b) (S.star binv)) := by simp only [S.mul_assoc]
      _ = S.mul binv (S.mul (S.mul b a) (S.star binv)) := by rw [hab]
      _ = S.mul (S.mul binv b) (S.mul a (S.star binv)) := by simp only [S.mul_assoc]
      _ = S.one := by rw [h2, k2, S.one_mul]

/-- `1 − i h` and `1 + i h` commute. -/
theorem sub_add_comm (x : A) :
    S.mul (S.add S.one (S.neg x)) (S.add S.one x) = S.mul (S.add S.one x) (S.add S.one (S.neg x)) := by
  rw [one_sub_mul_one_add, one_add_mul_one_sub]

/-- Cayley (implicit midpoint) step `U = (1 + i h)⁻¹ (1 − i h)` is unitary on both sides. -/
theorem cayley_unitary (h binv : A) (hh : S.star h = h)
    (h1 : S.mul (S.add S.one (S.mul S.iu h)) binv = S.one)
    (h2 : S.mul binv (S.add S.one (S.mul S.iu h)) = S.one) :
    S.mul (S.star (S.mul binv (S.add S.one (S.neg (S.mul S.iu h)))))
        (S.mul binv (S.add S.one (S.neg (S.mul S.iu h)))) = S.one ∧
      S.mul (S.mul binv (S.add S.one (S.neg (S.mul S.iu h))))
        (S.star (S.mul binv (S.add S.one (S.neg (S.mul S.iu h))))) = S.one := by
  apply pair_unitary S _ _ binv _ (sub_add_comm S _) h1 h2
  rw [S.star_add, S.star_one, star_neg, star_ih S h hh, neg_neg]

/-- `h` commutes with `1 ± i h`. -/
theorem comm_add (h c : A) (hc : S.mul c h = S.mul h c) :
    S.mul (S.add S.one c) h = S.mul h (S.add S.one c) := by
  rw [S.right_distrib, S.left_distrib, S.one_mul, S.mul_one, hc]

theorem ih_comm (h : A) : S.mul (S.mul S.iu h) h = S.mul h (S.mul S.iu h) := by
  rw [S.mul_assoc, ← S.mul_assoc h, ← S.iu_central h, S.mul_assoc]

/-- The Cayley step keeps `h`: `U* h U = h`, so every expectation of `h` is kept exactly. -/
theorem cayley_conserves (h binv : A) (hh : S.star h = h)
    (h1 : S.mul (S.add S.one (S.mul S.iu h)) binv = S.one)
    (h2 : S.mul binv (S.add S.one (S.mul S.iu h)) = S.one) :
    S.mul (S.mul (S.star (S.mul binv (S.add S.one (S.neg (S.mul S.iu h))))) h)
        (S.mul binv (S.add S.one (S.neg (S.mul S.iu h)))) = h := by
  have hb : S.mul h (S.add S.one (S.mul S.iu h)) = S.mul (S.add S.one (S.mul S.iu h)) h :=
    (comm_add S h _ (ih_comm S h)).symm
  have hbi : S.mul binv h = S.mul h binv := inv_comm S _ binv h h1 h2 hb
  have hneg : S.mul (S.neg (S.mul S.iu h)) h = S.mul h (S.neg (S.mul S.iu h)) := by
    rw [neg_mul, mul_neg, ih_comm]
  have ha : S.mul (S.add S.one (S.neg (S.mul S.iu h))) h
      = S.mul h (S.add S.one (S.neg (S.mul S.iu h))) := comm_add S h _ hneg
  have hU : S.mul h (S.mul binv (S.add S.one (S.neg (S.mul S.iu h))))
      = S.mul (S.mul binv (S.add S.one (S.neg (S.mul S.iu h)))) h := by
    rw [← S.mul_assoc, ← hbi, S.mul_assoc, ← ha, ← S.mul_assoc]
  rw [S.mul_assoc, hU, ← S.mul_assoc, (cayley_unitary S h binv hh h1 h2).1, S.one_mul]

/-! ## The S-matrix form -/

/-- `S = (1 + iK)(1 − iK)⁻¹` is unitary on both sides. -/
theorem smatrix_unitary (K ainv : A) (hK : S.star K = K)
    (h1 : S.mul (S.add S.one (S.neg (S.mul S.iu K))) ainv = S.one)
    (h2 : S.mul ainv (S.add S.one (S.neg (S.mul S.iu K))) = S.one) :
    S.mul (S.star (S.mul (S.add S.one (S.mul S.iu K)) ainv))
        (S.mul (S.add S.one (S.mul S.iu K)) ainv) = S.one ∧
      S.mul (S.mul (S.add S.one (S.mul S.iu K)) ainv)
        (S.star (S.mul (S.add S.one (S.mul S.iu K)) ainv)) = S.one := by
  have hc : S.mul ainv (S.add S.one (S.mul S.iu K)) = S.mul (S.add S.one (S.mul S.iu K)) ainv :=
    inv_comm S _ ainv _ h1 h2 (sub_add_comm S _).symm
  rw [← hc]
  apply pair_unitary S _ _ ainv _ (sub_add_comm S _).symm h1 h2
  rw [S.star_add, S.star_one, star_ih S K hK]

/-- With `S = 1 + D`, `S* S = 1` reads `D* D + (D + D*) = 0`. -/
theorem smatrix_defect (D : A)
    (hS : S.mul (S.star (S.add S.one D)) (S.add S.one D) = S.one) :
    S.add (S.mul (S.star D) D) (S.add D (S.star D)) = S.zero := by
  have : Std.Associative S.add := ⟨S.add_assoc⟩
  have : Std.Commutative S.add := ⟨S.add_comm⟩
  simp only [S.star_add, S.star_one, S.right_distrib, S.left_distrib, S.one_mul, S.mul_one] at hS
  apply add_left_cancel S (a := S.one)
  have e : S.add S.one (S.add (S.mul (S.star D) D) (S.add D (S.star D)))
      = S.add (S.add S.one D) (S.add (S.star D) (S.mul (S.star D) D)) := by ac_rfl
  rw [e, hS, S.add_zero]

/-- `j = i + i` commutes with everything. -/
theorem j_central (c : A) : S.mul (S.add S.iu S.iu) c = S.mul c (S.add S.iu S.iu) := by
  rw [S.left_distrib, S.right_distrib, S.iu_central]

theorem star_j : S.star (S.add S.iu S.iu) = S.neg (S.add S.iu S.iu) := by
  rw [S.star_add, S.star_iu, neg_add]

/-- `S = 1 + 2 i T` with `S* S = 1` gives `T − T* = 2 i T* T`, when two cancels. -/
theorem smatrix_identity (T : A)
    (hS : S.mul (S.star (S.add S.one (S.mul (S.add S.iu S.iu) T)))
      (S.add S.one (S.mul (S.add S.iu S.iu) T)) = S.one)
    (two : ∀ u v : A, S.add u u = S.add v v → u = v) :
    S.add T (S.neg (S.star T)) = S.mul (S.add S.iu S.iu) (S.mul (S.star T) T) := by
  have : Std.Associative S.add := ⟨S.add_assoc⟩
  have : Std.Commutative S.add := ⟨S.add_comm⟩
  have hz := smatrix_defect S _ hS
  have sD : S.star (S.mul (S.add S.iu S.iu) T)
      = S.neg (S.mul (S.add S.iu S.iu) (S.star T)) := by
    rw [S.star_mul, star_j, mul_neg, ← j_central]
  have q : S.mul (S.mul (S.add S.iu S.iu) (S.star T)) (S.mul (S.add S.iu S.iu) T)
      = S.mul (S.mul (S.add S.iu S.iu) (S.add S.iu S.iu)) (S.mul (S.star T) T) := by
    calc S.mul (S.mul (S.add S.iu S.iu) (S.star T)) (S.mul (S.add S.iu S.iu) T)
        = S.mul (S.add S.iu S.iu) (S.mul (S.star T) (S.mul (S.add S.iu S.iu) T)) :=
          S.mul_assoc _ _ _
      _ = S.mul (S.add S.iu S.iu) (S.mul (S.mul (S.star T) (S.add S.iu S.iu)) T) := by
          rw [S.mul_assoc (S.star T) (S.add S.iu S.iu) T]
      _ = S.mul (S.add S.iu S.iu) (S.mul (S.mul (S.add S.iu S.iu) (S.star T)) T) := by
          rw [j_central S (S.star T)]
      _ = S.mul (S.add S.iu S.iu) (S.mul (S.add S.iu S.iu) (S.mul (S.star T) T)) := by
          rw [S.mul_assoc (S.add S.iu S.iu) (S.star T) T]
      _ = S.mul (S.mul (S.add S.iu S.iu) (S.add S.iu S.iu)) (S.mul (S.star T) T) :=
          (S.mul_assoc _ _ _).symm
  have jj : S.mul (S.add S.iu S.iu) (S.add S.iu S.iu)
      = S.neg (S.add (S.add S.one S.one) (S.add S.one S.one)) := by
    rw [S.left_distrib, S.right_distrib, S.iu_sq,
      neg_add S (S.add S.one S.one) (S.add S.one S.one), neg_add S S.one S.one]
  rw [sD, neg_mul, q, jj, neg_mul, neg_neg] at hz
  -- hz : 4 X + (j T − j T*) = 0 with X = T* T; multiply by i on the left
  have hz2 := congrArg (S.mul S.iu) hz
  rw [mul_zero, S.left_distrib, S.left_distrib, mul_neg] at hz2
  have ijc : ∀ c : A, S.mul S.iu (S.mul (S.add S.iu S.iu) c) = S.neg (S.add c c) := by
    intro c
    rw [← S.mul_assoc, S.left_distrib, S.iu_sq, ← neg_add, neg_mul, S.right_distrib, S.one_mul]
  have i4 : ∀ c : A, S.mul S.iu (S.mul (S.add (S.add S.one S.one) (S.add S.one S.one)) c)
      = S.add (S.mul (S.add S.iu S.iu) c) (S.mul (S.add S.iu S.iu) c) := by
    intro c
    rw [← S.mul_assoc, S.left_distrib, S.left_distrib, S.mul_one, ← S.right_distrib]
  rw [i4, ijc, ijc, neg_neg] at hz2
  -- hz2 : (j X + j X) + (−(T + T) + (T* + T*)) = 0
  have e := neg_unique S (a := S.add (S.neg (S.add T T)) (S.add (S.star T) (S.star T)))
    (by rw [S.add_comm]; exact hz2)
  apply two
  rw [e, neg_add S (S.neg (S.add T T)) (S.add (S.star T) (S.star T)), neg_neg S (S.add T T),
    neg_add S (S.star T) (S.star T)]
  ac_rfl

/-- The chain for the S-matrix: `S = (1 + iK)(1 − iK)⁻¹ = 1 + 2 i T` gives
`T − T* = 2 i T* T`. -/
theorem smatrix_from_K (K ainv T : A) (hK : S.star K = K)
    (h1 : S.mul (S.add S.one (S.neg (S.mul S.iu K))) ainv = S.one)
    (h2 : S.mul ainv (S.add S.one (S.neg (S.mul S.iu K))) = S.one)
    (hT : S.add S.one (S.mul (S.add S.iu S.iu) T) = S.mul (S.add S.one (S.mul S.iu K)) ainv)
    (two : ∀ u v : A, S.add u u = S.add v v → u = v) :
    S.add T (S.neg (S.star T)) = S.mul (S.add S.iu S.iu) (S.mul (S.star T) T) := by
  apply smatrix_identity S T _ two
  rw [hT]
  exact (smatrix_unitary S K ainv hK h1 h2).1

end CayleyStep

/-! ## A finite model of the terms: `F₉ = (Z/3)[i]`

`−1` is not a square mod 3, so `(Z/3)[i]` is a field with nine elements; `star` is
`a + b i ↦ a − b i`. Every field of `StarAlg` is checked by `decide`, so the terms are
satisfiable. At the self-adjoint `h = 1` the Euler step has `U* U = 2 ≠ 1`, and the Cayley
step with the stated inverse `(1 + i)⁻¹ = 2 + i` keeps mass. Two cancels here (`2` is a unit
mod 3). -/

namespace CayleyStep.F9Model

structure F9 where
  re : Fin 3
  im : Fin 3
deriving DecidableEq

instance (P : F9 → Prop) [DecidablePred P] : Decidable (∀ a : F9, P a) :=
  decidable_of_iff (∀ r : Fin 3, ∀ i : Fin 3, P ⟨r, i⟩)
    ⟨fun h a => h a.re a.im, fun h r i => h ⟨r, i⟩⟩

def add (a b : F9) : F9 := ⟨a.re + b.re, a.im + b.im⟩
def mul (a b : F9) : F9 := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def neg (a : F9) : F9 := ⟨-a.re, -a.im⟩
def star (a : F9) : F9 := ⟨a.re, -a.im⟩
def zero : F9 := ⟨0, 0⟩
def one : F9 := ⟨1, 0⟩
def iu : F9 := ⟨0, 1⟩

def model : CayleyStep.StarAlg F9 where
  zero := zero
  one := one
  add := add
  mul := mul
  neg := neg
  star := star
  iu := iu
  add_assoc := by decide
  add_comm := by decide
  add_zero := by decide
  add_neg := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  left_distrib := by decide
  right_distrib := by decide
  star_add := by decide
  star_mul := by decide
  star_star := by decide
  star_one := by decide
  iu_central := by decide
  iu_sq := by decide
  star_iu := by decide

/-- The Euler step at `h = 1` has `U* U = 1 + h h = 2`. -/
theorem euler_at_one :
    mul (star (add one (neg (mul iu one)))) (add one (neg (mul iu one))) = ⟨2, 0⟩ := by decide

/-- The Cayley step at `h = 1` is unitary, through the general theorem. -/
theorem cayley_at_one :
    mul (star (mul ⟨2, 1⟩ (add one (neg (mul iu one))))) (mul ⟨2, 1⟩ (add one (neg (mul iu one))))
      = one :=
  (CayleyStep.cayley_unitary model one ⟨2, 1⟩ (by decide) (by decide) (by decide)).1

/-- Two cancels in `F₉`. -/
theorem two_cancels : ∀ u v : F9, add u u = add v v → u = v := by decide

end CayleyStep.F9Model

/-! ## The fixture: 2 × 2 matrices over the Gaussian integers

`H = (3/2) Z + 2 X`, kept as `H₂ = 2 H = [[3, 4], [4, −3]]`, so `H₂ H₂ = 25 I`.
Step `τ = 4/5`: the Cayley step uses `(τ/2) H = H₂ / 5`, so `5 U = V` with
`(5 I + i H₂) V = 5 (5 I − i H₂)`; the answer is `V = −i H₂`, that is `U = −i(3Z + 4X)/5`.
`V* V = 25 I` (mass kept), the flip weight is `|V₁₀|² / 25 = 16/25`, `V* H₂ V = 25 H₂`
(energy kept). `H` has eigenvalues `l = ±5/2` with projectors `P± = (I ± H₂/5)/2`; at
`s = 1/5` the exponents `2 l s = ±1` are whole, and `(−i) P₊ + i P₋` is the same `U`.
The Euler step with the same `τ` is `U = I − 2 i H₂ / 5`: `W = 5 U` has `W* W = 125 I`, so
`U* U = 5 I = I + τ² H²`. -/

namespace CayleyStep.GI2

structure G where
  re : Int
  im : Int
deriving DecidableEq

def G.add (a b : G) : G := ⟨a.re + b.re, a.im + b.im⟩
def G.mul (a b : G) : G := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def G.conj (a : G) : G := ⟨a.re, -a.im⟩
def G.ofInt (n : Int) : G := ⟨n, 0⟩
def G.normSq (a : G) : Int := a.re * a.re + a.im * a.im

/-- `[[a, b], [c, d]]`. -/
structure M where
  a : G
  b : G
  c : G
  d : G
deriving DecidableEq

def M.add (x y : M) : M := ⟨x.a.add y.a, x.b.add y.b, x.c.add y.c, x.d.add y.d⟩
def M.mul (x y : M) : M :=
  ⟨(x.a.mul y.a).add (x.b.mul y.c), (x.a.mul y.b).add (x.b.mul y.d),
   (x.c.mul y.a).add (x.d.mul y.c), (x.c.mul y.b).add (x.d.mul y.d)⟩
def M.star (x : M) : M := ⟨x.a.conj, x.c.conj, x.b.conj, x.d.conj⟩
def M.smul (k : G) (x : M) : M := ⟨k.mul x.a, k.mul x.b, k.mul x.c, k.mul x.d⟩
def M.scalar (n : Int) : M := ⟨G.ofInt n, G.ofInt 0, G.ofInt 0, G.ofInt n⟩

def gi : G := ⟨0, 1⟩
def gmi : G := ⟨0, -1⟩
def H2 : M := ⟨G.ofInt 3, G.ofInt 4, G.ofInt 4, G.ofInt (-3)⟩
def iH2 : M := M.smul gi H2
/-- `V = 5 U = −i H₂`. -/
def V : M := M.smul gmi H2
/-- Ten times the projectors: `10 P± = 5 I ± H₂`. -/
def P10p : M := (M.scalar 5).add H2
def P10m : M := (M.scalar 5).add (M.smul (G.ofInt (-1)) H2)
/-- Euler step times five: `W = 5 I − 2 i H₂`. -/
def W : M := (M.scalar 5).add (M.smul ⟨0, -2⟩ H2)

theorem H2_self_adjoint : H2.star = H2 := by decide
theorem H2_sq : H2.mul H2 = M.scalar 25 := by decide

/-- `V` solves the Cayley equation `(5 I + i H₂) V = 5 (5 I − i H₂)`. -/
theorem cayley_solves :
    ((M.scalar 5).add iH2).mul V = M.smul (G.ofInt 5) ((M.scalar 5).add (M.smul gmi H2)) := by
  decide

/-- Mass kept on both sides: `V* V = V V* = 25 I`. -/
theorem cayley_mass : V.star.mul V = M.scalar 25 ∧ V.mul V.star = M.scalar 25 := by decide

/-- Flip weight `|V₁₀|² = 16`, stay weight `|V₀₀|² = 9` (out of 25). -/
theorem flip_weight : V.c.normSq = 16 ∧ V.a.normSq = 9 := by decide

/-- Energy kept: `V* H₂ V = 25 H₂`. -/
theorem cayley_energy : (V.star.mul H2).mul V = M.smul (G.ofInt 25) H2 := by decide

/-- The quarter turn: `−i (10 P₊) + i (10 P₋) = 2 V`, the projectors square to ten times
themselves and annihilate each other. -/
theorem quarter_turn :
    (M.smul gmi P10p).add (M.smul gi P10m) = M.smul (G.ofInt 2) V ∧
      P10p.mul P10p = M.smul (G.ofInt 10) P10p ∧ P10m.mul P10m = M.smul (G.ofInt 10) P10m ∧
      P10p.mul P10m = M.scalar 0 := by decide

/-- The Euler step with the same `τ` loses unitarity: `W* W = 125 I ≠ 25 I`. -/
theorem euler_defect_fixture : W.star.mul W = M.scalar 125 ∧ W.star.mul W ≠ M.scalar 25 := by
  decide

end CayleyStep.GI2
