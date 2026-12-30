import Gln.Reciprocity.AllWeights.GaloisRepresentations.WeightMonodromy.PurePairs

open Matrix
open IsNilpotent (exp)

namespace ReciprocityAllWeights.FrobeniusSemisimplicity₂

variable {k n m : Type} [Field k] [CharZero k] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

abbrev IsSemisimple (A : Matrix n n k) : Prop := Module.End.IsSemisimple A.mulVecLin

open Polynomial

theorem exp_smul_add {N : Matrix n n k} (nil : IsNilpotent N) (x y : k) : exp (x • N) * exp (y • N) = exp ((x + y) • N) := by
  rw [add_smul, IsNilpotent.exp_add_of_commute (((Commute.refl N).smul_left x).smul_right y) (nil.smul x) (nil.smul y)]

theorem left_inv_eq_right_inv' {R : Type} [Monoid R] {a b c : R} (left : b * a = 1) (right : a * c = 1) : b = c := by
  rw [← mul_one b, ← right, ← mul_assoc, left, one_mul]

omit [CharZero k] in
theorem aeval_mulVecLin (A : Matrix n n k) (p : k[X]) : aeval A.mulVecLin p = (aeval A p).mulVecLin :=
  aeval_algHom_apply (Matrix.toLinAlgEquiv' (R := k) (n := n)) A p

theorem isSemisimple_iff_separable {A : Matrix n n k} : IsSemisimple A ↔ ∃ p : k[X], p.Separable ∧ aeval A p = 0 := by
  refine ⟨fun h => ⟨minpoly k A, ?_, minpoly.aeval k A⟩, fun ⟨p, sep, zero⟩ => ?_⟩
  · rw [PerfectField.separable_iff_squarefree, ← minpoly.algEquiv_eq (Matrix.toLinAlgEquiv' (R := k) (n := n)) A]
    exact Module.End.IsSemisimple.minpoly_squarefree h
  · exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero sep.squarefree (by rw [aeval_mulVecLin, zero, Matrix.mulVecLin_zero])

omit [CharZero k] in
theorem isSemisimple_aeval {A : Matrix n n k} (h : IsSemisimple A) (p : k[X]) : IsSemisimple (aeval A p) := by
  have := Module.End.IsSemisimple.aeval h p
  rwa [aeval_mulVecLin] at this

theorem exists_separable_isCoprime_X {A : Matrix n n k} (unit : IsUnit A) (h : IsSemisimple A) :
    ∃ p : k[X], p.Separable ∧ IsCoprime p X ∧ aeval A p = 0 := by
  obtain ⟨p, sep, zero⟩ := isSemisimple_iff_separable.1 h
  by_cases dvd : X ∣ p
  · obtain ⟨q, rfl⟩ := dvd
    rw [_root_.map_mul, aeval_X] at zero
    exact ⟨q, sep.of_mul_right, sep.isCoprime.symm, unit.mul_right_eq_zero.1 zero⟩
  · exact ⟨p, sep, (irreducible_X.coprime_iff_not_dvd.2 dvd).symm, zero⟩

theorem mul_exp_eq_conj {T N : Matrix n n k} {Q : k} (nil : IsNilpotent N) (rel : N * T = Q • (T * N)) (ne : Q ≠ 1) (c : k) :
    T * exp (c • N) = exp ((c / (Q - 1)) • N) * T * exp (-(c / (Q - 1)) • N) := by
  have Q1 : Q - 1 ≠ 0 := sub_ne_zero.2 ne
  have move (x : k) : exp (x • N) * T = T * exp ((x * Q) • N) :=
    ReciprocityAllWeights.WeightMonodromy₂.exp_mul (nil.smul _) (nil.smul _) (by rw [smul_mul_assoc, rel, smul_smul, mul_smul_comm])
  rw [move, mul_assoc, exp_smul_add nil]
  congr 3; field_simp; ring

theorem exp_mul_exp_neg {N : Matrix n n k} (nil : IsNilpotent N) (c : k) : exp (c • N) * exp (-c • N) = 1 := by
  rw [exp_smul_add nil]; simp

theorem IsSemisimple.of_injective {A : Matrix n n k} {B : Matrix m m k} {J : Matrix n m k} (h : IsSemisimple A) (comm : A * J = J * B)
    (inj : Function.Injective J.mulVec) : IsSemisimple B := by
  obtain ⟨p, sep, zero⟩ := isSemisimple_iff_separable.1 h
  refine isSemisimple_iff_separable.2 ⟨p, sep, Matrix.ext_iff_mulVec.2 fun v => inj ?_⟩
  have key : aeval A p * J = J * aeval B p := by
    rw [aeval_eq_sum_range, aeval_eq_sum_range, Matrix.sum_mul, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.smul_mul, Matrix.mul_smul, ReciprocityAllWeights.WeightMonodromy₂.pow_comm comm]
  show J *ᵥ (aeval B p *ᵥ v) = J *ᵥ ((0 : Matrix m m k) *ᵥ v)
  rw [Matrix.mulVec_mulVec, ← key, zero]; simp

theorem IsSemisimple.smul {A : Matrix n n k} (h : IsSemisimple A) (c : k) : IsSemisimple (c • A) := by
  have := isSemisimple_aeval h (C c * X)
  rwa [_root_.map_mul, aeval_C, aeval_X, ← Algebra.smul_def] at this

theorem IsSemisimple.of_smul {A : Matrix n n k} {c : k} (ne : c ≠ 0) (h : IsSemisimple (c • A)) : IsSemisimple A := by
  have := IsSemisimple.smul h c⁻¹
  rwa [smul_smul, inv_mul_cancel₀ ne, one_smul] at this

theorem IsSemisimple.pow {A : Matrix n n k} (h : IsSemisimple A) (j : ℕ) : IsSemisimple (A ^ j) := by
  have := isSemisimple_aeval h (X ^ j)
  rwa [_root_.map_pow, aeval_X] at this

theorem IsSemisimple.of_pow {A : Matrix n n k} (unit : IsUnit A) {j : ℕ} (pos : 0 < j) (h : IsSemisimple (A ^ j)) : IsSemisimple A := by
  obtain ⟨p, sep, cop, zero⟩ := exists_separable_isCoprime_X (unit.pow j) h
  refine isSemisimple_iff_separable.2 ⟨expand k j p, ?_, by rw [expand_aeval, zero]⟩
  have one : IsCoprime (expand k j p) (expand k j (derivative p)) := IsCoprime.map sep (expand k j).toRingHom
  have two : IsCoprime (expand k j p) (expand k j X) := IsCoprime.map cop (expand k j).toRingHom
  rw [expand_X, IsCoprime.pow_right_iff pos] at two
  have three : IsUnit (j : k[X]) := by
    rw [← C_eq_natCast]
    exact isUnit_C.2 (Nat.cast_ne_zero.2 pos.ne').isUnit
  rw [separable_def, derivative_expand]
  exact one.mul_right ((isCoprime_mul_unit_left_right three _ _).2 two.pow_right)

theorem IsSemisimple.of_mul_eq_one {A B : Matrix n n k} (h : IsSemisimple A) (one : A * B = 1) : IsSemisimple B := by
  obtain ⟨p, -, ⟨a, b, cop⟩, zero⟩ := exists_separable_isCoprime_X (IsUnit.of_mul_eq_one B one) h
  have left : aeval A b * A = 1 := by
    have := congrArg (aeval A) cop
    rwa [_root_.map_add, _root_.map_mul, _root_.map_mul, zero, mul_zero, zero_add, aeval_X, _root_.map_one] at this
  rw [← left_inv_eq_right_inv' left one]
  exact isSemisimple_aeval h b

theorem IsSemisimple.map {k' : Type} [Field k'] [CharZero k'] {A : Matrix n n k} (h : IsSemisimple A) (σ : k →+* k') : IsSemisimple (A.map σ) := by
  obtain ⟨p, sep, zero⟩ := isSemisimple_iff_separable.1 h
  refine isSemisimple_iff_separable.2 ⟨p.map σ, sep.map, ?_⟩
  have comp : (algebraMap k' (Matrix n n k')).comp σ = σ.mapMatrix.comp (algebraMap k (Matrix n n k)) := by
    ext c i j
    by_cases e : i = j <;> simp [Matrix.algebraMap_matrix_apply, e]
  have := map_aeval_eq_aeval_map comp p A
  rw [zero, _root_.map_zero] at this
  exact this.symm

theorem isSemisimple_mul_exp_iff {T N : Matrix n n k} {Q : k} (nil : IsNilpotent N) (rel : N * T = Q • (T * N)) (ne : Q ≠ 1) (c : k) :
    IsSemisimple (T * exp (c • N)) ↔ IsSemisimple T := by
  have inj (x : k) : Function.Injective (exp (x • N)).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.2 (IsNilpotent.isUnit_exp (nil.smul x))
  have back : exp (-(c / (Q - 1)) • N) * exp ((c / (Q - 1)) • N) = 1 := by
    rw [exp_smul_add nil]; simp
  rw [mul_exp_eq_conj nil rel ne c]
  refine ⟨fun h => IsSemisimple.of_injective h ?_ (inj (c / (Q - 1))), fun h => IsSemisimple.of_injective h ?_ (inj (-(c / (Q - 1))))⟩
  · rw [mul_assoc, back, mul_one]
  · rw [← mul_assoc, ← mul_assoc, back, one_mul]

theorem not_isSemisimple_block : ¬IsSemisimple (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) k) := by
  intro h
  have ss := isSemisimple_aeval h (X - 1)
  have e : aeval (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) k) (X - 1 : k[X]) = !![0, 1; 0, 0] := by
    rw [_root_.map_sub, aeval_X, _root_.map_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [e] at ss
  have nil : IsNilpotent (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k) := ⟨2, by
    rw [pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩
  have zero := Module.End.eq_zero_of_isNilpotent_isSemisimple (nil.map Matrix.toLinAlgEquiv') ss
  have := congrFun (congrFun ((_root_.map_eq_zero_iff _ Matrix.toLinAlgEquiv'.injective).1 zero) 0) 1
  simp at this

end ReciprocityAllWeights.FrobeniusSemisimplicity₂
