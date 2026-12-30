import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Module.BigOperators
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
section

noncomputable section
namespace DeRhamReciprocity.DerivationIterateLeibniz
open Finset

variable {F A : Type} [Field F] [CharZero F] [CommRing A] [Algebra F A]

omit [CharZero F] in
theorem leib (D : A →ₗ[F] A) (hD : ∀ x y, D (x * y) = x * D y + D x * y) (n : ℕ) (x y : A) :
    D^[n] (x * y) = ∑ ij ∈ antidiagonal n, n.choose ij.1 • (D^[ij.1] x * D^[ij.2] y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_antidiagonal_choose_succ_nsmul (M := A) (fun i j => D^[i] x * D^[j] y) n]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, hD, smul_add,
      sum_add_distrib, add_right_inj]
    refine sum_congr rfl fun ⟨i, j⟩ hij => ?_
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm]

def ex (D : A →ₗ[F] A) (M : ℕ) (x : A) : A := ∑ j ∈ range M, ((j.factorial : F)⁻¹) • D^[j] x

theorem coef (a b : ℕ) :
    (((a + b).factorial : F)⁻¹) * ((a + b).choose a : F) = ((a.factorial : F)⁻¹) * ((b.factorial : F)⁻¹) := by
  have e : ((a + b).choose a : F) * a.factorial * b.factorial = (a + b).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
    rw [Nat.add_sub_cancel_left] at this
    exact_mod_cast this
  have ha : (a.factorial : F) ≠ 0 := by exact_mod_cast a.factorial_ne_zero
  have hb : (b.factorial : F) ≠ 0 := by exact_mod_cast b.factorial_ne_zero
  rw [← e]
  field_simp
  exact div_self (by exact_mod_cast (Nat.choose_pos (Nat.le_add_right a b)).ne')

theorem ex_mul (D : A →ₗ[F] A) (hD : ∀ x y, D (x * y) = x * D y + D x * y) (x y : A) (P Q M : ℕ)
    (hx : ∀ a, P ≤ a → D^[a] x = 0) (hy : ∀ b, Q ≤ b → D^[b] y = 0) (hM : P + Q ≤ M) :
    ex D M (x * y) = ex D M x * ex D M y := by
  classical
  set G : ℕ × ℕ → A := fun p => (((p.1.factorial : F)⁻¹) * ((p.2.factorial : F)⁻¹)) • (D^[p.1] x * D^[p.2] y)
    with hGdef
  have hG : ∀ p : ℕ × ℕ, p ∉ range P ×ˢ range Q → G p = 0 := by
    intro p hp
    rw [mem_product, mem_range, mem_range, not_and_or, not_lt, not_lt] at hp
    rcases hp with h | h
    · simp [hGdef, hx _ h]
    · simp [hGdef, hy _ h]
  have hR : ex D M x * ex D M y = ∑ p ∈ range P ×ˢ range Q, G p := by
    have h1 : ex D M x * ex D M y = ∑ a ∈ range M, ∑ b ∈ range M, G (a, b) := by
      rw [ex, ex, sum_mul_sum]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      rw [hGdef, smul_mul_smul_comm]
    rw [h1, ← sum_product (s := range M) (t := range M) (f := G)]
    refine (sum_subset (fun p hp => ?_) fun p _ hp => hG p hp).symm
    rw [mem_product, mem_range, mem_range] at hp ⊢
    omega
  have hL : ∀ j, (((j.factorial : F)⁻¹) • D^[j] (x * y)) =
      ∑ p ∈ range P ×ˢ range Q, if p.1 + p.2 = j then G p else 0 := by
    intro j
    rw [leib D hD, Finset.smul_sum, ← sum_filter]
    have hc : ∀ p ∈ antidiagonal j,
        ((j.factorial : F)⁻¹) • (j.choose p.1 • (D^[p.1] x * D^[p.2] y)) = G p := by
      intro ⟨a, b⟩ hp
      have hab : a + b = j := mem_antidiagonal.1 hp
      subst hab
      rw [hGdef, ← Nat.cast_smul_eq_nsmul F, smul_smul, coef]
    rw [sum_congr rfl hc]
    refine (sum_subset (fun p hp => ?_) fun p hp hp' => ?_).symm
    · rw [mem_filter] at hp; exact mem_antidiagonal.2 hp.2
    · exact hG p fun hq => hp' (mem_filter.2 ⟨hq, mem_antidiagonal.1 hp⟩)
  rw [hR, ex, sum_congr rfl fun j _ => hL j, sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [Finset.sum_ite_eq, if_pos]
  rw [mem_product, mem_range, mem_range] at hp
  rw [mem_range]; omega

end DeRhamReciprocity.DerivationIterateLeibniz
end
end
section

noncomputable section
namespace DeRhamReciprocity.DerivationExponentialMul
open Finset

theorem truncatedExp_derivation_mul {F R : Type} [Field F] [CharZero F] [CommRing R] [Algebra F R] (D : Derivation F R R)
    (x y : R) (A B M : ℕ) (hx : ∀ a, A ≤ a → D^[a] x = 0) (hy : ∀ b, B ≤ b → D^[b] y = 0) (hM : A + B ≤ M) :
    (∑ i ∈ range M, ((i.factorial : F)⁻¹) • D^[i] x) * (∑ j ∈ range M, ((j.factorial : F)⁻¹) • D^[j] y) =
      ∑ n ∈ range M, ((n.factorial : F)⁻¹) • D^[n] (x * y) := by
  have hD : ∀ a b, D.toLinearMap (a * b) = a * D.toLinearMap b + D.toLinearMap a * b := by
    intro a b
    show D (a * b) = a * D b + D a * b
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm b]
  exact (DeRhamReciprocity.DerivationIterateLeibniz.ex_mul D.toLinearMap hD x y A B M hx hy hM).symm

end DeRhamReciprocity.DerivationExponentialMul
end
end
section

noncomputable section
namespace DeRhamReciprocity.GeneralizedEigenspaceEvaluation
open Polynomial

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

theorem gen_pow (S U : Module.End F V) (hSU : S * U = U * S) (lam : F) :
    ∀ (k : ℕ) (w : V), S w = lam • w →
      ((S * U - algebraMap F (Module.End F V) lam) ^ k) w = lam ^ k • ((U - 1) ^ k) w := by
  intro k
  induction k with
  | zero => intro w _; simp
  | succ k ih =>
    intro w hw
    have h1 : (S * U - algebraMap F (Module.End F V) lam) w = lam • (U - 1) w := by
      have : (S * U) w = (U * S) w := by rw [hSU]
      simp only [LinearMap.sub_apply, Module.algebraMap_end_apply, this, Module.End.mul_apply, hw,
        map_smul, Module.End.one_apply, smul_sub]
    have h2 : S ((U - 1) w) = lam • (U - 1) w := by
      have : (S * (U - 1)) w = ((U - 1) * S) w := by rw [mul_sub, sub_mul, hSU, mul_one, one_mul]
      simpa only [Module.End.mul_apply, hw, map_smul] using this
    rw [pow_succ, Module.End.mul_apply, h1, map_smul, ih _ h2, smul_smul, pow_succ, pow_succ,
      Module.End.mul_apply, mul_comm lam]

theorem eval_gen (T : Module.End F V) (lam c : F) (N : ℕ) (r : F[X]) (hr : (X - C lam) ^ N ∣ r - C c)
    (w : V) (hw : ((T - algebraMap F (Module.End F V) lam) ^ N) w = 0) : aeval T r w = c • w := by
  obtain ⟨q, hq⟩ := hr
  have e : r = C c + q * (X - C lam) ^ N := by rw [mul_comm, ← hq]; ring
  rw [e, map_add, aeval_C, map_mul, map_pow, map_sub, aeval_X, aeval_C, LinearMap.add_apply,
    Module.End.mul_apply, hw, map_zero, add_zero, Module.algebraMap_end_apply]

theorem core (S U : Module.End F V) (hSU : S * U = U * S) (lam : F) (hl : lam ≠ 0) (N : ℕ) (r : F[X])
    (hr : (X - C lam) ^ N ∣ r - C lam⁻¹) (v : V) (hv : S v = lam • v) (hN : ((U - 1) ^ N) v = 0) :
    aeval (S * U) (X * r) v = U v := by
  have hSv : S (U v) = lam • U v := by
    have : (S * U) v = (U * S) v := by rw [hSU]
    rw [← Module.End.mul_apply, this, Module.End.mul_apply, hv, map_smul]
  have hTv : (S * U) v = lam • U v := by
    have : (S * U) v = (U * S) v := by rw [hSU]
    rw [this, Module.End.mul_apply, hv, map_smul]
  have hc : Commute ((U - 1) ^ N) U :=
    ((Commute.refl U).sub_left (Commute.one_left U)).pow_left N
  have hUN : ((U - 1) ^ N) (U v) = 0 := by
    rw [← Module.End.mul_apply, hc.eq, Module.End.mul_apply, hN, map_zero]
  have hg := gen_pow S U hSU lam N (U v) hSv
  rw [hUN, smul_zero] at hg
  rw [mul_comm, map_mul, aeval_X, Module.End.mul_apply, hTv, map_smul, eval_gen _ lam _ N r hr _ hg,
    smul_smul, mul_inv_cancel₀ hl, one_smul]

end DeRhamReciprocity.GeneralizedEigenspaceEvaluation
end
end
section

open Polynomial

namespace DeRhamReciprocity
namespace AdjointPolynomialSquareRoot

variable {k : Type} [Field k] {E : Type} [AddCommGroup E] [Module k E]

theorem adj_pow (B : LinearMap.BilinForm k E) (T : E →ₗ[k] E)
    (hT : ∀ x y, B (T x) y = B x (T y)) (m : ℕ) (x y : E) :
    B ((T ^ m) x) y = B x ((T ^ m) y) := by
  induction m generalizing x y with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, hT, ih, ← Module.End.mul_apply, ← pow_succ, pow_succ']

theorem adj_aeval (B : LinearMap.BilinForm k E) (T : E →ₗ[k] E)
    (hT : ∀ x y, B (T x) y = B x (T y)) (p : k[X]) (x y : E) :
    B (aeval T p x) y = B x (aeval T p y) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial m a =>
    simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, map_smul,
      LinearMap.smul_apply, adj_pow B T hT]

theorem nil_zero (B : LinearMap.BilinForm k E) (T : E →ₗ[k] E)
    (hT : ∀ x y, B (T x) y = B x (T y))
    (hiso : ∀ p : k[X], (∀ x y, B (aeval T p x) (aeval T p y) = 0) → aeval T p = 0)
    (W : k[X]) (m : ℕ) (h : aeval T (W ^ (m + 1)) = 0) : aeval T W = 0 := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    apply ih
    apply hiso
    intro x y
    rw [adj_aeval B T hT, ← Module.End.mul_apply, ← map_mul,
      show W ^ (m + 1) * W ^ (m + 1) = W ^ (m + 1 + 1) * W ^ m by ring, map_mul, h, zero_mul]
    simp

theorem dvd_rad_pow [IsAlgClosed k] [DecidableEq k] (P W : k[X]) (hP0 : P ≠ 0)
    (hW : (∏ a ∈ P.roots.toFinset, (X - C a)) ∣ W) : P ∣ W ^ P.natDegree := by
  have hP := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := P))
  have h1 : P ∣ (P.roots.map fun a => X - C a).prod := by
    conv_lhs => rw [← hP]
    exact (isUnit_C.mpr (leadingCoeff_ne_zero.mpr hP0).isUnit).mul_left_dvd.mpr dvd_rfl
  have hle : P.roots ≤ P.natDegree • P.roots.toFinset.val := by
    rw [Multiset.le_iff_count]
    intro a
    rw [Multiset.count_nsmul, Multiset.toFinset_val, Multiset.count_dedup]
    split_ifs with h
    · rw [mul_one, ← IsAlgClosed.card_roots_eq_natDegree]; exact Multiset.count_le_card a _
    · simp [Multiset.count_eq_zero.2 h]
  refine h1.trans ((Multiset.prod_dvd_prod_of_le (Multiset.map_le_map hle)).trans ?_)
  rw [Multiset.map_nsmul, Multiset.prod_nsmul, ← Finset.prod_eq_multiset_prod]
  exact pow_dvd_pow_of_dvd hW _

theorem sqrt_poly [IsAlgClosed k] [FiniteDimensional k E] (B : LinearMap.BilinForm k E) (T : E →ₗ[k] E)
    (hT : ∀ x y, B (T x) y = B x (T y))
    (hiso : ∀ p : k[X], (∀ x y, B (aeval T p x) (aeval T p y) = 0) → aeval T p = 0)
    (hinj : Function.Injective T) : ∃ q : k[X], aeval T (q ^ 2 * X) = 1 := by
  classical
  set P := LinearMap.charpoly T with hPdef
  set R := P.roots.toFinset with hR
  set r0 : k[X] := ∏ a ∈ R.erase 0, (X - C a) with hr0
  have hW : (∏ a ∈ R, (X - C a)) ∣ X * r0 := by
    by_cases h0 : (0:k) ∈ R
    · rw [← Finset.mul_prod_erase R _ h0]; simp [r0]
    · rw [hr0, Finset.erase_eq_of_notMem h0]; exact dvd_mul_left _ _
  have hPd := dvd_rad_pow P (X * r0) (LinearMap.charpoly_monic T).ne_zero hW
  have hA : aeval T ((X * r0) ^ (P.natDegree + 1)) = 0 := by
    obtain ⟨c, hc⟩ := hPd
    rw [pow_succ, hc, mul_assoc, map_mul, hPdef, LinearMap.aeval_self_charpoly, zero_mul]
  have h1 := nil_zero B T hT hiso _ _ hA
  have h2 : aeval T r0 = 0 := by
    refine LinearMap.ext fun x => hinj ?_
    have := LinearMap.congr_fun h1 x
    simp only [map_mul, aeval_X, Module.End.mul_apply, LinearMap.zero_apply] at this
    simp [this]
  choose μ hμ using fun a : k => IsAlgClosed.exists_pow_nat_eq a⁻¹ two_pos
  set q := Lagrange.interpolate (R.erase 0) id μ with hq
  have hF : r0 ∣ q ^ 2 * X - 1 := by
    apply Finset.prod_dvd_of_coprime
    · intro a _ b _ hab
      exact pairwise_coprime_X_sub_C (s := id) Function.injective_id hab
    · intro a ha
      rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_mul, eval_pow, eval_X, eval_one]
      have := Lagrange.eval_interpolate_at_node (r := μ) (s := R.erase 0) (v := id) (Set.injOn_id _) ha
      simp only [id] at this
      rw [hq, this, hμ, inv_mul_cancel₀ (Finset.ne_of_mem_erase ha), sub_self]
  obtain ⟨c, hc⟩ := hF
  refine ⟨q, ?_⟩
  have : aeval T (q ^ 2 * X - 1) = 0 := by rw [hc, map_mul, h2, zero_mul]
  rwa [map_sub, map_one, sub_eq_zero] at this

end AdjointPolynomialSquareRoot
end DeRhamReciprocity
end
section

open Polynomial Matrix
open scoped Kronecker

noncomputable section
namespace DeRhamReciprocity
namespace WeightFamilyOverP
namespace KroneckerCharpolyDeterminant

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

theorem det_aeval_sub {F : Type*} [Field F] (C : Matrix m m F) (β : F) :
    (aeval C (X - Polynomial.C β)).det = (-1) ^ Fintype.card m * C.charpoly.eval β := by
  rw [eval_charpoly, ← det_neg, neg_sub, map_sub, aeval_X, aeval_C]
  rfl

theorem det_aeval_eq {F : Type*} [Field F] [IsAlgClosed F] (C : Matrix m m F) (h : F[X]) :
    (aeval C h).det = h.leadingCoeff ^ Fintype.card m *
      (h.roots.map fun β => (-1) ^ Fintype.card m * C.charpoly.eval β).prod := by
  let φ : F[X] →* F := (detMonoidHom : Matrix m m F →* F).comp (aeval C).toRingHom.toMonoidHom
  have hφ : ∀ q, φ q = (aeval C q).det := fun q => rfl
  rw [← hφ]
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (k := F) (p := h))]
  rw [map_mul, map_multiset_prod, Multiset.map_map, hφ, aeval_C, Algebra.algebraMap_eq_smul_one, det_smul, det_one,
    mul_one]
  congr 1
  congr 1
  exact Multiset.map_congr rfl fun β _ => (hφ _).trans (det_aeval_sub C β)

theorem det_aeval {F : Type*} [Field F] [IsAlgClosed F] {A B : Matrix m m F} (hAB : A.charpoly = B.charpoly)
    (h : F[X]) : (aeval A h).det = (aeval B h).det := by
  rw [det_aeval_eq, det_aeval_eq, hAB]

theorem ent_eval {F : Type*} [Field F] (S : Matrix n n F) (A : Matrix m m F) (x : F) (i j : n) :
    aeval A ((Matrix.scalar n (Polynomial.C x) - (X : F[X]) • S.map Polynomial.C) i j) =
      (if i = j then x else 0) • (1 : Matrix m m F) - S i j • A := by
  have e2 : aeval A ((X : F[X]) * Polynomial.C (S i j)) = S i j • A := by
    rw [map_mul, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.sub_apply, scalar_apply, diagonal_apply_eq, Matrix.smul_apply, map_apply, smul_eq_mul, if_true, map_sub,
      aeval_C, e2, Algebra.algebraMap_eq_smul_one]
  · simp only [Matrix.sub_apply, scalar_apply, diagonal_apply_ne _ hij, Matrix.smul_apply, map_apply, smul_eq_mul, hij, if_false,
      map_sub, map_zero, e2, zero_smul]

theorem kron_eval {F : Type*} [Field F] (S : Matrix n n F) (A : Matrix m m F) (x : F) :
    (S ⊗ₖ A).charpoly.eval x =
      (aeval A (Matrix.scalar n (Polynomial.C x) - (X : F[X]) • S.map Polynomial.C).det).det := by
  rw [eval_charpoly]
  have := Matrix.det_det (Matrix.scalar n (Polynomial.C x) - (X : F[X]) • S.map Polynomial.C)
    (aeval A : F[X] →ₐ[F] Matrix m m F).toRingHom
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
  rw [this]
  congr 1
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [Matrix.comp_apply, map_apply, ent_eval, Matrix.sub_apply, Matrix.smul_apply, one_apply, smul_eq_mul, scalar_apply,
    diagonal_apply, kroneckerMap_apply, Prod.mk.injEq]
  by_cases hij : i = j <;> by_cases hkl : k = l <;> simp [hij, hkl, Algebra.algebraMap_eq_smul_one]

theorem kron_closed {F : Type*} [Field F] [IsAlgClosed F] (S : Matrix n n F) {A B : Matrix m m F}
    (hAB : A.charpoly = B.charpoly) : (S ⊗ₖ A).charpoly = (S ⊗ₖ B).charpoly :=
  Polynomial.funext fun x => by rw [kron_eval, kron_eval, det_aeval hAB]

theorem kron_map {K L : Type*} [Field K] [Field L] (f : K →+* L) (S : Matrix n n K) (A : Matrix m m K) :
    (S ⊗ₖ A).map f = S.map f ⊗ₖ A.map f := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [kroneckerMap_apply]

theorem charpoly_kronecker_congr {K : Type*} [Field K] (S : Matrix n n K) {A B : Matrix m m K}
    (hAB : A.charpoly = B.charpoly) : (S ⊗ₖ A).charpoly = (S ⊗ₖ B).charpoly := by
  let f := algebraMap K (AlgebraicClosure K)
  apply Polynomial.map_injective f f.injective
  rw [← charpoly_map, ← charpoly_map, kron_map, kron_map]
  apply kron_closed
  rw [charpoly_map, charpoly_map, hAB]

end KroneckerCharpolyDeterminant
end WeightFamilyOverP
end DeRhamReciprocity
end
end
section

open Polynomial Matrix

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.CharpolyKroneckerPower

theorem expand_charpoly_pow {n : Type*} [DecidableEq n] [Fintype n] {K : Type*} [Field K] (p : ℕ)
    [Fact p.Prime] [CharP K p] (k : ℕ) (M : Matrix n n K) :
    expand K (p ^ k) (M ^ (p ^ k)).charpoly = M.charpoly ^ (p ^ k) := by
  cases isEmpty_or_nonempty n
  · simp [Matrix.charpoly, Matrix.det_isEmpty]
  · unfold charpoly
    rw [AlgHom.map_det, ← coe_detMonoidHom, ← (detMonoidHom : Matrix n n K[X] →* K[X]).map_pow]
    apply congr_arg det
    refine matPolyEquiv.injective ?_
    rw [map_pow, matPolyEquiv_charmatrix, sub_pow_char_pow_of_commute, ← C_pow]
    · exact (id (matPolyEquiv_eq_X_pow_sub_C (p ^ k) M) :)
    · exact (C M).commute_X

theorem kron_pow {m o : Type*} [Fintype m] [DecidableEq m] [Fintype o] [DecidableEq o] {R : Type*}
    [CommRing R] (A : Matrix m m R) (B : Matrix o o R) (k : ℕ) :
    (Matrix.kronecker A B) ^ k = Matrix.kronecker (A ^ k) (B ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, pow_succ, pow_succ]; exact (Matrix.mul_kronecker_mul _ _ _ _).symm

theorem pow_inj {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (k : ℕ) (f g : K[X])
    (h : f ^ (p ^ k) = g ^ (p ^ k)) : f = g := by
  have hi := (frobenius_inj K[X] p).iterate k
  apply hi
  simp only [iterate_frobenius]
  exact h

theorem charpoly_kron_of_pow {m o : Type*} [Fintype m] [DecidableEq m] [Fintype o] [DecidableEq o]
    {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (k : ℕ) (A : Matrix m m K)
    (P : Matrix o o K)
    (h : (Matrix.kronecker (A ^ (p ^ k)) (P ^ (p ^ k))).charpoly =
      (P ^ (p ^ k)).charpoly ^ Fintype.card m) :
    (Matrix.kronecker A P).charpoly = P.charpoly ^ Fintype.card m := by
  apply pow_inj p k
  rw [← expand_charpoly_pow p k, kron_pow, h, map_pow, expand_charpoly_pow p k, ← pow_mul,
    ← pow_mul, mul_comm]

end DeRhamReciprocity.MonodromyResidualImage.CharpolyKroneckerPower
end
end
section

open Matrix Polynomial

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.PermutationMatrixRepresentation

variable {G Ω : Type*} [Group G] [MulAction G Ω] [Fintype Ω] [DecidableEq Ω]

def pm (K : Type*) [Field K] (g : G) : Matrix Ω Ω K :=
  Matrix.of fun a b => if a = g • b then 1 else 0

theorem permMatrix_mul₂ (K : Type*) [Field K] (g h : G) :
    (pm K (g * h) : Matrix Ω Ω K) = pm K g * pm K h := by
  ext a b
  simp [pm, Matrix.mul_apply, mul_smul]

theorem pm_one (K : Type*) [Field K] : (pm K (1 : G) : Matrix Ω Ω K) = 1 := by
  ext a b
  simp [pm, Matrix.one_apply]

theorem permMatrix_pow (K : Type*) [Field K] (g : G) (k : ℕ) :
    (pm K (g ^ k) : Matrix Ω Ω K) = pm K g ^ k := by
  induction k with
  | zero => simp [pm_one]
  | succ k ih => rw [pow_succ, permMatrix_mul₂, ih, pow_succ]

theorem rep (g : G) : ∃ (r : Ω → Ω) (t : Ω → G), (∀ b, t b ∈ Subgroup.zpowers g) ∧
    (∀ b, t b • r b = b) ∧ ∀ b, r (g • b) = r b := by
  classical
  let r : Ω → Ω := fun b => Quotient.out (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers g) Ω) b)
  have hr : ∀ b, b ∈ MulAction.orbit (Subgroup.zpowers g) (r b) := fun b =>
    MulAction.mem_orbit_symm.1 (Quotient.mk_out (s := MulAction.orbitRel (Subgroup.zpowers g) Ω) b)
  choose t ht using fun b => MulAction.mem_orbit_iff.1 (hr b)
  refine ⟨r, fun b => (t b : G), fun b => (t b).2, fun b => ht b, fun b => ?_⟩
  show Quotient.out _ = Quotient.out _
  congr 1
  apply Quotient.sound
  exact ⟨⟨g, Subgroup.mem_zpowers g⟩, rfl⟩

end DeRhamReciprocity.MonodromyResidualImage.PermutationMatrixRepresentation
end
end
section

open Matrix Polynomial DeRhamReciprocity.MonodromyResidualImage.PermutationMatrixRepresentation

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.FreeActionCharpoly

variable {m K : Type*} [Fintype m] [DecidableEq m] [Field K]

theorem bd_kron {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (X : Ω → Matrix m m K) (Y : Matrix m m K)
    (P : Matrix Ω Ω K) (i j : m) (a b : Ω) :
    (blockDiagonal X * Matrix.kronecker Y P) (i, a) (j, b) = (X a * Y) i j * P a b := by
  simp [Matrix.mul_apply, Matrix.blockDiagonal_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, ite_mul, Finset.sum_mul, mul_assoc]

theorem kron_bd {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (Z : Ω → Matrix m m K) (Y : Matrix m m K)
    (P : Matrix Ω Ω K) (i j : m) (a b : Ω) :
    (Matrix.kronecker Y P * blockDiagonal Z) (i, a) (j, b) = (Y * Z b) i j * P a b := by
  simp [Matrix.mul_apply, Matrix.blockDiagonal_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, mul_ite, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem charpoly_one_kron {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : Matrix Ω Ω K) :
    (Matrix.kronecker (1 : Matrix m m K) P).charpoly = P.charpoly ^ Fintype.card m := by
  have h : charmatrix (Matrix.kronecker (1 : Matrix m m K) P) =
      Matrix.kronecker (1 : Matrix m m K[X]) (charmatrix P) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases hij : i = j <;> by_cases hab : a = b <;>
      simp [charmatrix_apply, Matrix.one_apply, Matrix.diagonal_apply, Matrix.kronecker,
        Matrix.kroneckerMap_apply, hij, hab]
  rw [Matrix.charpoly, h]
  have hd := Matrix.det_kronecker (1 : Matrix m m K[X]) (charmatrix P)
  rw [det_one, one_pow, one_mul] at hd
  exact hd

variable {G Ω : Type*} [Group G] [MulAction G Ω] [Fintype Ω] [DecidableEq Ω]

theorem charpoly_free (σ : G →* GL m K) (g : G)
    (hf : ∀ x ∈ Subgroup.zpowers g, ∀ ω : Ω, x • ω = ω → x = 1) :
    (Matrix.kronecker (σ g).val (pm K g : Matrix Ω Ω K)).charpoly =
      (pm K g : Matrix Ω Ω K).charpoly ^ Fintype.card m := by
  obtain ⟨r, t, htm, ht, hr⟩ := rep (Ω := Ω) g
  have key : ∀ b, t (g • b) = g * t b := by
    intro b
    have hx : (t (g • b))⁻¹ * (g * t b) ∈ Subgroup.zpowers g :=
      Subgroup.mul_mem _ (Subgroup.inv_mem _ (htm _))
        (Subgroup.mul_mem _ (Subgroup.mem_zpowers g) (htm b))
    have h1 := hf _ hx (r b) (by
      rw [mul_smul, mul_smul, ht b, inv_smul_eq_iff, ← hr b, ht])
    exact inv_mul_eq_one.1 h1
  let D : Matrix (m × Ω) (m × Ω) K := blockDiagonal fun a => ((σ (t a))⁻¹ : GL m K).val
  let E : Matrix (m × Ω) (m × Ω) K := blockDiagonal fun a => (σ (t a)).val
  have hDE : D * E = 1 := by
    simp only [D, E]
    rw [← blockDiagonal_mul]
    convert (blockDiagonal_one : blockDiagonal (1 : Ω → Matrix m m K) = 1) using 2
    funext a
    exact Units.inv_mul _
  have hED : E * D = 1 := by
    simp only [D, E]
    rw [← blockDiagonal_mul]
    convert (blockDiagonal_one : blockDiagonal (1 : Ω → Matrix m m K) = 1) using 2
    funext a
    exact Units.mul_inv _
  have hconj : D * Matrix.kronecker (σ g).val (pm K g) =
      Matrix.kronecker (1 : Matrix m m K) (pm K g : Matrix Ω Ω K) * D := by
    ext ⟨i, a⟩ ⟨j, b⟩
    rw [bd_kron, kron_bd, one_mul]
    by_cases hab : a = g • b
    · subst hab
      congr 1
      rw [key, map_mul, _root_.mul_inv_rev, ← Units.val_mul, inv_mul_cancel_right]
    · simp [pm, hab]
  have hk : Matrix.kronecker (σ g).val (pm K g : Matrix Ω Ω K) =
      E * (Matrix.kronecker (1 : Matrix m m K) (pm K g) * D) := by
    rw [← hconj, ← Matrix.mul_assoc, hED, Matrix.one_mul]
  rw [hk, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hDE, Matrix.mul_one, charpoly_one_kron]

end DeRhamReciprocity.MonodromyResidualImage.FreeActionCharpoly
end
end
