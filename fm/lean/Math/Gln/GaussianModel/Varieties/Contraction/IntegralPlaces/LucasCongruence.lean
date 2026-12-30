import Gln.GaussianModel.Varieties.Transfer.Defs
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Expand

noncomputable section
namespace GaussianVarieties.Integral
open Polynomial Matrix Finset
open scoped Kronecker
variable {B : Type} [CommRing B] [Nontrivial B] {n q : ℕ} (a b : B) (t : ℝ)

def binomials (n : ℕ) : Matrix (Fin n) (Fin n) B := of fun p q => ((X - C a) ^ p.1).coeff q

def first (n k : ℕ) : Matrix (Fin n) (Fin n) B := diagonal fun p => if p.1 < k then 1 else 0

theorem binomials_mul (T : B[X] →ₗ[B] B[X]) : binomials a n * of (fun p q : Fin n => (T (X ^ p.1)).coeff q) = of fun p q => (T ((X - C a) ^ p.1)).coeff q.1 := by
  ext p q
  conv_rhs => rw [of_apply, as_sum_range' ((X - C a) ^ p.1) n (by simp [(monic_X_sub_C a).natDegree_pow]), sum_range]
  simp [mul_apply, binomials, ← smul_X_eq_monomial]

theorem binomials_inv : binomials (-a) n * binomials a n = 1 := by
  convert binomials_mul (n := n) (-a) (taylor (-a)) using 2 <;> ext <;> simp [binomials, sub_eq_add_neg, one_apply, coeff_X_pow, Fin.ext_iff, eq_comm]

theorem pow_mod (j k : ℕ) : (X - C a) ^ j %ₘ (X - C a) ^ k = if j < k then (X - C a) ^ j else 0 := by
  have m := monic_X_sub_C a
  split_ifs with l
  exacts [(modByMonic_eq_self_iff (m.pow k)).2 (degree_lt_degree (by simpa [m.natDegree_pow])), (modByMonic_eq_zero_iff_dvd (m.pow k)).2 (pow_dvd_pow _ (not_lt.1 l))]

theorem rem_eq : Line.rem n a t = binomials (-a) n * (first n ⌈t * n⌉₊ * binomials a n) := by
  rw [← one_mul (Line.rem n a t), ← binomials_inv a, mul_assoc]
  refine congrArg _ ((binomials_mul a (modByMonicHom _)).trans ?_)
  ext; simp [first, pow_mod, binomials]; split_ifs <;> rfl

omit [Nontrivial B] in
theorem rem_map {C : Type} [CommRing C] (f : B →+* C) : (Line.rem n a t).map f = Line.rem n (f a) t := by
  ext; simp [Line.rem, ← coeff_map, map_modByMonic f ((monic_X_sub_C a).pow _)]

theorem rem_mul (s : ℝ) : Line.rem n a s * Line.rem n a t = Line.rem n a (min s t) := by
  simp only [rem_eq, mul_assoc]
  rw [← mul_assoc (binomials a n), show binomials a n * _ = 1 by simpa using binomials_inv (n := n) (-a), one_mul, ← mul_assoc (first _ _)]
  congr 2; simp [first, min_mul_of_nonneg, Nat.lt_ceil]; grind

theorem lucas {p : B} {g} (pos : 0 < q) (e : expand B q (X - C a) + C p * g = (X - C b) ^ q) (h : ℕ) (j c : Fin (n * q)) (l : j < ⌈t * (n * q : ℕ)⌉₊ ∨ q * (⌈t * n⌉₊ + h) ≤ j) :
    p ^ h ∣ (binomials b (n * q) * (Line.rem (n * q) b t - (Line.rem n a t ⊗ₖ (1 : Matrix (Fin q) _ B)).reindex finProdFinEquiv finProdFinEquiv) : Matrix _ _ B) j c := by
  have m := (monic_X_sub_C a).pow ⌈t * n⌉₊; have m' := m.expand pos
  have deg : (expand B q ((X - C a) ^ ⌈t * n⌉₊)).natDegree = ⌈t * n⌉₊ * q := by rw [natDegree_expand, (monic_X_sub_C a).natDegree_pow]; simp
  have coeff (f : B[X]) (r s : Fin q) (k : ℕ) : (X ^ r.1 * expand B q f).coeff (s + q * k) = if r = s then f.coeff k else 0 := by
    induction f using Polynomial.induction_on' with
    | add _ _ a b => simp only [map_add, mul_add, coeff_add, a, b]; split_ifs <;> simp
    | monomial i x =>
      rw [expand_monomial, X_pow_mul_monomial, coeff_monomial, coeff_monomial, ← ite_and]
      exact if_congr ⟨fun e => by have : r.1 = s := (by simpa [Nat.mod_eq_of_lt] using congrArg (· % q) e); exact ⟨Fin.ext this, by nlinarith⟩, by grind⟩ rfl rfl
  rw [show (Line.rem n a t ⊗ₖ 1).reindex finProdFinEquiv finProdFinEquiv = of fun p c : Fin (n * q) => (modByMonicHom (expand B q ((X - C a) ^ ⌈t * n⌉₊)) (X ^ p.1)).coeff c from ?_]
  · rw [mul_sub, binomials_mul]; erw [binomials_mul b (modByMonicHom _)]
    simp only [Matrix.sub_apply, of_apply, modByMonicHom_apply, pow_mod]
    have le : ⌈t * (n * q : ℕ)⌉₊ ≤ ⌈t * n⌉₊ * q := Nat.ceil_le.2 (by push_cast; grw [← Nat.le_ceil, mul_assoc])
    obtain l | l := l
    · rw [ite_eq_left l, (modByMonic_eq_self_iff m').2 (degree_lt_degree (by rw [deg, (monic_X_sub_C b).natDegree_pow]; simp; omega))]; simp
    obtain ⟨x, y, k⟩ := Ideal.mem_span_pair.1 (Ideal.pow_mem_of_pow_mem (.span {expand B q ((X - C a) ^ ⌈t * n⌉₊), C p ^ h}) (a := X - C b) (by
      rw [pow_mul, ← e]; exact Ideal.add_pow_mem_of_pow_mem_of_le _ (m := ⌈t * n⌉₊) (n := h) (Ideal.subset_span (by simp))
        (mul_pow (C p) g h ▸ Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))) (by simp)) l)
    rw [ite_eq_right (by nlinarith), ← k, add_modByMonic, mul_self_modByMonic m', mul_comm y, ← C_pow, C_mul', smul_modByMonic]; simp
  refine Matrix.ext (finProdFinEquiv.surjective.forall₂.2 fun ⟨i, r⟩ ⟨k, s⟩ => ?_)
  simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, of_apply, modByMonicHom_apply, finProdFinEquiv_apply_val]
  rw [(div_modByMonic_unique (X ^ r.1 * expand B q (X ^ i.1 /ₘ (X - C a) ^ ⌈t * n⌉₊)) (X ^ r.1 * expand B q (X ^ i.1 %ₘ (X - C a) ^ ⌈t * n⌉₊)) m' ⟨?_, ?_⟩).2, coeff]
  · simp [Line.rem, one_apply]
  · rw [mul_left_comm, ← mul_add, ← map_mul, ← map_add, modByMonic_add_div]; simp [pow_add, pow_mul]
  rw [degree_eq_natDegree m'.ne_zero, deg, degree_lt_iff_coeff_zero]; intro d l
  rw [← Nat.mod_add_div d q, coeff _ r ⟨_, Nat.mod_lt d pos⟩, coeff_eq_zero_of_degree_lt ((degree_modByMonic_lt _ m).trans_le
    (degree_le_of_natDegree_le (by simpa [(monic_X_sub_C a).natDegree_pow, Nat.le_div_iff_mul_le pos]))), ite_self]

end GaussianVarieties.Integral
