import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Koszul.LongExactSequence
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.DFinsupp.WellFounded
import Mathlib.Data.Pi.Interval

namespace SteinbergRankThree.Picard.Graded
open GaussianFoundations Finset MvPolynomial

variable {κ S : Type} [CommRing S] [Fintype κ] [DecidableEq κ] {sec : (κ → ℕ) → AddSubgroup S} {D n : κ → ℕ} {x : ∀ j, Fin (n j) → S}

def alternate (m : ℕ) (j : κ) (f : (κ → ℕ) → ℝ) (a : κ → ℕ) : ℝ := ∑ i ∈ range (m + 1), (-1) ^ i * m.choose i * f (a + i • Pi.single j 1)

theorem alternate_eval {p : MvPolynomial κ ℝ} {k j} (h : ∀ m ∈ p.support, m j < k) (a) :
    alternate k j (fun a => eval (fun j => (a j : ℝ)) p) a = 0 := by
  simp only [alternate, eval_eq', mul_sum]
  refine sum_comm.trans (sum_eq_zero fun m o => ?_)
  have e := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℝ) (h m o)) (a j)
  rw [fwdDiff_iter_eq_sum_shift] at e
  refine Eq.trans ?_ (mul_eq_zero_of_left e ((-1) ^ k * p.coeff m * ∏ l ∈ univ.erase j, (a l : ℝ) ^ m l))
  rw [sum_mul]
  refine sum_congr rfl fun i l => ?_
  have s : (-1 : ℝ) ^ i = (-1) ^ (k - i) * (-1) ^ k := by rw [← pow_add]; exact neg_one_pow_congr (by grind)
  rw [← mul_prod_erase _ _ (mem_univ j), prod_congr rfl (g := fun l => (a l : ℝ) ^ m l) fun l o => by simp [ne_of_mem_erase o], s]
  simp
  ring

theorem exists_poly_box (n : κ → ℕ) (f : (κ → ℕ) → ℝ) :
    ∃ p : MvPolynomial κ ℝ, (∀ m ∈ p.support, ∀ j, m j < n j) ∧ ∀ a : κ → ℕ, (∀ j, a j < n j) → f a = eval (fun j => (a j : ℝ)) p := by
  let V (j) := Matrix.vandermonde fun i : Fin (n j) => (i : ℝ)
  have e (j) (a c : Fin (n j)) : ∑ i, (V j)⁻¹ i c * (a : ℝ) ^ i.1 = if a = c then 1 else 0 := by
    rw [← Matrix.one_apply, ← (V j).mul_nonsing_inv (Matrix.det_vandermonde_ne_zero_iff.2 (Nat.cast_injective.comp Fin.val_injective)).isUnit]
    exact sum_congr rfl fun _ _ => mul_comm ..
  refine ⟨∑ c : ∀ j, Fin (n j), ∑ i : ∀ j, Fin (n j), monomial (Finsupp.equivFunOnFinite.symm (i ·)) (f (c ·) * ∏ j, (V j)⁻¹ (i j) (c j)),
    fun m o j => ?_, fun a l => ?_⟩
  · obtain ⟨c, -, o⟩ := mem_biUnion.1 (MvPolynomial.support_sum o)
    obtain ⟨i, -, o⟩ := mem_biUnion.1 (MvPolynomial.support_sum o)
    simp [mem_singleton.1 (support_monomial_subset o)]
  · obtain ⟨a, rfl⟩ : ∃ b : ∀ j, Fin (n j), (fun j => (b j).1) = a := ⟨fun j => ⟨_, l j⟩, rfl⟩
    have k (c : ∀ j, Fin (n j)) : ∑ i : ∀ j, Fin (n j), ∏ j, (V j)⁻¹ (i j) (c j) * (a j : ℝ) ^ (i j).1 = if a = c then 1 else 0 := by
      rw [← Fintype.prod_sum fun j i => (V j)⁻¹ i (c j) * (a j : ℝ) ^ i.1]
      simp [e, Fintype.prod_boole, funext_iff]
    simp [eval_monomial, mul_assoc, ← prod_mul_distrib, ← mul_sum, k]

theorem exists_alternate_bound (n a : κ → ℕ) : ∃ C, ∀ (f : (κ → ℕ) → ℝ) (ε), (∀ b : κ → ℕ, (∀ j, b j < n j) → f b = 0) →
    (∀ j b, b + n j • Pi.single j 1 ≤ a → |alternate (n j) j f b| ≤ ε) → |f a| ≤ C * ε := by
  induction a using WellFoundedLT.induction with | _ a h =>
  by_cases! o : ∀ j, a j < n j
  · exact ⟨0, fun f ε z _ => by simp [z a o]⟩
  obtain ⟨j, o⟩ := o
  obtain ⟨b, rfl⟩ : ∃ b, b + n j • Pi.single j 1 = a :=
    ⟨a - n j • Pi.single j 1, funext fun i => by by_cases e : i = j <;> simp [e, o]⟩
  choose! C h using h
  refine ⟨1 + ∑ i ∈ range (n j), (n j).choose i * C (b + i • Pi.single j 1), fun f ε z k => ?_⟩
  have u := k j b le_rfl
  rw [alternate, sum_range_succ] at u
  refine (le_of_eq (by simp)).trans ((abs_sub _ _).trans ((add_le_add u ((abs_sum_le_sum_abs
    (fun i => (-1) ^ i * (n j).choose i * f (b + i • Pi.single j 1)) (range (n j))).trans (sum_le_sum fun i m => ?_))).trans_eq (by rw [one_add_mul, sum_mul])))
  have l : b + i • Pi.single j 1 < b + n j • Pi.single j 1 :=
    Pi.lt_def.2 ⟨fun _ => Nat.add_le_add_left (Nat.mul_le_mul_right _ (mem_range.1 m).le) _, j, by simpa using m⟩
  simpa [mul_assoc] using mul_le_mul_of_nonneg_left (h _ l f ε z fun j c o => k j c (o.trans l.le)) ((n j).choose i).cast_nonneg

theorem exists_poly_near (D : κ → ℕ) (h : ∀ j i, x j i ∈ sec (Pi.single j 1)) : ∃ C, ∀ (E : Graded sec D), ∀ ε ≥ 0, E.Regular x ε →
    ∃ p : MvPolynomial κ ℝ, (∀ m ∈ p.support, ∀ j, m j < n j) ∧ ∀ a ≤ D, |E.rank a - eval (fun j => (a j : ℝ)) p| ≤ C * ε := by
  choose C k using exists_alternate_bound n
  obtain ⟨K, u⟩ := ((Set.finite_Iic D).image C).bddAbove
  refine ⟨K, fun E ε o r => (exists_poly_box n E.rank).imp fun p e => ⟨e.1, fun a l => ?_⟩⟩
  refine (k a (fun a => E.rank a - eval (fun j => (a j : ℝ)) p) ε (fun b l => sub_eq_zero.2 (e.2 b l)) fun j b m => ?_).trans
    (mul_le_mul_of_nonneg_right (u ⟨a, l, rfl⟩) o)
  have z := alternate_eval (fun m k => e.1 m k j) b
  simp only [alternate, mul_sub, sum_sub_distrib] at z ⊢
  rw [z, sub_zero]
  exact (abs_euler_le (h j) (m.trans l)).trans (r j b (m.trans l))

theorem Regular.exists_poly {E : Graded sec D} (r : E.Regular x) (h : ∀ j i, x j i ∈ sec (Pi.single j 1)) :
    ∃ p : MvPolynomial κ ℝ, (∀ m ∈ p.support, ∀ j, m j < n j) ∧ ∀ a ≤ D, E.rank a = eval (fun j => (a j : ℝ)) p :=
  let ⟨_, k⟩ := exists_poly_near D h
  by simpa only [mul_zero, abs_nonpos_iff, sub_eq_zero] using k E 0 le_rfl r

end SteinbergRankThree.Picard.Graded
