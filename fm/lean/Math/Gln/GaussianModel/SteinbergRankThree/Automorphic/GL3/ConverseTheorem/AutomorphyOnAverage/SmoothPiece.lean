import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Wick
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.AutomorphyOnAverage.ExponentialSeries

noncomputable section
namespace AutomorphicGLn.Converse.Average
open AutomorphicGLn.Statement MvPolynomial
open scoped ContDiff

def bumpData : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 3, by norm_num, by norm_num⟩

def bump (x : ℝ) : ℂ := bumpData x

theorem bump_smooth : ContDiff ℝ ∞ bump := Complex.ofRealCLM.contDiff.comp bumpData.contDiff

theorem bump_compact : HasCompactSupport bump := bumpData.hasCompactSupport.comp_left Complex.ofReal_zero

theorem bump_zero {x : ℝ} (h : 1 / 3 ≤ x) : bump x = 0 :=
  Complex.ofReal_eq_zero.2 (bumpData.zero_of_le_dist (h.trans (by simp [le_abs_self])))

theorem bump_one {x : ℝ} (h : |x| ≤ 1 / 4) : bump x = 1 :=
  Complex.ofReal_eq_one.2 (bumpData.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h))

theorem norm_bump_le (x : ℝ) : ‖bump x‖ ≤ 1 := (Complex.norm_of_nonneg bumpData.nonneg).trans_le bumpData.le_one

variable {k : Type} [Field k] [NumberField k] (a : Power k → ℂ) (y : ℝ)

variable (k) in
theorem finite_monomialDegree_le : {m : Power k →₀ ℕ | monomialDegree m ≤ y}.Finite := by
  refine ((upTo k y).finsupp fun n => Finset.Iic ⌊y / deg n⌋₊).finite_toSet.subset fun m (hm : _ ≤ y) =>
    Finset.mem_finsupp_iff.2 ⟨fun n hn => mem_upTo.2 (le_trans ?_ hm), fun n _ => Finset.mem_Iic.2 (Nat.le_floor ?_)⟩
  · exact Finsupp.le_weight_of_ne_zero (fun n => (deg_pos n).le) (Finsupp.mem_support_iff.1 hn)
  · rw [← m.single_add_erase n, map_add, monomialDegree_single] at hm
    rw [le_div_iff₀ (deg_pos n)]; linarith [monomialDegree_nonneg (m.erase n)]

def piece : Poly k := ∑ m ∈ (finite_monomialDegree_le k (y + 1 / 3)).toFinset, monomial m (term a m * bump (monomialDegree m - y))

theorem coeff_piece (m) : (piece a y).coeff m = term a m * bump (monomialDegree m - y) := by
  classical
  simp only [piece, coeff_sum, coeff_monomial, Finset.sum_ite_eq', Set.Finite.mem_toFinset, ite_eq_left_iff]
  intro (h : ¬monomialDegree m ≤ _)
  rw [bump_zero (by linarith), mul_zero]

theorem eval_piece (z : Power k → ℂ) : eval z (piece a y) = ∑' m, term (a * z) m * bump (monomialDegree m - y) := by
  have e (m) : term (a * z) m * bump (monomialDegree m - y) = (piece a y).coeff m * m.prod fun n i => z n ^ i := by
    rw [term_mul, mul_right_comm, coeff_piece]
  rw [tsum_congr e, tsum_eq_sum (s := (piece a y).support) fun m hm => by rw [notMem_support_iff.1 hm, zero_mul]]
  exact eval_eq _ _

theorem term_shift (s : ℂ) (m) : term (shift a s) m = term a m * Complex.exp (-s * monomialDegree m) := by
  refine (term_mul a m _).trans ?_
  simp [monomialDegree, Finsupp.weight_apply, Finsupp.sum, Finsupp.prod, ← Complex.exp_nat_mul, ← Complex.exp_sum, Finset.mul_sum,
    mul_left_comm]

theorem pderiv_piece (n) : pderiv n (piece a y) = C (a n) * piece a (y - deg n) := by
  ext m
  rw [coeff_pderiv, coeff_C_mul, coeff_piece, coeff_piece, mul_right_comm, term_add_single, map_add, monomialDegree_single]
  ring_nf

theorem piece_eq_one (h : |y| ≤ 1 / 4) : piece a y = 1 := by
  classical
  ext m
  rw [coeff_piece, coeff_one]
  split_ifs with e
  · simpa [← e] using bump_one (x := -y) (by rwa [abs_neg])
  · obtain ⟨n, hn⟩ := Finsupp.ne_iff.1 (Ne.symm e)
    have : deg n ≤ monomialDegree m := Finsupp.le_weight_of_ne_zero (fun n => (deg_pos n).le) hn
    rw [bump_zero (by linarith [log_two_le_deg n, Real.log_two_gt_d9, le_abs_self y]), mul_zero]

variable {a} in
theorem isHecke_piece {ex : Finset ℕ} {c : ℝ} (hc : 0 ≤ c) (zero : ∀ n, below n.1 ∈ ex → a n = 0)
    (le : ∀ n, ‖shift a c n‖ ≤ 1) : IsHecke ex (y + 1 / 3) ((Real.exp (c * (y + 1 / 3)) : ℂ)⁻¹ • piece a y) := by
  have near {m} (h : (piece a y).coeff m ≠ 0) : monomialDegree m ≤ y + 1 / 3 := by
    contrapose! h; rw [coeff_piece, bump_zero (by linarith), mul_zero]
  refine ⟨fun n hn h => ?_, fun m hm => near (mem_support_iff.1 (support_smul hm)), fun m => ?_⟩
  · obtain ⟨m, hm, hn⟩ := (mem_vars_iff_mem_support n).1 hn
    exact mem_support_iff.1 (support_smul hm) (by rw [coeff_piece, term_eq_zero hn (zero n h), zero_mul])
  · rw [coeff_smul]
    by_cases h : (piece a y).coeff m = 0
    · simp [h]
    have : ‖term (shift a c) m‖ ≤ 1 := by
      rw [term, Finsupp.prod, norm_prod]
      refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun n _ => ?_).trans Finset.prod_const_one.le
      grw [norm_div, norm_pow, le n]; simpa using Nat.cast_inv_le_one _
    grw [coeff_piece, norm_smul, norm_mul, norm_bump_le, norm_inv, Complex.norm_of_nonneg (Real.exp_pos _).le, ← near h]
    simpa [term_shift, Complex.norm_exp, Real.exp_neg, mul_comm] using this

variable [IsImaginaryQuadratic k]

theorem gauss_normal_mul_piece {b : Poly k} (h : ∀ m ∈ b.support, |monomialDegree m - y| ≤ 1 / 4) :
    gauss (normal b * piece a y) = eval (fun n => (n.2 : ℕ) * a (conjPower n)) b := by
  classical
  rw [b.as_sum]
  simp only [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  replace h := h m hm
  clear hm
  generalize b.coeff m = c
  obtain ⟨s, rfl⟩ := Multiset.toFinsupp.surjective m
  induction s using Multiset.induction generalizing y with
  | empty => simp [piece_eq_one a y (by simpa using h)]
  | cons n s ih =>
    rw [← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton] at h ⊢
    rw [map_add, monomialDegree_single] at h
    rw [monomial_single_add, pow_one, gauss_normal_X_mul, pderiv_piece, mul_left_comm, gauss_C_mul, deg_conjPower,
      ih _ (by convert h using 2; ring), eval_mul, eval_X, mul_assoc]

end AutomorphicGLn.Converse.Average
