import Gln.PadicHodgeTheory.DeRham.LocallyAnalytic.PadicLogarithm
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section

namespace DeRhamLocal.AnalyticAux

open Filter Topology Finset

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

section Alg
variable {A : Type} [CommRing A] [Algebra ℚ_[p] A]

variable (p) in
def bn (x : A) (i : ℕ) : A := (i.factorial : ℚ_[p])⁻¹ • ∏ l ∈ range i, (x - l)

theorem binomial_zero_right (x : A) : bn p x 0 = 1 := by simp [bn]

theorem binomial_one_right (x : A) : bn p x 1 = x := by simp [bn]

theorem binomial_succ_eq_smul_sub_mul (x : A) (i : ℕ) : bn p x (i + 1) = ((i : ℚ_[p]) + 1)⁻¹ • ((x - i) * bn p x i) := by
  simp only [bn, prod_range_succ, Nat.factorial_succ, mul_smul_comm, smul_smul]
  push_cast
  rw [mul_inv, mul_comm (x - i)]

theorem binomial_add_one_succ_eq_smul (x : A) (i : ℕ) : bn p (x + 1) (i + 1) = ((i : ℚ_[p]) + 1)⁻¹ • ((x + 1) * bn p x i) := by
  simp only [bn, prod_range_succ', Nat.factorial_succ, mul_smul_comm, smul_smul]
  push_cast
  rw [mul_inv, mul_comm (x + 1)]
  simp

theorem binomial_pascal_rule (x : A) (i : ℕ) : bn p (x + 1) (i + 1) = bn p x (i + 1) + bn p x i := by
  have h : ((i : ℚ_[p]) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
  have e : (x + 1) * bn p x i = (x - i) * bn p x i + ((i : ℚ_[p]) + 1) • bn p x i := by
    rw [Algebra.smul_def]; simp; ring
  rw [binomial_add_one_succ_eq_smul, binomial_succ_eq_smul_sub_mul, e, smul_add, smul_smul, inv_mul_cancel₀ h, one_smul]

theorem choose_smul_binomial (x : A) (j m : ℕ) :
    ((j + m).choose j : ℚ_[p]) • bn p x (j + m) = bn p x j * bn p (x - j) m := by
  simp only [bn, prod_range_add, smul_smul, smul_mul_smul_comm]
  congr 1
  · have h := Nat.add_choose_mul_factorial_mul_factorial m j
    rw [add_comm m j] at h
    have h1 : (j.factorial : ℚ_[p]) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    have h2 : (m.factorial : ℚ_[p]) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    have h3 : ((j + m).choose j : ℚ_[p]) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Nat.le_add_right j m)).ne'
    rw [← h]; push_cast; field_simp
  · congr 1
    refine prod_congr rfl fun l _ => ?_
    push_cast; ring

end Alg

theorem norm_inv_factorial (i : ℕ) : ‖((i.factorial : ℚ_[p]))⁻¹‖ ≤ (p : ℝ) ^ i := by
  have h1 : (i.factorial : ℚ_[p]) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  rw [norm_inv, Padic.norm_eq_zpow_neg_valuation h1, Padic.valuation_natCast, zpow_neg, inv_inv, zpow_natCast]
  exact pow_le_pow_right₀ hp (padicValNat_factorial_le p i)

variable {A : Type} [NormedCommRing A] [NormedAlgebra ℚ_[p] A] [NormOneClass A] [IsUltrametricDist A]

omit [NormedAlgebra ℚ_[p] A] in
theorem norm_sub_nat {x : A} {M : ℝ} (one : 1 ≤ M) (h : ‖x‖ ≤ M) (l : ℕ) : ‖x - l‖ ≤ M := by
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h ?_)
  rw [norm_neg]
  exact (IsUltrametricDist.norm_natCast_le_one A l).trans one

theorem norm_binomial_le₂ {x : A} {M : ℝ} (one : 1 ≤ M) (h : ‖x‖ ≤ M) (i : ℕ) : ‖bn p x i‖ ≤ (p * M) ^ i := by
  rw [bn, norm_smul, mul_pow]
  refine mul_le_mul (norm_inv_factorial i) ?_ (norm_nonneg _) (by positivity)
  refine (Finset.norm_prod_le _ _).trans ?_
  calc _ ≤ ∏ _l ∈ range i, M := prod_le_prod₀ (fun _ _ => norm_nonneg _) fun l _ => norm_sub_nat one h l
    _ = _ := by simp

theorem norm_term_le {N : A} {M : ℝ} (one : 1 ≤ M) (h : ‖N‖ ≤ M) (x : ℚ_[p]) (i : ℕ) :
    ‖x ^ i • bn p N i‖ ≤ (p * M * ‖x‖) ^ i := by
  rw [norm_smul, norm_pow, mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_binomial_le₂ one h i) (by positivity)

def F (N : A) (x : ℚ_[p]) : A := ∑' i, x ^ i • bn p N i

variable [CompleteSpace A]

theorem summable_F {N : A} {M : ℝ} (one : 1 ≤ M) (h : ‖N‖ ≤ M) {x : ℚ_[p]} (hx : p * M * ‖x‖ < 1) :
    Summable fun i => x ^ i • bn p N i :=
  Summable.of_norm_bounded (summable_geometric_of_lt_one (by positivity) hx) (norm_term_le one h x)

theorem F_pascal {N : A} {M : ℝ} (one : 1 ≤ M) (h : ‖N‖ ≤ M) {x : ℚ_[p]} (hx : p * M * ‖x‖ < 1) :
    F N x = (1 + x) • F (N - 1) x := by
  have h' : ‖N - 1‖ ≤ M := by simpa using norm_sub_nat one h 1
  have s := summable_F one h hx
  have s' := summable_F one h' hx
  have s'' := (summable_nat_add_iff 1).2 s'
  have e : ∀ i, x ^ (i + 1) • bn p N (i + 1) =
      x ^ (i + 1) • bn p (N - 1) (i + 1) + x • (x ^ i • bn p (N - 1) i) := fun i => by
    have := binomial_pascal_rule (p := p) (N - 1) i
    rw [sub_add_cancel] at this
    rw [this, smul_add, smul_smul, ← pow_succ']
  rw [add_smul, one_smul, F, s.tsum_eq_zero_add]
  simp only [e]
  rw [s''.tsum_add (s'.const_smul x), s'.tsum_const_smul]
  conv_rhs => rw [F]; lhs; rw [s'.tsum_eq_zero_add]
  simp only [binomial_zero_right, add_assoc]

theorem F_shift {N : A} {M : ℝ} (one : 1 ≤ M) (h : ‖N‖ ≤ M) {x : ℚ_[p]} (hx : p * M * ‖x‖ < 1) (j : ℕ) :
    F N x = (1 + x) ^ j • F (N - j) x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ih, F_pascal one (norm_sub_nat one h j) hx, smul_smul, ← pow_succ]
    push_cast; rw [sub_sub]

theorem F_add {N : A} {M : ℝ} (one : 1 ≤ M) (h : ‖N‖ ≤ M) {s y : ℚ_[p]} (hs : p * M * ‖s‖ < 1)
    (hy : p * M * ‖y‖ < 1) : F N (s + y) = ∑' j, (s ^ j • bn p N j) * F (N - j) y := by
  let T : ℕ × ℕ → A := fun z => (s ^ z.1 • bn p N z.1) * (y ^ z.2 • bn p (N - z.1) z.2)
  have hT : Summable T := by
    have g := (summable_geometric_of_lt_one (by positivity) hs).mul_of_nonneg
      (summable_geometric_of_lt_one (by positivity) hy) (fun _ => by positivity) (fun _ => by positivity)
    refine Summable.of_norm_bounded g fun z => (norm_mul_le _ _).trans ?_
    exact mul_le_mul (norm_term_le one h _ _) (norm_term_le one (norm_sub_nat one h _) _ _) (norm_nonneg _)
      (by positivity)
  have e1 : ∑' z, T z = ∑' j, (s ^ j • bn p N j) * F (N - j) y := by
    rw [hT.tsum_prod]
    refine tsum_congr fun j => ?_
    simp only [T, F]
    exact (summable_F one (norm_sub_nat one h j) hy).tsum_mul_left (s ^ j • bn p N j)
  rw [← e1, ← HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq T, F]
  refine Eq.trans ?_ (HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.2 hT).tsum_sigma.symm
  refine tsum_congr fun n => ?_
  rw [tsum_fintype, (Commute.all s y).add_pow', sum_smul, ← sum_coe_sort]
  refine sum_congr rfl fun ⟨⟨j, m⟩, hz⟩ _ => ?_
  have hz' : j + m = n := by simpa using hz
  subst hz'
  simp only [T, Function.comp, HasAntidiagonal.sigmaAntidiagonalEquivProd_apply, smul_mul_smul_comm,
    ← choose_smul_binomial, smul_smul, nsmul_eq_mul]
  rw [mul_comm]

theorem F_mul {N : A} {M : ℝ} (one : 1 ≤ M) (h : ‖N‖ ≤ M) {x y : ℚ_[p]} (hx : p * M * ‖x‖ < 1)
    (hy : p * M * ‖y‖ < 1) : F N ((1 + x) * (1 + y) - 1) = F N x * F N y := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hy1 : ‖y‖ ≤ 1 := by
    have : 1 ≤ p * M := one_le_mul_of_one_le_of_one_le hp one
    nlinarith [norm_nonneg y]
  have h1 : ‖1 + y‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simp) hy1)
  have hs : p * M * ‖x * (1 + y)‖ < 1 := by
    refine lt_of_le_of_lt ?_ hx
    gcongr
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) h1
  rw [show (1 + x) * (1 + y) - 1 = x * (1 + y) + y by ring, F_add one h hs hy]
  conv_rhs => rw [F, ← (summable_F one h hx).tsum_mul_right]
  refine tsum_congr fun j => ?_
  rw [F_shift one h hy j, mul_pow]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [mul_comm (x ^ j)]

end DeRhamLocal.AnalyticAux
