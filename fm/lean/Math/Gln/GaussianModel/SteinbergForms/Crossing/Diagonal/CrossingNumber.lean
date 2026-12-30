import Gln.GaussianModel.SteinbergForms.Lifting.Functionals.Main

noncomputable section
namespace SteinbergForms.Crossing.Diagonal
open Finset Polynomial Lifting Nets

variable {n j : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

theorem sum_slope {p : ℝ[X]} (h : p.natDegree < n) (j) : ∑ a ∈ range n, Lifting.slope n j a * p.eval (a : ℝ) = j.factorial * p.coeff j := by
  conv_rhs => rw [Lagrange.eq_interpolate (f := p) (s := range n) (v := Nat.cast) Nat.cast_injective.injOn (degree_le_natDegree.trans_lt (by simpa))]
  simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul, mul_sum, Lifting.slope]; congr! 1; ring

def slopes (n j k : ℕ) : ℝ[X] := ∑ a ∈ range n, Lifting.slope n j a • X ^ (k * a)

theorem dvd_slopes (n j k : ℕ) : (1 - X) ^ n ∣ slopes n j k - (k : ℝ) ^ j • slopes n j 1 := by
  rw [← neg_sub X, neg_pow, (isUnit_one.neg.pow n).mul_left_dvd, ← C_1, X_sub_C_pow_dvd_iff, X_pow_dvd_iff]
  intro i l
  have e (k : ℕ) : ((slopes n j k).comp (X + C 1)).coeff i = j.factorial * ((descPochhammer ℝ i).coeff j * k ^ j) / i.factorial := by
    rw [← comp_C_mul_X_coeff, ← sum_slope (n := n) (natDegree_comp_le.trans_lt (by grw [natDegree_C_mul_le]; simpa)), sum_div]
    simp only [slopes, Polynomial.sum_comp, finsetSum_coeff, smul_comp, X_pow_comp, coeff_smul, C_1, coeff_X_add_one_pow]
    simp [Nat.cast_choose_eq_descPochhammer_div, mul_div_assoc]
  rw [sub_comp, coeff_sub, smul_comp, coeff_smul, e, e]; simp; ring

variable (κ) in
def shift : AddMonoidAlgebra ℝ (κ → ℕ) →ₐ[ℝ] Module.End ℝ ((κ → ℕ) → ℝ) := AddMonoidAlgebra.lift _ _ _
  ⟨⟨fun a => LinearMap.funLeft ℝ ℝ (· + a.toAdd), by ext; simp⟩, fun _ _ => by ext; simp [add_assoc]⟩

def along (k : κ) : ℝ[X] →ₐ[ℝ] AddMonoidAlgebra ℝ (κ → ℕ) := aeval (.single (Pi.single k 1) 1)

omit [Fintype κ] in
theorem shift_along (k : κ) (j : ℕ) (f a) : shift κ (along k (X ^ j)) f a = f (a + Pi.single k j) := by
  rw [along, aeval_X_pow, AddMonoidAlgebra.single_pow, ← Pi.single_smul]; simp [shift]

variable (κ n) in
def small : Ideal (AddMonoidAlgebra ℝ (κ → ℕ)) := .span (.range fun k => along k ((1 - X) ^ n))

open CategoryTheory RamanujanBound in
theorem exists_small {p} (h : p ∈ small n κ) : ∃ W : ℕ, ∀ (A : Nets κ n) (C : LenCat ℚ) (N : A.Mod C), |shift κ p (len <| N.obj ·) 0| ≤ W * A.defect W N := by
  let P (p) := ∃ W : ℕ, ∀ (A : Nets κ n) (C : LenCat ℚ) (N : A.Mod C), |shift κ p (len <| N.obj ·) 0| ≤ W * A.defect W N
  have zero : P 0 := ⟨0, by simp⟩
  have add (p q) : P p → P q → P (p + q) := fun ⟨V, a⟩ ⟨W, b⟩ => ⟨V + W, fun A C N => by
    grw [map_add, LinearMap.add_apply, Pi.add_apply, abs_add_le, a, b, Nat.cast_add, add_mul]
    gcongr <;> exact A.defect_mono N (by simp)⟩
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 h
  refine sum_induction _ P add zero fun k _ => ?_
  induction c k using AddMonoidAlgebra.induction_linear with
  | zero => simpa
  | add p q a b => exact add_mul p q _ ▸ add _ _ a b
  | single a r =>
    obtain ⟨W, m⟩ := exists_window a
    refine ⟨⌈|r|⌉₊ + W, fun A C N => ?_⟩
    have e : (1 - X : ℝ[X]) ^ n = ∑ j ∈ range (n + 1), ((-1) ^ j * n.choose j : ℝ) • X ^ j := by
      rw [sub_eq_neg_add, add_pow]; congr! 1; rw [neg_pow]; simp [smul_eq_C_mul]; ring
    have s (f) : shift κ (.single a r) f 0 = r * f a := by simp [shift]
    simp only [map_mul, Module.End.mul_apply, s, e, map_sum, map_smul, LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply, shift_along, smul_eq_mul]
    simp only [mul_left_comm _ r, ← mul_sum, abs_mul, mul_assoc]
    exact mul_le_mul ((Nat.le_ceil _).trans (by simp)) (((N.abs_alt_le (A.isChain a k)).trans (A.homology_le_defect N m k)).trans (A.defect_mono N (by simp)))
      (abs_nonneg _) (by positivity)

variable [NeZero n]

theorem betaSides_bool (q : Bool → ℕ) [∀ i, NeZero (q i)] (φ) :
    Scheme.betaSides n q (fun _ => true) φ = beta n (q true) fun a => beta n (q false) fun b => φ (inc true a + inc false b) := by
  rw [Scheme.betaSides, ite_eq_left fun _ => rfl, piForm_split (f := fun _ : Unit => false) (g := fun _ : Unit => true) _ _ _ (by decide)]
  simp only [fun i => (piForm_unique (ι := Unit) (fun _ => Scheme.width n (q i)) (fun _ => beta n (q i)) · (Scheme.beta_mem n (q i))), pi.push_inc]

theorem exists_scaled (q : Bool → ℕ) [∀ i, NeZero (q i)] (k : ℕ) (s) : ∃ p ∈ small n (Bool × Fin 2), ∀ f,
    Scheme.betaSides n q s (fun a => f (k • a)) - k ^ (2 * (n - 1)) * Scheme.betaSides n q s f = shift _ p f 0 := by
  by_cases h : ∀ i, s i; swap; exact ⟨0, zero_mem _, fun _ => by simp only [Scheme.betaSides, h]; simp⟩
  obtain rfl : s = fun _ => true := funext h
  let β (c : Bool) (k : ℕ) := ∑ j ∈ range n, (-q c : ℝ) ^ j • (along (c, (0 : Fin 2)) (slopes n j k) * along (c, 1) (slopes n (n - 1 - j) k))
  let π := Ideal.Quotient.mkₐ ℝ (small n (Bool × Fin 2))
  have one (i j) : π (along i (slopes n j k)) = (k : ℝ) ^ j • π (along i (slopes n j 1)) := by
    rw [← map_smul, ← map_smul]
    exact Ideal.Quotient.eq.2 (map_sub (along i) .. ▸ Ideal.mem_of_dvd _ (_root_.map_dvd _ (dvd_slopes n j k)) (Ideal.subset_span ⟨i, rfl⟩))
  have two (c) : π (β c k) = (k : ℝ) ^ (n - 1) • π (β c 1) := by
    simp only [β, map_sum, map_smul, map_mul, one, smul_sum, smul_mul_smul, ← pow_add]
    exact sum_congr rfl fun j m => by rw [smul_comm, Nat.add_sub_of_le (Nat.le_sub_one_of_lt (mem_range.1 m))]
  have act (c k f x) : shift _ (β c k) f x = beta n (q c) fun a => f (x + k • inc c a) := by
    have e (a b : ℕ) : k • inc c ![a, b] = Pi.single (c, 0) (k * a) + Pi.single (c, 1) (k * b) := by
      ext ⟨d, i⟩; fin_cases i <;> simp [inc_apply, Pi.single_apply]
    simp only [β, beta, slopes, sum_mul_sum, smul_mul_smul, smul_sum, map_sum, map_smul, map_mul, Module.End.mul_apply, LinearMap.sum_apply, Finset.sum_apply,
      LinearMap.smul_apply, Pi.smul_apply, shift_along, smul_eq_mul, LinearMap.proj_apply, e, add_assoc, mul_assoc]
  refine ⟨β true k * β false k - (k : ℝ) ^ (2 * (n - 1)) • (β true 1 * β false 1), Ideal.Quotient.eq.1 (show π _ = π _ from ?_), fun f => ?_⟩
  · rw [map_mul, two, two, map_smul, map_mul, smul_mul_smul, two_mul, pow_add]
  simp only [betaSides_bool, map_sub, map_smul, map_mul, LinearMap.sub_apply, Pi.sub_apply, LinearMap.smul_apply, Pi.smul_apply, Module.End.mul_apply, act, zero_add,
    one_smul, smul_add, smul_eq_mul]

theorem beta_pow (q : ℕ) (f g : ℕ → ℝ) : beta n q (fun a => f (a 0) * g (a 1)) =
    ∑ j ∈ range n, (-q : ℝ) ^ j * ((∑ a ∈ range n, Lifting.slope n j a * f a) * ∑ a ∈ range n, Lifting.slope n (n - 1 - j) a * g a) := by
  simp only [beta, sum_mul_sum, LinearMap.sum_apply]; simp only [mul_sum]; congr! 3; simp; ring

theorem beta_beta (m q r : ℕ) : (beta (m + 1) q fun a => beta (m + 1) r fun b => ∏ k, (a k + b k : ℝ) ^ m) =
    (-1) ^ m * m.factorial ^ 2 * ∑ j ∈ range (m + 1), (q : ℝ) ^ j * r ^ (m - j) := by
  have one (j) (x : ℝ) : ∑ b ∈ range (m + 1), Lifting.slope (m + 1) j b * (x + b) ^ m = j.factorial * (x ^ (m - j) * m.choose j) := by
    rw [← coeff_X_add_C_pow]; rw [← sum_slope (n := m + 1) (by simp)]; simp [add_comm x]
  have two (j i) (l : i ≤ m) : ∑ a ∈ range (m + 1), Lifting.slope (m + 1) j a * (a : ℝ) ^ i = if j = i then (j.factorial : ℝ) else 0 := by
    simpa using sum_slope (p := X ^ i) (n := m + 1) (by simpa) j
  have e : (fun a : Fin 2 → ℕ => beta (m + 1) r fun b => ∏ k, (a k + b k : ℝ) ^ m) = ∑ j ∈ range (m + 1),
      ((-r : ℝ) ^ j * (j.factorial * m.choose j) * ((m - j).factorial * m.choose (m - j))) • fun a => (a 0 : ℝ) ^ (m - j) * (a 1 : ℝ) ^ (m - (m - j)) := by
    ext a
    simp only [Fin.prod_univ_two, beta_pow r (fun b => (a 0 + b : ℝ) ^ m) fun b => (a 1 + b : ℝ) ^ m, one, Finset.sum_apply]
    congr! 1; simp; ring
  rw [e, map_sum, ← sum_range_reflect, mul_sum]
  refine sum_congr rfl fun j h => ?_
  have l := mem_range_succ_iff.1 h
  rw [map_smul, beta_pow q (fun a => (a : ℝ) ^ _) fun a => (a : ℝ) ^ _]
  simp only [two _ _ (Nat.sub_le ..)]
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self l, ite_mul, mul_ite, zero_mul, mul_zero]
  rw [sum_eq_single_of_mem j h (by simp +contextual), ite_eq_left rfl, ite_eq_left rfl, Nat.choose_symm l, ← Nat.choose_mul_factorial_mul_factorial l,
    ← pow_mul_pow_sub (-1) l, neg_pow (r : ℝ), neg_pow (q : ℝ)]
  push_cast; ring

end SteinbergForms.Crossing.Diagonal
