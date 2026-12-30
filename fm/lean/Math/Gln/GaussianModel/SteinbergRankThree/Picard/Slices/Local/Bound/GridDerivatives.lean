import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Local.Defs
import Mathlib.LinearAlgebra.Lagrange

namespace SteinbergRankThree.Picard.Local.Bound
open Filter Finset MvPolynomial

variable {σ : Type}

def fact (m : σ →₀ ℕ) : ℝ := m.prod fun _ k => k.factorial

theorem fact_pos (m : σ →₀ ℕ) : 0 < fact m := prod_pos fun _ _ => by positivity

theorem jet_monomial (s : ℝ) (Q : MvPolynomial σ ℝ) (m c) : jet s Q (monomial m c) = c * (s ^ m.degree * fact m * Q.coeff m) := by
  have : monomial m c = c • basisMonomials σ ℝ m := by simp [smul_monomial]
  rw [this, map_smul, jet, Module.Basis.constr_basis]; rfl

theorem exists_weights (n k : ℕ) : ∃ w : Fin (n + 1) → ℝ, ∀ e ≤ n, ∑ i, w i * (i : ℝ) ^ e = if k = e then 1 else 0 := by
  refine ⟨fun i => (Lagrange.basis univ (fun i : Fin (n + 1) => (i : ℝ)) i).coeff k, fun e l => ?_⟩
  have := Lagrange.eq_interpolate (s := univ) (v := fun i : Fin (n + 1) => (i : ℝ)) (f := .X ^ e) (fun a _ b _ h => Fin.ext (by simpa using h))
    (by rw [Polynomial.degree_X_pow, Nat.cast_lt]; simpa using l)
  simpa [mul_comm, -map_pow] using congr(($this).coeff k).symm

theorem exists_grid (n k : ℕ) {δ : ℝ} (pos : 0 < δ) : ∃ K, ∀ᶠ s : ℝ in atTop, ∃ (w : Fin (n + 1) → ℝ) (x : Fin (n + 1) → ℕ),
    (∀ i, |w i| ≤ K ∧ x i ≤ s * δ) ∧ ∀ e ≤ n, ∑ i, w i * (x i : ℝ) ^ e = if k = e then s ^ k else 0 := by
  obtain ⟨w, hw⟩ := exists_weights n k
  have c : 0 < δ / (n + 1) := by positivity
  refine ⟨(2 / (δ / (n + 1))) ^ k * ‖w‖, ?_⟩
  filter_upwards [(tendsto_id.atTop_mul_const c).eventually_ge_atTop 1, eventually_gt_atTop 0] with s (l : 1 ≤ s * _) s0
  have h1 : (1 : ℝ) ≤ ⌊s * (δ / (n + 1))⌋₊ := by simpa using l
  have h2 := Nat.floor_le (zero_le_one.trans l)
  have h3 := Nat.lt_floor_add_one (s * (δ / (n + 1)))
  generalize ⌊s * (δ / (n + 1))⌋₊ = h at *
  refine ⟨fun i => (s / h) ^ k * w i, fun i => h * i, fun i => ⟨?_, ?_⟩, fun e l => ?_⟩
  · rw [abs_mul, abs_of_nonneg (by positivity)]
    gcongr ?_ ^ _ * ?_
    · rw [div_le_div_iff₀ (by linarith) c]; linarith
    · exact norm_le_pi_norm w i
  · have : (i : ℝ) ≤ n + 1 := mod_cast i.2.le
    push_cast; grw [h2, this]; field_simp; rfl
  · have : ∑ i : Fin (n + 1), (s / h) ^ k * w i * ((h * i : ℕ) : ℝ) ^ e = (s / h) ^ k * h ^ e * ∑ i, w i * (i : ℝ) ^ e := by
      rw [mul_sum]; congr! 1; push_cast; ring
    rw [this, hw e l]
    split_ifs with q
    · rw [q, ← mul_pow, div_mul_cancel₀ _ (by linarith), mul_one]
    · simp

def Controls (n : σ → ℕ) (δ : σ → ℝ) (g : MvPolynomial σ ℝ) (K : ℝ) : Prop := ∀ᶠ s : ℝ in atTop, ∀ k (Q : Fin k → MvPolynomial σ ℝ) M,
  (∀ i j, (Q i).degreeOf j ≤ n j) → (∀ a : σ → ℕ, (∀ j, a j ≤ s * δ j) → ∑ i, |eval (fun j => (a j : ℝ)) (Q i)| ≤ M) → ∑ i, |jet s (Q i) g| ≤ K * M

variable (n : σ → ℕ) {δ : σ → ℝ} (nonneg : ∀ j, 0 ≤ δ j)
include nonneg

theorem controls_monomial {m : σ →₀ ℕ} (pos : ∀ j ∈ m.support, 0 < δ j) (c) : ∃ K, Controls n δ (monomial m c) K := by
  classical
  choose K h using fun j : m.support => exists_grid (n j) (m j) (pos j j.2)
  refine ⟨|c * fact m| * ∑ _ : ∀ j : m.support, Fin (n j + 1), ∏ j, K j, ?_⟩
  filter_upwards [eventually_all.2 h, eventually_ge_atTop 0] with s h s0 k Q M deg le
  choose w x b e using h
  let a (z : ∀ j : m.support, Fin (n j + 1)) (j : σ) : ℕ := if h : j ∈ m.support then x ⟨j, h⟩ (z ⟨j, h⟩) else 0
  have one (d : σ →₀ ℕ) (l : ∀ j, d j ≤ n j) :
      ∑ z : ∀ j : m.support, Fin (n j + 1), (∏ j, w j (z j)) * d.prod (fun j k => (a z j : ℝ) ^ k) = if m = d then s ^ m.degree else 0 := by
    by_cases sub : d.support ⊆ m.support
    · simp only [d.prod_of_support_subset sub _ fun _ _ => pow_zero _, ← prod_coe_sort m.support, ← prod_mul_distrib, a, coe_mem, dite_true]
      rw [← Fintype.prod_sum fun j i => w j i * (x j i : ℝ) ^ d j]
      simp only [fun j : m.support => e j _ (l j), Fintype.prod_ite_zero, prod_pow_eq_pow_sum, sum_coe_sort]
      refine if_congr ⟨fun q => Finsupp.ext fun j => ?_, fun q => by simp [q]⟩ rfl rfl
      by_cases mem : j ∈ m.support
      · exact q ⟨j, mem⟩
      · rw [Finsupp.notMem_support_iff.1 mem, Finsupp.notMem_support_iff.1 (mt (sub ·) mem)]
    · obtain ⟨j, p, q⟩ := not_subset.1 sub
      rw [ite_eq_right (by grind)]
      exact sum_eq_zero fun z _ => mul_eq_zero_of_right _ (prod_eq_zero p (by simp only [a, dite_eq_right q]; simpa using p))
  have key i : s ^ m.degree * (Q i).coeff m = ∑ z : ∀ j : m.support, Fin (n j + 1), (∏ j, w j (z j)) * eval (fun j => (a z j : ℝ)) (Q i) := by
    simp only [eval_eq, mul_sum]
    rw [sum_comm]
    simp only [mul_left_comm (∏ j, w j _), ← mul_sum]
    simp only [Finsupp.prod] at one
    rw [sum_congr rfl fun d hd => congrArg ((Q i).coeff d * ·) (one d fun j => degreeOf_le_iff.1 (deg i j) d hd)]
    simp +contextual [mul_comm]
  have form i : jet s (Q i) (monomial m c) = c * fact m * (s ^ m.degree * (Q i).coeff m) := by rw [jet_monomial]; ring
  simp only [form, abs_mul (c * fact m), ← mul_sum, mul_assoc |_|, key]
  gcongr
  grw [sum_le_sum fun i _ => abs_sum_le_sum_abs .., sum_comm, sum_mul]
  gcongr with z
  simp only [abs_mul, ← mul_sum, abs_prod]
  refine mul_le_mul_of_nonneg (by gcongr; exact (b _ _).1) (le _ fun j => ?_) (by positivity) (le_trans (by positivity) (le 0 fun j => ?_))
  · unfold a; split_ifs
    exacts [(b _ _).2, by simpa using mul_nonneg s0 (nonneg j)]
  · simpa using mul_nonneg s0 (nonneg j)

theorem exists_controls {g : MvPolynomial σ ℝ} (pos : ∀ j ∈ g.vars, 0 < δ j) : ∃ K, Controls n δ g K := by
  rw [g.as_sum]
  refine sum_induction _ (∃ K, Controls n δ · K) (fun f g ⟨K, h⟩ ⟨K', h'⟩ => ⟨K + K', ?_⟩) ⟨0, by simp [Controls]⟩ fun m hm =>
    controls_monomial n nonneg (fun j hj => pos j ((mem_vars_iff_mem_support j).2 ⟨m, hm, hj⟩)) _
  filter_upwards [h, h'] with s h h' k Q M deg le
  grw [add_mul, ← h k Q M deg le, ← h' k Q M deg le, ← sum_add_distrib]
  exact sum_le_sum fun i _ => map_add (jet s (Q i)) f g ▸ abs_add_le ..

end SteinbergRankThree.Picard.Local.Bound
