import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Tactic

namespace FormsAsCovers.Summit.Products.First

open Polynomial Finset Filter Topology

variable {ε : ℝ}

theorem exists_interpolation (D : ℕ) : ∃ L : ℕ → ℝ[X], (∀ i ∈ range (D + 1), (L i).natDegree ≤ D) ∧
    ∀ p : ℝ[X], p.natDegree ≤ D → ∑ i ∈ range (D + 1), C (p.eval (i + 1 : ℝ)) * L i = p := by
  have inj : Set.InjOn (fun i : ℕ => (i + 1 : ℝ)) (range (D + 1)) := fun _ _ _ _ => by simp
  exact ⟨Lagrange.basis _ _, fun i m => by simp [Lagrange.natDegree_basis inj m], fun p l =>
    (Lagrange.eq_interpolate inj (degree_le_natDegree.trans_lt (by rw [card_range]; exact_mod_cast Nat.lt_succ_of_le l))).symm⟩

theorem exists_coeff_le (D e k : ℕ) : ∃ K ≥ 0, ∀ ⦃p : ℝ[X]⦄ ⦃δ : ℝ⦄, p.natDegree ≤ D → 0 ≤ δ → (∀ b : ℚ≥0, 0 < b → |p.eval (b : ℝ)| ≤ b ^ e + δ) →
    ∀ s : ℚ≥0, 0 < s → |p.coeff k| ≤ K * ((s ^ e + δ) / s ^ k) := by
  obtain ⟨L, -, h⟩ := exists_interpolation D
  refine ⟨∑ i ∈ range (D + 1), (i + 1) ^ e * |(L i).coeff k|, by positivity, fun p δ l z bound s q => ?_⟩
  have t : (0 : ℝ) < s := mod_cast q
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), ← abs_of_pos (pow_pos t k), ← abs_mul, ← comp_C_mul_X_coeff,
    ← h (p.comp _) (by rwa [natDegree_comp, natDegree_C_mul_X _ t.ne', mul_one]), finsetSum_coeff, sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  rw [coeff_C_mul, abs_mul, mul_right_comm]; gcongr
  have := bound (s * (i + 1)) (by positivity)
  simp only [eval_comp, eval_mul, eval_C, eval_X]; push_cast at this; rw [mul_pow] at this
  nlinarith [one_le_pow₀ (n := e) (show (1 : ℝ) ≤ i + 1 by simp)]

theorem natDegree_le_of_bound {p : ℝ[X]} {e : ℕ} {C δ : ℝ} (h : ∀ b : ℚ≥0, 0 < b → |p.eval (b : ℝ)| ≤ C * (b ^ e + δ)) : p.natDegree ≤ e := by
  by_contra! l
  obtain ⟨n, a, b⟩ := ((((abs_div_tendsto_atTop_atTop_of_degree_gt p (X ^ e) (degree_lt_degree (by simpa)) (by simp)).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop
    (C + |C * δ|)).and (eventually_ge_atTop 1)).exists
  have one : (1 : ℝ) ≤ n ^ e := one_le_pow₀ (mod_cast b)
  rw [Function.comp, eval_pow, eval_X, abs_div, abs_of_pos (one_pos.trans_le one), lt_div_iff₀ (by positivity)] at a
  have := h n (mod_cast b); push_cast at this
  nlinarith [le_abs_self (C * δ), abs_nonneg (C * δ)]

theorem eventually_power (D e : ℕ) (B : ℝ) (pos : 0 < ε) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ ⦃p : ℝ[X]⦄, p.natDegree ≤ D → (∀ b : ℚ≥0, 0 < b → |p.eval (b : ℝ)| ≤ b ^ e + δ) →
    ∀ b, |b| ≤ B → |p.eval b - p.coeff e * b ^ e| ≤ ε := by
  obtain ⟨η, z, hη⟩ := exists_pos_mul_lt pos (∑ k ∈ (range (D + e + 1)).erase e, B ^ k)
  have each k (n : k ≠ e) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ ⦃p : ℝ[X]⦄, p.natDegree ≤ D → (∀ b : ℚ≥0, 0 < b → |p.eval (b : ℝ)| ≤ b ^ e + δ) → |p.coeff k| ≤ η := by
    obtain ⟨K, q, h⟩ := exists_coeff_le D e k
    obtain ⟨m, a, b⟩ := (((tendsto_const_div_atTop_nhds_zero_nat K).eventually_lt_const z).and (eventually_ge_atTop 1)).exists
    have key {i j : ℕ} (l : i < j) : K * ((m : ℝ) ^ i / m ^ j) < η := lt_of_le_of_lt (calc
      _ ≤ K * ((m : ℝ) ^ i / m ^ (i + 1)) := by gcongr; exacts [mod_cast b, l]
      _ = _ := by field_simp; ring) a
    obtain ⟨s, t, small⟩ : ∃ s : ℚ≥0, 0 < s ∧ K * ((s ^ e + 0) / s ^ k) < η := n.lt_or_gt.elim
      (fun l => ⟨(m : ℚ≥0)⁻¹, by positivity, by simpa [inv_mul_eq_div] using key l⟩) fun l => ⟨m, by positivity, by simpa using key l⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((((tendsto_id.const_add _).div_const _).const_mul K).eventually_le_const small)] with δ x y p l bound
    exact (h l (le_of_lt x) bound s t).trans y
  filter_upwards [(eventually_all_finset ((range (D + e + 1)).erase e)).2 fun k m => each k (ne_of_mem_erase m)] with δ h p l bound b le
  rw [eval_eq_sum_range' (n := D + e + 1) (by omega), ← sum_erase_eq_sub (f := fun k => p.coeff k * b ^ k) (mem_range.2 (by omega))]
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ hη.le)
  rw [sum_mul]; gcongr with k m
  rw [abs_mul, abs_pow, mul_comm]
  exact mul_le_mul (by gcongr) (h k m l bound) (abs_nonneg _) (pow_nonneg ((abs_nonneg _).trans le) _)

theorem eventually_multiple (D e : ℕ) (K : ℝ) (R : ℚ≥0) (pos : 0 < ε) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ ⦃f : ℚ≥0 → ℝ⦄, (∃ p : ℝ[X], p.natDegree ≤ D ∧ ∀ b, 0 < b → f b = p.eval ↑b) →
    (∀ b, 0 < b → |f b| ≤ K * (b ^ e + δ)) → ∃ c, ∀ b ∈ Set.Ioc 0 R, |f b - c * b ^ e| ≤ ε := by
  obtain ⟨m, z, big⟩ : ∃ m > 0, K ≤ m := ⟨K ⊔ 1, by positivity, le_sup_left⟩
  filter_upwards [self_mem_nhdsWithin, eventually_power D e R (div_pos pos z)] with δ (q : 0 < δ) h f ⟨p, deg, val⟩ bound
  refine ⟨p.coeff e, fun b i => ?_⟩
  have := h (p := C m⁻¹ * p) ((natDegree_C_mul_le ..).trans deg) (fun b x => by
    rw [eval_C_mul, abs_mul, abs_inv, abs_of_pos z, inv_mul_le_iff₀ z, ← val b x]
    exact (bound b x).trans (mul_le_mul_of_nonneg_right big (by positivity))) b ((abs_of_nonneg b.cast_nonneg).trans_le (NNRat.cast_le.2 i.2))
  rw [eval_C_mul, coeff_C_mul, mul_assoc, ← mul_sub, abs_mul, abs_inv, abs_of_pos z, inv_mul_eq_div, div_le_div_iff_of_pos_right z] at this
  rwa [val b i.1]

theorem exists_eq_eval {D : ℕ} {f : ℚ≥0 → ℝ} (h : ∀ (b : Option (Fin (D + 1)) → ℚ≥0) (s : _ → ℝ), (∀ i, 0 < b i) →
    (∀ p : ℝ[X], p.natDegree ≤ D → ∑ i, s i * p.eval ↑(b i) = 0) → ∑ i, s i * f (b i) = 0) : ∃ p : ℝ[X], p.natDegree ≤ D ∧ ∀ b, 0 < b → f b = p.eval ↑b := by
  obtain ⟨L, deg, eq⟩ := exists_interpolation D
  refine ⟨∑ i ∈ range (D + 1), C (f (i + 1)) * L i, natDegree_sum_le_of_forall_le _ _ fun i m => (natDegree_C_mul_le ..).trans (deg i m), fun b p => ?_⟩
  have sum (f : ℚ≥0 → ℝ) : ∑ i : Option (Fin (D + 1)), i.elim (-1) (fun i => (L i).eval ↑b) * f (i.elim b (· + 1)) =
      (∑ i ∈ range (D + 1), C (f (i + 1)) * L i).eval ↑b - f b := by simp [sum_range, eval_finsetSum, mul_comm, neg_add_eq_sub]
  refine (sub_eq_zero.1 ((sum f).symm.trans (h _ _ (by rintro (_ | _); exacts [p, Nat.cast_add_one_pos _]) fun q l => ?_))).symm
  rw [sum (q.eval ·)]; push_cast; rw [eq q l, sub_self]

end FormsAsCovers.Summit.Products.First
