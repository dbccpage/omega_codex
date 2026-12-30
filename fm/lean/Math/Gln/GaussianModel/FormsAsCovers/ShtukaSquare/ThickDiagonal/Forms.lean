import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.ComputeDegree

namespace FormsAsCovers.Blur.Diagonal
open Polynomial Set

variable {d : ℕ} {f g : ℝ → ℝ} {V : ℝ → ℝ → ℝ → ℝ} {θ δ t θ' δ' t' c : ℝ}

def IsPoly (d : ℕ) (f : ℝ → ℝ) : Prop := ∃ p : ℝ[X], p.natDegree ≤ d ∧ ∀ x ∈ Icc (0 : ℝ) 1, f x = p.eval x

theorem IsPoly.sub : IsPoly d f → IsPoly d g → IsPoly d fun x => f x - g x
  | ⟨p, a, h⟩, ⟨q, b, k⟩ => ⟨p - q, (natDegree_sub_le ..).trans (max_le a b), fun x m => by simp [h x m, k x m]⟩

theorem isPoly_pow (a b : ℝ) : IsPoly d fun x => a - b * x ^ d := ⟨C a - C b * X ^ d, (natDegree_sub_le ..).trans (max_le (by simp) (natDegree_C_mul_X_pow_le ..)), by simp⟩

theorem exists_markov (d : ℕ) : ∃ (s : Finset ℝ), ↑s ⊆ Ioc (0 : ℝ) 1 ∧ ∃ C > 0, ∀ f, IsPoly d f → ∀ ε ≥ 0, (∀ x ∈ s, |f x - f 0| ≤ ε) →
    ∀ x ∈ Icc (0 : ℝ) 1, |f x - f 0| ≤ C * ε * x := by
  obtain ⟨s, sub, card⟩ := (Ioc_infinite (zero_lt_one' ℝ)).exists_subset_card_eq (d + 1)
  obtain ⟨C, bound⟩ := isCompact_Icc.bddAbove_image (K := Icc (0 : ℝ) 1) (f := fun x => ∑ i ∈ s, |(Lagrange.basis s id i).eval x| / i) (by fun_prop)
  refine ⟨s, sub, max C 1, by positivity, fun f ⟨p, deg, e⟩ ε pos small x m => ?_⟩
  have slope (x) (m : x ∈ Icc (0 : ℝ) 1) : |f x - f 0| = |p.divX.eval x| * x := by
    rw [e x m, e 0 (by simp)]; conv_lhs => rw [← p.divX_mul_X_add]
    simp [abs_of_nonneg m.1]
  rw [slope x m]
  refine mul_le_mul_of_nonneg_right ?_ m.1
  grw [← le_max_left, ← bound ⟨x, m, rfl⟩, Lagrange.eq_interpolate (f := p.divX) (s := s) (injOn_id _)
    (degree_le_natDegree.trans_lt (by exact_mod_cast (natDegree_divX_le.trans deg).trans_lt (by omega))), Lagrange.interpolate_apply, eval_finsetSum,
    Finset.abs_sum_le_sum_abs, Finset.sum_mul]
  refine Finset.sum_le_sum fun i k => ?_
  grw [eval_mul, eval_C, abs_mul, id, (le_div_iff₀ (sub k).1).2 ((slope i (Ioc_subset_Icc_self (sub k))).ge.trans (small i k))]
  exact le_of_eq (by ring)

def IsForm (d : ℕ) (V : ℝ → ℝ → ℝ → ℝ) : Prop := ∃ (s : Finset (ℕ × ℕ × ℕ)) (c : ℕ × ℕ × ℕ → ℝ), (∀ i ∈ s, i.1 + i.2.1 + i.2.2 = d) ∧
  ∀ θ ≥ 0, ∀ δ ≥ 0, ∀ t > 0, V θ δ t = ∑ i ∈ s, c i * (θ ^ i.1 * δ ^ i.2.1 * t ^ i.2.2)

theorem IsForm.scale (h : IsForm d V) (p : 0 < c) (x : 0 ≤ θ) (y : 0 ≤ δ) (z : 0 < t) : V (c * θ) (c * δ) (c * t) = c ^ d * V θ δ t := by
  obtain ⟨s, a, deg, e⟩ := h
  rw [e _ (by positivity) _ (by positivity) _ (by positivity), e θ x δ y t z, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i m => by rw [← deg i m]; ring

theorem IsForm.isPoly (h : IsForm d V) (θ θ' δ δ' t t' : ℝ)
    (k : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ θ' * x + θ ∧ 0 ≤ δ' * x + δ ∧ 0 < t' * x + t ∧ f x = V (θ' * x + θ) (δ' * x + δ) (t' * x + t)) : IsPoly d f := by
  obtain ⟨s, a, deg, e⟩ := h
  have pow (a b : ℝ) (i : ℕ) : ((C a * X + C b) ^ i).natDegree ≤ i := (natDegree_pow_le_of_le i natDegree_linear_le).trans (mul_one i).le
  refine ⟨∑ i ∈ s, C (a i) * ((C θ' * X + C θ) ^ i.1 * (C δ' * X + C δ) ^ i.2.1 * (C t' * X + C t) ^ i.2.2), natDegree_sum_le_of_forall_le _ _ fun i m =>
    deg i m ▸ (natDegree_C_mul_le ..).trans (natDegree_mul_le_of_le (natDegree_mul_le_of_le (pow ..) (pow ..)) (pow ..)), fun x m => ?_⟩
  obtain ⟨p, q, r, eq⟩ := k x m
  simp [eq, e _ p _ q _ r, eval_finsetSum]

end FormsAsCovers.Blur.Diagonal
