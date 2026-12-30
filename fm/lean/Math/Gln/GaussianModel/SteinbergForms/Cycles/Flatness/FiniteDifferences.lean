import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.SpecificLimits.Basic

namespace SteinbergForms.Cycle.Flat
open Filter Topology Finset Function Polynomial
variable {m : ℕ} {w : ℝ}

def diff (n : ℕ) (u : ℕ → ℝ) : ℝ := ∑ j ∈ range (n + 1), (-1) ^ (n - j) * n.choose j * u j

theorem diff_one (u) : diff 1 u = u 1 - u 0 := by simp [diff, sum_range_succ]; ring

theorem diff_eval {q : ℝ[X]} (d : q.natDegree ≤ m) (t δ : ℝ) : diff (m + 1) (fun j => q.eval (t + j * δ)) = 0 := by
  have := congrFun (fwdDiff_iter_eq_zero_of_degree_lt (P := q.comp (C δ * X + C t)) (n := m + 1)
    (natDegree_comp_le.trans_lt (by grw [natDegree_linear_le]; omega))) 0
  simpa [fwdDiff_iter_eq_sum_shift, diff, -iterate_succ, add_comm t, mul_comm δ] using this

theorem exists_polynomial {f : ℝ → ℝ} (mono : MonotoneOn f (Set.Ici w)) (h : ∀ t ≥ w, ∀ δ > 0, diff (m + 1) (fun j => f (t + j * δ)) = 0) :
    ∃ q : ℝ[X], q.natDegree ≤ m ∧ ∀ t ≥ w, f t = q.eval t := by
  have key (δ) (p : 0 < δ) : ∃ q : ℝ[X], q.natDegree ≤ m ∧ ∀ j : ℕ, f (w + j * δ) = q.eval (w + j * δ) := by
    have i : Set.InjOn (fun j : ℕ => w + j * δ) (range (m + 1)) := fun _ _ _ _ => by simp [p.ne']
    obtain ⟨q, d, e⟩ : ∃ q : ℝ[X], q.natDegree ≤ m ∧ ∀ j ∈ range (m + 1), q.eval (w + j * δ) = f (w + j * δ) :=
      ⟨_, natDegree_le_of_degree_le (by simpa using Lagrange.degree_interpolate_le (fun j : ℕ => f (w + j * δ)) i), fun _ => Lagrange.eval_interpolate_at_node (fun j : ℕ => f (w + j * δ)) i⟩
    refine ⟨q, d, fun j => ?_⟩
    induction j using Nat.strong_induction_on with | h j k =>
    obtain l | l := lt_or_ge j (m + 1); exact (e j (by simpa using l)).symm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' l
    have := (h (w + j * δ) (by simp; positivity) δ p).trans (diff_eval d (w + j * δ) δ).symm
    simp only [diff, add_assoc w, ← add_mul, ← Nat.cast_add, sum_range_succ _ (m + 1)] at this
    rw [sum_congr rfl fun a m => by rw [k (j + a) (by simpa using m)]] at this; simpa using this
  obtain ⟨q, d, e⟩ := key 1 one_pos
  have k (N : ℕ) (p : 0 < N) (j : ℕ) : f (w + j / N) = q.eval (w + j / N) := by
    obtain ⟨r, -, h⟩ := key (N : ℝ)⁻¹ (by positivity)
    obtain rfl := eq_of_infinite_eval_eq q r (Set.infinite_of_injective_forall_mem (f := fun j : ℕ => w + j * 1) (fun _ _ => by simp)
      fun j => (e j).symm.trans (by simpa [p.ne'] using h (j * N)))
    exact h j
  refine ⟨q, d, fun t l => ?_⟩
  have z := sub_nonneg.2 l
  have c : Tendsto (fun s => q.eval (w + s)) (𝓝 (t - w)) (𝓝 (q.eval t)) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  refine le_antisymm (ge_of_tendsto (c.comp ((tendsto_nat_ceil_mul_div_atTop z).comp tendsto_natCast_atTop_atTop)) ?_)
    (le_of_tendsto (c.comp ((tendsto_nat_floor_mul_div_atTop z).comp tendsto_natCast_atTop_atTop)) ?_) <;> filter_upwards [eventually_gt_atTop 0] with N p
  · exact (mono l (by simp; positivity) (sub_le_iff_le_add'.1 ((le_div_iff₀ (by positivity)).2 (Nat.le_ceil _)))).trans (k N p _).le
  · exact (k N p _).ge.trans (mono (by simp; positivity) l (le_sub_iff_add_le'.1 ((div_le_iff₀ (by positivity)).2 (Nat.floor_le (by positivity)))))

theorem exists_mvPolynomial {σ : Type} [Fintype σ] [DecidableEq σ] {f : (σ → ℝ) → ℝ}
    (h : ∀ x, (∀ k, w ≤ x k) → ∀ a, ∃ q : ℝ[X], q.natDegree ≤ m ∧ ∀ t ≥ w, f (update x a t) = q.eval t) :
    ∃ p : MvPolynomial σ ℝ, (∀ k, p.degreeOf k ≤ m) ∧ ∀ x, (∀ k, w ≤ x k) → f x = p.eval x := by
  suffices ∀ (s : Finset σ) (y : σ → ℝ), ∃ p : MvPolynomial σ ℝ, (∀ k, p.degreeOf k ≤ if k ∈ s then m else 0) ∧ ∀ x, (∀ k, w ≤ x k) → (∀ k ∉ s, x k = y k) → f x = p.eval x by
    simpa using this univ 0
  intro s; induction s using Finset.induction with
  | empty => exact fun y => ⟨.C (f y), by simp [MvPolynomial.degreeOf_C], by simp +contextual [← funext_iff]⟩
  | insert a s n i =>
    intro y; choose p d e using fun j : ℕ => i (update y a (w + j))
    have free (j x t) : (p j).eval (update x a t) = (p j).eval x := MvPolynomial.eval₂_congr _ _ _ fun {k c} u z => update_of_ne (by
      rintro rfl; exact Finsupp.mem_support_iff.1 u (by simpa [n] using MvPolynomial.degreeOf_le_iff.1 (d j k) c (by simpa))) ..
    have i : Set.InjOn (fun j : ℕ => w + j) (range (m + 1)) := fun _ _ _ _ => by simp
    let L := Lagrange.basis (range (m + 1)) fun j : ℕ => w + j
    refine ⟨∑ j ∈ range (m + 1), ∑ r ∈ range (m + 1), .C ((L j).coeff r) * (.X a ^ r * p j), fun k => ?_, fun x l z => ?_⟩
    · refine (MvPolynomial.degreeOf_sum_le ..).trans (Finset.sup_le fun j _ => (MvPolynomial.degreeOf_sum_le ..).trans (Finset.sup_le fun r l => ?_))
      grw [MvPolynomial.degreeOf_C_mul_le, MvPolynomial.degreeOf_mul_le, MvPolynomial.degreeOf_pow_le, d, MvPolynomial.degreeOf_X]
      by_cases e : k = a <;> simp_all
    obtain ⟨q, b, k⟩ := h x l a
    rw [← update_eq_self a x, k _ (l a), update_eq_self, Lagrange.eq_interpolate (f := q) i (degree_le_natDegree.trans_lt (Nat.cast_lt.2 (by simpa))),
      Lagrange.interpolate_apply, eval_finsetSum, map_sum]
    refine sum_congr rfl fun j u => ?_
    rw [eval_mul, eval_C, ← k _ (by simp), e j _ (fun k => by rw [update_apply]; split <;> simp [l]) (by grind),
      eval_eq_sum_range' (n := m + 1) (by simp [Lagrange.natDegree_basis i u])]
    simp [mul_comm (MvPolynomial.eval _ _), sum_mul, mul_assoc, L, free]

end SteinbergForms.Cycle.Flat
