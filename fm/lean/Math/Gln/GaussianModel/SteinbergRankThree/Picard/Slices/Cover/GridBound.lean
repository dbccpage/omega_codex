import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.StabilityConditions.Defs
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Algebra.MvPolynomial

namespace SteinbergRankThree.Picard.Slices
open Finset Polynomial

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq ι] {n : κ → ℕ} {f : (κ → ℂ) → ℂ}

noncomputable def gridPolys (n : κ → ℕ) : Submodule ℂ ((κ → ℂ) → ℂ) :=
  .span ℂ {f | ∃ q : κ → ℂ[X], (∀ j, (q j).natDegree ≤ n j) ∧ f = fun z => ∏ j, (q j).eval (z j)}

theorem sum_mem_gridPolys {α : Type} (s : Finset α) (c : α → ℂ) (q : α → κ → ℂ[X]) (h : ∀ a ∈ s, ∀ j, (q a j).natDegree ≤ n j)
    (e : ∀ z, f z = ∑ a ∈ s, c a * ∏ j, (q a j).eval (z j)) : f ∈ gridPolys n := by
  convert (gridPolys n).sum_smul_mem c fun a m => Submodule.subset_span ⟨q a, h a m, rfl⟩
  ext z; simp [e]

theorem affine_mem_gridPolys (h : f ∈ gridPolys n) (s : ℂ) (c : κ → ℂ) : (fun z => f fun j => s * z j + c j) ∈ gridPolys n := by
  induction h using Submodule.span_induction with
  | zero => exact zero_mem _
  | add _ _ _ _ a b => exact add_mem a b
  | smul r _ _ a => exact Submodule.smul_mem _ r a
  | mem f h =>
    obtain ⟨q, h, rfl⟩ := h
    exact Submodule.subset_span ⟨fun j => (q j).comp (C s * X + C (c j)),
      fun j => natDegree_comp_le.trans ((Nat.mul_le_mul (h j) natDegree_linear_le).trans_eq (mul_one _)), by simp⟩

theorem aeval_mem_gridPolys {p : MvPolynomial κ ℝ} (h : ∀ m ∈ p.support, ∀ j, m j ≤ n j) : (fun z : κ → ℂ => MvPolynomial.aeval z p) ∈ gridPolys n :=
  sum_mem_gridPolys p.support (fun m => (p.coeff m : ℝ)) (fun m j => X ^ m j) (by simpa using h) (by simp [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq'])

omit [Fintype κ] in
theorem aeval_natCast (p : MvPolynomial κ ℝ) (a : κ → ℕ) : MvPolynomial.aeval (fun j => (a j : ℂ)) p = p.eval fun j => (a j : ℝ) := by
  induction p using MvPolynomial.induction_on <;> simp [*]

theorem multiaffineInterpolant_mem_gridPolys [DecidableEq κ] (g : Finset ι → ℂ) {π : ι → κ} (h : ∀ j, #{i | π i = j} = n j) :
    (fun z => multiaffineInterpolant g (z ∘ π)) ∈ gridPolys n := by
  refine sum_mem_gridPolys univ g (fun c j => ∏ i with π i = j, if i ∈ c then X else 1 - X) (fun c _ j => ?_) fun z => sum_congr rfl fun c _ => ?_
  · rw [← h, card_eq_sum_ones]
    exact (natDegree_prod_le ..).trans (sum_le_sum fun _ _ => by split_ifs <;> compute_degree)
  · rw [mul_comm, ← prod_fiberwise univ π]
    simp only [eval_prod]
    congr! 3 with j _ i m
    split_ifs <;> simp [(mem_filter.1 m).2]

theorem multiaffineInterpolant_at_corner (g : Finset ι → ℂ) (c) : multiaffineInterpolant g (fun i => (corner c i : ℕ)) = g c := by
  refine (Fintype.sum_eq_single c fun b e => ?_).trans (by simp +contextual [corner])
  obtain ⟨i, e⟩ := not_forall.1 (mt Finset.ext e)
  rw [prod_eq_zero (mem_univ i) (by by_cases i ∈ b <;> simp_all [corner]), zero_mul]

theorem exists_grid_bound (n : κ → ℕ) {K : Set (κ → ℂ)} (h : IsCompact K) :
    ∃ C > 0, ∀ f ∈ gridPolys n, ∀ δ, (∀ a ≤ n, ‖f (a ·)‖ ≤ δ) → ∀ z ∈ K, ‖f z‖ ≤ C * δ := by
  classical
  let G := Fintype.piFinset fun j => Iic (n j)
  let w (a : κ → ℕ) (z : κ → ℂ) := ∏ j, (Lagrange.basis (Iic (n j)) Nat.cast (a j)).eval (z j)
  have e (f) (m : f ∈ gridPolys n) (z) : f z = ∑ a ∈ G, w a z * f (a ·) := by
    induction m using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ a b => simp [a, b, mul_add, sum_add_distrib]
    | smul r _ _ a => simp [a, mul_sum, mul_left_comm]
    | mem f h =>
      obtain ⟨q, h, rfl⟩ := h
      simp only [w, ← prod_mul_distrib]
      refine Eq.trans (prod_congr rfl fun j _ => ?_) (prod_univ_sum _ fun j a => (Lagrange.basis (Iic (n j)) Nat.cast a).eval (z j) * (q j).eval ↑a)
      conv_lhs => rw [Lagrange.eq_interpolate (f := q j) (s := Iic (n j)) Nat.cast_injective.injOn
        (degree_le_natDegree.trans_lt (Nat.cast_lt.2 (by simpa using h j)))]
      simp [eval_finsetSum, mul_comm]
  obtain ⟨C, p, k⟩ := (h.image (f := fun z => ∑ a ∈ G, ‖w a z‖) (by fun_prop)).isBounded.exists_pos_norm_le
  refine ⟨C, p, fun f m δ l z o => ?_⟩
  grw [e f m, ← k _ ⟨z, o, rfl⟩, ← Real.le_norm_self (∑ a ∈ G, _), sum_mul]
  · exact norm_sum_le_of_le _ fun a m => norm_mul_le_of_le le_rfl (l a fun j => mem_Iic.1 (Fintype.mem_piFinset.1 m j))
  all_goals exact (norm_nonneg _).trans (l n le_rfl)

end SteinbergRankThree.Picard.Slices
