import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Lagrange

namespace FormsAsCovers.Language
open Filter Topology Finset

variable {r : ℕ} {p : ℚ≥0 → ℝ}

def polys (r : ℕ) : Submodule ℝ (ℚ≥0 → ℝ) where
  carrier := {p | ∀ a, (fwdDiff a)^[r + 1] p = 0}
  zero_mem' a := Function.iterate_fixed (by ext; simp [fwdDiff]) _
  add_mem' h k a := by rw [fwdDiff_iter_add, h a, k a, add_zero]
  smul_mem' c _ h a := by rw [fwdDiff_iter_const_smul, h a, smul_zero]

theorem one_mem_polys : 1 ∈ polys r := fun a => by
  rw [Function.iterate_succ_apply, show fwdDiff a (1 : ℚ≥0 → ℝ) = 0 by ext; simp [fwdDiff]]
  exact Function.iterate_fixed (by ext; simp [fwdDiff]) _

open Polynomial in
theorem eq_zero_of_polys (m : p ∈ polys r) (z : ∀ k : Fin (r + 1), p (k : ℕ) = 0) : p = 0 := funext fun a => by
  obtain ⟨q, l, e⟩ : ∃ q : ℝ[X], q.natDegree ≤ r ∧ ∀ k : ℕ, p (k / a.den) = q.eval (k : ℝ) := by
    refine ⟨∑ j ∈ range (r + 1), C ((fwdDiff (a.den : ℚ≥0)⁻¹)^[j] p 0 / j.factorial) * descPochhammer ℝ j,
      natDegree_sum_le_of_forall_le _ _ fun j l => (natDegree_C_mul_le ..).trans (by simpa [descPochhammer_natDegree] using l), fun k => ?_⟩
    have e := shift_eq_sum_fwdDiff_iter (a.den : ℚ≥0)⁻¹ p k 0
    rw [zero_add, nsmul_eq_mul, ← div_eq_mul_inv] at e
    rw [e, eval_finsetSum]
    refine sum_congr_of_eq_on_inter (fun j _ n => ?_) (fun j _ n => ?_) fun j _ _ => ?_
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 (mem_range.not.1 n))
      rw [Function.iterate_add_apply, m, Function.iterate_fixed (by ext; simp [fwdDiff])]; simp
    · simp [descPochhammer_eval_eq_descFactorial, show k < j by simpa using n]
    · simp only [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose, nsmul_eq_mul]; push_cast; field_simp
  obtain rfl : q = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero q (f := fun k : Fin (r + 1) => ((k * a.den : ℕ) : ℝ))
    (fun _ _ h => by simpa [Fin.val_inj] using h) (fun k => by rw [← e]; simpa using z k) (by simpa)
  simpa [NNRat.num_div_den] using e a.num

theorem exists_inverse (r : ℕ) {I : Type*} {l : Filter I} [l.NeBot] {μ : I → (ℚ≥0 → ℝ) →ₗ[ℝ] ℝ} (one : Tendsto (μ · 1) l (𝓝 1)) :
    ∃ c : ℕ →₀ ℝ, ∀ p ∈ polys r, ∀ q : ℕ → ℝ, (∀ n : ℕ, Tendsto (μ · fun a => p (a + n)) l (𝓝 (q n))) → p 0 = c.sum fun n x => x * q n := by
  let M : Submodule ℝ ((ℚ≥0 → ℝ) × (ℕ → ℝ)) :=
    { carrier := {x | x.1 ∈ polys r ∧ ∀ n : ℕ, Tendsto (μ · fun a => x.1 (a + n)) l (𝓝 (x.2 n))}
      zero_mem' := ⟨zero_mem _, fun _ => tendsto_const_nhds.congr fun i => (μ i).map_zero.symm⟩
      add_mem' h k := ⟨add_mem h.1 k.1, fun n => ((h.2 n).add (k.2 n)).congr fun i => ((μ i).map_add ..).symm⟩
      smul_mem' c _ h := ⟨Submodule.smul_mem _ c h.1, fun n => ((h.2 n).const_smul c).congr fun i => ((μ i).map_smul ..).symm⟩ }
  let val (a : ℚ≥0) : M →ₗ[ℝ] ℝ := .proj a ∘ₗ .fst .. ∘ₗ M.subtype
  let lim (n : ℕ) : M →ₗ[ℝ] ℝ := .proj n ∘ₗ .snd .. ∘ₗ M.subtype
  have : FiniteDimensional ℝ M := .of_injective (LinearMap.pi fun k : Fin (r + 1) => val (k : ℕ)) <| (injective_iff_map_eq_zero _).2 fun ⟨⟨p, q⟩, m, t⟩ z => by
    obtain rfl : p = 0 := eq_zero_of_polys m (congrFun z)
    exact Subtype.ext (Prod.ext rfl (funext fun n => tendsto_nhds_unique (t n) (M.zero_mem.2 n)))
  have key (k : ℕ) : ∀ p ∈ polys r, (fwdDiff 1)^[k] p = 0 → (∀ n : ℕ, Tendsto (μ · fun a => p (a + n)) l (𝓝 0)) → p = 0 := by
    induction k with
    | zero => exact fun _ _ z _ => z
    | succ k ih =>
      intro p m z t
      have d := ih (fwdDiff 1 p) ((polys r).sub_mem (fun a => funext fun b => (fwdDiff_iter_comp_add ..).trans (congrFun (m a) _)) m) z fun n =>
        (sub_zero (0 : ℝ) ▸ (t (n + 1)).sub (t n)).congr fun i => by rw [← map_sub]; simp only [Nat.cast_succ, ← add_assoc]; rfl
      have same (n : ℕ) : p n = p 0 := by simpa using Function.Periodic.nat_mul_eq (f := p) (c := 1) (fun a => sub_eq_zero.1 (congrFun d a)) n
      have e : p = p 0 • 1 := sub_eq_zero.1 (eq_zero_of_polys (sub_mem m (Submodule.smul_mem _ _ one_mem_polys)) (by simp [same]))
      have := tendsto_nhds_unique (one.const_smul (p 0)) ((t 0).congr fun i => by rw [← map_smul, ← e]; simp)
      rw [e, show p 0 = 0 by simpa using this, zero_smul]
  obtain ⟨c, e⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 <| FiniteDimensional.mem_span_of_iInf_ker_le_ker (L := lim) (K := val 0) fun x z =>
    congrFun (key _ x.1.1 x.2.1 (x.2.1 1) fun n => (show x.1.2 n = 0 from (Submodule.mem_iInf _).1 z n) ▸ x.2.2 n) 0
  exact ⟨c, fun p m q t => (LinearMap.congr_fun e ⟨(p, q), m, t⟩).symm.trans (LinearMap.finsupp_sum_apply ..)⟩

end FormsAsCovers.Language
