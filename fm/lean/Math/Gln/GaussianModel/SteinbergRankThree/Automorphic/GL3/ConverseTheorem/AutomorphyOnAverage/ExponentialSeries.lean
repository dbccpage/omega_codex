import Mathlib

noncomputable section
namespace AutomorphicGLn.Converse.Average
open Complex Filter Topology Finsupp Asymptotics
open scoped Nat

variable {ι : Type} (z : ι → ℂ) (m : ι →₀ ℕ)

def term : ℂ := m.prod fun n i => z n ^ i / i !

@[simp] theorem term_zero : term z 0 = 1 := prod_zero_index

theorem term_erase (n : ι) : term z m = z n ^ m n / (m n)! * term z (m.erase n) := (mul_prod_erase' m n _ (by simp)).symm

theorem term_add_single (n : ι) : term z (m + single n 1) * (m n + 1) = z n * term z m := by
  rw [term_erase z _ n, term_erase z m n]
  simp [Nat.factorial_succ]; field_simp; ring

theorem term_mul (a : ι → ℂ) : term (z * a) m = term z m * m.prod fun n i => a n ^ i := by
  rw [term, term, ← prod_mul]; congr; ext; simp; ring

variable {z m} in
theorem term_eq_zero {n : ι} (hn : n ∈ m.support) (h : z n = 0) : term z m = 0 :=
  Finset.prod_eq_zero hn (by simp_all)

theorem norm_term : (‖term z m‖ : ℂ) = term (fun n => ‖z n‖) m := by simp [term, Finsupp.prod]

open Classical in
theorem hasSum_term_finset (s : Finset ι) :
    HasSum (fun m : ι →₀ ℕ => if m.support ⊆ s then term z m else 0) (exp (∑ n ∈ s, z n)) := by
  induction s using Finset.induction with
  | empty => convert hasSum_single (0 : ι →₀ ℕ) _ <;> simp +contextual
  | insert n s hn ih =>
    have e := exp_eq_exp_ℂ ▸ NormedSpace.expSeries_div_hasSum_exp (z n)
    have sum := summable_mul_of_summable_norm (f := fun i : ℕ => z n ^ i / i !)
      (g := fun m : ι →₀ ℕ => if m.support ⊆ s then term z m else 0) e.summable.norm ih.summable.norm
    have := e.mul ih sum
    rw [← Function.Injective.hasSum_iff (g := fun m : ι →₀ ℕ => (m n, m.erase n))] at this
    · rw [Finset.sum_insert hn, exp_add]
      exact this.congr_fun fun m => by simp [Finset.subset_insert_iff, ← term_erase]
    · exact Function.LeftInverse.injective (g := fun x : ℕ × (ι →₀ ℕ) => single n x.1 + x.2) (single_add_erase n)
    · rintro ⟨i, m⟩ h
      by_cases hm : m.support ⊆ s
      · have : n ∉ m.support := fun h => hn (hm h)
        exact (h ⟨single n i + m, by simp [notMem_support_iff.1 this]⟩).elim
      · simp [hm]

variable {z} in
theorem hasSum_term (hz : Summable z) : HasSum (term z) (exp (∑' n, z n)) := by
  classical
  have sum : Summable fun m => ‖term z m‖ := by
    refine summable_of_sum_le (c := Real.exp (∑' n, ‖z n‖)) (fun _ => norm_nonneg _) fun T => ?_
    have : HasSum (fun m : ι →₀ ℕ => if m.support ⊆ T.biUnion support then ‖term z m‖ else 0)
        (Real.exp (∑ n ∈ T.biUnion support, ‖z n‖)) := by
      rw [← hasSum_ofReal]; push_cast
      exact (hasSum_term_finset _ _).congr_fun fun m => by split_ifs <;> simp [norm_term]
    grw [← hz.norm.sum_le_tsum (T.biUnion support) (by simp), ← sum_le_hasSum T (fun _ _ => by positivity) this]
    exact Finset.sum_le_sum fun m hm => by simp [Finset.subset_biUnion_of_mem support hm]
  refine sum.of_norm.hasSum_iff.2 (tendsto_nhds_unique (l := (atTop : Filter (Finset ι))) ?_ (Tendsto.cexp hz.hasSum))
  simp only [← (hasSum_term_finset z _).tsum_eq]
  exact tendsto_tsum_of_dominated_convergence sum
    (fun m => tendsto_nhds_of_eventually_eq ((eventually_ge_atTop m.support).mono fun s hs => by simp [show m.support ⊆ s from hs]))
    (.of_forall fun s m => by split_ifs <;> simp)

theorem norm_le_of_powers {Z : Multiset ℂ} {r : ℝ} (hr : 0 < r)
    (h : (fun l : ℕ => (Z.map (· ^ l)).sum) =O[atTop] (r ^ ·)) {z : ℂ} (hz : z ∈ Z) : ‖z‖ ≤ r := by
  have all (T : Finset ℂ) : (fun l : ℕ => (Z.map fun w => (∏ a ∈ T, (w - a)) * w ^ l).sum) =O[atTop] (r ^ ·) := by
    induction T using Finset.induction with
    | empty => simpa using h
    | insert a T ha ih =>
      have := (ih.comp_tendsto (tendsto_add_atTop_nat 1)).trans
        ((isBigO_const_mul_self r (r ^ ·) atTop).congr_left fun l => (pow_succ' r l).symm)
      refine (this.sub (ih.const_mul_left a)).congr_left fun l => ?_
      simp only [Function.comp, ← Multiset.sum_map_mul_left, ← Multiset.sum_map_sub, Finset.prod_insert ha]
      congr 2; ext; ring
  have : (fun l : ℕ => (Z.count z * ∏ a ∈ Z.toFinset.erase z, (z - a)) * z ^ l) =O[atTop] (r ^ ·) := by
    refine (all (Z.toFinset.erase z)).congr_left fun l => ?_
    rw [Multiset.sum_map_eq_nsmul_single z fun w ne hw => by rw [Finset.prod_eq_zero (i := w) (by simp [*]) (sub_self w), zero_mul]]
    simp [mul_assoc]
  rw [isBigO_const_mul_left_iff (by simp [hz, Finset.prod_eq_zero_iff, sub_eq_zero])] at this
  by_contra! lt
  refine (isLittleO_pow_pow_of_lt_left hr.le lt).not_isBigO (.of_forall fun l => by positivity) ?_
  simpa only [norm_pow] using this.norm_left

end AutomorphicGLn.Converse.Average
