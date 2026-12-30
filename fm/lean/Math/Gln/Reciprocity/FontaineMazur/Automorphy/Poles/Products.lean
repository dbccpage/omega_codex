import Mathlib

open Real Filter Topology Finset PowerSeries

namespace FontaineMazurTheory.Automorphy.Poles

theorem prod_sum_range {V R : Type*} [CommSemiring R] {f : V → ℕ → R} (h0 : ∀ v, f v 0 = 1) (s : Finset V) (n : ℕ) :
    ∏ v ∈ s, ∑ m ∈ range n, f v m = ∑ e ∈ s.finsupp fun _ => range n, e.prod f := by
  classical
  rw [prod_sum, Finset.finsupp, sum_map]
  exact sum_congr (by congr!) fun e _ => (Finsupp.prod_indicator_index_eq_prod_attach e fun v _ => h0 v).symm

theorem eventually_subset_finsupp {V : Type*} (t : Finset (V →₀ ℕ)) :
    ∀ᶠ s : Finset V in atTop, ∀ᶠ n in atTop, t ⊆ s.finsupp fun _ => range n := by
  filter_upwards [t.eventually_all.2 fun e _ => eventually_ge_atTop e.support] with s hs
  filter_upwards [t.eventually_all.2 fun e _ => s.eventually_all.2 fun v _ => eventually_gt_atTop (e v)] with n hn e he
  exact mem_finsupp_iff.2 ⟨hs e he, fun v hv => mem_range.2 (hn e he v hv)⟩

structure SumsTo {ι : Type*} (f : ι → ℂ) (S : ℂ) (B : ℝ) : Prop where
  summable : Summable (‖f ·‖)
  le : ∑' i, ‖f i‖ ≤ exp B
  eq : ∑' i, f i = S

theorem SumsTo.finsupp {V : Type*} {f : V → ℕ → ℂ} {S : V → ℂ} {B : V → ℝ} {P : ℂ} (h0 : ∀ v, f v 0 = 1)
    (h : ∀ v, SumsTo (f v) (S v) (B v)) (B0 : ∀ v, 0 ≤ B v) (hB : Summable B) (hP : HasProd S P) :
    SumsTo (fun e : V →₀ ℕ => e.prod f) P (∑' v, B v) := by
  have le (t : Finset (V →₀ ℕ)) : ∑ e ∈ t, ‖e.prod f‖ ≤ exp (∑' v, B v) := by
    obtain ⟨s, hs⟩ := (eventually_subset_finsupp t).exists
    obtain ⟨n, hn⟩ := hs.exists
    have := prod_sum_range (f := fun v m => ‖f v m‖) (by simp [h0]) s n
    refine (sum_le_sum_of_subset_of_nonneg hn fun _ _ _ => norm_nonneg _).trans ?_
    simp only [Finsupp.prod, norm_prod] at this ⊢
    grw [← this, ← hB.sum_le_tsum s fun v _ => B0 v, exp_sum]
    gcongr with v
    exact ((h v).1.sum_le_tsum _ fun _ _ => norm_nonneg _).trans (h v).2
  have sum := summable_of_sum_le (fun _ => norm_nonneg _) le
  refine ⟨sum, sum.tsum_le_of_sum_le le, HasProd.unique ((closed_nhds_basis _).tendsto_right_iff.2 fun U hU => ?_) hP⟩
  obtain ⟨t, ht⟩ := eventually_atTop.1 (sum.of_norm.hasSum.eventually_mem hU.1)
  refine (eventually_subset_finsupp t).mono fun s hs => hU.2.mem_of_tendsto
    (tendsto_finsetProd s fun v _ => (h v).3 ▸ (h v).1.of_norm.hasSum.tendsto_sum_nat) (hs.mono fun n hn => ?_)
  rw [prod_sum_range h0]
  exact ht _ hn

variable {x c S T : ℂ} {A B δ : ℝ} {F G : PowerSeries ℂ}

theorem SumsTo.mul (hF : SumsTo (fun m => coeff m F * x ^ m) S A) (hG : SumsTo (fun m => coeff m G * x ^ m) T B) :
    SumsTo (fun m => coeff m (F * G) * x ^ m) (S * T) (A + B) := by
  have eq (m) : coeff m (F * G) * x ^ m = ∑ i ∈ antidiagonal m, coeff i.1 F * x ^ i.1 * (coeff i.2 G * x ^ i.2) := by
    rw [coeff_mul, sum_mul]
    exact sum_congr rfl fun i hi => by rw [← mem_antidiagonal.1 hi]; ring
  simp only [eq]
  have sum := summable_norm_sum_mul_antidiagonal_of_summable_norm hF.1 hG.1
  refine ⟨sum, ?_, by rw [← hF.3, ← hG.3, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hF.1 hG.1]⟩
  grw [exp_add, ← hF.2, ← hG.2, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hF.1.norm hG.1.norm]
  exact sum.tsum_le_tsum (fun m => norm_sum_le_of_le _ fun _ _ => norm_mul_le ..)
    (summable_norm_sum_mul_antidiagonal_of_summable_norm hF.1.norm hG.1.norm).of_norm

theorem SumsTo.linear (h : ‖c * x‖ ≤ δ) : SumsTo (fun m => coeff m (1 - C c * X) * x ^ m) (1 - c * x) (2 * δ) := by
  have zero (m) (hm : m ∉ range 2) : coeff m (1 - C c * X) * x ^ m = 0 := by
    simp [coeff_X, show m ≠ 0 by grind, show m ≠ 1 by grind]
  have zero' (m hm) := norm_eq_zero.2 (zero m hm)
  refine ⟨summable_of_ne_finset_zero zero', ?_, by rw [tsum_eq_sum zero]; simp [sum_range_succ, sub_eq_add_neg]⟩
  rw [tsum_eq_sum zero']
  simpa [sum_range_succ] using show 1 + ‖c * x‖ ≤ exp (2 * δ) by linarith [add_one_le_exp (2 * δ), norm_nonneg (c * x)]

theorem SumsTo.geometric (h : ‖c * x‖ ≤ δ) (hδ : δ ≤ 1 / 2) :
    SumsTo (fun m => coeff m (PowerSeries.mk fun l => c ^ l) * x ^ m) (1 - c * x)⁻¹ (2 * δ) := by
  have lt : ‖c * x‖ < 1 := by linarith
  simp only [coeff_mk, ← mul_pow]
  refine ⟨summable_norm_geometric_of_norm_lt_one lt, le_trans ?_ (add_one_le_exp _), tsum_geometric_of_norm_lt_one lt⟩
  simp only [norm_pow]
  rw [tsum_geometric_of_lt_one (norm_nonneg _) lt, inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith [norm_nonneg (c * x)]

theorem SumsTo.prod {ι : Type*} (s : Finset ι) {F : ι → PowerSeries ℂ} {S : ι → ℂ}
    (h : ∀ i, SumsTo (fun m => coeff m (F i) * x ^ m) (S i) B) :
    SumsTo (fun m => coeff m (∏ i ∈ s, F i) * x ^ m) (∏ i ∈ s, S i) (#s * B) := by
  induction s using Finset.cons_induction with
  | empty => simpa using SumsTo.linear (c := 0) (x := x) (δ := 0) (by simp)
  | cons i s hi ih =>
    rw [prod_cons, prod_cons, card_cons, Nat.cast_succ, add_one_mul, add_comm]
    exact (h i).mul ih

end FontaineMazurTheory.Automorphy.Poles
