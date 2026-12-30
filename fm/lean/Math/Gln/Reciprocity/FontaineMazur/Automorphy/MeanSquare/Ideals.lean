import Gln.Reciprocity.FontaineMazur.Automorphy.Poles.Places
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section

open NumberField Filter Real Finset Topology FontaineMazurTheory.Automorphy.Poles
open scoped Classical

namespace FontaineMazurTheory.Automorphy.MeanSquare

variable {K : Type} [Field K] [NumberField K]

theorem sum_prod_le_exp {ι : Type*} {f : ι → ℕ → ℝ} {c : ι → ℝ} {S : ℝ} (one : ∀ v, f v 0 = 1) (nonneg : ∀ v m, 0 ≤ f v m)
    (le : ∀ v t, ∑ m ∈ t, f v m ≤ exp (c v)) (sum : ∀ T, ∑ v ∈ T, c v ≤ S) (s : Finset (ι →₀ ℕ)) :
    ∑ e ∈ s, e.prod f ≤ exp S := by
  let T := s.biUnion (·.support)
  have sub {e} (he : e ∈ s) : e.support ⊆ T := subset_biUnion_of_mem _ he
  calc _ = ∑ e ∈ s.image fun e (v : T) => e v, ∏ v : T, f v (e v) := by
        rw [sum_image fun e he e' he' h => Finsupp.ext fun v => if hv : v ∈ T then congrFun h ⟨v, hv⟩ else by
          rw [Finsupp.notMem_support_iff.1 (hv <| sub he ·), Finsupp.notMem_support_iff.1 (hv <| sub he' ·)]]
        exact sum_congr rfl fun e he => (e.prod_of_support_subset (sub he) f fun v _ => one v).trans (prod_coe_sort ..).symm
    _ ≤ ∏ v : T, ∑ m ∈ s.image (· v), f v m := by
        rw [prod_univ_sum]
        exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 fun e he => Fintype.mem_piFinset.2 fun v =>
          mem_image.2 ⟨e, he, rfl⟩) fun _ _ _ => prod_nonneg fun _ _ => nonneg ..
    _ ≤ ∏ v : T, exp (c v) := prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => nonneg ..) fun _ _ => le ..
    _ ≤ _ := by rw [← exp_sum, sum_coe_sort, exp_le_exp]; exact sum T

private theorem local_factor (C : ℕ) :
    ∃ A ≥ 0, ∀ σ ≥ (1 / 4 : ℝ), ∀ t : Finset ℕ, ∑ m ∈ t, ((m : ℝ) + 1) ^ C * exp (-σ * m) ≤ exp (A * exp (-σ)) := by
  obtain ⟨A, hA⟩ := ((summable_nat_add_iff 1).2 (summable_pow_mul_exp_neg_nat_mul C (r := 1 / 4) (by norm_num))).mul_right
    (exp (1 / 2))
  refine ⟨A, hA.nonneg fun _ => by positivity, fun σ hσ t => le_trans (le_trans (sum_le_sum fun m _ => ?_)
    (sum_le_hasSum t (fun _ _ => by positivity) ((hA.mul_right (exp (-σ))).add (hasSum_ite_eq 0 1)))) (add_one_le_exp _)⟩
  split_ifs with h
  · exact le_add_of_nonneg_of_le (by positivity) (by simp [h])
  have : (1 : ℝ) ≤ m := mod_cast Nat.pos_of_ne_zero h
  simp only [mul_assoc, ← exp_add, add_zero]; push_cast
  gcongr _ * exp ?_; nlinarith

variable (K) in
theorem exists_sum_divisor_le (C : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ A, ∀ M > (0 : ℕ), ∀ (X Z : ℝ) (s : Finset (Place K →₀ ℕ)),
    (∀ e ∈ s, logNorm e ≤ X ∧ Z ≤ ∑ v ∈ above K M, e v * log (RamanujanSelberg.q v)) →
    ∑ e ∈ s, e.prod (fun _ m => ((m : ℝ) + 1) ^ C) ≤ exp ((1 + δ) * X - Z / 2 + (A + 2 * (Module.finrank ℚ K * log M))) := by
  obtain ⟨A, A0, hA⟩ := local_factor C
  obtain ⟨S, hS⟩ := ((summable_q (K := K) (lt_add_of_pos_right 1 hδ)).mul_left A).add ((summable_q (K := K) one_lt_two).mul_left (A ^ 4))
  simp only [q_rpow] at hS
  refine ⟨S, fun M hM X Z s hs => ?_⟩
  let σ (v : Place K) := (if v ∈ above K M then 1 / 2 else 1 + δ) * log (RamanujanSelberg.q v)
  have main := sum_prod_le_exp (f := fun v m => ((m : ℝ) + 1) ^ C * exp (-σ v * m)) (S := S + 2 * (Module.finrank ℚ K * log M))
    (by simp) (fun _ _ => by positivity) (fun v => hA _ (by simp only [σ]; split_ifs <;> nlinarith [half_le_log (two_le_q v)]))
    (fun T => ?_) s
  · grw [exp_add, ← main, mul_sum]
    refine sum_le_sum fun e he => ?_
    simp only [Finsupp.prod, prod_mul_distrib, ← exp_sum]
    rw [mul_left_comm, ← exp_add]
    refine le_mul_of_one_le_right (by positivity) (one_le_exp ?_)
    have : (∑ v ∈ above K M, e v * log (RamanujanSelberg.q v)) / 2 ≤ (1 + δ) * logNorm e + ∑ v ∈ e.support, -σ v * e v := by
      rw [← sum_subset (inter_subset_right (s₁ := e.support)) fun v h k => by simp_all, ← sum_ite_mem, logNorm, Finsupp.sum,
        mul_sum, sum_div, ← sum_add_distrib]
      refine sum_le_sum fun v _ => ?_
      simp only [σ]; split_ifs <;> nlinarith [mul_nonneg (e v).cast_nonneg (log_q_pos v).le]
    nlinarith [(hs e he).1, (hs e he).2]
  have card : ∑ v ∈ T, (if v ∈ above K M then 1 else 0 : ℝ) ≤ 2 * (Module.finrank ℚ K * log M) :=
    le_trans (by simpa using card_le_card inter_subset_right) (card_above K hM)
  grw [← card, ← sum_le_hasSum T (fun _ _ => by positivity) hS, ← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  simp only [σ]; split_ifs
  · rw [add_assoc, show -2 * log (RamanujanSelberg.q v) = (4 : ℕ) * -(1 / 2 * log (RamanujanSelberg.q v)) by push_cast; ring, exp_nat_mul, ← mul_pow]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    generalize A * _ = x
    nlinarith [sq_nonneg (x ^ 2 - 1 / 2), sq_nonneg (x - 1 / 2)]
  · rw [add_zero, neg_mul]; exact le_add_of_nonneg_right (by positivity)

theorem frequently_le_sum {f : Place K → ℝ} (mean : HasDirichletMean f 1) (nonneg : ∀ v, 0 ≤ f v) {δ : ℝ} (hδ : 0 < δ) :
    ∃ᶠ x : ℝ in atTop, ∃ s : Finset (Place K), (∀ v ∈ s, log (RamanujanSelberg.q v) ∈ Set.Icc x (x + 1)) ∧ exp ((1 - δ) * x) ≤ ∑ v ∈ s, f v := by
  by_contra! h
  have mem {k : ℕ} {v : Place K} (hv : ⌊log (RamanujanSelberg.q v)⌋₊ = k) : log (RamanujanSelberg.q v) ∈ Set.Icc (k : ℝ) (k + 1) :=
    hv ▸ ⟨Nat.floor_le (log_q_pos v).le, (Nat.lt_floor_add_one _).le⟩
  have fin (k : ℕ) : {v : Place K | ⌊log (RamanujanSelberg.q v)⌋₊ = k}.Finite :=
    (eventually_cofinite.1 ((summable_q (K := K) one_lt_two).tendsto_cofinite_zero.eventually_lt_const (exp_pos (-2 * (k + 1))))).subset
      fun v hv => not_lt.2 (by rw [q_rpow, exp_le_exp]; linarith [(mem hv).2])
  have pos (s : ℝ) (v) : 0 ≤ f v * exp (s * log (RamanujanSelberg.q v)) := mul_nonneg (nonneg v) (exp_nonneg _)
  have sum : Summable fun v => f v * exp (-1 * log (RamanujanSelberg.q v)) := by
    refine (summable_partition (pos _) (s := fun k => (fin k).toFinset) (by simp)).2 ⟨fun _ => .of_finite,
      .of_norm_bounded_eventually_nat (summable_exp_nat_mul_iff.2 (neg_lt_zero.2 hδ)) ?_⟩
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with k hk
    rw [Finset.tsum_subtype' _ fun v => f v * exp (-1 * log (RamanujanSelberg.q v)), norm_of_nonneg (sum_nonneg fun v _ => pos _ v)]
    refine (sum_le_sum (g := fun v => f v * exp (-k)) fun v hv => mul_le_mul_of_nonneg_left
      (exp_le_exp.2 (by linarith [(mem ((fin k).mem_toFinset.1 hv)).1])) (nonneg v)).trans ?_
    grw [← sum_mul, (hk _ fun v hv => mem ((fin k).mem_toFinset.1 hv)).le, ← exp_add, exp_le_exp]
    linarith
  refine one_ne_zero (tendsto_nhds_unique mean ?_)
  simp only [q_rpow]
  refine tendsto_bdd_div_atTop_nhds_zero (.of_forall fun s => tsum_nonneg (pos _)) (eventually_mem_nhdsWithin.mono fun s hs =>
    (le_norm_self _).trans (tsum_of_norm_bounded sum.hasSum fun v => ?_)) (tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.2 ⟨((continuous_sub_right 1).tendsto' 1 0 (by simp)).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun s (h : 1 < s) => show 0 < s - 1 from sub_pos.2 h⟩)))
  have := nonneg v; have := log_q_pos v; have : 1 < s := hs
  rw [norm_of_nonneg (pos _ v)]; gcongr

end FontaineMazurTheory.Automorphy.MeanSquare
