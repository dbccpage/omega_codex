import Gln.GaussianModel.Foundations.Zeros.EulerProduct.FactorLogarithms

noncomputable section
namespace GaussianFoundations.Zeros
open Complex Filter Topology Set MeasureTheory Statement LFun

theorem factorAt_roots {a : ℝ → ℂ} {p : ℕ} {A : Multiset ℂ} {s : ℂ} (hp : p.Prime) (hα : ∀ z ∈ A, ‖z‖ ≤ 1)
    (ha : ∀ j : ℕ+, a ((j : ℕ) * Real.log p) = (A.map (· ^ (j : ℕ))).sum) (hs : 0 < s.re) :
    factorAt a p s = (A.map fun z => 1 - z * (p : ℂ) ^ (-s)).prod⁻¹ := by
  have hx : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_natCast_cpow_of_pos hp.pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by simpa)
  simp only [factorAt, ha, neg_mul_comm, cpow_nat_mul]
  clear ha
  generalize (p : ℂ) ^ (-s) = x at hx
  suffices ∃ l, HasSum (fun j : ℕ+ => (A.map (· ^ (j : ℕ))).sum / (j : ℕ) * x ^ (j : ℕ)) l ∧
      (A.map fun z => 1 - z * x).prod⁻¹ = exp l by
    obtain ⟨l, h1, h2⟩ := this; rw [h1.tsum_eq, h2]
  induction A using Multiset.induction with
  | empty => exact ⟨0, by simp, by simp⟩
  | cons z A ih =>
    rw [Multiset.forall_mem_cons] at hα
    obtain ⟨l, h1, h2⟩ := ih hα.2
    have hz : ‖z * x‖ < 1 := by grw [norm_mul, hα.1, one_mul]; exact hx
    have h3 := (PNat.coe_injective.hasSum_iff fun j hj => by
      simp [show j = 0 from Nat.eq_zero_of_not_pos fun h => hj ⟨⟨j, h⟩, rfl⟩]).2 (hasSum_taylorSeries_neg_log hz)
    refine ⟨_, (h3.add h1).congr_fun fun j => by simp; ring, ?_⟩
    rw [exp_add, exp_neg, exp_log (sub_ne_zero.2 fun h => by simp [← h] at hz), ← h2, Multiset.map_cons,
      Multiset.prod_cons, mul_inv]

theorem factorAt_one {p : ℕ} {s : ℂ} (hp : p.Prime) (hs : 0 < s.re) : factorAt 1 p s = (1 - (p : ℂ) ^ (-s))⁻¹ := by
  simpa using factorAt_roots (a := 1) (A := {1}) hp (by simp) (by simp) hs

namespace LFun
variable {κ s : ℂ}

def decay (κ : ℂ) (ξ : ℝ) : ℂ := exp (-κ * (|ξ| : ℝ))

theorem measurable_decay : Measurable (decay κ) := by unfold decay; fun_prop

theorem norm_decay (hκ : 0 ≤ κ.re) (ξ : ℝ) : ‖decay κ ξ‖ ≤ 1 := by simp [decay, norm_exp]; positivity

theorem archimedean_k1_decay_sub_add_two (hκ : 0 ≤ κ.re) (hs : 0 < s.re) :
    arch k1 (decay κ) s - arch k1 (decay (κ + 2)) s = 1 / (1 + κ) - 1 / (s + κ) := by
  have h1 : (-(1 + κ)).re < 0 := by simp only [neg_re, add_re, one_re]; linarith
  have h2 : (-(s + κ)).re < 0 := by simp only [neg_re, add_re]; linarith
  have := integral_sub (integrableOn_exp_mul_complex_Ioi h1 0) (integrableOn_exp_mul_complex_Ioi h2 0)
  simp only [integral_exp_mul_complex_Ioi h1, integral_exp_mul_complex_Ioi h2, ofReal_zero, mul_zero, exp_zero,
    neg_div_neg_eq] at this
  rw [← this, arch, arch, ← integral_sub (dom_k1.integrable_mul measurable_decay (norm_decay hκ) hs)
    (dom_k1.integrable_mul measurable_decay (norm_decay (by simp; linarith)) hs)]
  refine setIntegral_congr_fun measurableSet_Ioi fun ξ (hξ : 0 < ξ) => ?_
  have h0 : 1 - exp (-2 * ξ) ≠ 0 := sub_ne_zero.2 fun h => by simpa [norm_exp, hξ.ne'] using congrArg norm h.symm
  simp only [decay, k1, abs_of_pos hξ, neg_add, add_mul, exp_add, neg_one_mul]
  generalize exp (-2 * ξ) = e at h0
  field_simp

theorem archimedean_k0_decay_sub_add_two (hκ : 0 ≤ κ.re) (hs : 0 < s.re) :
    arch k0 (decay κ) s - arch k0 (decay (κ + 2)) s = (s - 1) / (1 + κ) - log (s + κ) + log (1 + κ) := by
  have hf (s : ℂ) (hs : 0 < s.re) := (hasDerivAt_archimedean_k0 measurable_decay (norm_decay hκ) hs).fun_sub
    (hasDerivAt_archimedean_k0 measurable_decay (norm_decay (κ := κ + 2) (by simp; linarith)) hs)
  have hg (s : ℂ) (hs : 0 < s.re) := ((((hasDerivAt_id' s).sub_const 1).div_const (1 + κ)).fun_sub
    (((hasDerivAt_id' s).add_const κ).clog (.inl (by simp; linarith)))).add_const (log (1 + κ))
  exact (isOpen_re 0).eqOn_of_deriv_eq (convex_halfSpace_re_gt 0).isPreconnected
    (fun s h => (hf s h).differentiableAt.differentiableWithinAt) (fun s h => (hg s h).differentiableAt.differentiableWithinAt)
    (fun s h => by rw [(hf s h).deriv, (hg s h).deriv, archimedean_k1_decay_sub_add_two hκ h]) (x := 1) (by simp) (by simp [arch, k0]) hs

theorem archimedean_k0_decay_sub_eq_sum (hκ : 0 ≤ κ.re) (hs : 0 < s.re) (n : ℕ) :
    arch k0 (decay κ) s - arch k0 (decay (κ + 2 * n)) s = (s - 1) * ∑ j ∈ Finset.range n, (1 + (κ + 2 * j))⁻¹ +
      ∑ j ∈ Finset.range n, (log (1 + (κ + 2 * j)) - log (s + (κ + 2 * j))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_succ, mul_add_one, ← add_assoc]
    linear_combination ih + archimedean_k0_decay_sub_add_two (κ := κ + 2 * n) (by simp; positivity) hs

theorem tendsto_archimedean_k0_decay (hκ : 0 ≤ κ.re) (hs : 0 < s.re) :
    Tendsto (fun n : ℕ => arch k0 (decay (κ + 2 * n)) s) atTop (𝓝 0) := by
  have hn (n : ℕ) := norm_decay (κ := κ + 2 * n) (by simp; positivity)
  rw [← integral_zero ℝ ℂ (μ := volume.restrict (Ioi 0))]
  refine tendsto_integral_of_dominated_convergence _ (fun n => (dom_k0.integrable_mul measurable_decay (hn n) hs).1)
    ((dom_k0.integrable hs).norm.const_mul 1) (fun n => .of_forall fun ξ => norm_mul_le_of_le (hn n ξ) le_rfl)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun ξ (hξ : 0 < ξ) => ?_)
  have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := decay 2 ξ) (by simp [decay, norm_exp, hξ.ne'])).mul_const
    (decay κ ξ * k0 s ξ)
  rw [zero_mul] at this
  refine this.congr fun n => ?_
  simp only [decay, ← exp_nat_mul, ← mul_assoc, ← exp_add]; congr 2; ring

end LFun

theorem factorAtInfinity_exp {κ : ℂ} (hκ : 0 ≤ κ.re) : ∃ B : ℂ, ∀ s : ℂ, 0 < s.re →
    factorAtInfinity (fun ξ => exp (-κ * ξ)) s = exp ((s - 1) * B) * Gamma ((s + κ) / 2) / Gamma ((1 + κ) / 2) := by
  set b := fun n : ℕ => ∑ j ∈ Finset.range (n + 1), (1 + (κ + 2 * j))⁻¹ - log n / 2
  have lim {s : ℂ} (hs : 0 < s.re) := ((tendsto_archimedean_k0_decay hκ hs).comp (tendsto_add_atTop_nat 1)).const_sub (arch k0 (decay κ) s)
  have ne {s : ℂ} (hs : 0 < s.re) (j : ℕ) : s + (κ + 2 * j) ≠ 0 := ne_zero_of_re_pos (by simp; positivity)
  obtain ⟨B, hB⟩ : ∃ B, Tendsto b atTop (𝓝 B) := by
    refine ⟨_, ((((lim (s := 3) (by simp)).add (((tendsto_const_div_atTop_nhds_zero_nat (3 + κ)).add_const 2).clog
      (by simp))).sub_const (log (1 + κ))).div_const 2).congr' ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have e : 1 + (κ + 2 * (n + 1 : ℕ)) = (n : ℝ) * ((3 + κ) / n + 2) := by push_cast; field_simp; ring
    have h1 := Finset.sum_range_sub' (fun j : ℕ => log (1 + (κ + 2 * j))) (n + 1)
    rw [e, log_ofReal_mul (by positivity) (right_ne_zero_of_mul (e ▸ ne (s := 1) (by simp) (n + 1)))] at h1
    simp only [show ∀ j : ℕ, 1 + (κ + 2 * (j + 1 : ℕ)) = 3 + (κ + 2 * j) by intro j; push_cast; ring,
      Nat.cast_zero, mul_zero, add_zero, natCast_log] at h1
    simp only [Function.comp, archimedean_k0_decay_sub_eq_sum (s := 3) hκ (by simp), h1, b]; ring
  refine ⟨B, fun s hs => ?_⟩
  have e : arch k0 (fun ξ => exp (-κ * ξ)) s = arch k0 (decay κ) s - 0 := by
    rw [sub_zero]; exact setIntegral_congr_fun measurableSet_Ioi fun ξ (hξ : 0 < ξ) => by simp [decay, abs_of_pos hξ]
  rw [factorAtInfinity_eq, e, eq_div_iff (Gamma_ne_zero_of_re_pos (by simp; positivity))]
  refine tendsto_nhds_unique_of_eventuallyEq ((lim hs).cexp.mul (GammaSeq_tendsto_Gamma _))
    ((hB.const_mul _).cexp.mul (GammaSeq_tendsto_Gamma _)) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 (j : ℕ) : exp (log (1 + (κ + 2 * j)) - log (s + (κ + 2 * j))) = ((1 + κ) / 2 + j) / ((s + κ) / 2 + j) := by
    rw [exp_sub, exp_log (ne hs j), exp_log (ne (by simp) j), ← div_div_div_cancel_right₀ two_ne_zero]; congr 1 <;> ring
  simp only [Function.comp, archimedean_k0_decay_sub_eq_sum hκ hs, exp_add, exp_sum, h1, Finset.prod_div_distrib, GammaSeq, cpow_def_of_ne_zero h0, b]
  have h2 : ∏ j ∈ Finset.range (n + 1), ((1 + κ) / 2 + j) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => ne_zero_of_re_pos (by simp; positivity)
  rw [mul_assoc, div_mul_div_cancel₀' h2]
  simp only [← mul_div_assoc, ← mul_assoc, ← exp_add]; congr 3; ring

theorem classical_factors {n : ℕ} (k : Fin n → ℂ) (α : ℕ → Fin n → ℂ) (hk : ∀ i, 0 ≤ (k i).re) (hα : ∀ p i, ‖α p i‖ ≤ 1) :
    ∃ (a : ℝ → ℂ) (B : ℂ), Measurable a ∧ (∀ ξ, ‖a ξ‖ ≤ n) ∧ ∀ s : ℂ, 0 < s.re →
      factorAtInfinity a s = exp ((s - 1) * B) * ∏ i, Gamma ((s + k i) / 2) / Gamma ((1 + k i) / 2) ∧
      ∀ p : ℕ, p.Prime → factorAt a p s = ∏ i, (1 - α p i * (p : ℂ) ^ (-s))⁻¹ := by
  choose B e using fun i => factorAtInfinity_exp (hk i)
  let f (x : Nat.Primes × ℕ+) := (x.2 : ℕ) * Real.log x.1.1
  have inj : f.Injective := fun ⟨p, i⟩ ⟨q, j⟩ h => by
    simp only [f, ← Real.log_pow] at h
    obtain ⟨h, h'⟩ := p.2.pow_inj' q.2 i.ne_zero j.ne_zero
      (mod_cast Real.log_injOn_pos (mem_Ioi.2 (pow_pos (Nat.cast_pos.2 p.2.pos) _)) (mem_Ioi.2 (pow_pos (Nat.cast_pos.2 q.2.pos) _)) h)
    exact Prod.ext (Subtype.ext h) (PNat.eq h')
  let a := f.extend (fun x => ∑ i, α x.1 i ^ (x.2 : ℕ)) fun ξ => ∑ i, decay (k i) ξ
  have few : {ξ | ∑ i, decay (k i) ξ ≠ a ξ}.Countable := (countable_range f).mono fun ξ => not_imp_comm.1 fun h => (f.extend_apply' _ (fun ξ => ∑ i, decay (k i) ξ) _ h).symm
  refine ⟨a, ∑ i, B i, (Finset.measurable_fun_sum _ fun _ _ => measurable_decay).measurable_of_countable_ne few, fun ξ => ?_, fun s hs => ⟨?_, fun p hp => ?_⟩⟩
  · simp only [a, Function.extend]
    split_ifs <;> refine (norm_sum_le_of_le _ (n := 1) fun i _ => ?_).trans (by simp)
    exacts [(norm_pow _ _).trans_le (pow_le_one₀ (norm_nonneg _) (hα _ _)), norm_decay (hk i) ξ]
  · simp only [Finset.mul_sum, exp_sum, ← Finset.prod_mul_distrib, ← mul_div_assoc, ← e _ s hs, factorAtInfinity_eq]
    rw [← exp_sum]; congr 1
    refine (integral_congr_ae ((few.ae_notMem _).mono fun ξ h => ?_)).trans ((integral_finsetSum .univ fun i _ =>
      dom_k0.integrable_mul measurable_decay (norm_decay (hk i)) hs).trans (Finset.sum_congr rfl fun i _ =>
      setIntegral_congr_fun measurableSet_Ioi fun ξ h => by simp [decay, abs_of_pos h.out]))
    simp only [← not_not.1 h, Finset.sum_mul]
  · rw [factorAt_roots (A := Finset.univ.val.map (α p)) hp (Multiset.forall_mem_map_iff.2 fun i _ => hα p i)
      (fun j => (inj.extend_apply _ _ (⟨p, hp⟩, j)).trans (by rw [Multiset.map_map]; rfl)) hs, Multiset.map_map, Finset.prod_inv_distrib]
    rfl

end GaussianFoundations.Zeros
