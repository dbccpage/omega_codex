import Gln.Reciprocity.FontaineMazur.Primes.Contour
import Gln.Reciprocity.FontaineMazur.Primes.Sums

noncomputable section

open Real MeasureTheory Filter Topology FontaineMazurTheory.Weil

namespace FontaineMazurTheory.Primes

def coefficients (a : ℕ → ℝ) (n : ℕ) : ℂ := if n.Prime then (log n * a n : ℝ) else 0

variable {a : ℕ → ℝ} {δ : ℝ}

theorem Continues.abs_primeSum_plateau_sub_le (h : Continues (coefficients a) δ) :
    ∃ K > 0, ∀ w α β : ℝ, 0 < w → w ≤ 1 → 0 ≤ α → α ≤ β →
      |primeSum a (plateau w α β) - δ * (β - α)| ≤ K / w ^ 6 * exp (-(2 / 5) * α) := by
  obtain ⟨K, hK, bound⟩ := h.norm_tsum_sub_le
  obtain ⟨M, hM, derivs⟩ := exists_abs_iteratedDeriv_plateau_le 6
  refine ⟨K * (1 + M) * (5 / 2), by positivity, fun w α β hw hw' hα le => ?_⟩
  have main := bound _ (isTest_plateau hw α β) fun v hv => plateau_of_le hw le (hv.trans hα)
  have sum : ∑' n : ℕ, coefficients a n / n * plateau w α β (log n) = primeSum a (plateau w α β) := by
    rw [primeSum, Complex.ofReal_tsum]
    congr with n
    unfold coefficients
    split_ifs <;> push_cast <;> ring
  rw [sum, deg_plateau hw le] at main
  norm_cast at main
  refine main.trans ?_
  have int : ∫ v, (|plateau w α β v| + |iteratedDeriv 6 (plateau w α β) v|) * exp (-(2 / 5) * v) ≤
      ∫ v in Set.Ioi α, (1 + M) / w ^ 6 * exp (-(2 / 5) * v) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ici α), integral_Ici_eq_integral_Ioi]
    · refine integral_mono_of_nonneg (.of_forall fun v => by positivity)
        ((integrableOn_exp_mul_Ioi (by norm_num) α).const_mul _) (.of_forall fun v => ?_)
      dsimp only
      grw [abs_plateau_le, derivs 6 le_rfl w hw, add_div,
        ← one_le_one_div (by positivity) (pow_le_one₀ (n := 6) hw.le hw')]
    · intro v hv
      have zero : plateau w α β =ᶠ[𝓝 v] fun _ => 0 :=
        (eventually_le_nhds (not_le.1 hv)).mono fun _ => plateau_of_le hw le
      simp [zero.iteratedDeriv_eq, zero.eq_of_nhds]
  rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num)] at int
  grw [int]
  exact le_of_eq (by ring)

theorem primeSum_plateau (a : ℕ → ℝ) {w α β : ℝ} (hw : 0 < w) (le : α ≤ β) :
    primeSum a (plateau w α β) =
      ∑ p ∈ between (exp α) (exp (β + w)), log p / p * a p * plateau w α β (log p) :=
  primeSum_eq_sum (fun _ hp => (mem_between.1 hp).1) fun _ hp _ ne => mem_between_exp.2
    ⟨hp, le_of_not_ge (mt (plateau_of_le hw le) ne), le_of_not_ge (mt (plateau_of_ge hw le) ne)⟩

theorem Continues.hasDensity (h : Continues (coefficients a) δ) (hδ : 0 < δ)
    (nonneg : ∀ p, 0 ≤ a p) (le_one : ∀ p, a p ≤ 1) : HasDensity a δ (1 / 20) := by
  obtain ⟨K, hK, bound⟩ := h.abs_primeSum_plateau_sub_le
  refine .of_large hδ (by norm_num) (by norm_num) nonneg le_one (K + δ) ?_
  filter_upwards [eventually_ge_atTop 8] with u hu v le
  set w := exp (-(1 / 20) * u) with eq
  have hw : 0 < w := exp_pos _
  have hw' : w ≤ 1 := exp_le_one_iff.2 (by linarith)
  have pos (p : ℕ) : 0 ≤ log p / p * a p := mul_nonneg (weight_nonneg p) (nonneg p)
  have near {α β : ℝ} (hα : u - 1 ≤ α) (le : α ≤ β) :
      |primeSum a (plateau w α β) - δ * (β - α)| ≤ K * w := by
    grw [bound w α β hw hw' (by linarith) le, div_mul_eq_mul_div, mul_div_assoc, eq, ← exp_nat_mul,
      ← exp_sub]
    gcongr
    push_cast
    linarith
  rw [abs_le]
  constructor
  · obtain long | short := le_total u (v - w)
    · have : primeSum a (plateau w u (v - w)) ≤ ∑ p ∈ between (exp u) (exp v), log p / p * a p := by
        rw [primeSum_plateau a hw long, sub_add_cancel]
        exact Finset.sum_le_sum fun p _ => mul_le_of_le_one_right (pos p) (plateau_le_one ..)
      linarith [(abs_le.1 (near (by linarith) long)).1]
    · nlinarith [Finset.sum_nonneg fun p (_ : p ∈ between (exp u) (exp v)) => pos p]
  · have long : u - w ≤ v := by linarith
    have : ∑ p ∈ between (exp u) (exp v), log p / p * a p ≤ primeSum a (plateau w (u - w) v) := by
      rw [primeSum_plateau a hw long]
      refine le_trans (Finset.sum_le_sum fun p hp => ?_) (Finset.sum_le_sum_of_subset_of_nonneg
        (between_mono (exp_le_exp.2 (by linarith)) (exp_le_exp.2 (by linarith)))
        fun p _ _ => mul_nonneg (pos p) (plateau_nonneg hw long _))
      obtain ⟨-, h₁, h₂⟩ := mem_between_exp.1 hp
      rw [plateau_eq_one hw (by linarith) h₂, mul_one]
    linarith [(abs_le.1 (near (by linarith) long)).2]

end FontaineMazurTheory.Primes
