import Gln.Reciprocity.FontaineMazur.Character.Defs
import Gln.Reciprocity.FontaineMazur.Primes.Main

noncomputable section

open Real Filter Topology Finset MeasureTheory FontaineMazurTheory.Primes

namespace FontaineMazurTheory.Character

variable {a b : ℕ → ℂ} {m n : ℂ}

theorem hasMean_iff : HasMean a m ↔ ∀ (D : ℝ → ℝ) (u v : ℝ), Continuous D → (∀ t ∉ Set.Icc u v, D t = 0) →
    Tendsto (fun x => ∑ p ∈ between (exp (x - v)) (exp (x - u)), (log p / p * D (x - log p)) • a p) atTop
      (𝓝 ((∫ u, D u) • m)) := by
  have eq {D : ℝ → ℝ} {u v : ℝ} (zero : ∀ t ∉ Set.Icc u v, D t = 0) (x : ℝ) :
      (∑' p : ℕ, if p.Prime then (log p / p * D (x - log p)) • a p else 0) =
        ∑ p ∈ between (exp (x - v)) (exp (x - u)), (log p / p * D (x - log p)) • a p := by
    refine (tsum_eq_sum fun p out => ite_eq_right_iff.2 fun hp => ?_).trans
      (sum_congr rfl fun p mem => if_pos (mem_between.1 mem).1)
    rw [zero _ fun h => out (mem_between_exp.2 ⟨hp, by linarith [h.2], by linarith [h.1]⟩), mul_zero, zero_smul]
  refine ⟨fun h D u v hD zero => (h D hD (.intro isCompact_Icc zero)).congr (eq zero), fun h D hD hs => ?_⟩
  obtain ⟨u, v, sub⟩ := bddBelow_bddAbove_iff_subset_Icc.1 ⟨hs.isCompact.bddBelow, hs.isCompact.bddAbove⟩
  have zero : ∀ t ∉ Set.Icc u v, D t = 0 := fun t ht => image_eq_zero_of_notMem_tsupport (mt (@sub t) ht)
  exact (h D u v hD zero).congr fun x => (eq zero x).symm

theorem _root_.FontaineMazurTheory.Primes.HasDensity.hasMean {a : ℕ → ℝ} {δ θ : ℝ} (h : HasDensity a δ θ) :
    HasMean (fun p => a p) δ := fun D hD hs => by
  convert (h.tendsto_primeSum hD hs).ofReal using 2 with x
  · rw [primeSum, Complex.ofReal_tsum]
    refine tsum_congr fun p => ?_
    split_ifs
    · rw [Complex.real_smul, ← Complex.ofReal_mul, mul_right_comm]
    · rfl
  · simp [Weil.deg, mul_comm]

namespace HasMean

theorem add (h : HasMean a m) (h' : HasMean b n) : HasMean (fun p => a p + b p) (m + n) := by
  rw [hasMean_iff] at *
  intro D u v hD zero
  simpa only [smul_add, sum_add_distrib] using (h D u v hD zero).add (h' D u v hD zero)

theorem mul_const (h : HasMean a m) (c : ℂ) : HasMean (fun p => a p * c) (m * c) := by
  rw [hasMean_iff] at *
  intro D u v hD zero
  simpa only [sum_mul, smul_mul_assoc] using (h D u v hD zero).mul_const c

theorem const (c : ℂ) : HasMean (fun _ => c) c := by simpa using hasDensity_one.hasMean.mul_const c

theorem sum {ι : Type*} {a : ι → ℕ → ℂ} {m : ι → ℂ} (h : ∀ i, HasMean (a i) (m i)) (s : Finset ι) :
    HasMean (fun p => ∑ i ∈ s, a i p) (∑ i ∈ s, m i) := by
  induction s using Finset.cons_induction with
  | empty => exact const 0
  | cons i s _ ih => simpa only [sum_cons] using (h i).add ih

theorem congr (h : HasMean a m) (bad : Finset ℕ) (eq : ∀ p ∉ bad, p.Prime → a p = b p) : HasMean b m := by
  rw [hasMean_iff] at *
  refine fun D u v hD zero => (h D u v hD zero).congr' ?_
  filter_upwards [bad.eventually_all.2 fun p _ => eventually_gt_atTop (log p + v)] with x hx
  refine sum_congr rfl fun p mem => ?_
  obtain ⟨hp, le, -⟩ := mem_between_exp.1 mem
  rw [eq p (fun h => by linarith [hx p h]) hp]

theorem share {a : ℕ → ℝ} {m c : ℝ} (h : HasMean (fun p => a p) m) (pos : 0 < m) {P : ℕ → Prop} [DecidablePred P]
    (bad : Finset ℕ) (le : ∀ p ∉ bad, p.Prime → a p ≤ if P p then 1 else 0) (hc : 1 < c) :
    ∀ᶠ X : ℝ in atTop, m / 4 * log c ≤ ∑ p ∈ between X (c * X) with P p, log p / p := by
  replace h := h.congr (b := fun p => (min (a p) (if P p then 1 else 0) : ℝ)) bad fun p good hp => by
    rw [min_eq_left (le p good hp)]
  have hL := log_pos hc
  let D : ContDiffBump (-log c / 2) := ⟨log c / 4, log c / 2, by positivity, by linarith⟩
  have large : 2 * (log c / 4) ≤ ∫ u, D u :=
    (volume_real_closedBall D.rIn_pos.le).ge.trans (D.measure_closedBall_le_integral volume)
  have lim := hasMean_iff.1 h D (-log c) 0 D.continuous fun t ht => D.zero_of_le_dist (by
    change log c / 2 ≤ |t - -log c / 2|
    grind)
  simp only [Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_sum, tendsto_ofReal_iff] at lim
  filter_upwards [tendsto_log_atTop.eventually (lim.eventually_const_le (u := m / 4 * log c) (by nlinarith)),
    eventually_gt_atTop 0] with X hX X0
  rw [sub_zero, sub_neg_eq_add, exp_add, exp_log X0, exp_log (by linarith), mul_comm X] at hX
  rw [sum_filter]
  refine hX.trans (sum_le_sum fun p _ => ?_)
  refine (mul_le_mul_of_nonneg_left (min_le_right ..) (mul_nonneg (weight_nonneg p) D.nonneg)).trans ?_
  split_ifs
  · simpa using mul_le_of_le_one_right (weight_nonneg p) D.le_one
  · simp

end HasMean

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {ℓ : ℕ} [Fact ℓ.Prime]

def normalTrace (σ : PadicAlgCl ℓ →+* ℂ) (w : ℕ) (τ : Gal(Ω/ℚ) → PadicAlgCl ℓ) (p : ℕ) : ℂ :=
  σ (τ (frob Ω p)) / (√p : ℝ) ^ w

end FontaineMazurTheory.Character
