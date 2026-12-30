import Gln.Reciprocity.FontaineMazur.Boxes.RandomWalk.Defs
import Gln.Reciprocity.FontaineMazur.Primes.Density

noncomputable section

open Real Finset

namespace FontaineMazurTheory.Boxes

variable {K K' A x : ℝ} {κ κ' : ℝ → ℂ} {a a' : ℕ → ℂ}

namespace IsKernel

theorem nonneg (h : IsKernel K κ) : 0 ≤ K := (norm_nonneg _).trans (h.norm_le 0)

theorem mono (h : IsKernel K κ) (le : K ≤ K') : IsKernel K' κ :=
  ⟨fun u hu => h.eq_zero u (le.trans hu), fun u => (h.norm_le u).trans le,
    fun u u' => (h.norm_sub_le u u').trans (by gcongr)⟩

theorem zero : IsKernel 0 fun _ => 0 := ⟨by simp, by simp, by simp⟩

theorem add (h : IsKernel K κ) (h' : IsKernel K' κ') : IsKernel (K + K') fun u => κ u + κ' u where
  eq_zero u hu := by
    rw [h.eq_zero u (by linarith [h'.nonneg]), h'.eq_zero u (by linarith [h.nonneg]), add_zero]
  norm_le u := norm_add_le_of_le (h.norm_le u) (h'.norm_le u)
  norm_sub_le u u' := by
    rw [add_sub_add_comm, add_mul]
    exact norm_add_le_of_le (h.norm_sub_le u u') (h'.norm_sub_le u u')

theorem sum {ι : Type*} {s : Finset ι} {K : ι → ℝ} {κ : ι → ℝ → ℂ} (h : ∀ i ∈ s, IsKernel (K i) (κ i)) :
    IsKernel (∑ i ∈ s, K i) fun u => ∑ i ∈ s, κ i u := by
  induction s using Finset.cons_induction with
  | empty => simpa using zero
  | cons i s hi ih => simpa only [sum_cons] using (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem const_mul (h : IsKernel K κ) {c : ℂ} (le : ‖c‖ ≤ A) (one_le : 1 ≤ A) :
    IsKernel (A * K) fun u => c * κ u where
  eq_zero u hu := by rw [h.eq_zero u (by nlinarith [h.nonneg]), mul_zero]
  norm_le u := norm_mul_le_of_le le (h.norm_le u)
  norm_sub_le u u' := by rw [← mul_sub, mul_assoc]; exact norm_mul_le_of_le le (h.norm_sub_le u u')

theorem comp_add (h : IsKernel K κ) {v : ℝ} (le : |v| ≤ A) : IsKernel (K + A) fun u => κ (u + v) := by
  have h' : IsKernel (K + A) κ := h.mono (by linarith [abs_nonneg v])
  refine ⟨fun u hu => h.eq_zero _ ?_, fun u => h'.norm_le _, fun u u' => ?_⟩
  · have := abs_sub (u + v) v
    rw [add_sub_cancel_right] at this
    linarith
  · simpa using h'.norm_sub_le (u + v) (u' + v)

theorem continuous (h : IsKernel K κ) : Continuous κ :=
  (LipschitzWith.of_dist_le' (K := K) fun u u' => by simpa [dist_eq_norm] using h.norm_sub_le u u').continuous

theorem hasSum (h : IsKernel K κ) (a : ℕ → ℂ) {u v : ℝ} (hu : u ≤ x - K) (hv : x + K ≤ v) :
    HasSum (fun p : ℕ => if p.Prime then (log p / p) • (κ (x - log p) * a p) else 0)
      (∑ p ∈ Primes.between (exp u) (exp v), (log p / p) • (κ (x - log p) * a p)) := by
  rw [← sum_congr rfl fun p hp => if_pos (e := (0 : ℂ)) (t := (log p / p) • (κ (x - log p) * a p))
    (Primes.mem_between.1 hp).1]
  refine hasSum_sum_of_ne_finset_zero fun p hp => ?_
  split_ifs with prime
  · rw [h.eq_zero, zero_mul, smul_zero]
    contrapose! hp
    rw [abs_lt] at hp
    exact Primes.mem_between_exp.2 ⟨prime, by linarith, by linarith⟩
  · rfl

theorem smoothMean_eq (h : IsKernel K κ) (a : ℕ → ℂ) {u v : ℝ} (hu : u ≤ x - K) (hv : x + K ≤ v) :
    smoothMean κ a x = ∑ p ∈ Primes.between (exp u) (exp v), (log p / p) • (κ (x - log p) * a p) :=
  (h.hasSum a hu hv).tsum_eq

theorem smoothMean_add (h : IsKernel K κ) (h' : IsKernel K' κ') (a : ℕ → ℂ) (x : ℝ) :
    smoothMean (fun u => κ u + κ' u) a x = smoothMean κ a x + smoothMean κ' a x := by
  rw [smoothMean, smoothMean, smoothMean,
    ← (h.hasSum a le_rfl le_rfl).summable.tsum_add (h'.hasSum a le_rfl le_rfl).summable]
  exact tsum_congr fun p => by split_ifs <;> simp only [add_mul, smul_add, add_zero]

theorem smoothMean_sum {ι : Type*} {s : Finset ι} {K : ι → ℝ} {κ : ι → ℝ → ℂ}
    (h : ∀ i ∈ s, IsKernel (K i) (κ i)) (a : ℕ → ℂ) (x : ℝ) :
    smoothMean (fun u => ∑ i ∈ s, κ i u) a x = ∑ i ∈ s, smoothMean (κ i) a x := by
  induction s using Finset.cons_induction with
  | empty => simp [smoothMean]
  | cons i s hi ih =>
    have h' : ∀ j ∈ s, IsKernel (K j) (κ j) := fun j hj => h j (by simp [hj])
    simp only [sum_cons]
    rw [(h i (by simp)).smoothMean_add (sum h'), ih h']

theorem smoothMean_add_right (h : IsKernel K κ) (a a' : ℕ → ℂ) (x : ℝ) :
    smoothMean κ (fun p => a p + a' p) x = smoothMean κ a x + smoothMean κ a' x := by
  simp only [h.smoothMean_eq _ le_rfl le_rfl, mul_add, smul_add, sum_add_distrib]

end IsKernel

theorem smoothMean_const_mul (c : ℂ) (κ : ℝ → ℂ) (a : ℕ → ℂ) (x : ℝ) :
    smoothMean (fun u => c * κ u) a x = c * smoothMean κ a x := by
  rw [smoothMean, smoothMean, ← tsum_mul_left]
  exact tsum_congr fun p => by split_ifs <;> simp only [mul_assoc, mul_smul_comm, mul_zero]

theorem smoothMean_const_mul_right (c : ℂ) (κ : ℝ → ℂ) (a : ℕ → ℂ) (x : ℝ) :
    smoothMean κ (fun p => c * a p) x = c * smoothMean κ a x := by
  rw [← smoothMean_const_mul]
  simp only [smoothMean, mul_assoc, mul_left_comm c]

theorem smoothMean_comp_add (v : ℝ) (κ : ℝ → ℂ) (a : ℕ → ℂ) (x : ℝ) :
    smoothMean (fun u => κ (u + v)) a x = smoothMean κ a (x + v) := by
  simp only [smoothMean, sub_add_eq_add_sub]

theorem sum_weight_between_le {u v : ℝ} (le : u ≤ v) :
    ∑ p ∈ Primes.between (exp u) (exp v), log p / p ≤ 4 * (v - u + 1) :=
  Primes.sum_weight_le (u := u) (sub_nonneg.2 le) fun p hp => by simpa using Primes.mem_between_exp.1 hp

theorem norm_sum_between_le {u v : ℝ} (le : u ≤ v) (h : ∀ p, ‖a p‖ ≤ A) :
    ‖∑ p ∈ Primes.between (exp u) (exp v), (log p / p) • a p‖ ≤ 4 * (v - u + 1) * A := by
  have := (norm_nonneg _).trans (h 0)
  grw [← sum_weight_between_le le, sum_mul]
  refine norm_sum_le_of_le _ fun p _ => ?_
  have := Primes.weight_nonneg p
  rw [norm_smul, norm_of_nonneg this]
  gcongr
  exact h p

theorem IsKernel.norm_smoothMean_le (h : IsKernel K κ) (ha : ∀ p, ‖a p‖ ≤ A) (x : ℝ) :
    ‖smoothMean κ a x‖ ≤ 4 * (2 * K + 1) * (K * A) := by
  rw [h.smoothMean_eq a le_rfl le_rfl]
  exact (norm_sum_between_le (by linarith [h.nonneg]) fun p => norm_mul_le_of_le (h.norm_le _) (ha p)).trans_eq
    (by ring)

theorem IsKernel.norm_smoothMean_sub_le (h : IsKernel K κ) (ha : ∀ p, ‖a p‖ ≤ A) (x y : ℝ) :
    ‖smoothMean κ a x - smoothMean κ a y‖ ≤ 8 * (2 * K + 3) * (K * A) * |x - y| := by
  have hK := h.nonneg
  have hA := (norm_nonneg _).trans (ha 0)
  rcases le_total |x - y| 1 with le | le
  · have := abs_le.1 le
    rw [h.smoothMean_eq a (u := x - K - 1) (v := x + K + 1) (by linarith) (by linarith),
      h.smoothMean_eq a (u := x - K - 1) (v := x + K + 1) (by linarith) (by linarith), ← sum_sub_distrib]
    simp only [← smul_sub, ← sub_mul]
    refine (norm_sum_between_le (A := K * |x - y| * A) (by linarith) fun p => norm_mul_le_of_le
      (by simpa using h.norm_sub_le (x - log p) (y - log p)) (ha p)).trans ?_
    have : 0 ≤ (2 * K + 3) * (K * A) * |x - y| := by positivity
    linarith
  · grw [norm_sub_le_of_le (h.norm_smoothMean_le ha x) (h.norm_smoothMean_le ha y), ← le]
    nlinarith [mul_nonneg hK hA]

theorem abs_exp_sub_exp_le {u v M : ℝ} (hu : u ≤ M) (hv : v ≤ M) : |exp u - exp v| ≤ exp M * |u - v| := by
  simpa using (convex_Iic M).norm_image_sub_le_of_norm_deriv_le (f := exp) (C := exp M)
    (fun _ _ => differentiableAt_exp) (fun y hy => by simpa using hy) hv hu

theorem norm_exp_smul_sub_le {β U u v : ℝ} {c c' : ℂ} (hu : |u| ≤ U) (hv : |v| ≤ U) (hc : ‖c‖ ≤ A)
    (h : ‖c - c'‖ ≤ K * |u - v|) : ‖exp (β * u) • c‖ ≤ exp (|β| * U) * A ∧
    ‖exp (β * u) • c - exp (β * v) • c'‖ ≤ exp (|β| * U) * (|β| * A + K) * |u - v| := by
  have le {u : ℝ} (hu : |u| ≤ U) : β * u ≤ |β| * U := (le_abs_self _).trans (by rw [abs_mul]; gcongr)
  have bound {u : ℝ} (hu : |u| ≤ U) : ‖exp (β * u)‖ ≤ exp (|β| * U) := by simpa using le hu
  constructor
  · grw [norm_smul, bound hu, hc]
  · rw [show exp (β * u) • c - exp (β * v) • c' =
      (exp (β * u) - exp (β * v)) • c + exp (β * v) • (c - c') by module]
    grw [norm_add_le, norm_smul, norm_smul, bound hv, h, norm_eq_abs, abs_exp_sub_exp_le (le hu) (le hv), hc]
    rw [← mul_sub, abs_mul]
    exact le_of_eq (by ring)

theorem exists_meanSlope_le (β K A U : ℝ) : ∃ C > (0 : ℝ), ∀ {κ a}, IsKernel K κ → (∀ p, ‖a p‖ ≤ A) →
    ∀ x {u}, |u| ≤ U → ‖meanSlope β κ a x u‖ ≤ C ∧
      ∀ {v}, |v| ≤ U → ‖meanSlope β κ a x u - meanSlope β κ a x v‖ ≤ C * |u - v| := by
  refine ⟨max (max (exp (|β| * U) * (4 * (2 * K + 1) * (K * A)))
    (exp (|β| * U) * (|β| * (4 * (2 * K + 1) * (K * A)) + 8 * (2 * K + 3) * (K * A)))) 1, by positivity,
    fun {κ a} h ha x u hu => ?_⟩
  have key {v} (hv : |v| ≤ U) := norm_exp_smul_sub_le (β := β) hu hv (h.norm_smoothMean_le ha (x + u))
    ((h.norm_smoothMean_sub_le ha (x + u) (x + v)).trans_eq (by rw [add_sub_add_left_eq_sub]))
  exact ⟨(key hu).1.trans (le_max_of_le_left (le_max_left ..)), fun hv => (key hv).2.trans
    (mul_le_mul_of_nonneg_right (le_max_of_le_left (le_max_right ..)) (abs_nonneg _))⟩

end FontaineMazurTheory.Boxes
