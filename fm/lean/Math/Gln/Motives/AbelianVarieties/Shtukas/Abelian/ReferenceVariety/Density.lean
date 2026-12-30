import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.ClassicalStatements
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.RepresentationVirtualLattice

noncomputable section
namespace ShtukaTheory.Abelian.Reference
open Filter Topology Finset Real

variable {A B : Set ℕ} {ε δ : ℝ}

theorem DensityLE.mono (h : DensityLE A ε) (s : B ⊆ A) : DensityLE B ε := Filter.Eventually.mono h fun _ h =>
  le_trans (mod_cast card_le_card fun p m => by simp only [mem_filter] at m ⊢; exact ⟨m.1, s m.2⟩) h

open Classical in
theorem DensityLE.union (h : DensityLE A ε) (k : DensityLE B δ) : DensityLE (A ∪ B) (ε + δ) := by
  filter_upwards [h, k] with x h k
  refine le_trans ?_ ((add_le_add h k).trans_eq (add_mul _ _ _).symm)
  exact_mod_cast le_trans (card_le_card fun p m => by simpa [and_or_left] using m) (card_union_le _ _)

def Thin (A : Set ℕ) : Prop := ∀ ε > 0, DensityLE A ε

theorem Thin.mono (h : Thin A) (s : B ⊆ A) : Thin B := fun ε p => (h ε p).mono s

theorem Thin.union (h : Thin A) (k : Thin B) : Thin (A ∪ B) := fun ε p =>
  add_halves ε ▸ (h _ (half_pos p)).union (k _ (half_pos p))

theorem sqrt_le_primes (pos : 0 < ε) : ∀ᶠ x : ℕ in atTop, √x ≤ ε * #(Nat.primesLE x) := by
  have small {c : ℝ} (h : 0 < c) : ∀ᶠ x : ℕ in atTop, log x ≤ c * √x := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually ((isLittleO_log_rpow_atTop one_half_pos).def h)] with x h
    rw [← sqrt_eq_rpow, norm_of_nonneg (sqrt_nonneg _)] at h
    exact le_of_abs_le h
  filter_upwards [small (c := ε / 4) (by positivity), small (c := 1 / 8) (by norm_num), eventually_ge_atTop 2] with x a b two
  have two : (2 : ℝ) ≤ x := mod_cast two
  have l : 0 < log x := log_pos (by linarith)
  have s := mul_self_sqrt (x.cast_nonneg (α := ℝ))
  have s' : √x ≤ x := sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have : log (x + 1) ≤ log (x ^ 2) := log_le_log (by linarith) (by nlinarith)
  rw [log_pow, Nat.cast_ofNat] at this
  have k : x / 4 ≤ Nat.primeCounting x * log x := by nlinarith [(div_le_iff₀ l).1 (Chebyshev.pi_ge x), log_two_gt_d9]
  rw [Nat.primesLE_card_eq_primeCounting]
  exact le_of_mul_le_mul_right (by nlinarith [mul_le_mul_of_nonneg_left a (sqrt_nonneg x)]) l

open Classical in
theorem many_of_not_thin (h : ¬ Thin A) : ∃ᶠ x : ℕ in atTop, √x ≤ #{p ∈ Nat.primesLE x | p ∈ A} := fun k =>
  h fun _ pos => (k.and (sqrt_le_primes pos)).mono fun _ h => (not_le.1 h.1).le.trans h.2

theorem thin_lt (n : ℕ) : Thin (Set.Iio n) := fun ε pos => by
  filter_upwards [sqrt_le_primes pos, eventually_ge_atTop (n ^ 2)] with x a b
  refine le_trans (le_trans ?_ (le_sqrt_of_sq_le (x := n) (mod_cast b))) a
  exact_mod_cast (card_le_card (t := range n) fun p m => by simp_all).trans (card_range n).le

theorem thin_exists {A : ℕ → Set ℕ} (n : ℕ) (h : ∀ k, Thin (A k)) : Thin {p | ∃ k ≤ n, p ∈ A k} := by
  induction n with
  | zero => simpa using h 0
  | succ n ih =>
    refine (ih.union (h (n + 1))).mono ?_
    rintro p ⟨k, _ | l, m⟩
    exacts [.inr m, .inl ⟨k, l, m⟩]

open Classical in
theorem Thin.rare (h : Thin A) {I : Index} {x : I → ℝ} (t : Tendsto x I.𝒰 atTop) : I.Rare x fun _ => A := by
  refine Tendsto.comp (g := fun x => ∑ q ∈ Galois.window ∅ x with q ∈ A, log q / q) (tendsto_order.2 ⟨fun a lt =>
    .of_forall fun _ => lt.trans_le (sum_nonneg fun q _ => div_nonneg (log_natCast_nonneg q) q.cast_nonneg), fun ε pos => ?_⟩) t
  have two : Tendsto (fun x : ℝ => exp (1 / 2) * x) atTop atTop := tendsto_id.const_mul_atTop (exp_pos _)
  have l4 : 0 < log 4 := log_pos (by norm_num)
  filter_upwards [two.eventually (Chebyshev.eventually_primeCounting_le one_pos), two.eventually_gt_atTop 1,
    (tendsto_nat_floor_atTop.comp two).eventually (h (ε / 2 / (log 4 + 1) / exp (1 / 2)) (by positivity)),
    eventually_gt_atTop 0] with x a one b x0
  have l := log_pos one
  refine lt_of_le_of_lt ?_ (half_lt_self pos)
  calc _ ≤ ∑ q ∈ Galois.window ∅ x with q ∈ A, log (exp (1 / 2) * x) / x := sum_le_sum fun q m => by
        obtain ⟨-, -, a, b⟩ := Galois.mem_window.1 (mem_filter.1 m).1
        exact div_le_div₀ l.le (log_le_log (x0.trans_le a) b) x0 a
    _ ≤ ε / 2 / (log 4 + 1) / exp (1 / 2) * ((log 4 + 1) * (exp (1 / 2) * x) / log (exp (1 / 2) * x)) *
        (log (exp (1 / 2) * x) / x) := by
      rw [sum_const, nsmul_eq_mul]
      rw [Nat.primesLE_card_eq_primeCounting] at b
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (b.trans (mul_le_mul_of_nonneg_left a (by positivity)))) (by positivity)
      refine Nat.cast_le.2 (card_le_card (filter_subset_filter _ fun q m => ?_))
      obtain ⟨p, -, -, b⟩ := Galois.mem_window.1 m
      exact Nat.mem_primesLE.2 ⟨Nat.le_floor b, p⟩
    _ = _ := by generalize log (exp (1 / 2) * x) = L at l; field_simp

end ShtukaTheory.Abelian.Reference
