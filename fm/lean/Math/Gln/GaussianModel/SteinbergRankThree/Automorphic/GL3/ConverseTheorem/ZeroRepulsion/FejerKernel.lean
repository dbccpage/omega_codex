import Mathlib

noncomputable section
namespace AutomorphicGLn.Converse.Zeros
open Finset ComplexConjugate

structure IsFejer (T : ℕ) (w : ℕ → ℝ) : Prop where
  nonneg : ∀ l ∈ range T, 0 ≤ w l
  le_one : ∀ l ∈ range T, w l ≤ 1
  sum : ∑ l ∈ range T, w l = (T - 1) / 2
  pos (z : ℂ) : ‖z‖ ≤ 1 → -1 / 2 ≤ ∑ l ∈ range T, w l * (z ^ (l + 1)).re

theorem exists_fejer {T : ℕ} (hT : 0 < T) : ∃ w, IsFejer T w := by
  have T0 : (0 : ℝ) < T := mod_cast hT
  have step (f : ℕ → ℝ) (T : ℕ) : ∑ l ∈ range (T + 1), ((T + 1 : ℕ) - 1 - l : ℝ) * f l =
      ∑ l ∈ range T, (T - 1 - l : ℝ) * f l + ∑ l ∈ range T, f l := by
    rw [sum_range_succ, ← sum_add_distrib]; simp; exact sum_congr rfl fun _ _ => by ring
  refine ⟨fun l => (T - 1 - l) / T, fun l hl => ?_, fun l _ => ?_, ?_, fun z hz => ?_⟩
  · have : (l + 1 : ℝ) ≤ T := mod_cast mem_range.1 hl
    exact div_nonneg (by linarith) T0.le
  · rw [div_le_one T0]; linarith [l.cast_nonneg (α := ℝ)]
  · have (T : ℕ) : ∑ l ∈ range T, (T - 1 - l : ℝ) * 1 = (T - 1) / 2 * T := by
      induction T with
      | zero => simp
      | succ T ih => rw [step, ih]; simp; ring
    rw [← sum_div, div_eq_iff T0.ne', ← this]; simp only [mul_one]
  · have (T : ℕ) : ‖∑ l ∈ range T, z ^ (l + 1)‖ ^ 2 ≤ T + 2 * ∑ l ∈ range T, (T - 1 - l : ℝ) * (z ^ (l + 1)).re := by
      induction T with
      | zero => simp
      | succ T ih =>
        have e : ∑ l ∈ range (T + 1), z ^ (l + 1) = (∑ l ∈ range T, z ^ (l + 1) + 1) * z := by
          rw [sum_range_succ', add_mul, sum_mul]; simp [pow_succ]
        rw [step, e, norm_mul, ← Complex.re_sum]
        grw [hz]
        generalize ∑ l ∈ range T, z ^ (l + 1) = A at *
        simp only [mul_one, Complex.sq_norm, Complex.normSq_add, map_one, Nat.cast_succ] at ih ⊢
        linarith
    simp only [div_mul_eq_mul_div, ← sum_div]
    rw [le_div_iff₀ T0]
    linarith [(sq_nonneg _).trans (this T)]

structure IsNeg (q μ B : ℝ) (g : ℕ → ℂ) (W : Multiset ℂ) : Prop where
  card : W.card ≤ B
  norm : ∀ z ∈ W, ‖z‖ ≤ 1
  error (l : ℕ) : ‖g l + (W.map (· ^ (l + 1))).sum‖ ≤ B * (q ^ (l + 1) + μ * (l + 1))

variable {q μ B B' ϱ E : ℝ} {g g' : ℕ → ℂ} {W W' : Multiset ℂ} {T : ℕ} {w : ℕ → ℝ}

namespace IsNeg

theorem add (h : IsNeg q μ B g W) (h' : IsNeg q μ B' g' W') : IsNeg q μ (B + B') (fun l => g l + g' l) (W + W') := by
  refine ⟨by simpa using add_le_add h.card h'.card, fun z hz => (Multiset.mem_add.1 hz).elim (h.norm z) (h'.norm z), fun l => ?_⟩
  rw [Multiset.map_add, Multiset.sum_add, add_add_add_comm, add_mul]
  exact norm_add_le_of_le (h.error l) (h'.error l)

theorem star (h : IsNeg q μ B g W) : IsNeg q μ B (fun l => conj (g l)) (W.map conj) := by
  refine ⟨by simpa using h.card, by simpa using h.norm, fun l => le_trans (le_of_eq ?_) (h.error l)⟩
  rw [← Complex.norm_conj]; simp [map_multiset_sum]

theorem congr (h : IsNeg q μ B g W) (e : ∀ l, g l = g' l) : IsNeg q μ B g' W := funext e ▸ h

theorem mono (h : IsNeg q μ B g W) (hq : 0 ≤ q) (hμ : 0 ≤ μ) (le : B ≤ B') : IsNeg q μ B' g W :=
  ⟨h.card.trans le, h.norm, fun l => (h.error l).trans (by gcongr)⟩

theorem re_le (h : IsNeg q μ B g W) (hw : IsFejer T w) (ϱ0 : 0 < ϱ)
    (hE : ∑ l ∈ range T, (q ^ (l + 1) + μ * (l + 1)) / ϱ ^ (l + 1) ≤ E - 1 / 2) {u : ℂ} (hu : ϱ ≤ ‖u‖) (hW : ∀ z ∈ W, ‖z‖ ≤ ‖u‖) :
    ∑ l ∈ range T, w l * (g l / u ^ (l + 1)).re ≤ E * B ∧ (u ∈ W → ∑ l ∈ range T, w l * (g l / u ^ (l + 1)).re ≤ E * B - T / 2) := by
  have B0 : 0 ≤ B := (Nat.cast_nonneg _).trans h.card
  have u0 := ϱ0.trans_le hu
  set Ψ := fun z : ℂ => ∑ l ∈ range T, w l * ((z / u) ^ (l + 1)).re + 1 / 2 with hΨ
  have e (W : Multiset ℂ) : (W.map Ψ).sum = ∑ l ∈ range T, w l * ((W.map (· ^ (l + 1))).sum / u ^ (l + 1)).re + W.card / 2 := by
    induction W using Multiset.induction_on with
    | empty => simp
    | cons z W ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ih]
      simp only [hΨ, Multiset.map_cons, Multiset.sum_cons, add_div, Complex.add_re, mul_add, sum_add_distrib, div_pow,
        Multiset.card_cons, Nat.cast_succ]
      ring
  have main : ∑ l ∈ range T, w l * ((g l + (W.map (· ^ (l + 1))).sum) / u ^ (l + 1)).re ≤ B * (E - 1 / 2) := by
    grw [← hE, mul_sum]
    refine sum_le_sum fun l hl => ?_
    refine (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (hw.nonneg l hl)).trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg _) (hw.le_one l hl)).trans ?_
    rw [norm_div, norm_pow, ← mul_div_assoc]
    exact div_le_div₀ ((norm_nonneg _).trans (h.error l)) (h.error l) (by positivity) (by gcongr)
  simp only [add_div, Complex.add_re, mul_add, sum_add_distrib] at main
  have pos : ∀ x ∈ W.map Ψ, 0 ≤ x := Multiset.forall_mem_map_iff.2 fun z hz => by
    have := hw.pos (z / u) (by rw [norm_div, div_le_one u0]; exact hW z hz)
    simp only [hΨ]; linarith
  refine ⟨by linarith [Multiset.sum_nonneg pos, e W, h.card], fun m => ?_⟩
  have one : Ψ u = T / 2 := by simp [hΨ, norm_pos_iff.1 u0, hw.sum]; ring
  linarith [Multiset.single_le_sum pos _ (Multiset.mem_map_of_mem _ m), e W, h.card]

theorem detect (h : IsNeg q μ B g W) (hw : IsFejer T w) (ϱ0 : 0 < ϱ)
    (hE : ∑ l ∈ range T, (q ^ (l + 1) + μ * (l + 1)) / ϱ ^ (l + 1) ≤ E - 1 / 2) {z : ℂ} (hz : z ∈ W) (le : ϱ ≤ ‖z‖) :
    ∃ r : ℝ, (∀ z ∈ W, ‖z‖ ≤ r) ∧ T / 2 - E * B ≤ ∑ l ∈ range T, w l * (‖g l‖ / r ^ (l + 1)) := by
  obtain ⟨u, m, hu⟩ := W.exists_max_image (‖·‖) (by rintro rfl; simp at hz)
  refine ⟨‖u‖, hu, ?_⟩
  refine le_trans (by linarith [(h.re_le hw ϱ0 hE (le.trans (hu z hz)) hu).2 m]) (?_ : -∑ l ∈ range T, w l * (g l / u ^ (l + 1)).re ≤ _)
  rw [← sum_neg_distrib]
  refine sum_le_sum fun l hl => ?_
  rw [← mul_neg, ← norm_pow, ← norm_div]
  exact mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (Complex.abs_re_le_norm _)) (hw.nonneg l hl)

theorem sum_le {p : ℕ → ℝ} (h : IsNeg q μ B (fun l => p l) W) (hw : IsFejer T w) (ϱ0 : 0 < ϱ)
    (hE : ∑ l ∈ range T, (q ^ (l + 1) + μ * (l + 1)) / ϱ ^ (l + 1) ≤ E - 1 / 2) {r : ℝ} (hr : ϱ ≤ r) (hW : ∀ z ∈ W, ‖z‖ ≤ r) :
    ∑ l ∈ range T, w l * (p l / r ^ (l + 1)) ≤ E * B := by
  have e : ‖(r : ℂ)‖ = r := Complex.norm_of_nonneg (ϱ0.le.trans hr)
  simpa only [← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re] using
    (h.re_le hw ϱ0 hE (u := r) (by rwa [e]) (by rwa [e])).1

end IsNeg

theorem norm_pow_lt_of_zero_repulsion (q0 : 0 ≤ q) {q' : ℝ} (hq : q < q') : ∃ C > 0, ∀ (μ B : ℝ) (T : ℕ) (p r : ℕ → ℝ) (g W₁ W₂ W₃ z),
    0 ≤ μ → C * B < T → (∀ l, 0 ≤ p l) → (∀ l, ∀ a > 0, ‖g l‖ ≤ p l / a + a * r l / 4) → IsNeg q μ B (fun l => p l) W₁ →
    IsNeg q μ B g W₂ → IsNeg q μ B (fun l => (r l - 1 : ℝ)) W₃ → z ∈ W₂ → q' ≤ ‖z‖ ^ 2 → (‖z‖ ^ 2) ^ T < μ * T ^ 2 := by
  have q'0 := q0.trans_lt hq
  have S : Summable fun l : ℕ => (q / q') ^ (l + 1) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by positivity) ((div_lt_one q'0).2 hq))
  obtain ⟨E, E0, hE'⟩ : ∃ E > 0, ∑' l : ℕ, (q / q') ^ (l + 1) + 1 = E - 1 / 2 :=
    ⟨∑' l : ℕ, (q / q') ^ (l + 1) + 3 / 2, by positivity, by ring⟩
  refine ⟨6 * E, by positivity, fun μ B T p r g W₁ W₂ W₃ z μ0 hT p0 cs h₁ h₂ h₃ m hz => not_le.1 fun le => ?_⟩
  have B0 : 0 ≤ E * B := mul_nonneg E0.le ((Nat.cast_nonneg _).trans h₁.card)
  have T0 : (0 : ℝ) < T := by linarith
  obtain ⟨w, hw⟩ := exists_fejer (T := T) (mod_cast T0)
  have ϱ0 := q'0.trans_le hz
  have z0 : 0 < ‖z‖ := (norm_nonneg z).lt_of_ne fun e => by simp [← e] at ϱ0
  have z1 := h₂.norm z m
  have ϱ1 : ‖z‖ ^ 2 ≤ ‖z‖ := by nlinarith
  have hE : ∑ l ∈ range T, (q ^ (l + 1) + μ * (l + 1)) / (‖z‖ ^ 2) ^ (l + 1) ≤ E - 1 / 2 := by
    simp only [← hE', add_div, sum_add_distrib, ← div_pow]
    refine add_le_add (le_trans (by gcongr) (S.sum_le_tsum (range T) fun _ _ => by positivity)) ?_
    refine (sum_le_card_nsmul _ _ (μ * T / (‖z‖ ^ 2) ^ T) fun l hl => ?_).trans ?_
    · exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (mod_cast mem_range.1 hl) μ0) (by positivity)
        (pow_le_pow_of_le_one ϱ0.le (ϱ1.trans z1) (mem_range.1 hl))
    · rw [card_range, nsmul_eq_mul, ← mul_div_assoc, div_le_one (by positivity)]; linarith
  have first := h₁.sum_le hw ϱ0 hE le_rfl fun y hy => not_lt.1 fun lt => by
    obtain ⟨u, hu, big⟩ := h₁.detect hw ϱ0 hE hy lt.le
    simp only [Complex.norm_of_nonneg (p0 _)] at big
    linarith [h₁.sum_le hw ϱ0 hE (lt.le.trans (hu y hy)) hu]
  have third := h₃.sum_le hw ϱ0 hE (ϱ1.trans z1) h₃.norm
  simp only [one_pow, div_one, mul_sub, mul_one, sum_sub_distrib, hw.sum] at third
  obtain ⟨u, hu, big⟩ := h₂.detect hw ϱ0 hE m ϱ1
  have : ∑ l ∈ range T, w l * (‖g l‖ / u ^ (l + 1)) ≤
      ∑ l ∈ range T, w l * (p l / (‖z‖ ^ 2) ^ (l + 1)) + (∑ l ∈ range T, w l * r l) / 4 := by
    rw [sum_div, ← sum_add_distrib]
    refine sum_le_sum fun l hl => ?_
    have := hw.nonneg l hl
    grw [← hu z m, cs l (‖z‖ ^ (l + 1)) (by positivity)]
    rw [pow_right_comm _ 2]
    exact le_of_eq (by field_simp)
  linarith

end AutomorphicGLn.Converse.Zeros
