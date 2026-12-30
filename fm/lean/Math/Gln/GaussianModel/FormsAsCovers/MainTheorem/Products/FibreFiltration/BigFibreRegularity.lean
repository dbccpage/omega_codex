import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.RelationFibres
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.FirmPreimage

noncomputable section

namespace FormsAsCovers.Summit.Products.Steps

open Grand.Limit Filter Topology Products.Lat Products.Lat.Stage Finset

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {g e : Point}
  {L : Leg ι} {Ker rel N : W.Sub} {Q a b s t : ℕ} {n : ℚ≥0 → ℕ} {ρ : ℚ≥0} {r : ℕ → ℝ}

theorem grid_add (q a b s a' b' s') : grid q a b s + grid q a' b' s' = grid q (a + a') (b + b') (s + s') := by
  ext1 i; cases i <;> simp [grid, add_div]

theorem grid_mul (p : 0 < t) (q a b s) : grid (t * q) (t * a) (t * b) (t * s) = grid q a b s := by
  have : (t : ℚ≥0) ≠ 0 := by positivity
  simp only [grid, Nat.cast_mul, mul_left_comm 2 (t : ℚ≥0), mul_div_mul_left _ _ this]

theorem grid_self (p : 0 < Q) : grid Q Q Q Q = grid 1 1 1 1 ∧ grid Q Q Q 0 = grid 1 1 1 0 := ⟨by simpa using grid_mul p 1 1 1 1, by simpa using grid_mul p 1 1 1 0⟩

structure Sound (L : Leg ι) (Ker : W.Sub) (g : Point) (Q : ℕ) (n : ℚ≥0 → ℕ) (r : ℕ → ℝ) : Prop where
  lt : L.f < g .fast
  one : 1 ≤ g .slow
  large : F.r₂ < Q
  nonneg (j : ℕ) : 0 ≤ r j
  linear (j : ℕ) : IsLinear g (L.small Ker j)
  first (j : ℕ) : ∀ b ≤ Q, Regular Q (g + grid Q 0 b 0) (L.small Ker j) (r j)
  second (j : ℕ) : ∀ a ≤ Q, ∀ s ≤ Q, ∀ b, ∀ t > 0, b + (F.r₂ + 1) * t ≤ 2 * Q → fault (W.vertex F.second (t / (2 * Q))) (g + grid Q a b s) (L.small Ker j) ⊤ ≤ r j
  embeds : ∀ a ≤ Q, ∀ b ≤ Q, ∃ s : Finset (W.Scalar (Dir.one.by (1 - a / Q))), #s ≤ n (a / Q) ∧ ∀ j, torsion s (g + grid Q a b 0) (L.small Ker j) ≤ r j

theorem Sound.axis (h : Sound L Ker g Q n r) (la : a ≤ Q) (lb : b ≤ Q) (ls : s ≤ Q) {x} (m : x ∈ [F.first, F.second, F.slowAxis]) (p : 0 < t)
    (fit : grid Q a b s x.i + (x.r + 1) * grid Q t t t x.i ≤ grid 1 1 1 1 x.i) : (∀ j, fault (W.vertex x (grid Q t t t x.i)) (g + grid Q a b s) (L.small Ker j) ⊤ ≤ r j) ∧
      ∀ k ≤ x.r + 1, ∃ a' ≤ Q, ∃ b' ≤ Q, ∃ s' ≤ Q, grid Q a b s + k • x.i.by (grid Q t t t x.i) = grid Q a' b' s' := by
  have pos := h.large.pos
  have cast {a r : ℕ} {c : ℚ≥0} (l : a / c + (r + 1) * (t / c) ≤ Q / c) (p : 0 < c) : a + (r + 1) * t ≤ Q := by
    rw [← mul_div_assoc, ← add_div, div_le_div_iff_of_pos_right p] at l; exact_mod_cast l
  have eq a b s : grid Q a b s .one = a / Q ∧ grid Q a b s .two = b / (2 * Q) ∧ grid Q a b s .slow = s / Q := by simp [grid]
  rw [← (grid_self pos).1] at fit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  obtain rfl | rfl | rfl := m <;> simp only [eq] at fit <;> replace fit := cast fit (by positivity)
  · rw [(eq t t t).1]; refine ⟨fun j => by simpa [add_assoc, grid_add] using h.first j b lb a t p fit s ls, fun k l => ⟨a + k * t, by grw [l, fit], b, lb, s, ls, ?_⟩⟩
    ext1 i; cases i <;> simp [grid]; ring
  · rw [(eq t t t).2.1]; refine ⟨fun j => h.second j a la s ls b t p (by omega), fun k l => ⟨a, la, b + k * t, by grw [l, fit], s, ls, ?_⟩⟩
    ext1 i; cases i <;> simp [grid]; ring
  · refine ⟨fun j => (((h.linear j).add _).fault_slow _).trans_le (h.nonneg j), fun k l => ⟨a, la, b, lb, s + k * t, by grw [l, fit], ?_⟩⟩
    ext1 i; cases i <;> simp [grid]; ring

variable [NeZero d]

theorem Sound.irregularity_small_fibre_le {q} (h : Sound L Ker g (t * q) n r) (wide : 2 * F.centre (grid q 1 1 1) + F.span (grid q 1 1 1) < q) (j) :
    quotientIrregularity (grid q 1 1 1) g (L.small Ker j) ≤ #(F.box (grid q 1 1 1)) * (4 * r j) := by
  have p := Nat.pos_of_mul_pos_right h.large.pos
  rw [(h.linear j).irregularity_eq_sum_of_isLinear, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun o m => (sum_le_card_nsmul _ _ (r j) fun i k => ?_).trans ((nsmul_le_nsmul_left (h.nonneg j) (card_le_univ _)).trans (by simp))
  obtain ⟨a, la, b, lb, s, ls, rfl⟩ := mem_box m
  have mem : F.axis i ∈ [F.first, F.second, F.slowAxis] := by
    replace k := (mem_filter.1 k).2
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    all_goals simp [Frame.axis, grid] at k ⊢
  rw [← grid_mul p q 1, ← grid_mul p q a]
  refine (h.axis (by gcongr; omega) (by gcongr; omega) (by gcongr; omega) mem (by simpa) ?_).1 j
  rw [grid_mul p, grid_mul p, ← (grid_self wide.pos).1]
  generalize F.axis i = x at mem
  have q0 := wide.pos; rw [F.span_grid q0] at wide; simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  have eq a b s : grid q a b s .one = a / q ∧ grid q a b s .two = b / (2 * q) ∧ grid q a b s .slow = s / q := by simp [grid]
  obtain rfl | rfl | rfl := mem <;> simp only [eq] <;> rw [← mul_div_assoc, ← add_div] <;> gcongr <;> norm_cast <;> omega

end FormsAsCovers.Summit.Products.Steps
