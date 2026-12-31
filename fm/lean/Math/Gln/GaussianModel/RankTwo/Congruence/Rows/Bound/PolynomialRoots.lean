import Gln.GaussianModel.RankTwo.Congruence.Rows.MarkedPoints.SlopeClasses

namespace RankTwoForms.Congruence.Rows.Bound
open Lattices Finset

variable {p : RayPrime} {n : ℕ} {ρ V : ℝ} {Λ : Lat} {g h : G} {x : Fld}

theorem close_le_two (p x c) : close p x c ≤ 2 := by unfold close; split_ifs <;> simp

theorem one_le_close {c : Fld} : 1 ≤ close p x c ↔ p.abv (x - c) < 1 := by
  have : (1 / p : ℝ) ≤ 1 := by simpa using Nat.cast_inv_le_one (α := ℝ) p
  unfold close; split_ifs with a b b <;> simp [a]
  exact a (b.trans_le this)

theorem exists_roots (hn : 0 < n) (hV : 0 ≤ V) {rows : Finset Lat} {F : Lat → Finset Fld} {m : Bool → Lat → ℝ}
    (hF : ∀ y ∈ rows, ∀ c ∈ F y, ∃ g ∈ line ρ Λ, neighbour p g = y ∧ coord g 1 1 ∉ p.asIdeal ∧ slope g = c) (card : ∀ y ∈ rows, #(F y) = n)
    (hm : ∀ b y, m b y ∈ Set.Icc 0 V) :
    ∃ (roots : Finset Fld) (mass : Bool → Fld → ℝ), (∀ c ∈ roots, p.abv c ≤ 1) ∧ (∀ b c, 0 ≤ mass b c) ∧
      (∀ b, ∑ c ∈ roots, mass b c = ∑ y ∈ rows, m b y) ∧ (∀ b x, ∑ c ∈ roots, mass b c * close p x c ≤ 2 * V) ∧
      ∀ b x, ∀ y ∈ rows, (∃ c ∈ F y, 1 ≤ close p x c) → ∑ c ∈ roots, mass b c * close p x c = m b y / n * (∑ c ∈ F y, close p x c : ℕ) := by
  classical
  have n0 : (0 : ℝ) < n := mod_cast hn
  let mass b c := ∑ y ∈ rows, if c ∈ F y then m b y / n else 0
  have sum b (f : Fld → ℝ) : ∑ c ∈ rows.biUnion F, mass b c * f c = ∑ y ∈ rows, m b y / n * ∑ c ∈ F y, f c := by
    simp only [mass, sum_mul, ite_mul, zero_mul, mul_sum]
    exact sum_comm.trans (sum_congr rfl fun y k => by rw [sum_ite_mem, inter_eq_right.2 (subset_biUnion_of_mem F k)])
  have one b x y (k : y ∈ rows) (e : ∃ c ∈ F y, 1 ≤ close p x c) :
      ∑ c ∈ rows.biUnion F, mass b c * close p x c = m b y / n * (∑ c ∈ F y, close p x c : ℕ) := by
    rw [sum, Nat.cast_sum]
    refine sum_eq_single_of_mem y k fun y' k' ne => mul_eq_zero_of_right _ (sum_eq_zero fun c' i' => ?_)
    obtain ⟨c, i, e⟩ := e
    obtain ⟨g, l, rfl, d, rfl⟩ := hF y k c i
    obtain ⟨h, l', rfl, d', rfl⟩ := hF y' k' c' i'
    by_contra e'
    refine ne ((neighbour_eq_iff p ((mem_line.1 l').2.trans (mem_line.1 l).2.symm) d).2 ⟨d', ?_⟩)
    rw [← sub_sub_sub_cancel_left _ _ x]
    exact (abv_sub_le p _ _).trans_lt (max_lt (one_le_close.1 e) (one_le_close.1 (Nat.pos_of_ne_zero (mod_cast e'))))
  refine ⟨rows.biUnion F, mass, fun c k => ?_, fun b c => sum_nonneg fun y _ => by have := (hm b y).1; positivity, fun b => ?_, fun b x => ?_, one⟩
  · obtain ⟨y, k, i⟩ := mem_biUnion.1 k
    obtain ⟨g, -, -, d, rfl⟩ := hF y k c i
    exact padicNorm_slope p d
  · exact (by simp : _ = _).trans ((sum b fun _ => 1).trans (sum_congr rfl fun y k => by simp [card y k, hn.ne']))
  · by_cases e : ∃ y ∈ rows, ∃ c ∈ F y, 1 ≤ close p x c
    · obtain ⟨y, k, e⟩ := e
      have := (hm b y).1
      grw [one b x y k e, sum_le_card_nsmul _ _ 2 fun c _ => close_le_two p x c, card y k, ← (hm b y).2]
      apply le_of_eq; simp [field]
    · rw [sum, sum_eq_zero fun y k => mul_eq_zero_of_right _ (sum_eq_zero fun c i => by simpa using fun l => e ⟨y, k, c, i, l⟩)]
      positivity

end RankTwoForms.Congruence.Rows.Bound
