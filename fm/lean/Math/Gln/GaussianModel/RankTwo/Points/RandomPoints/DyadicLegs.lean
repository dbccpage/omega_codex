import Gln.GaussianModel.RankTwo.Points.RandomPoints.TypicalPrimes

noncomputable section
namespace RankTwoForms.Points
open Real
variable {p : RayPrime} {P N : ℕ}

def offset (p : RayPrime) (P : ℕ) : LogLeg := p.leg.log - (Leg.real P).log

@[simp] theorem exp_offset_mul : Leg.exp (offset p P) * .real P = p.leg := Leg.ext (sub_add_cancel ..)

theorem mem_dyadicBase (p : RayPrime) : p ∈ dyadic (dyadicBase p) := mem_dyadic.2 ⟨dyadicBase_lt _, le_dyadicBase _⟩

theorem offset_fst (m : p ∈ dyadic P) : (offset p P).1 ∈ Set.Icc 0 1 := by
  obtain ⟨lo, hi⟩ := mem_dyadic.1 m
  have o : (0 : ℝ) < P := mod_cast (by omega : 0 < P)
  have := log_le_log (y := 2 * P) (prime_pos p) (mod_cast hi)
  exact ⟨sub_nonneg.2 (log_le_log o (mod_cast lo.le)), show log p - log P ≤ 1 by linarith [log_mul two_ne_zero o.ne', log_le_sub_one_of_pos two_pos]⟩

theorem offset_snd : ‖(offset p P).2.1‖ ≤ 2⁻¹ := by simpa [offset] using p.norm_turn_fst_le

theorem offset_cls : (offset p P).2.2 = p.cls := sub_zero _

abbrev LegGroup (N : ℕ) := Fin N × (Fin datum.d → Fin N) × ∀ i, Fin (datum.ord i)

def LegGroup.leg (k : LegGroup N) : Leg := .exp (k.1 / N, fun i => k.2.1 i / N - 2⁻¹, fun i => k.2.2 i)

theorem LegGroup.coe_leg (k : LegGroup N) : (k.leg : ℝ) = exp (k.1 / N) := rfl

theorem exists_legGroup (n : 0 < N) (m : p ∈ dyadic P) : ∃ k : LegGroup N, ‖offset p P - k.leg.log‖ ≤ 1 / N := by
  have h (x : ℝ) (m : x ∈ Set.Icc 0 1) : ∃ k : Fin N, |x - k / N| ≤ 1 / N := by
    obtain rfl | l := m.2.eq_or_lt
    · exact ⟨⟨N - 1, by omega⟩, by simp [Nat.cast_pred n, sub_div, n.ne']⟩
    refine ⟨⟨⌊x * N⌋₊, (Nat.floor_lt' n.ne').2 (mul_lt_of_lt_one_left (by positivity) l)⟩, ?_⟩
    have := m.1
    rw [sub_div' (by positivity), abs_div, Nat.abs_cast]; gcongr; exact Nat.abs_sub_floor_le (by positivity)
  obtain ⟨a, x⟩ := h _ (offset_fst m)
  choose b y using fun i => h ((offset p P).2.1 i + 2⁻¹) <| by
    have := abs_le.1 ((norm_le_pi_norm _ i).trans (offset_snd (p := p) (P := P))); constructor <;> linarith
  exact ⟨(a, b, fun i => ⟨_, p.natCls_lt i⟩), max_le x (max_le ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by simpa [LegGroup.leg, sub_sub_eq_add_sub] using y i)
    ((norm_eq_zero.2 (sub_eq_zero.2 offset_cls)).trans_le (by positivity)))⟩

end RankTwoForms.Points
