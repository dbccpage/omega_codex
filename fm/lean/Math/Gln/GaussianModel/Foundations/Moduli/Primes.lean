import Gln.GaussianModel.Foundations.Moduli.Defs

namespace GaussianFoundations.Moduli.SmoothCurve
open Filter Real Set
variable {L L' : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L'] {c : SmoothCurve L} {c' : SmoothCurve L'}

theorem OneOrbit.hasChar {p : ℕ} (k : p.Prime) : c.OneOrbit (log p) → c.HasChar p := fun ⟨v, e, _⟩ =>
  ⟨k, v.place, 1, by rw [pow_one, ← e, v.stab_eq]; exact Flow.hasLength_zpowers v.pos⟩

theorem AlmostAllPrimes.infinite (h : c.AlmostAllPrimes) (h' : c'.AlmostAllPrimes) : {p | c.HasChar p ∧ c'.HasChar p}.Infinite := by
  intro fin
  set S := {p | c.HasChar p ∧ c'.HasChar p}
  obtain ⟨C, b⟩ := (Asymptotics.IsBigO.add h h').bound
  obtain ⟨m, b, one, big⟩ := (tendsto_natCast_atTop_atTop.eventually <| ((tendsto_pow_atTop two_ne_zero).eventually b).and <|
    (eventually_gt_atTop (1 : ℝ)).and (eventually_gt_atTop ((C + 2 * S.ncard + 2) / log 2))).exists
  have f (P : ℕ → Prop) : {p : ℕ | p.Prime ∧ p ≤ (m : ℝ) ^ 2 ∧ P p}.Finite := (finite_le_nat (m ^ 2)).subset fun _ h => mod_cast h.2.1
  have l : log ((m : ℝ) ^ 2) ≤ 2 * m := by rw [log_pow]; push_cast; linarith [log_le_self m.cast_nonneg]
  have l' : log ((m : ℝ) ^ 2 + 1) ≤ 2 * m := by
    rw [log_le_iff_le_exp (by positivity)]; nlinarith [quadratic_le_exp_of_nonneg (x := 2 * m) (by positivity)]
  have pos : 0 < log ((m : ℝ) ^ 2) := log_pos (by nlinarith)
  rw [norm_of_nonneg (by positivity), sqrt_sq m.cast_nonneg, norm_of_nonneg (by positivity), ← mul_div_assoc, le_div_iff₀ pos] at b
  have count := (ncard_le_ncard (s := (Nat.primesLE (m ^ 2) : Set ℕ)) (fun p h => ?_)
    (fin.union ((f fun p => ¬c.OneOrbit (log p)).union (f fun p => ¬c'.OneOrbit (log p))))).trans
      ((ncard_union_le ..).trans (Nat.add_le_add_left (ncard_union_le ..) _))
  · rw [ncard_coe_finset, Nat.primesLE_card_eq_primeCounting, ← Nat.cast_le (α := ℝ)] at count
    have := (Chebyshev.pi_ge (m ^ 2)).trans count
    push_cast at this
    rw [div_le_iff₀ pos] at this; rw [div_lt_iff₀ (by positivity)] at big
    nlinarith [mul_le_mul_of_nonneg_left l S.ncard.cast_nonneg]
  · obtain ⟨le, k⟩ := Nat.mem_primesLE.1 h
    have le : p ≤ (m : ℝ) ^ 2 := mod_cast le
    have := OneOrbit.hasChar (c := c) k; have := OneOrbit.hasChar (c := c') k
    simp only [S, mem_union, mem_ofPred_eq]; tauto

end GaussianFoundations.Moduli.SmoothCurve
