import Gln.GaussianModel.RankTwo.Planes.Degree.LineValues
import Gln.GaussianModel.RankTwo.Planes.Degree.Jets

namespace RankTwoForms.Planes
open GaussianFoundations Maass Lattices Real Filter Degree
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L}

theorem Coordinate.hasDegree (Y : Coordinate W) (M : Y.Moves) : Y.HasDegree := fun B => by
  obtain ⟨d, d0, H⟩ := Y.moves_scale M
  have C := Y.C_pos
  obtain ⟨k, big⟩ := exists_lt_nsmul d0 6
  obtain ⟨ε, e, small⟩ : ∃ ε > (0 : ℝ), 8 * (k + 2) ^ 2 * ε < 1 := exists_pos_mul_lt one_pos _
  obtain ⟨h, h0, thin⟩ := exists_pos_mul_lt (lt_min (pow_pos e 2) e) (16 * Y.C)
  rw [mul_assoc, lt_min_iff] at thin
  obtain ⟨g, g', r, l, H⟩ := H _ (mul_pos C h0)
  obtain ⟨c, c0, T⟩ := Y.exists_takes B l h0 e.le thin.1.le fun w => (H w).1
  obtain ⟨c', c0', T'⟩ := Y.exists_takes B l h0 e.le thin.1.le fun w => (H w).2.1
  have ample := Y.eventually_loss (P := ⟨g, r, 1, 0⟩) (Q := ⟨g', r, 1, 0⟩) h0 (mul_pos C h0)
  refine ⟨ε ⊓ (ε * (c ⊓ c') * h / ((k + 1) * exp h * r)), by positivity, ?_⟩
  have far : Tendsto (· / r) (atTop.comap Leg.toReal) (atTop.comap Leg.toReal) :=
    tendsto_comap_iff.2 (by simpa only [Function.comp_def, Leg.coe_div] using tendsto_comap.atTop_div_const r.pos)
  filter_upwards [far.eventually (eventually_beside (T.and (T'.and ample)) h0), tendsto_comap.eventually_ge_atTop 1] with R ⟨p, ⟨T, T', ample⟩, near⟩ R1 w
  have q := w.pos
  have p0 := prime_pos p
  have le := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (c ⊓ c') * p)).le
  obtain ⟨Z, T, A⟩ := T _ (le.trans (by gcongr; simp)) R R1 near w
  obtain ⟨Z', T', A'⟩ := T' _ (le.trans (by gcongr; simp)) R R1 near w
  have a : 0 < h * w / (k + 1 : ℕ) := by positivity
  have v := modulus_power (W := W) (p := p) (mul_pos h0 q)
  rw [← mul_div_cancel₀ (h * w) (Nat.cast_ne_zero.2 k.add_one_ne_zero)] at A A'
  by_contra! low
  have := (nonempty_jets W Y.countable a _ _).some.distAt_le a e (by positivity) (mul_pos h0 q) v.1 (fun _ => Y.bdl _) (fun _ => Y.on _)
    (fun _ => Y.rk_val _) T T' ⟨Y.on _, Y.rk_val _⟩ ⟨Y.on _, Y.rk_val _⟩ A A' <| low.mono fun ζ ⟨A, b, n, l⟩ => ⟨A, b, by rw [Int.cast_natCast]; exact n.trans inf_le_left, ?_⟩
  · have apart := (Y.of_loss v (mul_comm (w : ℝ) h ▸ ample w)).2.2
    simp only [Problem.scale_mk, mul_comm w, one_mul] at apart
    have k0 := k.cast_nonneg (α := ℝ)
    grw [nsmul_eq_mul, (H w).2.2, apart, show Y.C * h ≤ ε by linarith] at big
    linarith [show 0 ≤ (8 * k ^ 2 + 31 * k + 32) * ε by positivity]
  · have : R ≤ exp h * r * p := by
      rw [← p.coe_leg, ← exp_add, ← exp_add, exp_le_exp]
      linarith [neg_le_of_abs_le (show |p.leg.log.1 - (R.log.1 - r.log.1)| ≤ h from near.abs_le)]
    refine l.le.trans (mul_le_mul_of_nonneg_right ?_ (log_natCast_nonneg ζ))
    grw [← Nat.le_ceil, inf_le_right (a := ε), this]
    exact le_of_eq (by push_cast; field)

end RankTwoForms.Planes
