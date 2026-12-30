import Gln.GaussianModel.Ramanujan.FormalSchemes.RankRings.Defs

namespace RamanujanBound.Formal

class RankRing (R : Type*) [Ring R] where
  rk : R → ℝ
  isRank : IsRank rk
  regular (a : R) : ∃ b, a * b * a = a

export RankRing (rk)

variable {R : Type*} [Ring R]

instance [h : RankRing R] : IsRankRing R := ⟨h.regular, _, h.isRank⟩

variable (R) in
noncomputable abbrev IsRankRing.toRankRing [h : IsRankRing R] : RankRing R := ⟨_, h.exists_rank.choose_spec, h.regular⟩

variable [RankRing R]

theorem rk_pos {a : R} (h : a ≠ 0) : 0 < rk a := RankRing.isRank.pos h
theorem rk_mul_le_left (a b : R) : rk (a * b) ≤ rk a := RankRing.isRank.mul_le_left a b
theorem rk_mul_le_right (a b : R) : rk (a * b) ≤ rk b := RankRing.isRank.mul_le_right a b
theorem rk_mul_mul_le (a b c : R) : rk (a * b * c) ≤ rk b := (rk_mul_le_left ..).trans (rk_mul_le_right ..)

@[simp] theorem rk_zero : rk (0 : R) = 0 := by
  simpa using RankRing.isRank.add (e := (0 : R)) (f := 0) (by simp) (by simp) (by simp) (by simp)

@[simp] theorem rk_nonneg (a : R) : 0 ≤ rk a := by simpa using rk_mul_le_left a 0
theorem rk_le_rk_one (a : R) : rk a ≤ rk (1 : R) := by simpa using rk_mul_le_left 1 a
@[simp] theorem rk_eq_zero {a : R} : rk a = 0 ↔ a = 0 := ⟨fun h => by_contra fun n => (rk_pos n).ne' h, fun h => h ▸ rk_zero⟩

theorem rk_add_le (a b : R) : rk (a + b) ≤ rk a + rk b := by
  obtain ⟨g, hg⟩ := RankRing.regular a
  obtain ⟨e, ee, ea, le⟩ : ∃ e, e * e = e ∧ e * a = a ∧ rk e ≤ rk a := ⟨a * g, by rw [← mul_assoc, hg], hg, rk_mul_le_left ..⟩
  obtain ⟨h, hh⟩ := RankRing.regular ((1 - e) * b)
  obtain ⟨f, ff, ef, fb, lf⟩ : ∃ f, f * f = f ∧ e * f = 0 ∧ f * ((1 - e) * b) = (1 - e) * b ∧ rk f ≤ rk b :=
    ⟨(1 - e) * b * h, by rw [← mul_assoc, hh], by simp [← mul_assoc, mul_sub, ee], hh, rk_mul_mul_le ..⟩
  have z : (1 - e) * f = f := by simp [sub_mul, ef]
  have s := RankRing.isRank.add (f := f * (1 - e)) ee (by rw [← mul_assoc, mul_assoc f, z, ff]) (by simp [← mul_assoc, ef])
    (by simp [mul_assoc, sub_mul, ee])
  have t : (e + f * (1 - e)) * (a + b) = a + b := by
    simp only [mul_add, add_mul, mul_assoc, fb]; simp [sub_mul, ea]
  linarith [t ▸ rk_mul_le_left (e + f * (1 - e)) (a + b), rk_mul_le_left f (1 - e)]

theorem exists_rk_sub_le (a d : R) : ∃ g, rk (a - g * (d * a)) + rk (d * a) ≤ rk a := by
  obtain ⟨g, hg⟩ := RankRing.regular (d * a)
  obtain ⟨h, hh⟩ := RankRing.regular a
  obtain ⟨e, ee, ea, le⟩ : ∃ e, e * e = e ∧ e * a = a ∧ rk e ≤ rk a := ⟨a * h, by rw [← mul_assoc, hh], hh, rk_mul_le_left ..⟩
  obtain ⟨u, uu, eu, ue, ua⟩ : ∃ u, u * u = u ∧ e * u = u ∧ u * e = u ∧ u * a = a * g * (d * a) := by
    refine ⟨a * g * (d * a) * h * e, ?_, by simp only [← mul_assoc, ea], by rw [mul_assoc, ee], ?_⟩
    · calc _ = a * g * (d * (a * h * (e * a)) * g * (d * a)) * h * e := by simp only [mul_assoc]
        _ = _ := by rw [ea, hh, hg]
    · calc _ = a * g * (d * (a * h * (e * a))) := by simp only [mul_assoc]
        _ = _ := by rw [ea, hh]
  have s := RankRing.isRank.add (f := e - u) uu (by simp [mul_sub, sub_mul, *]) (by simp [mul_sub, *]) (by simp [sub_mul, *])
  have x := rk_mul_mul_le d u a
  have y := rk_mul_le_left (e - u) a
  rw [mul_assoc, ua, ← mul_assoc, ← mul_assoc d, hg] at x
  rw [sub_mul, ea, ua] at y
  rw [add_sub_cancel] at s
  exact ⟨a * g, by linarith⟩

instance : RankRing Rᵐᵒᵖ where
  rk a := rk a.unop
  isRank := ⟨fun n => rk_pos (by simpa), fun _ _ => rk_mul_le_right .., fun _ _ => rk_mul_le_left .., fun a b c d =>
    RankRing.isRank.add (congrArg MulOpposite.unop a) (congrArg MulOpposite.unop b) (congrArg MulOpposite.unop d) (congrArg MulOpposite.unop c)⟩
  regular := IsRankRing.regular

open Classical in
noncomputable instance {k : Type*} [Field k] : RankRing k where
  rk a := if a = 0 then 0 else 1
  isRank := by
    refine ⟨fun h => by simp [h], fun a b => ?_, fun a b => ?_, fun {a b} _ _ h _ => ?_⟩
    all_goals by_cases x : a = 0 <;> by_cases y : b = 0 <;> simp [x, y]
    simp [x, y] at h
  regular a := ⟨a⁻¹, mul_inv_mul_cancel a⟩

end RamanujanBound.Formal
