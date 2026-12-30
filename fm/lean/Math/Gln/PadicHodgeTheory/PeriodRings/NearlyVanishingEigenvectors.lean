import Gln.PadicHodgeTheory.PeriodRings.TiltPeriodRing

open WittVector NNReal Filter Topology
open scoped Matrix
noncomputable section
namespace PeriodRingTheory

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Fact (¬ IsUnit (p : R))]
  {C : Type} [NormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C]
  [Algebra R C] [IsC p R C]

local notation "B" => BB p R C
local notation "θ" => thetaP p R C

theorem exists_pow_eq_near {h : ℕ} (hh : 0 < h) {s : PreTilt R p}
    (hs : ‖sharp p R C (s ^ p ^ h - s)‖ < 1) :
    ∃ s', s' ^ p ^ h = s' ∧ ‖sharp p R C (s - s')‖ < 1 := by
  have hq : 1 < p ^ h := Nat.one_lt_pow hh.ne' (Fact.out : p.Prime).one_lt
  set r := ‖sharp p R C (s ^ p ^ h - s)‖
  have h0 : 0 ≤ r := norm_nonneg _
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 hs).comp (tendsto_add_atTop_nat 1)
  obtain ⟨y, hy⟩ := exists_tilt_lim (C := C) (fun n => s ^ p ^ (h * n)) (fun n => r ^ (n + 1))
    (fun _ _ h => pow_le_pow_of_le_one h0 hs.le (by omega)) lim fun n => by
      rw [mul_add_one, add_comm (h * n), pow_add, pow_mul s, ← sub_pow_char_pow, map_pow, norm_pow,
        pow_mul]
      exact pow_le_pow_of_le_one h0 hs.le (Nat.lt_pow_self hq)
  refine ⟨y, sub_eq_zero.1 ((sharp_eq_zero (C := C)).1 (norm_le_zero_iff.1
    (ge_of_tendsto' lim fun n => ?_))), ?_⟩
  · have e : y ^ p ^ h - y = (y - s ^ p ^ (h * n)) ^ p ^ h + -(y - s ^ p ^ (h * (n + 1))) := by
      rw [sub_pow_char_pow, ← pow_mul, ← pow_add, mul_add_one]
      ring
    rw [e]
    refine (norm_sharp_add_le _ _).trans (max_le ?_ ?_)
    · rw [map_pow, norm_pow]
      exact (pow_le_of_le_one (norm_nonneg _) (norm_sharp_le _) (by omega)).trans (hy n)
    · rw [norm_sharp_neg]
      exact (hy _).trans (pow_le_pow_of_le_one h0 hs.le (Nat.le_succ _))
  · rw [← norm_sharp_neg, neg_sub]
    simpa using (hy 0).trans_lt (by simpa)

theorem exists_pow_mul_toDeRham_mem_lattice (c : ℝ) (N : ℕ) : ∃ s, ∀ x : B, ‖x‖ ≤ c → ∀ l : ℕ,
    (p : DeRhamPeriodRingPlus₂ p R) ^ s * jB p R C (fr^[l] x) ∈ lat p R 0 N := by
  have hp := norm_p_tiltCompletion_pos (p := p) (R := R) (C := C)
  obtain ⟨s, hs⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hp.le norm_p_tiltCompletion_lt_one).mul_const
    c).eventually_le_const (u := ‖(p : B)‖ ^ (0 + N)) (by simpa using pow_pos hp N) |>.exists
  refine ⟨s, fun x hx l => ?_⟩
  simpa using toDeRham_mem_lat_of_norm_le (x := (p : B) ^ s * fr^[l] x) N (le_trans (by
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left ((norm_fr_iterate_le _ _).trans hx) (by positivity)) hs)

end PeriodRingTheory
