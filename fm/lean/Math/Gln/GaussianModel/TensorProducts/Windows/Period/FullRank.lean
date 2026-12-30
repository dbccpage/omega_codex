import Gln.GaussianModel.TensorProducts.Windows.Period.ShortestPeriod
import Gln.GaussianModel.TensorProducts.Windows.Dual
import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.Periods

noncomputable section
namespace GaussianTensorProducts.Window.Period
open Grand Grand.𝔸 Set Filter Topology
open FormsAsCovers.Tube (ι grid points start stop age)

variable {n k : ℕ} {c : Chain n} {a r l : ℝ} {u : Fin n → ℝ} {i : Fin n} {τ : ℝ → ℝ}

theorem mem_ball_iff : u ∈ ball c r ↔ WithLp.toLp 2 u ∈ trace c r := exists_congr fun x => and_congr_right' (WithLp.toLp_injective 2 (V := Fin n → ℝ)).eq_iff.symm

theorem Born.trunc (o : Born c n a) (h : HasIntegralTailCovectors c k a) (m : u ∈ ball c a) : (fun i : Fin n => if i < k then u i else 0) ∈ ball c a := by
  induction e : n - k generalizing k with
  | zero => convert m; grind
  | succ d ih =>
    have m := ih (k := k + 1) (h.mono le_rfl k.le_succ) (by omega)
    let t : Fin n := ⟨k, by omega⟩
    obtain ⟨z, e⟩ := h t le_rfl _ m fun i l => by grind
    convert sub_mem m (zsmul_mem (o t t.2) z) with i
    rw [← single_eq, Pi.sub_apply, Pi.single_apply]; grind

theorem Born.entire (o : Born c n a) (h : HasIntegralTailCovectors c k a) (e : i < k → Entire c k i a) : Entire c n i a := fun u m _ => by
  obtain l | l := lt_or_ge i.1 k
  · simpa [l] using e l _ (o.trunc h m) fun i l => by grind
  simpa using h i l _ (o.trunc (k := i + 1) (h.mono le_rfl (by omega)) m) fun i l => by grind

def Exact (c : Chain n) (r : ℝ) : Prop := Born c n r ∧ ∀ i, Entire c n i r

theorem exact_iff : Exact c r ↔ ∀ u, u ∈ ball c r ↔ ∃ m : Fin n → ℤ, (fun i => (m i : ℝ)) = u := by
  refine ⟨fun h u => ⟨fun m => ?_, fun ⟨_, e⟩ => e ▸ h.1.mem low_top fun _ => ⟨_, rfl⟩⟩,
    fun h => ⟨fun i _ => (h _).2 ⟨Pi.single i 1, by ext; simp [Pi.single_apply]⟩, fun i u m _ => let ⟨m, e⟩ := (h u).1 m; ⟨m i, e ▸ rfl⟩⟩⟩
  choose z e using fun i => h.2 i u m low_top
  exact ⟨z, (funext e).symm⟩

theorem exact_iff_points (A : c.Atomic r) : Exact c r ↔ points c (c.time 1 r) = grid n := by
  rw [exact_iff, points_time A, SetLike.ext_iff, (WithLp.toLp_surjective 2).forall]
  exact forall_congr' fun u => iff_congr mem_ball_iff (exists_congr fun _ => (WithLp.toLp_injective 2 (V := Fin n → ℝ)).eq_iff.symm)

namespace Exact
variable (h : Exact c r) (z : c.z = 0) (all : ∀ r, c.Atomic r)
include h z all

theorem stays : Stays c := ⟨z, _, (all r).time_mem 1, (exact_iff_points (all r)).1 h⟩

theorem long_iff : Long c n i l ↔ l < window c i := by
  have s := h.stays z all
  have sharp (r) := sharp_of_atomic z (all r)
  obtain ⟨t, T⟩ := exists_between s.start_lt
  obtain ⟨ρ, -, rfl⟩ := s.mem_times T.2
  have ex := (exact_iff_points (all ρ)).2 (s.mem T.1.le T.2).2
  obtain ⟨M, f, f'⟩ := s.flip_time (all ρ) T
  have ne : (Pi.single i 1 : Fin n → ℤ) ≠ 0 := by simp
  have born {a} : Pi.single i 1 ∈ ball c a ↔ start c - age c (Pi.single i 1) ≤ c.time 1 a := by
    rw [← s.mem_points ne, points_time (all a), mem_ball_iff, show ι (Pi.single i 1) = WithLp.toLp 2 (Pi.single i 1) by ext; simp [Pi.single_apply]]
  have early {a} := HasIntegralTailCovectors.time_sub (a := a) (fun i _ => (ex.2 i).mono le_rfl i.2) z (all ρ)
  obtain ⟨β, d⟩ := FormsAsCovers.Tube.exists_delta n
  have time {b} (l : ρ ≤ b) : c.mirror.time 1 (-b) + c.upto b (Test.mirror β) = c.mirror.G β := by
    have B := M.mono (neg_le_neg l)
    have := FormsAsCovers.Tube.before_narrow s.mirror.sharp (B.time_mem 1) d.1 fun u m o => by
      obtain ⟨v, rfl⟩ := s.mirror.points_le (by linarith [not_lt.1 (mt (FormsAsCovers.Tube.time_lt s.mirror.sharp M B).1 (neg_le_neg l).not_gt), T.1]) m
      exact (FormsAsCovers.Tube.apply_fibre d.1 ⟨real_vec .., by simp⟩).trans (d.2.2 v (by simpa using o))
    rw [c.mirror.before_eq_upto 1 (B.time_mem 1), B.radius_time 1, d.2.1, one_mul] at this
    simpa [this] using c.mirror.upto_add_mirror (-b) β
  have late {b} (l : ρ ≤ b) : timeOfRadius c b - timeOfRadius c ρ = c.mirror.time 1 (-ρ) - c.mirror.time 1 (-b) := by linarith [time l, time le_rfl, ex.1.upto_sub d l]
  have inner (v : Euc (Fin n)) : inner ℝ (ι (Pi.single i 1)) v = v i := by rw [real_inner_comm, FormsAsCovers.Tube.inner_ι]; simp [Pi.single_apply]
  rw [window, duration]
  refine ⟨fun ⟨a, b, A, B, lt⟩ => ?_, fun lt => ?_⟩
  · have A := born.1 (min_rec' (Pi.single i 1 ∈ ball c ·) A (ex.1 i i.2))
    obtain ⟨ξ, perp, int, e⟩ := exists_character (c := c) (r := max b ρ) (v := ι (Pi.single i 1)) fun v m =>
      inner v ▸ max_rec' (Entire c n i) B (ex.2 i) v (mem_ball_iff.2 m) low_top
    have B := (s.mirror.mem_points ne).1 ((points_time (M.mono (neg_le_neg (le_max_right b ρ)))).ge (mem_trace.2 ⟨ξ, (sharp _).mem_stab perp, int, e⟩))
    linarith [early (min_le_right a ρ), late (le_max_right b ρ), timeOfRadius_mono c (min_le_left a ρ), timeOfRadius_mono c (le_max_left b ρ)]
  have := s.age_nonneg (Pi.single i 1); have := s.mirror.age_nonneg (Pi.single i 1)
  obtain ⟨T, T'⟩ := T
  obtain ⟨a, -, A⟩ := s.mem_times (t := start c - age c (Pi.single i 1)) (by linarith)
  obtain ⟨o, O, e⟩ := s.mirror.mem_times (t := start c.mirror - age c.mirror (Pi.single i 1)) (by linarith)
  obtain ⟨t, lo, hi⟩ := exists_between (a₁ := c.mirror.time 1 o) (lt_min (b := c.mirror.time 1 (-ρ))
    (c := c.mirror.time 1 (-ρ) + c.time 1 ρ - c.time 1 a - l) (by linarith) (by linarith))
  obtain ⟨hi, hi'⟩ := lt_min_iff.1 hi
  obtain ⟨b, B, rfl⟩ := s.mirror.mem_times (t := t) (by linarith)
  obtain ⟨ξ, st, int, eq⟩ := mem_trace.1 ((points_time O).le ((s.mirror.mem_points ne).2 e.ge))
  refine ⟨a, -b, born.2 A.ge, ?_, ?_⟩
  · rintro _ ⟨x, m, rfl⟩ -
    have := exists_inner int m.2 (FormsAsCovers.Tube.orthogonal (by simpa using (FormsAsCovers.Tube.time_lt s.mirror.sharp O B).1 lo) m.1 st)
    rwa [eq, inner] at this
  have := late (le_neg.1 ((FormsAsCovers.Tube.time_lt s.mirror.sharp B M).1 hi).le)
  rw [neg_neg] at this
  linarith [early ((FormsAsCovers.Tube.time_lt z (all a) (all ρ)).1 (by linarith)).le]

theorem le_window (o : Obeys c τ) (short : ¬Long c n i l) (long : ∀ k ≠ i, Long c n k l) : τ 0 ≤ l := by
  have t := o 1 (by simpa using h.stays z all)
  simp only [position, map_one, Real.log_one, neg_zero, inv_one, one_smul, h.long_iff z all, not_lt] at t short long
  exact not_lt.1 fun lt => let ⟨k, ne, le⟩ := t.lt i (short.trans_lt lt); (long k ne).not_ge (le.trans short)

end Exact
end GaussianTensorProducts.Window.Period
