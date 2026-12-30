import Gln.Motives.AbelianVarieties.Shtukas.State.ApproximableFlags
import Gln.Motives.AbelianVarieties.Shtukas.Chart.ReadingFlags
import Gln.Motives.AbelianVarieties.Shtukas.Average.Tame
open scoped FiniteCoverTheory.Flags

namespace ShtukaTheory
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter Topology
variable {I : Index} {S : I → System} {φ : Fibre I S} {Ω X : I → Type} {y z w : ∀ i, (S i).Flag (Ω i)}

theorem Fibre.IsSum.of_red (h : ∀ c i, (((φ.red c i).flag (y i)) + ((φ.red c i).flag (z i))) = (φ.red c i).flag (w i)) :
    φ.IsSum y z w := fun ε hε => .of_forall fun c => .of_forall fun i => by rw [h, dist_self]; positivity

namespace State
variable [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]

theorem log_card_le (h : I.Sample Ω) : ∃ C, ∀ᶠ i in I.𝒰, Real.log (Nat.card (Ω i)) ≤ C * I.U i := by
  obtain ⟨a, h⟩ := h
  exact ⟨a + 1, (h _ (lt_add_one a)).mono fun i h =>
    (Real.log_le_iff_le_exp (Nat.cast_pos.2 Nat.card_pos)).2 ((le_abs_self _).trans h)⟩

theorem log_index_le (h : I.Sample X) (D : ∀ i, AddSubgroup (X i)) : ∃ C, ∀ᶠ i in I.𝒰, Real.log (D i).index ≤ C * I.U i :=
  (log_card_le h).imp fun _ h => h.mono fun i h => le_trans (Real.log_le_log (Nat.cast_pos.2 Nat.card_pos)
    (Nat.cast_le.2 (Nat.le_of_dvd Nat.card_pos (D i).index_dvd_card))) h

theorem bounded_index (h : I.Sample X) (D : ∀ i, AddSubgroup (X i)) : I.Bounded fun i => Real.log (D i).index / I.U i :=
  (log_index_le h D).imp fun _ h => h.mono fun i h => by
    rwa [abs_of_nonneg (div_nonneg (Real.log_natCast_nonneg _) (I.U_nonneg i)), div_le_iff₀ (I.U_pos i)]

theorem tame_whole (h : I.Sample Ω) (t : ℝ) : I.Tame fun i => (S i).whole (Ω i) t := by
  obtain ⟨C, h⟩ := log_card_le h
  exact Average.tame_chart (B := t ^ 2 * C) (.of_forall fun _ => isChart_bot) (h.mono fun i h =>
    ((S i).size_whole_sq t).trans_le (by rw [mul_assoc]; gcongr))

theorem tame_quot (h : I.Sample X) (D : ∀ i, AddSubgroup (X i)) : I.Tame fun i => (S i).quot (D i) := by
  obtain ⟨C, h⟩ := log_index_le h D
  exact Average.tame_chart (B := C) (.of_forall fun i => (isReading_leftRel (D i)).isChart)
    (h.mono fun i h => ((S i).size_quot_sq (D i)).trans_le h)

set_option backward.isDefEq.respectTransparency false in
theorem dist_clip_le_dist_hom_flag_clip {S T : System} (f : S.Hom T) {Ω : Type} [Finite Ω] [Nonempty Ω] (y : S.Flag Ω) (a b : ℝ) :
    dist y (clip y a b) ≤ dist (f.flag y) (clip (f.flag y) a b) := by
  have key {X Y : S.L Ω} (h : X ≤ Y ∨ Y ≤ X) : GaussianFoundations.exc X Y ≤ GaussianFoundations.exc (f.sub X) (f.sub Y) := by
    rcases h with h | h
    · exact (FiniteCoverTheory.Flags.exc_eq_zero_of_le h).trans_le (GaussianFoundations.exc_nonneg ..)
    · simp [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, h, show f.sub Y ≤ f.sub X from f.subFlagMap₂.mono h]
  have chain (s t) : Cover.step y s ≤ Cover.step (clip y a b) t ∨ Cover.step (clip y a b) t ≤ Cover.step y s := by
    rw [Cover.step_clip]; split_ifs
    exacts [.inl le_top, (le_total t s).imp (Cover.step_anti y ·) (Cover.step_anti y ·), .inr bot_le]
  rw [← f.flag_truncate]
  apply dist_le_of_gap <;> intro s t <;> simp only [f.cut_flag]
  exacts [key (chain s t), key (chain t s).symm]

set_option backward.isDefEq.respectTransparency false in
theorem tame_of_normed_of_approximable (h : I.Normed y) (ok : IsApproximable (pt φ y)) : I.Tame y := fun ε hε => by
  rw [IsApproximable] at ok
  obtain ⟨a, ⟨u, f, p⟩, d⟩ := Metric.mem_closure_iff.1 ok (ε / 2) (half_pos hε)
  obtain ⟨b, hb, c⟩ := ((eventually_gt_atTop 0).and f.cap).exists
  refine ⟨b, hb, ?_⟩
  rw [← I.𝒰.unique (tendsto_snd' I), eventually_map]
  filter_upwards [((lim_pt (φ := φ) h).dist p).eventually (ge_mem_nhds d)] with j d
  have e := dist_truncation_le (raw φ y j) (u j) (-b) b
  rw [FiniteCoverTheory.Flags.InCap.clip_eq_self_of_mem_Icc (c j)] at e
  have q := I.sqrt_pos j.2
  rw [← inv_mul_le_iff₀' q, ← dist_dil (by positivity), smul_clip_of_nonneg (by positivity), mul_neg, mul_comm b, inv_mul_cancel_left₀ q.ne']
  refine (dist_clip_le_dist_hom_flag_clip (φ.red j.1 j.2) ..).trans ?_
  rw [System.Hom.flag_dil]
  exact (dist_triangle_right (raw φ y j) (clip (raw φ y j) (-b) b) (u j)).trans (by linarith)

end State
end ShtukaTheory
