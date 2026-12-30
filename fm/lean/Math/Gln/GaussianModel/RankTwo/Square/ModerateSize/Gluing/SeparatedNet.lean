import Gln.GaussianModel.RankTwo.Square.Boxes

noncomputable section
namespace RankTwoForms.Square.Moderate.Glue
open MeasureTheory Set Metric

variable {r δ k H : ℝ}

theorem boxAt_volOf (c : Posn) (p : 0 ≤ r) (l : r ≤ 4⁻¹) : boxAt (c - (r, 0)) (volOf (2 * r)) = ball c r := by
  have e := sideOf_volOf (a := 2 * r) (by positivity)
  rw [boxAt_eq_ball (.inl (by linarith)), e]; simp

theorem real_ball_mem (c : Posn) (p : 0 ≤ r) : volume.real (ball c (r / 2)) ∈ Icc (volOf r) (volOf (2 * r)) := by
  have q : 0 ≤ 2 * r := by positivity
  refine ⟨(real_boxAt (ξ := c - (r / 2, 0)) (volOf_nonneg p)).ge.trans (measureReal_mono (boxAt_subset_ball.trans (by simp [sideOf_volOf p])) measure_ball_ne_top), ?_⟩
  obtain l | l := le_total (2 * r) 1
  · rw [← boxAt_volOf c (by positivity) (by linarith), real_boxAt (volOf_nonneg (by positivity))]; gcongr; linarith
  rw [volOf_of_one_le l, ← real_boxAt (ξ := c - (r, 0)) q, boxAt_eq_ball (.inr l), sideOf_of_one_le l]
  exact measureReal_mono (by simpa using ball_subset_ball (half_le_self p)) measure_ball_ne_top

theorem card_le_of_apart {α : Type} {s : Finset α} {f : α → Posn} (c : Posn) (p : 0 < δ) (n : 0 ≤ k)
    (apart : (s : Set α).Pairwise fun a b => δ ≤ dist (f a) (f b)) (near : ∀ a ∈ s, dist (f a) c ≤ k * δ) : s.card ≤ (2 * (2 * k + 1)) ^ boxDim := by
  have := measureReal_mono (μ := volume) (s₁ := ⋃ a ∈ s, ball (f a) (δ / 2)) (s₂ := ball c ((2 * k + 1) * δ / 2))
    (iUnion₂_subset fun a m => ball_subset_ball' (by linarith [near a m])) measure_ball_ne_top
  rw [measureReal_biUnion_finset (apart.imp fun _ _ h => ball_disjoint_ball (by linarith)) (fun _ _ => measurableSet_ball) fun _ _ => measure_ball_ne_top] at this
  replace := (s.card_nsmul_le_sum _ _ fun a _ => (real_ball_mem (f a) p.le).1).trans (this.trans (real_ball_mem c (by positivity)).2)
  rw [nsmul_eq_mul, ← mul_assoc] at this
  exact le_of_mul_le_mul_right (this.trans (volOf_mul_le p.le (by linarith))) (volOf_pos p)

abbrev overlap : ℝ := 18 ^ boxDim

structure Net (H : ℝ) (s : Finset Posn) : Prop where
  mem (a : s) : a.1.1 ∈ Icc 0 2
  card_le : s.card ≤ (2 * (2 * (2 * H) + 1)) ^ boxDim
  cardNeighboursLe (a : s) : Finset.card {b | dist b a < 4 * H⁻¹} ≤ overlap
  covers {ξ : Posn} : ξ.1 ∈ Icc 0 2 → ∃ a : s, dist ξ a < H⁻¹

theorem Net.exists (p : 0 < H) : ∃ s, Net H s := by
  let P (s : Finset Posn) := (∀ a ∈ s, a.1 ∈ Icc 0 2) ∧ (s : Set Posn).Pairwise (H⁻¹ ≤ dist · ·)
  have q := inv_pos.2 p
  have card {s} (h : P s) := card_le_of_apart (k := 2 * H) 0 q (by positivity) h.2 fun a m => by
    grw [dist_zero_right, Posn.norm_le, mul_inv_cancel_right₀ p.ne', abs_of_nonneg (h.1 a m).1, (h.1 a m).2]; norm_num
  obtain ⟨_, ⟨s, h, rfl⟩, max⟩ := BddAbove.exists_isGreatest_of_nonempty (S := Finset.card '' {s | P s})
    ⟨_, forall_mem_image.2 fun _ h => Nat.le_floor (card h)⟩ ⟨_, ∅, by simp [P], rfl⟩
  refine ⟨s, fun a => h.1 _ a.2, card h, fun a => (card_le_of_apart (k := 4) (f := Subtype.val) a q (by simp)
    (fun b _ c _ n => h.2 b.2 c.2 (Subtype.val_injective.ne n)) fun b m => (Finset.mem_filter.1 m).2.le).trans_eq (by norm_num), fun {ξ} m => ?_⟩
  by_contra! far
  have new : ξ ∉ s := fun m => q.not_ge (by simpa using far ⟨ξ, m⟩)
  refine (max ⟨s.cons ξ new, ⟨by simpa only [Finset.forall_mem_cons] using ⟨m, h.1⟩, ?_⟩, rfl⟩).not_gt (by rw [Finset.card_cons]; omega)
  rw [Finset.coe_cons]; exact h.2.insert fun a m _ => ⟨far ⟨a, m⟩, dist_comm ξ a ▸ far ⟨a, m⟩⟩

end RankTwoForms.Square.Moderate.Glue
