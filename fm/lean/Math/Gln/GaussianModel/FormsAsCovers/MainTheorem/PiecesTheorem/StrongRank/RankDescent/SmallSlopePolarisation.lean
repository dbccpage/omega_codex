import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.AlmostRegularity

namespace FormsAsCovers.Summit.Prime.StrongRankDescent

open Robustness Robustness.Link
open Grand.Limit (Divisors IsConvex)

variable {P : Type} [Divisors P] {H : (convex P).Convex} {H' : (convex (P × ℝ)).Convex} {h : Deg H} {q e : Deg H'} {N : ℕ} {L : ℕ+} {ε δ t : ℝ}

theorem exists_linePolarisation (polar : (H'.1 ⟨·, 0⟩) = H.1) (flat : h.1 ∘ Prod.fst ∈ Deg H') (ends : ∀ x, e.1 x = |x.2|) (cv : IsConvex q.1) (near : ∀ x, |q.1 x - h.1 x.1| ≤ δ * |x.2|) (pos : 0 < δ)
    (long : 2 * δ ≤ t) (slight : 6 * δ ≤ ε * L) (short : N * (3 * t) ≤ L) : ∃ s : SmallSlopeLinePolarisation h (q + t • e) N ε, s.L = L := by
  obtain ⟨r, low, high⟩ := exists_rat_btwn (show t - 2 * δ < t - δ by linarith)
  have one : breadth e = 1 + 1 := congrArg (fun w : ℝ × ℝ => w.1 + w.2) (HasSlopes.of_eq (w := (1, 1)) 0 fun _ _ z => by simp [ends, abs_of_pos z] : HasSlopes e.1 _).eq
  have le : slopes q ≤ (δ, δ) := (hasSlopes q).le (u' := fun x => h.1 x.1 + δ * |x.2|) (.of_eq h.1 fun _ _ z => by simp [abs_of_pos z, mul_comm])
    fun x => sub_le_iff_le_add'.1 (le_of_abs_le (near x))
  replace le : breadth q ≤ δ + δ := add_le_add le.1 le.2
  refine ⟨⟨L, polar, funext fun p => by simpa [ends, sub_eq_zero] using near (p, 0), ⟨_, flat⟩, (r : ℝ) • e, fun _ => rfl, ⟨r, by linarith, fun x => congrArg (_ * ·) (ends x)⟩, fun x => ?_,
    (cv.add (IsConvex.const_mul (Divisors.sup_mem (Summit.Line.isConvex_snd (P := P) 1) (Summit.Line.isConvex_snd (-1))) (show 0 ≤ t - r by linarith))).congr fun _ => by
      simp [ends, abs_eq_max_neg]; ring, ?_, ?_⟩, rfl⟩
  · change h.1 x.1 ≤ q.1 x + t * e.1 x - r * e.1 x
    rw [ends]; nlinarith [neg_le_of_abs_le (near x), abs_nonneg x.2]
  · simp only [map_sub, map_add, map_smul, smul_eq_mul, one]; linarith
  · grw [← short, map_add, map_smul, smul_eq_mul, one]; gcongr; linarith

end FormsAsCovers.Summit.Prime.StrongRankDescent
