import Gln.GaussianModel.SteinbergForms.Descent.Angles.NarrowObjects

namespace SteinbergForms.Descent.Angle
open SteinbergRankThree.Picard.Slices Angles Triangles Real

variable {C : Type*} [Triangles C] {σ ρ : Angles C} {a b : ℝ} (H : σ.HasCuts) (m : Moves σ ρ a b) (o : a ≤ b) (l : b - a < π)
include H m o l

theorem exists_split : ∃ k > 0, ∀ θ E, ∀ ε > 0, ρ.h θ E ≤ ε → ∃ A Q, Tri A E Q ∧ ρ.above θ A ≤ k * ε ∧ ρ.below (θ + π) Q ≤ k * ε := by
  obtain ⟨r, pr, rfl⟩ : ∃ r > 0, b = a + π - 8 * r := ⟨(π - b + a) / 8, by linarith, by ring⟩
  obtain ⟨N, _, hN⟩ := m r pr
  obtain ⟨k, _, hk⟩ := exists_tail_bound pr
  have tp : 0 < tan ((π - 2 * r) / 2) := tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  refine ⟨N + tan ((π - 2 * r) / 2) * (1 + 2 * k * N), by positivity, fun θ E ε p g => ?_⟩
  obtain ⟨A, Q, c⟩ := H.exists_isCut E (θ + 4 * r - a) p
  have u : ρ.above (θ + π - 3 * r) A ≤ N * ε := by grw [← c.above_le]; exact (hN ..).2 (by linarith)
  have v : ρ.below (θ + 3 * r) Q ≤ N * ε := by grw [← c.below_le]; exact (hN ..).1 (by linarith)
  have hA (t) (_ : θ + π - 2 * r ≤ t) : ρ.h t A ≤ k * (N * ε) := by grw [((hk ρ (θ + π - 3 * r) t A).1 (by linarith)).2, add_zero, u]
  have hQ (t) (_ : t ≤ θ + 2 * r) : ρ.h (t - π) Q ≤ k * (N * ε) := by grw [((hk ρ (θ + 3 * r) t Q).2 (by linarith)).2, sub_zero, v]
  refine ⟨A, Q, c.tri, ?_, ?_⟩
  · have := ρ.above_le_tan A (θ := θ) (t := θ + (π - 2 * r)) (by linarith) (by linarith)
    rw [add_sub_cancel_left] at this
    linear_combination this + ρ.above_anti A (show θ + π - 3 * r ≤ θ + (π - 2 * r) by linarith) + u +
      tan ((π - 2 * r) / 2) * (ρ.h_le c.tri.prev θ + ρ.h_unshift θ Q + g + hQ θ (by linarith) + hA (θ + (π - 2 * r)) (by linarith))
  · have := ρ.above_le_tan Q (θ := θ + 2 * r - π) (t := θ) (by linarith) (by linarith)
    have e := ρ.above_add_below (θ + 2 * r - π) Q
    rw [show θ - (θ + 2 * r - π) = π - 2 * r by ring] at this
    rw [sub_add_cancel] at e
    linear_combination this - e + ρ.above_add_below θ Q + ρ.below_mono Q (show θ + 2 * r ≤ θ + 3 * r by linarith) + v +
      tan ((π - 2 * r) / 2) * (ρ.h_le c.tri.next θ + ρ.h_shift θ A + g + hQ _ le_rfl + hA (θ + π) (by linarith))

theorem cuts_of_gaps (g : ∀ E θ, ∀ ε > 0, ∃ A Q, Tri A E Q ∧ ρ.h θ A ≤ ε ∧ ρ.h (θ - π) Q ≤ ε) : ρ.HasCuts := by
  obtain ⟨k, pk, split⟩ := exists_split H m o l
  intro E θ ε p
  obtain ⟨δ, q, small⟩ := exists_pos_mul_lt p (k * (2 + k))
  have x : 0 < k * δ := by positivity
  obtain ⟨A, Q, T, gA, gQ⟩ := g E θ δ q
  obtain ⟨A₁, A₂, S, u, v⟩ := split θ A δ q gA
  obtain ⟨R, T, S⟩ := assoc S T
  have := ρ.h_le_below A₂ (θ := θ + π) (t := θ - π) ⟨pi_div_two_pos.le, le_rfl⟩ (by linarith)
  rw [sin_pi_div_two] at this
  obtain ⟨R₁, R₂, S, u', v'⟩ := split (θ - π) R (δ + k * δ) (by positivity) (by linarith [ρ.h_le S (θ - π)])
  obtain ⟨B, S, T⟩ := coassoc T S
  exact ⟨B, R₂, T, by linarith [ρ.above_anti B (show θ ≤ θ + ε by linarith), ρ.above_le S θ, ρ.above_anti R₁ (show θ - π ≤ θ by linarith)],
    by linarith [ρ.below_mono R₂ (show θ - ε ≤ θ - π + π by linarith)]⟩

end SteinbergForms.Descent.Angle
