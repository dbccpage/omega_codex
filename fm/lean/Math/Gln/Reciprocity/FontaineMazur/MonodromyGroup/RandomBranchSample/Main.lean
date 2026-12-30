import Gln.Reciprocity.FontaineMazur.MonodromyGroup.RandomBranchSample.Amplification
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.RandomBranchSample.Entropy

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

open Sample

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {𝓠 : Filter ℕ} {A B R y : ℝ → G.Sub} {σ t c : ℝ} {n : ℕ}

theorem Algebraic.exists_sample [IsThick 𝓠] (base : G.HasBaseCurve P) (hA : Algebraic P atTop 𝓠 A) (hσ : σ ∈ Ioc 0 1) :
    ∃ t y c R, IsSample P σ t y ∧ Closes P σ t y (fun u => A (u + c)) R := by
  obtain ⟨σ, rfl⟩ : ∃ τ, σ = 7 * τ := ⟨σ / 7, by ring⟩
  have pos : 0 < σ := by linarith [hσ.1]
  obtain ⟨t, ht, r, hr, h⟩ := hA.exists_piece base pos
  have pieces (η) (hη : η > (0 : ℝ)) :
      ∃ T' β T, IsPiece P A t σ r η T' β T ∧ ∀ᶠ u in atTop, r - η ≤ val (T u) - val (T' u) := by
    obtain ⟨T', β, T, R, hT', hβ, hT, hR, ge, le, fills, k⟩ := h η hη
    exact ⟨T', β, T, ⟨hT', hβ, hT, ge, le, fills, k.mono fun u k => by linarith [k.2.1, relVal_of_ge (ge u)], R, hR,
      k.mono fun u k => ⟨k.2.2.1, by linarith [k.2.2.2]⟩⟩, k.mono fun _ k => k.1⟩
  obtain ⟨s, hs, β, T, piece, whole⟩ := exists_whole_piece ht hr (fun _ => exists_subspace_piece ht pieces)
    (lt_min pos (mul_pos pos ht))
  have le := min_le_left σ (σ * t)
  exact ⟨t, piece.exists_sample ht ⟨pos, by linarith [hσ.2]⟩ (by linarith) le (min_le_right ..)
    (whole.mono fun _ _ => by linarith)⟩

theorem Built.exists_closes (built : Built P A n B) (hy : IsSample P σ t y) (h : Closes P σ t y (fun u => A (u + c)) R) :
    ∃ R, Closes P (6 ^ n * σ) t y (fun u => B (u + c)) R := by
  have le (n : ℕ) : σ ≤ 6 ^ n * σ := le_mul_of_one_le_left hy.nonneg (one_le_pow₀ (by norm_num))
  have step (n : ℕ) : 2 * (6 ^ n * σ + 6 ^ n * σ + σ) ≤ 6 ^ (n + 1) * σ := by rw [pow_succ]; linarith [le n]
  induction built with
  | letter n f => exact ⟨_, (h.rename f).mono hy.pos (le n)⟩
  | rational n hR => exact ⟨_, (Closes.of_rational (hR.shift c) t y).mono hy.pos (hy.nonneg.trans (le n))⟩
  | sup _ _ a b => exact ⟨_, (a.choose_spec.sup b.choose_spec hy).mono hy.pos (step _)⟩
  | inf _ _ a b => exact ⟨_, (a.choose_spec.inf b.choose_spec hy).mono hy.pos (step _)⟩

theorem Algebraic.closable [IsThick 𝓠] (base : G.HasBaseCurve P) (hA : Algebraic P atTop 𝓠 A) :
    Closable P fun u => G.tensor.left (A u) := fun σ hσ => by
  obtain ⟨B, n, hB, generates⟩ := hA.exists_generator base (ε := σ / 4) (by positivity)
  obtain ⟨τ, hτ, small⟩ := exists_pos_mul_lt (lt_min one_pos (half_pos hσ)) ((6 : ℝ) ^ n)
  obtain ⟨one, half⟩ := lt_min_iff.1 small
  have le : τ ≤ 6 ^ n * τ := le_mul_of_one_le_left hτ.le (one_le_pow₀ (by norm_num))
  obtain ⟨t, y, a, R, hy, h⟩ := hB.exists_sample base ⟨hτ, le.trans one.le⟩
  refine ⟨t, y, hy.mono (by linarith), fun c => ?_⟩
  obtain ⟨C, built, near⟩ := generates (c - a)
  obtain ⟨R, h⟩ := built.exists_closes hy h
  refine ⟨R, (h.of_dist_le (ε := σ / 4) hy ?_).mono hy.pos ?_⟩
  · simpa only [add_add_sub_cancel] using (IsRange.tendsto_add atTop a).eventually near
  · linarith [mul_le_mul_of_nonneg_right (le.trans one.le) hσ.le]

end FontaineMazurTheory.Monodromy
