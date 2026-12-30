import Gln.GaussianModel.RankTwo.Points.Balance.Frames.YomdinPerBlock

namespace RankTwoForms.Heights.Exact
open GaussianFoundations Maass ValuedField Filter Topology Set
open Points.Balance (fibreHull eventually_small)

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} (w : Weight P) {s a₀ γ ε : ℝ}

structure DegreeLeBlockDegree (X V : Samp K P) (d ζ : ℝ) : Prop where
  pos : 0 < w X.rank
  block : ∃ v > 0, ∀ z, V.rank z = v
  wears : (X.map red).SampledCutSharesBounded w (V.map red) ((1 + 2 * ζ) * d + ζ) ζ

theorem eventually_flat (s0 : 0 < s) (g : 0 < γ) (R : ℝ) : ∀ᶠ ζ in 𝓝[>] 0, ∀ {X V : Samp K P} {a κ μ}, DegreeLeBlockDegree w X V ((s + ζ) / a) ζ → 0 < a → a ≤ R → 0 < κ →
    0 < μ → (1 - γ ^ 2 / 2) * (s * μ) ≤ fibreHull w X κ (s * μ) → fibreHull w (X * V) κ (2 * (a * μ)) ≤ (1 + γ ^ 2) * (a * μ) →
      (1 - 8 * γ) * (a * μ) ≤ fibreHull w (X * V) κ (a * μ) := by
  filter_upwards [eventually_small (f := fun ζ => (1 + 2 * ζ) * (s + ζ) + ζ * R) (c := s + γ ^ 2 / 2 * s) (by simp; positivity),
    eventually_small (f := id) (pow_pos g 4), self_mem_nhdsWithin]
  intro ζ l (l₁ : ζ ≤ _) (z : 0 < ζ) X V a κ μ ⟨x1, ⟨v, v0, r'⟩, W⟩ a0 le k m low high
  have x2 : 0 < w (X * V).rank := by rw [w.congr (g := fun z => X.rank z * v) (by simp [r']), w.mul_const]; positivity
  have W := W.mono (d' := (1 + γ ^ 2 / 2) * s / a) (by field_simp; nlinarith) l₁
  rw [fibreHull, le_div_iff₀ (by positivity)] at low ⊢
  rw [fibreHull, div_le_iff₀ (by positivity)] at high
  have := W.yomdin (v := v) (ν := a * μ * κ) (by simpa using r') ?_ ?_ g (by positivity) (by positivity)
  · rw [← Samp.map_mul, Samp.rank_map] at this; linarith
  · rw [Samp.rank_map, show (1 + γ ^ 2 / 2) * s / a * (a * μ * κ) = s * μ * κ + γ ^ 2 / 2 * (s * μ * κ) by field_simp]
    refine le_trans ?_ (low.trans (Samp.hull_mono _ _ (le_add_of_nonneg_right (by positivity))))
    linarith [show 0 ≤ γ ^ 4 * (s * μ * κ * w X.rank) by positivity]
  · rw [← Samp.map_mul, Samp.rank_map, ← mul_assoc 2]; linarith

theorem eventually_rectangle (a0 : 0 < a₀) (e : 0 < ε) (R : ℝ) : ∀ᶠ s in 𝓝[>] 0, ∀ᶠ ζ in 𝓝[>] 0, ∀ {M V V' : Samp K P} {a b κ},
    DegreeLeBlockDegree w M V ((s + ζ) / a) ζ → DegreeLeBlockDegree w (M * V) V' ((s + ζ) / b) ζ → a ∈ Icc a₀ R → b ∈ Icc a₀ R → 0 < κ → s * s - ζ ≤ fibreHull w M κ (s * s) →
      fibreHull w (M * V) κ (2 * (a * s)) ≤ (s + a) * s + ζ → fibreHull w (M * V * V') κ (2 * (b * a)) ≤ (s + a) * (s + b) + ζ →
        (1 - 8 * ε) * (b * a) ≤ fibreHull w (M * V * V') κ (b * a) := by
  set γ := ε ^ 2 / 16 with eq
  have g : 0 < γ := by positivity
  filter_upwards [eventually_small (f := fun s => s) (c := γ ^ 2 * a₀ / 2) (by positivity), self_mem_nhdsWithin,
    eventually_small (f := fun s => s * R + R * s + s * s) (c := ε ^ 2 * (a₀ * a₀) / 2) (by simp only [mul_zero, zero_mul, add_zero]; positivity)]
  intro s l (s0 : 0 < s) l'
  filter_upwards [eventually_flat (K := K) w s0 g R, eventually_flat (K := K) w s0 e R, eventually_small (f := id) (show 0 < γ ^ 2 / 2 * (s * s) by positivity),
    eventually_small (f := id) (show 0 < γ ^ 2 * a₀ / 2 * s by positivity), eventually_small (f := id) (show 0 < ε ^ 2 * (a₀ * a₀) / 2 by positivity)]
  intro ζ one two (z₁ : ζ ≤ _) (z₂ : ζ ≤ _) (z₃ : ζ ≤ _) M V V' a b κ row col ⟨a1, a2⟩ ⟨b1, b2⟩ k low high top
  have pa := a0.trans_le a1
  have one := one row pa a2 k s0 (by linarith) (high.trans (by grw [a1] at l z₂; nlinarith))
  refine two col (a0.trans_le b1) b2 k pa (by rw [mul_comm _ a]; exact one.trans_eq' (by rw [eq]; ring)) (top.trans ?_)
  have : ε ^ 2 * (a₀ * a₀) ≤ ε ^ 2 * (b * a) := by gcongr; linarith
  nlinarith

end RankTwoForms.Heights.Exact
