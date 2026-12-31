import Gln.GaussianModel.RankTwo.Points.Cuts.RowDegree
import Gln.GaussianModel.RankTwo.Points.Cuts.Yomdin

noncomputable section
namespace RankTwoForms.Points.Balance
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Component Filter Topology Set

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {w : Weight P} {s a₀ γ ε : ℝ}

def fibreHull (w : Weight P) (X : Samp K P) (κ Λ : ℝ) : ℝ := (X.map red).hull w (Λ * κ) / (κ * w X.rank)

structure BlockDegreeBounds (G : Grids K w) (X V : Samp K P) (b a ζ : ℝ) : Prop where
  rank : ∃ x > 0, X.HasRank w x
  block : ∃ v > 0, ∀ z, V.rank z = v
  size : V.size = 1
  bound : G.OftenRowBound X b
  fills : ∃ τ ≤ ζ ^ 2 * a, ∃ η ≤ ζ * a, G.FillsRow V a τ η

theorem eventually_small {f : ℝ → ℝ} {c : ℝ} (h : f 0 < c) (k : Continuous f := by fun_prop) : ∀ᶠ x in 𝓝[>] 0, f x ≤ c :=
  ((k.tendsto 0).eventually_le_const h).filter_mono nhdsWithin_le_nhds

variable [w.IsMean]

theorem eventually_flat (G : Grids K w) (s0 : 0 < s) (g : 0 < γ) (R : ℝ) : ∀ᶠ ζ in 𝓝[>] 0, ∀ {X V a κ μ}, BlockDegreeBounds G X V (s + ζ) a ζ → 0 < a → a ≤ R → 0 < κ →
    0 < μ → (1 - γ ^ 2 / 2) * (s * μ) ≤ fibreHull w X κ (s * μ) → fibreHull w (X * V) κ (2 * (a * μ)) ≤ (1 + γ ^ 2) * (a * μ) →
      (1 - 8 * γ) * (a * μ) ≤ fibreHull w (X * V) κ (a * μ) := by
  filter_upwards [eventually_small (f := fun ζ => (1 + 2 * ζ) * (s + ζ) + ζ * R) (c := s + γ ^ 2 / 2 * s) (by simp; positivity),
    eventually_small (f := id) (pow_pos g 4), eventually_small (f := id) one_half_pos, self_mem_nhdsWithin]
  intro ζ l (l₁ : ζ ≤ _) (l₂ : ζ ≤ _) (z : 0 < ζ) X V a κ μ ⟨⟨x, x0, r⟩, ⟨v, v0, r'⟩, size, bound, τ, t, η, e, fills⟩ a0 le k m low high
  have x1 : 0 < w X.rank := by simpa [r.mean_eq] using x0
  have x2 : 0 < w (X * V).rank := by rw [w.congr (g := fun z => X.rank z * v) (by simp [r']), w.mul_const]; positivity
  have W := (bound.wears r fills size t e l₂).mono (d' := (1 + γ ^ 2 / 2) * s / a) (by field_simp; nlinarith) l₁
  rw [fibreHull, le_div_iff₀ (by positivity)] at low ⊢
  rw [fibreHull, div_le_iff₀ (by positivity)] at high
  have := W.yomdin (v := v) (ν := a * μ * κ) (by simpa using r') ?_ ?_ g (by positivity) (by positivity)
  · rw [← Samp.map_mul, Samp.rank_map] at this; linarith
  · rw [Samp.rank_map, show (1 + γ ^ 2 / 2) * s / a * (a * μ * κ) = s * μ * κ + γ ^ 2 / 2 * (s * μ * κ) by field_simp]
    refine le_trans ?_ (low.trans (Samp.hull_mono _ _ (le_add_of_nonneg_right (by positivity))))
    linarith [show 0 ≤ γ ^ 4 * (s * μ * κ * w X.rank) by positivity]
  · rw [← Samp.map_mul, Samp.rank_map, ← mul_assoc 2]; linarith

theorem eventually_rectangle (G : Grids K w) {c c' : ℝ} (p : 0 < c) (q : 0 < c') (a0 : 0 < a₀) (e : 0 < ε) (R : ℝ) : ∀ᶠ u in 𝓝[>] 0, ∀ᶠ ζ in 𝓝[>] 0,
    ∀ {M V V' a b κ}, BlockDegreeBounds G M V (c * u + ζ) a ζ → BlockDegreeBounds G.swap (M * V) V' (c' * u + ζ) b ζ → a ∈ Icc a₀ R → b ∈ Icc a₀ R → 0 < κ →
      c * u * (c' * u) - ζ ≤ fibreHull w M κ (c * u * (c' * u)) → fibreHull w (M * V) κ (2 * (a * (c' * u))) ≤ (c * u + a) * (c' * u) + ζ →
        fibreHull w (M * V * V') κ (2 * (b * a)) ≤ (c * u + a) * (c' * u + b) + ζ → (1 - 8 * ε) * (b * a) ≤ fibreHull w (M * V * V') κ (b * a) := by
  set γ := ε ^ 2 / 16 with eq
  have g : 0 < γ := by positivity
  filter_upwards [eventually_small (f := fun u => c * u) (c := γ ^ 2 * a₀ / 2) (by simp only [mul_zero]; positivity), self_mem_nhdsWithin,
    eventually_small (f := fun u => c * u * R + R * (c' * u) + c * u * (c' * u)) (c := ε ^ 2 * (a₀ * a₀) / 2) (by simp only [mul_zero, zero_mul, add_zero]; positivity)]
  intro u l (u0 : 0 < u) l'
  have s0 := mul_pos p u0; have s1 := mul_pos q u0
  filter_upwards [eventually_flat G s0 g R, eventually_flat G.swap s1 e R, eventually_small (f := id) (show 0 < γ ^ 2 / 2 * (c * u * (c' * u)) by positivity),
    eventually_small (f := id) (show 0 < γ ^ 2 * a₀ / 2 * (c' * u) by positivity), eventually_small (f := id) (show 0 < ε ^ 2 * (a₀ * a₀) / 2 by positivity)]
  intro ζ one two (z₁ : ζ ≤ _) (z₂ : ζ ≤ _) (z₃ : ζ ≤ _) M V V' a b κ row col ⟨a1, a2⟩ ⟨b1, b2⟩ k low high top
  have pa := a0.trans_le a1
  have one := one row pa a2 k s1 (by linarith) (high.trans (by grw [a1] at l z₂; nlinarith))
  refine two col (a0.trans_le b1) b2 k pa (by rw [mul_comm _ a]; exact one.trans_eq' (by rw [eq]; ring)) (top.trans ?_)
  have : ε ^ 2 * (a₀ * a₀) ≤ ε ^ 2 * (b * a) := by gcongr; linarith
  nlinarith

end RankTwoForms.Points.Balance
