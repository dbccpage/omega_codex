import Gln.GaussianModel.RationalPoints.ProfileCalculus.GraphLeastSlope

noncomputable section
namespace GaussianFoundations.Points
open Lin.Sub Rules Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {ε : ℝ}

theorem Axis.layer_slopes (F : Axis c) {α : Type*} {l : Filter α} {φ β : α → Z → ℝ} {φ₀ : Z → ℝ} {w : α → ℝ} {w₀ : ℝ} {z : Z}
    (_div : c.spectrum.Divisor φ₀) (conv : Converges l φ φ₀) (nonneg : ∀ i, 0 ≤ φ i) (lim : Tendsto w l (𝓝 w₀)) (room : mass φ₀ < w₀)
    (le : ∀ᶠ i in l, w i ≤ F.width) (thin : ∀ δ > 0, ∀ᶠ i in l, Smooth (β i) ∧ Thin δ z (β i) ∧ c.spectrum.energy (β i) ≤ δ * mass (β i))
    (p : 0 < ε) : ∀ᶠ i in l,
      let s := (w₀ - mass φ₀) * Z.exp z + 2 * c.spectrum.eval φ₀ z - comass φ₀
      F.width * (h0 (F.K (φ i + β i) ⊓ F.T (w i)) (F.K (φ i) ⊓ F.T (w i)) (-s) + h1 (F.K (φ i + β i) ⊓ F.T (w i)) (F.K (φ i) ⊓ F.T (w i)) (-s)) ≤
        ε * mass (β i) := by
  obtain rfl | _ := l.eq_or_neBot; simp
  have s₀ : Smooth φ₀ := ⟨conv.2, fun x => ge_of_tendsto' (conv.4 x) fun i => nonneg i x⟩
  have t : Tendsto β l (thinAt z) := (hasBasis_thinAt z).tendsto_right_iff.2 fun δ p => (thin δ p).mono fun _ h => ⟨h.1, h.2.1⟩
  have excess := lim.sub conv.tendsto_mass
  replace room := sub_pos.2 room
  generalize w₀ - mass φ₀ = a at *
  have ez := Z.exp_pos z
  obtain ⟨η, q, lt, small⟩ : ∃ η > 0, 2 * η < a ∧ (3 * Z.exp z + 2 * √(Z.exp z) + 2 * a + 8) * η ≤ ε := by
    obtain ⟨δ, q, small⟩ := exists_pos_mul_lt p (3 * Z.exp z + 2 * √(Z.exp z) + 2 * a + 8)
    exact ⟨min δ (a / 3), by positivity, by linarith [min_le_right δ (a / 3)], by grw [min_le_left, small]⟩
  obtain ⟨δ, pos, above⟩ := s₀.layerAbove_nearby c (z := z) (a := a - η) (by linarith) (sub_lt_self _ q)
  filter_upwards [t.eventually above, c.spectrum.eventually_margin conv.sub_lim pos, thin η q, le, excess.eventually_const_le (sub_lt_self _ q),
    excess.eventually_le_const (lt_add_of_pos_right _ q), conv.tendsto_comass.eventually_const_le (sub_lt_self _ q),
    conv.tendsto_comass.eventually_le_const (lt_add_of_pos_right _ q), t.eventually (thinAt.mass_lt q), t.eventually (thinAt.comass q),
    t.eventually (thinAt.mean ((c.spectrum.continuous_eval s₀.1).fun_add (Z.continuous_exp.sqrt.const_mul η)) q), c.spectrum.eventually_eval conv q]
    with i above m ⟨b, th, E⟩ le a₁ a₂ ν₁ ν₂ μ ν mean near
  have sφ : Smooth (φ i) := ⟨conv.1 i, nonneg i⟩
  have sq := F.subquotient_of_smooth sφ b (w i); have := b.profile.mass_nonneg; have := b.profile.comass_nonneg; have := F.width_pos
  have add := sφ.profile.mass_add b.profile
  have r₁ := (F.rk_K_T sφ.profile le).trans (max_eq_left (by linarith))
  have r₂ := (F.rk_K_T (sφ.add b).profile le).trans (max_eq_left (by linarith))
  have h₁ := F.ht_K sφ (by linarith) le; have h₂ := F.ht_K (sφ.add b) (by linarith) le
  rw [sφ.profile.comass_add b.profile, c.spectrum.energy_add sφ.1 b.1] at h₂; rw [add] at h₂ r₂
  have pair : c.spectrum.pair (φ i) (β i) ≤ ∫ x, β i x * (c.spectrum.eval φ₀ x + η * √(Z.exp x)) := by
    rw [← c.spectrum.integral_eval sφ.1 b.1]
    refine integral_mono (c.spectrum.integrable_eval sφ.1 b.1) ?_ fun x => mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 (near x)).2]) (b.2 x)
    simpa only [mul_comm (β i _)] using th.1.integrable_mul ((c.spectrum.continuous_eval s₀.1).fun_add (Z.continuous_exp.sqrt.const_mul η))
  have prod : (w i - mass (φ i) - mass (β i)) * comass (β i) ≤ (a + η) * (mass (β i) * (Z.exp z + η)) := by
    gcongr <;> linarith [(abs_le.1 ν).2]
  have ge := slopesGe_zero.1 ((above _ sφ m F (by linarith) le).mono (sub_le_sub_left ν₂ _))
  set s := a * Z.exp z + 2 * c.spectrum.eval φ₀ z - comass φ₀ with hs
  generalize F.K (φ i + β i) ⊓ F.T (w i) = X, F.K (φ i) ⊓ F.T (w i) = Y at *
  have low : h1 X Y (-s) ≤ η * (Z.exp z + 2) * (rk Y - rk X) := h1_le sq fun V v l₁ l₂ => by
    grw [rk_mono l₁, hs]; linarith [ge V v l₁ l₂]
  linear_combination F.width * (h0_sub_h1 X Y (-s) + 2 * low) + h₂ - h₁ + (2 * η * (Z.exp z + 2) - s) * (r₁ - r₂) + prod + E +
    2 * (pair + (abs_le.1 mean).2) + mass (β i) * (ν₁ - hs + small + η * (by linarith : η ≤ a))

variable (c) in
def _root_.GaussianFoundations.Curve.diagonals : Filter (Z → ℝ) := c.square.thin ⊓ ⨅ δ > 0, 𝓟 {α | Smooth α ∧ c.spectrum.Margin α δ δ}

omit [c.spectrum.Growth] in
theorem diagonals_le : c.diagonals ≤ c.square.thin := inf_le_left

omit [c.spectrum.Growth] in
theorem eventually_margin (p : 0 < ε) : ∀ᶠ α in c.diagonals, Smooth α ∧ c.spectrum.Margin α ε ε :=
  mem_inf_of_right (mem_iInf_of_mem ε (mem_iInf_of_mem p (mem_principal_self _)))

theorem exists_smul_diagonal {P : (Z → ℝ) → Prop} (h : ∀ᶠ α in c.diagonals, P α) : ∃ ψ : Z → ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0, P (t • ψ) := by
  have basis : (⨅ δ > 0, 𝓟 {α | Smooth α ∧ c.spectrum.Margin α δ δ}).HasBasis (0 < ·) fun δ => {α | Smooth α ∧ c.spectrum.Margin α δ δ} :=
    hasBasis_biInf_principal' (fun _ p _ q => ⟨_, lt_min p q, fun _ h => ⟨h.1, h.2.mono (min_le_left ..) (min_le_left ..)⟩,
      fun _ h => ⟨h.1, h.2.mono (min_le_right ..) (min_le_right ..)⟩⟩) ⟨1, one_pos⟩
  obtain ⟨⟨δ, η⟩, ⟨p, q⟩, h⟩ := (c.square.hasBasis_thin.inf basis).eventually_iff.1 h
  obtain ⟨ψ, s, k, sub, adj, pos, one⟩ := exists_smooth_diagonal (Zeros.Spectrum.Growth.lie c.spectrum) (Metric.closedBall_mem_nhds 1 p)
  obtain ⟨a, le⟩ := s.continuous.bddAbove_range_of_hasCompactSupport k
  have lim : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have small (b : ℝ) : ∀ᶠ t in 𝓝[>] 0, t * b ≤ δ := (lim.mul_const b).eventually_le_const (by simpa)
  refine ⟨ψ, ?_⟩
  filter_upwards [small a, small (c.spectrum.energy ψ), c.spectrum.eventually_margin (zero_smul ℝ ψ ▸ (Converges.const s.1).smul lim) q,
    self_mem_nhdsWithin] with t l₁ l₂ m (r : 0 < t)
  have pr := (s.profile.isProfile k).smul r.le; have st := s.smul r.le; have f := st.square_fin c pr.3
  refine h ⟨⟨⟨pr, fun x => (mul_le_mul_of_nonneg_left (le ⟨x, rfl⟩) r.le).trans l₁, fun n => sub (subset_tsupport _ (right_ne_zero_of_mul n))⟩,
    f.1, st.continuous, by rw [adj_smul, adj], mul_pos r pos, ?_⟩, st, m⟩
  rw [f.2, c.spectrum.energy_smul, mass_smul, one]; nlinarith

instance : c.diagonals.NeBot := ⟨fun e => (exists_smul_diagonal (c := c) (P := fun _ => False) (by simp [e])).elim fun _ h => h.exists.elim fun _ => id⟩

theorem Axis.slopesGe_diagonal (F : Axis c) (p : 0 < ε) : ∀ᶠ α in c.diagonals, ∀ w, ε ≤ w → w ≤ F.width → SlopesGe 0 ⊥ (F.K α ⊓ F.T w) (-ε) := by
  filter_upwards [eventually_margin (half_pos p), diagonals_le (c.square.eventually_mass_le (half_pos p)),
    diagonals_le (c.square.eventually_diagonal p)] with α ⟨s, m⟩ (small : mass α ≤ _) (d : c.square.Diagonal ε α) w l l'
  exact (F.slopesGe_K s m (by linarith) l').mono (by linarith [d.comass])

end GaussianFoundations.Points
