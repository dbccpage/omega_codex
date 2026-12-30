import Gln.GaussianModel.Foundations.CurveSquare.ThinBoxes.BumpVanishing
import Gln.GaussianModel.Foundations.Graphs.Boxes.LimitFormula

noncomputable section
namespace GaussianFoundations.Rules
open Filter Topology MeasureTheory Set Boxes
variable {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] {Z : Flow} (c : Curve L Z) [MovingDivisors c] [Graphs c] [G : GraphBoxes c]

namespace Thin
variable {θ b t ρ ε C H : ℝ}

theorem bump_le_add (S : Agreement Z) {σ : Z} (ht : S.t₁ < t) (hρ : 0 ≤ ρ) (hH : 0 ≤ H) (l : S.s σ H ≤ t) : S.bump t σ ≤ S.bump (t + ρ) σ + H * ρ := by
  have i {t} (h : S.t₁ < t) := (S.integrableOn_bump h σ).mono_set (s := Ioc 0 H) Ioc_subset_Ioi_self
  have ht' : S.t₁ < t + ρ := by linarith
  rw [← sub_le_iff_le_add', S.bump_eq_of_le l, S.bump_eq_of_le (H := H) (by linarith), ← integral_sub (i ht) (i ht')]
  exact (integral_mono ((i ht).sub (i ht')) (integrable_const ρ) fun h => by dsimp; grind).trans_eq (by simp [hH])

theorem box_bump (ht : c.S.t₁ < t) (h1 : t + ρ ≤ 1) (hθ : 0 < θ) (hb : 0 ≤ b) (r0 : 0 ≤ ε + C / θ) (hρ : 3 * (ε + C / θ) + θ * b < ρ)
    (l : ∀ h ≥ 0, c.S.γ - c.S.s 1 h ≤ ε + C * h) : G.ℓ (c.S.bump t 1) b (c.S.bump (t + ρ) 1) = 0 := by
  have ht' : c.S.t₁ < t + ρ := by linarith [mul_nonneg hθ.le hb]
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt (sub_pos.2 hρ) 3
  obtain ⟨δ, hδ, near⟩ := c.S.s_near η hη
  obtain ⟨f, one, zero, k, m⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := (1 : Z)))
    (Metric.isOpen_ball (x := 1) (ε := δ)).isClosed_compl (by simpa)
  have p : IsProfile (b • ⇑f) := (IsProfile.of_continuous f.continuous k fun σ => (m σ).1).smul hb
  have q := c.S.isProfile_bump ht'
  obtain ⟨y, z, e⟩ := ((Λ_eq_zero (ε := ε + η) (C := C) (b := b) p ht h1 hθ (by linarith) (by linarith) (fun σ => mul_le_of_le_one_right hb (m σ).2)
    fun σ n h h0 => by linarith [l h h0, near 1 σ (Metric.mem_ball'.1 (by_contra fun o => right_ne_zero_of_mul n (zero o))) h]).and
    (G.Λ_eq (c.S.isProfile_bump ht) p q)).exists
  have cont : Continuous (integrand G.ℓ (c.S.bump t) (b • ⇑f) (c.S.bump (t + ρ))) :=
    .mul (by fun_prop) (G.continuous.comp₃ (c.S.continuous_bump ht).fst'
      (by dsimp; fun_prop (disch := exact fun _ => (Z.exp_pos _).ne')) ((c.S.continuous_bump ht').comp continuous_mul))
  have pos x : 0 ≤ integrand G.ℓ (c.S.bump t) (b • ⇑f) (c.S.bump (t + ρ)) x := mul_nonneg (Z.exp_pos _).le (G.nonneg ..)
  by_contra n
  refine (integral_pos_of_integrable_nonneg_nonzero (x := (1, 1)) cont ((integrable_sides p.integrable q.integrable).mono' cont.aestronglyMeasurable
    (.of_forall fun x => ?_)) pos (by simpa [integrand, one rfl] using n)).ne (z.symm.trans e)
  have u := Z.exp_pos x.1
  rw [Real.norm_of_nonneg (pos x), integrand]
  grw [G.mono (c.S.bump_nonneg ..) le_rfl le_rfl]
  exact le_of_eq (by rw [G.zero (mul_nonneg (inv_nonneg.2 u.le) (p.nonneg _)) (q.nonneg _), mul_assoc, mul_inv_cancel_left₀ u.ne'])

theorem exists_boxes : ∃ κ > 0, ∃ m > 0, ∀ a b ε C θ : ℝ, 0 ≤ a → 0 ≤ b → 0 < θ → 0 ≤ ε + C / θ → 3 * (ε + C / θ) + θ * (m * b) < κ * (1 - a) →
    (∀ h ≥ 0, c.S.γ - c.S.s 1 h ≤ ε + C * h) → G.ℓ 1 a b = 0 := by
  obtain ⟨t, ht, lt⟩ := exists_between c.S.t₁_lt
  obtain ⟨H, hH, l⟩ := c.S.exists_bound ht
  have m := c.S.bump_one_pos ht lt
  obtain ⟨κ, hκ, s⟩ := exists_between (lt_min (sub_pos.2 lt) (div_pos m hH))
  rw [lt_min_iff, lt_div_iff₀ hH] at s
  refine ⟨κ, hκ, _, m, fun a b ε C θ ha hb hθ r0 hρ e => ?_⟩
  have ρ0 : 0 < κ * (1 - a) := hρ.trans_le' (by positivity)
  have z := box_bump c ht (by linarith [c.S.γ_le_one, mul_nonneg hκ.le ha, s.1]) hθ (by positivity) r0 hρ e
  refine (mul_eq_zero_iff_left (pow_pos m 2).ne').1 ?_
  rw [← G.smul 1 a b m, mul_one, G.symm]
  refine ((G.mono le_rfl le_rfl ?_).trans_eq z).antisymm (G.nonneg ..)
  linarith [bump_le_add c.S ht ρ0.le hH.le (l 1), mul_lt_mul_of_pos_right s.2 (pos_of_mul_pos_right ρ0 hκ.le)]

end Thin

theorem box_eq_zero : ∀ a < 1, ∃ b > 0, GraphBoxes.ℓ c 1 a b = 0 := by
  intro a ha
  obtain ⟨κ, hκ, m, hm, z⟩ := Thin.exists_boxes c
  obtain ⟨ε, hε, s⟩ := exists_pos_mul_lt (mul_pos hκ (sub_pos.2 (max_lt ha one_pos))) 7
  obtain ⟨δ, hδ, l⟩ := c.S.exists_lt_s ((sub_lt_self _ hε).trans_eq c.S.s_one.symm)
  refine ⟨ε ^ 2 * δ / m, by positivity, ((G.mono le_rfl (le_max_left a 0) le_rfl).trans_eq (z _ _ ε δ⁻¹ (ε * δ)⁻¹ (le_max_right ..) (by positivity)
    (by positivity) (by positivity) (s.trans_eq' (by field_simp; ring)) fun h p => ?_)).antisymm (G.nonneg ..)⟩
  obtain e | e := le_total h δ
  · linarith [c.S.antitone_s 1 e, mul_nonneg (inv_nonneg.2 hδ.le) p]
  · linarith [c.S.γ_le_one, c.S.s_nonneg 1 h, (one_le_inv_mul₀ hδ).2 e]

theorem box_eq_zero_lipschitz : c.Lipschitz → ∃ C > 0, ∀ a b : ℝ, 0 ≤ a → a < 1 → C * b ≤ (1 - a) ^ 2 → GraphBoxes.ℓ c 1 a b = 0 := by
  intro lip
  obtain ⟨κ, hκ, m, hm, z⟩ := Thin.exists_boxes c
  obtain ⟨D, l⟩ := c.drift_le_mul lip
  obtain ⟨C, hC⟩ := exists_gt (max D 0)
  obtain ⟨hD, hC⟩ := max_lt_iff.1 hC
  refine ⟨25 * C * m / κ ^ 2, by positivity, fun a b ha a1 hb => ?_⟩
  have p := sub_pos.2 a1
  refine ((G.mono le_rfl le_rfl ((le_div_iff₀' (by positivity)).2 hb)).trans_eq (z _ _ 0 C (5 * C / (κ * (1 - a))) ha (by positivity)
    (by positivity) (by positivity) (by rw [zero_add]; field_simp; norm_num) fun h p => ?_)).antisymm (G.nonneg ..)
  obtain rfl | p := p.eq_or_lt
  · simp
  · simpa [c.s_eq, c.alg_of_expr c.expr_B] using (l h p).trans (mul_le_mul_of_nonneg_right hD.le p.le)

end GaussianFoundations.Rules
