import Gln.Reciprocity.FontaineMazur.Traces.RandomRounding.Fibre

noncomputable section

open Finset Filter Real CatZeroCone EuclideanCone FontaineMazurTheory.Traces
open FontaineMazurTheory.Traces.Model (integral_const)
open scoped RealInnerProductSpace BigOperators

namespace FontaineMazurTheory.DeRham.Algebraic.Unseen

variable {M : Model} {Ω : Type} [Finite Ω] [Nonempty Ω] {γ Λ Λ' : ℝ} {C first : ℕ} {x : M.Point Ω}
  {σ : ∀ p, M.Place p → Equiv.Perm Ω}

theorem eventually_exists_prime_sees (σ : ∀ p, M.Place p → Equiv.Perm Ω) (pos : 0 < ‖x‖)
    (mass : M.mass x = -‖x‖ ^ 2) (two : 2 ≤ Λ) (size : 100 * log (Nat.card Ω) ≤ Λ * ‖x‖ ^ 2) :
    ∀ᶠ X : ℝ in atTop, ∃ (p : ℕ) (w : ℝ), p.Prime ∧ p = exp w * X ∧ Λ⁻¹ ≤ w ∧ w ≤ 1 ∧
      20 * (‖x‖ ^ 2 / Λ) ≤ 𝔼 v, (M.atDepth v (X / p)).pair (M.eta σ x w 1 X) (M.relabel (σ p v) x) := by
  obtain ⟨D, near⟩ := Window.abs_weight_sub_le
  have inv : 0 < Λ⁻¹ := by positivity
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (Λ ^ D), eventually_forall_ge_atTop.2
    (isLittleO_log_id_atTop.tendsto_div_nhds_zero.eventually_le_const inv)] with X hX large light
  by_contra! none
  have bary (w : ℝ) := M.isBarycentre_eta σ x w one_pos hX
  simp only [one_mul] at bary
  have upper := (bary 1).norm_sq_le_of_steps (c := 41 * (‖x‖ ^ 2 / Λ)) (fun _ _ => M.norm_relabel _ _)
    fun p hp η hη => by
      obtain ⟨prime, lower, upper⟩ := mem_window.1 hp
      obtain ⟨w, e⟩ : ∃ w, p = exp w * X :=
        ⟨log (p / X), by rw [exp_log (div_pos (hX.trans_le lower) hX), div_mul_cancel₀ _ hX.ne']⟩
      have same : (window 1 X).filter (· < p) = window w X := by
        ext q
        rw [mem_filter, mem_window, mem_window, ← e, ← Nat.cast_lt (α := ℝ)]
        grind
      obtain rfl := (same ▸ hη).unique (bary w)
      have last : log p / p * ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 / Λ := by
        rw [div_eq_inv_mul _ Λ]; exact mul_le_mul_of_nonneg_right (light p lower) (sq_nonneg _)
      suffices 𝔼 v, (M.atDepth v (X / p)).pair (M.eta σ x w 1 X) (M.relabel (σ p v) x) ≤
        20 * (‖x‖ ^ 2 / Λ) by linarith
      rcases le_total Λ⁻¹ w with wide | narrow
      · exact (none p w prime e wide (exp_le_exp.1 (by nlinarith))).le
      have weight_le : weight (window w X) ≤ 20 * Λ⁻¹ := by
        linarith [(abs_le.1 (near two large (one_le_exp_iff.1 (by nlinarith : 1 ≤ exp w)))).2]
      refine expect_le univ_nonempty fun v _ => (Points.Pairing.pair_le ..).trans ?_
      grw [M.norm_relabel, (bary w).norm_le fun _ _ _ => (M.norm_relabel _ _).le, weight_le]
      exact le_of_eq (by ring)
  have half : 1 / 2 ≤ weight (window 1 X) := by
    linarith [(abs_le.1 (near two large zero_le_one)).1, inv_anti₀ two_pos two]
  have lower := M.mass_sq_le (M.eta σ x 1 1 X)
  simp only [(bary 1).mass_eq, M.mass_relabel, mass, integral_const] at lower
  grw [upper, show log (Nat.card Ω) ≤ Λ * ‖x‖ ^ 2 / 100 by linarith] at lower
  generalize weight (window 1 X) = W at half lower
  field_simp at lower
  linarith

variable (fibres : M.HasFibres C first γ σ x) (hx : M.HeightLE x 0) (pos : 0 < ‖x‖)
  (mass : M.mass x = -‖x‖ ^ 2) (two : 2 ≤ γ) (hΛ : 2 ≤ Λ) (hγ : γ ≤ Λ') (hΛ' : Λ ≤ Λ')
  (size : 100 * log (Nat.card Ω) ≤ Λ * ‖x‖ ^ 2)

include fibres hx pos mass two hΛ hγ hΛ' size

theorem exists_fibre_sees : ∃ (w δ : ℝ) (h : M.Point Ω) (exceptions : Finset ℕ), w ≤ 1 ∧
    ‖h‖ ≤ 5 * ‖x‖ ∧ 10 * (‖x‖ ^ 2 / Λ) ≤ ⟪x, h⟫ ∧ ∑ p ∈ exceptions, log p ≤ Λ' ^ C * 4 ∧
    ∀ p : ℕ, p.Prime → first ≤ p → p ∉ exceptions → ∀ j : ℕ, 1 ≤ j →
      𝔼 v, (M.atDepth v δ).dis (M.eta σ x w 1 (p ^ j / exp w)) (M.relabel (σ p v ^ j) h) ≤ ‖x‖ / Λ := by
  have one : 1 ≤ Λ := by linarith
  have one' := one.trans hΛ'
  have := log_nonneg one'
  obtain ⟨δ, hδ, shallow, shallow'⟩ : ∃ δ, 0 < δ ∧ δ ≤ Λ⁻¹ * 3⁻¹ ∧ δ ≤ 1 * 3⁻¹ / (γ + log Λ') ^ C :=
    ⟨_, by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨X, hX, ⟨p, w, prime, e, wide, hw, sees⟩, large⟩ := ((eventually_gt_atTop 0).and <|
    (eventually_exists_prime_sees σ pos mass hΛ size).and <| eventually_forall_ge_atTop.2 <|
    (eventually_ge_atTop (first : ℝ)).and <| (tendsto_log_atTop.eventually_gt_atTop (Λ' ^ C * 4)).and <|
    (tendsto_log_atTop.const_mul_atTop hδ).eventually_gt_atTop
      (2 * (1 * Λ' ^ C * (1 + 1) * ‖x‖ ^ 2) * ‖x‖ ^ 2 / (‖x‖ ^ 2 / Λ) ^ 2)).exists
  have lower : 1 ≤ exp w := one_le_exp (le_trans (by positivity) wide)
  have upper : exp w ≤ 3 := by linarith [exp_le_exp.2 hw, exp_one_lt_d9]
  obtain ⟨hfirst, heavy, general⟩ := large p (by nlinarith)
  obtain ⟨h, E, height, few, agree⟩ := 
    fibres.exists_fibre hγ (le_trans (by gcongr) wide) hw one_pos (inv_pos.2 (exp_pos w))
  replace agree := fun p a b c j d => (agree p a b c j d).trans (show _ ≤ ‖x‖ / Λ by gcongr)
  replace few : ∑ p ∈ E, log p ≤ Λ' ^ C * 4 := few.trans (by rw [inv_inv]; gcongr; linarith)
  replace height : M.HeightLE h (1 * Λ' ^ C * (1 + 1) * ‖x‖ ^ 2) :=
    M.height_mono height (by gcongr; exact inv_le_one_of_one_le₀ lower)
  have near := agree p prime (mod_cast hfirst) (fun mem => heavy.not_ge <|
    (single_le_sum (fun q _ => log_natCast_nonneg q) mem).trans few) 1 le_rfl
  rw [show (p : ℝ) ^ 1 * (exp w)⁻¹ = X by rw [e]; field_simp] at near
  simp only [pow_one] at near
  replace near := (expect_le_expect fun v _ => M.atDepth_dis_mono v hδ (shallow'.trans (by gcongr)) _ _).trans near
  have norm : ‖M.eta σ x w 1 X‖ ≤ 4 * ‖x‖ := by
    grw [(M.isBarycentre_eta σ x w one_pos hX).norm_le fun _ _ _ => (M.norm_relabel _ _).le,
      Window.weight_le_four hw hX]
  refine ⟨w, _, h, E, hw, ?_, ?_, few, agree⟩
  · linarith [(abs_le.1 (M.abs_norm_sub_le near)).1, div_le_self pos.le one]
  have swap := sees.trans <| expect_le_expect fun v _ => M.swap v (θ := Λ⁻¹) (by positivity) hδ
    (shallow.trans (by rw [e, div_mul_cancel_right₀ hX.ne']; gcongr)) _ _
  rw [expect_add_distrib, Fintype.expect_const] at swap
  have change := (abs_le.1 (M.abs_expect_pair_sub_le near fun v => (M.norm_relabel (σ p v) x).le)).2
  simp only [Points.Pairing.pair_relabel] at change
  have cost : Λ⁻¹ * ‖M.eta σ x w 1 X‖ ^ 2 ≤ Λ⁻¹ * (4 * ‖x‖) ^ 2 := by
    gcongr; exact EuclideanCone.norm_nonneg _
  by_contra! blind
  have liouville := M.sum_log_le_of_le_pair (s := {p}) (by simpa) hδ hx height (ε := ‖x‖ ^ 2 / Λ)
    (by positivity) fun q hq => by
      obtain rfl := mem_singleton.1 hq
      simp only [div_eq_mul_inv _ Λ] at swap change blind ⊢
      linarith
  rw [sum_singleton, mul_zero, zero_div, zero_add] at liouville
  exact general.not_ge liouville

end FontaineMazurTheory.DeRham.Algebraic.Unseen
