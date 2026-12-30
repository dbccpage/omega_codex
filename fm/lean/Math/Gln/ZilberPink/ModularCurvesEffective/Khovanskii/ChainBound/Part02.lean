import Mathlib
import Gln.ZilberPink.ModularCurvesEffective.Khovanskii.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularCurvesEffective.K

open Metric Set MeasureTheory

theorem TransversalRayLifting.glue {X V : Type} [NormedAddCommGroup X] [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set X}
    {H : X → V} {v d : V} {a b c : ℝ} {σ σ' : ℝ → X} (h : Lift U H v d a b σ) (h' : Lift U H v d b c σ')
    (e : σ b = σ' b) : Lift U H v d a c fun t => if t ≤ b then σ t else σ' t :=
  ⟨((h.1.congr fun t ht => if_pos ht.2).union_of_isClosed (h'.1.congr fun t ht => by
      rcases ht.1.eq_or_lt with rfl | h1
      exacts [(if_pos le_rfl).trans e, if_neg h1.not_ge]) isClosed_Icc isClosed_Icc).mono
    Icc_subset_Icc_union_Icc, fun t ht => by
      beta_reduce
      split_ifs with h1
      exacts [h.2 t ⟨ht.1, h1⟩, h'.2 t ⟨le_of_not_ge h1, ht.2⟩]⟩

theorem transversalRayLifting_of : K4a → TransversalRayLifting := by
  intro k4 X V _ _ _ _ _ _ U H ρ R₀ ι _ p d hL hρ hK hp
  obtain ⟨-, k2, k3⟩ := k4 X V U H hL
  obtain ⟨ε, hε, hs⟩ := k3 _ (hK (R₀ + 1)) fun x hx => hx.1
  obtain ⟨B, hB⟩ := (hK (R₀ + 1)).exists_bound_of_continuousOn (hL.2.1.continuousOn.mono fun x hx => hx.1)
  have h1 : ∀ i, ∃ T σ, 0 ≤ T ∧ Lift U H (H (p i)) (d i) 0 T σ ∧ σ 0 = p i ∧ R₀ + 1 < ρ (σ T) := fun i => by
    by_contra h
    push Not at h
    have h0 := norm_pos_iff.2 (hp i).2.2
    obtain ⟨δ, h2, h3⟩ : ∃ δ, 0 < δ ∧ δ * ‖d i‖ < ε :=
      ⟨ε / 2 / ‖d i‖, by positivity, by rw [div_mul_cancel₀ _ h0.ne']; linarith⟩
    have h4 : ∀ n : ℕ, ∃ σ, Lift U H (H (p i)) (d i) 0 (n * δ) σ ∧ σ 0 = p i := fun n => by
      induction n with
      | zero => exact ⟨fun _ => p i, ⟨continuousOn_const, by simp [(hp i).1]⟩, rfl⟩
      | succ n ih =>
        obtain ⟨σ, h4, h5⟩ := ih
        have h6 : 0 ≤ n * δ := by positivity
        obtain ⟨h7, h8⟩ := h4.2 _ ⟨h6, le_rfl⟩
        obtain ⟨s, s1, s2, s3⟩ := hs _ ⟨h7, h _ σ h6 h4 h5⟩
        rw [h8] at s1 s2 s3
        have h9 : ∀ t ∈ Icc (n * δ) ((n + 1 : ℕ) * δ), H (p i) + t • d i ∈
            ball (H (p i) + (n * δ) • d i) ε := fun t ht => by
          rw [mem_ball_iff_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
            Real.norm_of_nonneg (sub_nonneg.2 ht.1)]
          push_cast at ht
          exact lt_of_le_of_lt (by gcongr; linarith [ht.2]) h3
        exact ⟨_, TransversalRayLifting.glue h4 (σ' := fun t => s (H (p i) + t • d i)) ⟨s1.comp (by fun_prop) h9,
          fun t ht => s3 _ (h9 t ht)⟩ s2.symm, (if_pos h6).trans h5⟩
    obtain ⟨n, hn⟩ := exists_nat_gt ((B + ‖H (p i)‖) / (δ * ‖d i‖))
    obtain ⟨σ, h5, h6⟩ := h4 n
    have h7 : 0 ≤ n * δ := by positivity
    have h8 := norm_sub_le_of_le (hB _ ⟨(h5.2 _ ⟨h7, le_rfl⟩).1, h _ σ h7 h5 h6⟩) (le_refl ‖H (p i)‖)
    rw [(h5.2 _ ⟨h7, le_rfl⟩).2, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg h7, mul_assoc] at h8
    exact h8.not_gt ((div_lt_iff₀ (by positivity)).1 hn)
  choose T σ h2 h3 h4 h5 using h1
  obtain ⟨R, hR, h6⟩ : ∃ R ∈ Ioo R₀ (R₀ + 1), R ∉ ⋃ i, (ρ ∘ σ i) '' {t | HasDerivAt (ρ ∘ σ i) 0 t} :=
    not_subset.1 fun h => by
      simpa using measure_mono_null h (measure_iUnion_null fun i =>
        addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
          (fun t ht => ht.hasFDerivAt.hasFDerivWithinAt) (by simp))
  refine ⟨R, hR.1, hR.2, fun i => ?_⟩
  obtain ⟨τ, hτ, h7⟩ := intermediate_value_Ioo (h2 i) (hρ.continuousOn.comp (h3 i).1 fun t ht =>
    ((h3 i).2 t ht).1) (⟨(h4 i ▸ (hp i).2.1 : ρ (σ i 0) ≤ R₀).trans_lt hR.1, hR.2.trans (h5 i)⟩ : R ∈ Ioo _ _)
  obtain ⟨ζ, h8, h9⟩ := k2 _ _ _ _ _ (h3 i) τ hτ
  exact ⟨τ, σ i, hτ.1, ⟨(h3 i).1.mono (Icc_subset_Icc_right hτ.2.le), fun t ht =>
    (h3 i).2 t ⟨ht.1, ht.2.trans hτ.2.le⟩⟩, h4 i, h7, ζ, h9, fun h => h6 (mem_iUnion.2 ⟨i, τ,
      (((hρ.differentiableOn one_ne_zero).hasFDerivAt (hL.1.mem_nhds ((h3 i).2 τ
        (Ioo_subset_Icc_self hτ)).1)).comp_hasDerivAt τ h8).congr_deriv h, h7⟩)⟩

end ModularCurvesEffective.K
