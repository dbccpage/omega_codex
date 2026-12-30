import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.StabilityConditions.CutAdditivity

noncomputable section

namespace SteinbergRankThree.Picard.Slices.Angles
open Filter Real Set Triangles MeasureTheory

variable {C : Type*} [Triangles C] {σ σ' ρ ρ' : Angles C} {a b a' b' θ : ℝ} {E : C} {w : ℂ}

instance instAdd : Add (Angles C) where
  add σ ρ :=
  { Z E := σ.Z E + ρ.Z E
    χ θ E := σ.χ θ E + ρ.χ θ E
    Z_add T := by rw [σ.Z_add T, ρ.Z_add T]; ring
    χ_le T θ := by linarith [σ.χ_le T θ, ρ.χ_le T θ]
    χ_zero θ := by simp [χ_zero]
    χ_shift θ E := by simp [χ_shift]
    convex E _ _ _ p q r := by linarith [σ.convex E p q r, ρ.convex E p q r]
    χ_atBot E := by filter_upwards [σ.χ_atBot E, ρ.χ_atBot E] with θ p q; simp [p, q]
    χ_atTop E := by filter_upwards [σ.χ_atTop E, ρ.χ_atTop E] with θ p q; simp [p, q]; ring }

instance : SMul ℂ (Angles C) where
  smul w σ :=
  { Z E := w * σ.Z E
    χ θ E := ‖w‖ * σ.χ (θ - w.arg) E
    Z_add T := by rw [σ.Z_add T]; ring
    χ_le T θ := by grw [σ.χ_le T, mul_add]
    χ_zero θ := by simp [χ_zero]
    χ_shift θ E := by rw [χ_shift, add_sub_right_comm]
    convex E a b c p q r := by
      have := σ.convex E (a := a - w.arg) (b := b - w.arg) (c := c - w.arg) (by linarith) (by linarith) (by linarith)
      simp only [sub_sub_sub_cancel_right] at this
      linear_combination ‖w‖ * this
    χ_atBot E := by
      filter_upwards [(tendsto_atBot_add_const_right _ (-w.arg) tendsto_id).eventually (σ.χ_atBot E)] with θ p
      exact mul_eq_zero_of_right _ p
    χ_atTop E := by
      filter_upwards [(tendsto_atTop_add_const_right _ (-w.arg) tendsto_id).eventually (σ.χ_atTop E)] with θ p
      rw [id, ← sub_eq_add_neg] at p
      rw [p, sin_sub, cos_sub, Complex.mul_re, Complex.mul_im, ← Complex.norm_mul_cos_arg w, ← Complex.norm_mul_sin_arg w]; ring }

instance : PartialOrder (Angles C) where
  le σ ρ := (∀ E, σ.Z E = ρ.Z E) ∧ ∀ θ E, σ.χ θ E ≤ ρ.χ θ E
  le_refl _ := ⟨fun _ => rfl, fun _ _ => le_rfl⟩
  le_trans _ _ _ p q := ⟨fun E => (p.1 E).trans (q.1 E), fun θ E => (p.2 θ E).trans (q.2 θ E)⟩
  le_antisymm σ ρ p q := by
    have := funext p.1
    have := funext₂ fun θ E => (p.2 θ E).antisymm (q.2 θ E)
    cases σ; cases ρ; congr

@[simp] theorem add_Z : (σ + ρ).Z E = σ.Z E + ρ.Z E := rfl
@[simp] theorem add_χ : (σ + ρ).χ θ E = σ.χ θ E + ρ.χ θ E := rfl
@[simp] theorem add_lin : (σ + ρ).lin θ E = σ.lin θ E + ρ.lin θ E := by simp [lin]; ring
@[simp] theorem add_h : (σ + ρ).h θ E = σ.h θ E + ρ.h θ E := by simp [h]; ring

@[simp] theorem add_above : (σ + ρ).above θ E = σ.above θ E + ρ.above θ E := by
  simpa only [above, add_h] using integral_add (σ.integrable_h E).integrableOn (ρ.integrable_h E).integrableOn

@[simp] theorem add_below : (σ + ρ).below θ E = σ.below θ E + ρ.below θ E := by
  simpa only [below, add_h] using integral_add (σ.integrable_h E).integrableOn (ρ.integrable_h E).integrableOn

@[simp] theorem add_mass : (σ + ρ).mass E = σ.mass E + ρ.mass E := by
  simp only [mass, add_h, integral_add (σ.integrable_h E) (ρ.integrable_h E), add_div]

@[simp] theorem smul_Z : (w • σ).Z E = w * σ.Z E := rfl
@[simp] theorem smul_χ : (w • σ).χ θ E = ‖w‖ * σ.χ (θ - w.arg) E := rfl
@[simp] theorem smul_h : (w • σ).h θ E = ‖w‖ * σ.h (θ - w.arg) E := by simp [h, mul_add, add_sub_right_comm]

@[simp] theorem smul_lin : (w • σ).lin θ E = ‖w‖ * σ.lin (θ - w.arg) E := by
  rw [lin, lin, smul_Z, sin_sub, cos_sub, Complex.mul_re, Complex.mul_im, ← Complex.norm_mul_cos_arg w, ← Complex.norm_mul_sin_arg w]; ring

@[simp] theorem smul_mass : (w • σ).mass E = ‖w‖ * σ.mass E := by
  simp only [mass, smul_h, integral_const_mul, integral_sub_right_eq_self (σ.h · E), mul_div_assoc]

@[simp] theorem smul_above : (w • σ).above θ E = ‖w‖ * σ.above (θ - w.arg) E := by
  simp only [above, smul_h, integral_const_mul]
  rw [← (measurePreserving_sub_right volume w.arg).setIntegral_preimage_emb (measurableEmbedding_subRight _) (σ.h · E)]
  simp

@[simp] theorem smul_below : (w • σ).below θ E = ‖w‖ * σ.below (θ - w.arg) E := by
  simp only [below, smul_h, integral_const_mul]
  rw [← (measurePreserving_sub_right volume w.arg).setIntegral_preimage_emb (measurableEmbedding_subRight _) (σ.h · E)]
  simp [sub_right_comm θ w.arg]

theorem h_le_h (l : σ ≤ ρ) (θ E) : σ.h θ E ≤ ρ.h θ E := add_le_add (l.2 _ _) (l.2 _ _)
theorem lin_eq_lin (l : σ ≤ ρ) (θ E) : σ.lin θ E = ρ.lin θ E := by rw [lin, lin, l.1]

theorem above_le_above (l : σ ≤ ρ) (θ E) : σ.above θ E ≤ ρ.above θ E :=
  integral_mono (σ.integrable_h E).integrableOn (ρ.integrable_h E).integrableOn (h_le_h l · E)

theorem below_le_below (l : σ ≤ ρ) (θ E) : σ.below θ E ≤ ρ.below θ E :=
  integral_mono (σ.integrable_h E).integrableOn (ρ.integrable_h E).integrableOn (h_le_h l · E)

def Moves (σ ρ : Angles C) (a b : ℝ) : Prop :=
  ∀ s > 0, ∃ M > 0, ∀ θ t E, (t + s ≤ θ + a → ρ.below t E ≤ M * σ.below θ E) ∧ (θ + b + s ≤ t → ρ.above t E ≤ M * σ.above θ E)

theorem Moves.of_bound {M : ℝ} (p : 0 < M) (l : ∀ θ E, ρ.below (θ + a) E ≤ M * σ.below θ E) (u : ∀ θ E, ρ.above (θ + b) E ≤ M * σ.above θ E) :
    Moves σ ρ a b := fun _ _ =>
  ⟨M, p, fun θ _ E => ⟨fun _ => (ρ.below_mono E (by linarith)).trans (l θ E), fun _ => (ρ.above_anti E (by linarith)).trans (u θ E)⟩⟩

theorem Moves.of_le (l : ρ ≤ σ) : Moves σ ρ 0 0 := .of_bound one_pos (by simpa using below_le_below l) (by simpa using above_le_above l)

theorem Moves.mono (H : Moves σ ρ a b) (l : a' ≤ a := by linarith) (u : b ≤ b' := by linarith) : Moves σ ρ a' b' := fun s p =>
  let ⟨M, p, H⟩ := H s p
  ⟨M, p, fun θ t E => ⟨fun _ => (H θ t E).1 (by linarith), fun _ => (H θ t E).2 (by linarith)⟩⟩

theorem Moves.trans (H : Moves σ ρ a b) (K : Moves ρ ρ' a' b') : Moves σ ρ' (a + a') (b + b') := fun s p => by
  obtain ⟨M, _, H⟩ := H _ (half_pos p)
  obtain ⟨N, _, K⟩ := K _ (half_pos p)
  refine ⟨N * M, by positivity, fun θ t E => ⟨fun _ => ?_, fun _ => ?_⟩⟩
  · grw [(K (θ + a - s / 2) t E).1 (by linarith), (H θ _ E).1 (by linarith), mul_assoc]
  · grw [(K (θ + b + s / 2) t E).2 (by linarith), (H θ _ E).2 (by linarith), mul_assoc]

theorem Moves.add (H : Moves σ ρ a b) (K : Moves σ ρ' a b) : Moves σ (ρ + ρ') a b := fun s p => by
  obtain ⟨M, _, H⟩ := H s p
  obtain ⟨N, _, K⟩ := K s p
  refine ⟨M + N, by positivity, fun θ t E => ⟨fun l => ?_, fun l => ?_⟩⟩
  · grw [add_below, (H θ t E).1 l, (K θ t E).1 l, add_mul]
  · grw [add_above, (H θ t E).2 l, (K θ t E).2 l, add_mul]

theorem Moves.left (H : Moves σ (ρ + ρ') a b) : Moves σ ρ a b :=
  (H.trans (.of_bound (a := 0) (b := 0) one_pos (by simp [below_nonneg]) (by simp [above_nonneg]))).mono

theorem Moves.right (H : Moves σ (ρ + ρ') a b) : Moves σ ρ' a b :=
  (H.trans (.of_bound (a := 0) (b := 0) one_pos (by simp [below_nonneg]) (by simp [above_nonneg]))).mono

theorem Moves.smul (H : Moves σ ρ a b) (w : ℂ) : Moves σ (w • ρ) (a + w.arg) (b + w.arg) :=
  H.trans (.of_bound (M := ‖w‖ + 1) (by positivity) (by simp [add_mul, below_nonneg]) (by simp [add_mul, above_nonneg]))

theorem Moves.le (H : Moves σ ρ a b) (l : ρ' ≤ ρ) : Moves σ ρ' a b := (H.trans (.of_le l)).mono

theorem Moves.mass_le (H : Moves σ ρ a b) : ∃ M > 0, ∀ E, ρ.mass E ≤ M * σ.mass E := by
  obtain ⟨M, p, H⟩ := H 1 one_pos
  refine ⟨M, p, fun E => ?_⟩
  obtain ⟨t, e⟩ := (ρ.above_atTop E).exists
  have := (H (t + π + 1 - a) (t + π) E).1 (by linarith)
  grw [σ.below_le_mass] at this
  linarith [ρ.above_add_below t E]

end SteinbergRankThree.Picard.Slices.Angles
