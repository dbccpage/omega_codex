import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace SteinbergForms.Filling.Chow
open Real Set

theorem exists_secant {G : ℝ → ℝ} {x₀ θ w δ β ζ : ℝ} (p : 0 < x₀) (q : 0 < δ) (z : 0 < ζ) (b : 0 ≤ β) (w₀ : 0 ≤ w) (l : w ≤ x₀) (h : ∀ x ∈ Icc x₀ θ, G x ≤ x)
    (big : x₀ * (exp (2 / δ) + 1) ≤ θ) (k : β * x₀ ≤ G x₀) : ∃ x τ, x₀ ≤ x ∧ x + w ≤ θ ∧ β ≤ τ ∧ G x = τ * x ∧ ∀ y ∈ Icc 0 w, G (x + y) ≤ G x + (τ + 2 * δ) * y + ζ := by
  have t : x₀ ≤ θ := by nlinarith [exp_pos (2 / δ)]
  have t₀ := p.trans_le t
  let f (x) := G x / x - δ * log (x / x₀)
  have top (x) (m : x ∈ Icc x₀ θ) : f x ≤ 1 - δ * log (x / x₀) := sub_le_sub_right ((div_le_one (p.trans_le m.1)).2 (h x m)) _
  have pos (x) (m : x ∈ Icc x₀ θ) : 0 ≤ δ * log (x / x₀) := mul_nonneg q.le (log_nonneg ((one_le_div p).2 m.1))
  have lo : β ≤ f x₀ := by simpa [f, p.ne', le_div_iff₀ p]
  obtain ⟨x, m, a, c⟩ : ∃ x ∈ Icc x₀ θ, β ≤ f x ∧ ∀ y ∈ Icc x₀ θ, f y ≤ f x + ζ / θ := by
    have B : BddAbove (f '' Icc x₀ θ) := ⟨1, forall_mem_image.2 fun x m => by linarith [top x m, pos x m]⟩
    obtain ⟨_, ⟨x, m, rfl⟩, c⟩ := exists_lt_of_lt_csSup ((nonempty_Icc.2 t).image f) (sub_lt_self _ (div_pos z t₀))
    have (y) (m : y ∈ Icc x₀ θ) : f y ≤ f x + ζ / θ := by linarith [le_csSup B (mem_image_of_mem f m)]
    obtain a | a := le_total β (f x)
    exacts [⟨x, m, a, this⟩, ⟨x₀, ⟨le_rfl, t⟩, lo, fun y m => by linarith [this y m]⟩]
  have x0 := p.trans_le m.1
  have r : x + w ≤ θ := by
    have : log (x / x₀) ≤ 2 / δ := by rw [le_div_iff₀' q]; linarith [top x m]
    rw [log_le_iff_le_exp (by positivity), div_le_iff₀' p] at this; linarith
  refine ⟨x, G x / x, m.1, r, a.trans (sub_le_self _ (pos x m)), by field_simp, fun y ⟨y0, n⟩ => ?_⟩
  have e : G (x + y) / (x + y) ≤ G x / x + δ * (y / x) + ζ / θ := by
    have a := c (x + y) ⟨by linarith [m.1], by linarith⟩
    have b := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (x := (x + y) / x) (by positivity)) q.le
    simp (disch := positivity) only [f, log_div] at a b
    rw [add_div, div_self x0.ne'] at b; linarith
  have u : y / x ≤ 1 := (div_le_one x0).2 (by linarith [m.1])
  have v : (x + y) / θ ≤ 1 := (div_le_one t₀).2 (by linarith)
  calc _ ≤ _ := (div_le_iff₀ (by positivity)).1 e
    _ = G x + (G x / x + (1 + y / x) * δ) * y + ζ * ((x + y) / θ) := by field_simp; ring
    _ ≤ _ := by grw [u, v]; norm_num

end SteinbergForms.Filling.Chow
