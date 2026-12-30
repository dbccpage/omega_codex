import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.FixedSystems.Width
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.Powers.TermVolumes

namespace SteinbergRankThree.Hodge
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Power

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {u B ε : ℝ}

theorem Power.certified_cls (u0 : 0 ≤ u) (e : 0 < ε) (B : ℝ) :
    ∀ᶠ i in certified V u, ‖V.cls i.2‖ ≤ B * i.1 → (u - ε) * i.1 ^ 2 ≤ V.cls i.2 ⬝ V.cls i.2 := by
  obtain ⟨H, _, w, h, big, w0⟩ := V.exists_big
  replace h := Polarised.Finite.of_width h
  obtain ⟨θ, θ0, small⟩ := (((show Continuous fun θ : ℝ => 2 * θ * (B * ‖V.cls H‖) + θ ^ 2 * w by fun_prop).tendsto 0).eventually_le_const
    (u := ε / 2) (by simpa)).exists_gt
  have large : ∀ᶠ i in certified V u, 1 ≤ θ / 2 * i.1 := eventually_certified.2 (.of_forall fun _ _ =>
    ((tendsto_id.const_mul_atTop (half_pos θ0)).eventually_ge_atTop 1).mono fun _ t _ _ _ _ => t)
  filter_upwards [certified_mul u0 h big w0 (half_pos θ0) (half_pos e), certified_finite, large] with i f ⟨t, x⟩ large b
  replace f := f ⌊θ * i.1⌋₊ (by linarith [Nat.lt_floor_add_one (θ * i.1)])
  rw [Variety.vol_up (x.mul (h.pow _)), Variety.cls_mul x (h.pow _), Variety.cls_pow h] at f
  simp only [add_dot, dot_add, smul_dot, dot_smul, Variety.cls_dot_self h big, dot_comm (V.cls H) (V.cls i.2)] at f
  have d0 := V.cls_dot_nonneg i.2 H
  have d : V.cls i.2 ⬝ V.cls H ≤ B * i.1 * ‖V.cls H‖ := by grw [← b, ← abs_dot_le, ← le_abs_self]
  have m := Nat.floor_le (a := θ * i.1) (by positivity)
  grw [m, m, d] at f
  linear_combination f + i.1 ^ 2 * small

theorem Family.vol_le_cls {𝓢} {𝓕 : Family V 𝓢} {X : ℕ → Sys Ω} (x : 𝓕.Rational X) (b : ∀ᶠ n in 𝓕.𝒰, V.Finite (X n) ∧ ‖V.cls (X n)‖ ≤ B * 𝓕.unit n)
    (e : 0 < ε) : ∀ᶠ n in 𝓕.𝒰, (𝓕.vol X - ε) * 𝓕.unit n ^ 2 ≤ V.cls (X n) ⬝ V.cls (X n) := by
  obtain ⟨j, j0, f⟩ := certified_terms x (certified_cls (vol_nonneg x) e B)
  filter_upwards [f, b] with n f ⟨o, b⟩
  simp only [Variety.cls_pow o, norm_smul, Real.norm_natCast, smul_dot, dot_smul] at f
  linear_combination (norm := (apply le_of_eq; field)) f o (by linear_combination (j : ℝ) * b) / (j : ℝ) ^ 2

theorem Variety.eventually_pad_volume (e : 0 < ε) : ∀ᶠ η in atTop, ∀ᶠ p in V.pads η, (1 - ε) * η ^ 2 ≤ V.cls p.1 ⬝ V.cls p.1 := by
  obtain ⟨B, b⟩ := V.exists_norm_cls_le
  obtain ⟨C, c⟩ := V.pad_width
  obtain ⟨j, j0, f⟩ := certified_pads (certified_cls (V := V) zero_le_one e (B * C))
  filter_upwards [f, eventually_gt_atTop 0] with t f t0
  filter_upwards [f, c t t0] with p f ⟨c, _⟩
  simp only [cls_pow (.of_width c), norm_smul, Real.norm_natCast, smul_dot, dot_smul] at f
  linear_combination (norm := (apply le_of_eq; field)) f (by linear_combination (j : ℝ) * b _ _ c) / (j : ℝ) ^ 2

theorem Variety.IsSharp.pad_volume (sharp : V.IsSharp) {η : ℝ} (n : 0 < η) (e : 0 < ε) :
    ∀ᶠ p in V.pads η, (1 - ε) * η ^ 2 ≤ V.cls p.1 ⬝ V.cls p.1 := by
  obtain ⟨B, b⟩ := V.exists_norm_cls_le
  obtain ⟨C, c⟩ := V.pad_width
  obtain ⟨j, j0, f⟩ := ((eventually_gt_atTop 0).and (certified_sharp sharp n (certified_cls (sq_nonneg η) (mul_pos e (pow_pos n 2)) (B * C * η)))).exists
  filter_upwards [f, c η n] with p f ⟨c, _⟩
  simp only [cls_pow (.of_width c), norm_smul, Real.norm_natCast, smul_dot, dot_smul] at f
  linear_combination (norm := (apply le_of_eq; field)) f (by linear_combination (j : ℝ) * b _ _ c) / (j : ℝ) ^ 2

end SteinbergRankThree.Hodge
