import Gln.GaussianModel.Foundations.Motives.NumberFields.MarkedLine.Main
import Gln.GaussianModel.LanglandsGroup.Models.Scale.Theta.NumberFields.MarkedLine.Stack
import Gln.GaussianModel.LanglandsGroup.Models.Scale.Theta.NumberFields.Model.Defs
import Gln.GaussianModel.LanglandsGroup.Models.Scale.Theta.NumberFields.Faithful.Main

noncomputable section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Fields
namespace LanglandsGroupTheory.AnyScale.Fields
open Finset Filter Topology GaussianFoundations.Theta
open Ideles (Place)
open scoped Nat
variable {K : Type} [Field K] [NumberField K] {L L₀ L' : Lin} [World L] [World L₀] [World L'] {𝓜 : LargeMatrices K L}
  {V : Place K → L₀.Div} {V' : Place K → L'.Div} (ψ : Scaling 𝓜 V) {𝒰 : Ultrafilter ℕ} {c : ℕ → ℝ} (Λ : ModelUltralimit 𝒰 (fun _ => L₀) c L')
  (term : ∀ n 𝔭, Λ.term n (V' 𝔭) = c n • V 𝔭) (pos : ∀ 𝔭, 0 < ddeg (V' 𝔭))

private theorem tiny (C : ℝ) : Tendsto (fun n : ℕ => C / (n + 1 : ℕ)) atTop (𝓝 0) := (tendsto_const_div_atTop_nhds_zero_nat C).comp (tendsto_add_atTop_nat 1)

include term pos

theorem exists_lineCode [Reductions L] {X : Line 𝓜} (r : 0 ∈ X.unmarkedPoints₃) {W : ℕ → ℕ} (hc : ∀ n, c n = (n + 1 : ℕ) * W n) (big : Tendsto W atTop atTop) :
    ∃ A, IsFieldCode V' A ∧ ∀ g, Λ.To (fun n => ψ (valueStack₂ (conjLine g⁻¹ X) (n + 1) (W n))) (A 0 g) := by
  have W0 n : 0 < W n := Nat.pos_of_ne_zero fun z => by simpa [hc, z] using Λ.pos n
  let w t n := ⌈Real.exp t * W n⌉₊
  have w0 t n : 0 < w t n := Nat.ceil_pos.2 (by have := W0 n; positivity)
  have ratio t : Tendsto (fun n => (w t n / W n : ℝ)) atTop (𝓝 (Real.exp t)) :=
    (tendsto_nat_ceil_mul_div_atTop t.exp_nonneg).comp (tendsto_natCast_atTop_atTop.comp big)
  have ratios s t : Tendsto (fun n => (w s n / w t n : ℝ)) atTop (𝓝 (Real.exp (s - t))) :=
    Real.exp_sub s t ▸ ((ratio s).div (ratio t) t.exp_ne_zero).congr fun n => div_div_div_cancel_right₀ (by simpa using (W0 n).ne') _ _
  have R (g : K ≃ₐ[ℚ] K) := zero_mem_conjLine r g⁻¹
  choose C C' low using fun g => exists_bundle_near_pile (R g)
  have ex t g : ∃ A, Λ.To (fun n => ψ (valueStack₂ (conjLine g⁻¹ X) (n + 1) (w t n))) A ∧ Bdl A ∧ ht A ≤ C' g * Real.exp t := by
    choose Y b d h using fun n : ℕ => low g (n + 1) n.succ_pos _ (w0 t n)
    have H n : Bdl (ψ (Y n)) ∧ ht (ψ (Y n)) / c n ≤ C' g * (w t n / W n) := (ψ.ht_le (b n)).imp_right fun l => by
      grw [hc, l, h]; apply le_of_eq; field
    have u := ((ratio t).const_mul (C' g)).mono_left Λ.le_atTop
    obtain ⟨A, lim⟩ := Λ.exists_lim (.of_ht_le ((u.eventually_le_const (lt_add_one _)).mono fun n l => (H n).imp_right (·.trans l)))
    exact ⟨A, Λ.to_congr lim (squeeze_zero (fun _ => dist_nonneg) (fun n => ((ψ.dist_eq ..).trans (dist_comm ..)).trans_le (d n)) ((tiny _).mono_left Λ.le_atTop)),
      lim.ht_le_of_tendsto (.of_forall H) u⟩
  choose A lim b h using ex
  have near g {u v : ℕ → ℕ} {ρ} (u0 : ∀ n, 0 < u n) (v0 : ∀ n, 0 < v n) (t : Tendsto (fun n => (u n / v n : ℝ)) atTop (𝓝 ρ)) :
      ∃ f : ℕ → ℝ, Tendsto f 𝒰 (𝓝 (4 * #X.pts * |1 - ρ|)) ∧
        ∀ n, dist (ψ (valueStack₂ (conjLine g⁻¹ X) (n + 1) (u n))) (ψ (valueStack₂ (conjLine g⁻¹ X) (n + 1) (v n))) ≤ f n :=
    ⟨fun n => 4 * #X.pts * |1 - (u n / v n : ℝ)| + (4 * #X.pts + 6) / (n + 1 : ℕ),
      by simpa only [add_zero] using (((t.const_sub 1).abs.const_mul (4 * #X.pts : ℝ)).add (tiny (4 * #X.pts + 6))).mono_left Λ.le_atTop,
      fun n => by simpa only [card_conjLine, ψ.dist_eq] using dist_valueStack_le (q := n + 1) (R g) n.succ_pos (u0 n) (v0 n)⟩
  refine ⟨A, ⟨fun g => Metric.uniformContinuous_iff.2 fun ε e => ?_, (Finite.exists_le C').imp fun M l t g => ⟨b t g, by grw [h, l]⟩, fun ε e => ?_⟩,
    fun g => by simpa [w] using lim 0 g⟩
  · obtain ⟨δ, d0, H⟩ := Metric.eventually_nhds_iff.1 ((Continuous.tendsto' (f := fun x => 4 * #X.pts * |1 - Real.exp x|) (by fun_prop) 0 0 (by simp)).eventually_lt_const e)
    refine ⟨δ, d0, fun s t d => ?_⟩
    obtain ⟨f, u, l⟩ := near g (w0 s) (w0 t) (ratios s t)
    exact (le_of_tendsto_of_tendsto' ((lim s g).tendsto_dist (lim t g)) u l).trans_lt (H (by simpa using! d))
  obtain ⟨h, h0, H⟩ := exists_congruent r (div_pos e four_pos)
  obtain ⟨d, d0, scale⟩ := ψ.distAt_le
  rw [← Nat.cofinite_eq_atTop] at H
  refine ⟨h / d, by positivity, (Nat.Primes.coe_nat_injective.tendsto_cofinite.eventually H).mono fun p H 𝔭 F frob t g => ?_⟩
  have p0 := p.2.pos
  have lp : 0 < Real.log p := Real.log_pos (mod_cast p.2.one_lt)
  obtain ⟨f, u, l⟩ := near (g * F) (ρ := 1) (fun n => Nat.mul_pos p0 (w0 t n)) (w0 (t + Real.log p))
    (by simpa [mul_div_assoc, Real.exp_neg, Real.exp_log, p0, p0.ne'] using (ratios t (t + Real.log p)).const_mul (p : ℝ))
  refine (le_of_tendsto_of_tendsto ((Λ.to_congr (lim _ _) (squeeze_zero (fun _ => dist_nonneg) l (by simpa using u))).tendsto_distAt (lim t g)
    (by have := pos 𝔭; rw [map_smul]; positivity)) (((tiny 6).const_add (4 * (ε / 4))).mono_left Λ.le_atTop) (Λ.le_atTop ?_)).trans (by linarith)
  have thick : Tendsto (fun n => (n + 1) * w t n) atTop atTop := tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right _ (w0 t n)) (tendsto_add_atTop_nat 1)
  filter_upwards [thick.eventually (Nat.cofinite_eq_atTop ▸ H)] with n H
  have := Λ.pos n
  have := w0 t n
  rw [map_smul, term, smul_smul]
  refine (scale _ (by positivity) ..).trans ((distAt_smul_mono _ _ (𝓜.div_nonneg _) (t := h * ((n + 1) * w t n : ℕ) * Real.log p) (by positivity) ?_).trans ?_)
  · rw [Nat.cast_mul, hc]; unfold w; grw [← Nat.le_ceil]; apply le_of_eq; field
  rw [distAt_eq (Reduction.posDiv_prime _ _ (by positivity)), dist_comm]
  refine dist_reduction_valueStack_le (R _) (R _) (by simp) (by simp [meanMark_conjLine]) n.succ_pos this (Nat.mul_pos p0 this) ?_
  simpa only [card_conjLine, mul_inv_rev, mul_inv_cancel_left, mul_left_comm p.1] using H p.2 𝔭 F frob (g * F)⁻¹

include ψ in
theorem exists_fieldCode {C} (charges : Marks.HasCharges L C) (hc : ∀ n, ∃ k : ℕ, c n = (n + 1)! * k) {g : K ≃ₐ[ℚ] K} (ne : g ≠ 1) :
    ∃ A, IsFieldCode V' A ∧ A 0 g ≠ A 0 1 := by
  choose k hc using hc
  have k0 n : 0 < k n := Nat.pos_of_ne_zero fun z => by simpa [hc, z] using Λ.pos n
  have W0 n : 0 < n ! * k n := Nat.mul_pos n.factorial_pos (k0 n)
  obtain ⟨X, r, a, a0, far⟩ := exists_line 𝓜 charges (inv_ne_one.2 ne) (𝒰 := 𝒰.map fun n => (n + 1) * (n ! * k n)) fun j j0 =>
    Λ.le_atTop ((eventually_ge_atTop j).mono fun n l => ⟨Nat.mul_pos n.succ_pos (W0 n), ((Nat.dvd_factorial j0 l).mul_right _).mul_left _⟩)
  obtain ⟨A, code, lim⟩ := exists_lineCode ψ Λ term pos r (W := fun n => n ! * k n) (by simp [hc, Nat.factorial_succ, mul_assoc])
    (tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right _ (k0 n)) factorial_tendsto_atTop)
  refine ⟨A, code, dist_pos.1 ((sub_pos.2 a0).trans_le (le_of_tendsto_of_tendsto (((tiny 2).const_sub a).mono_left Λ.le_atTop)
    ((lim g).tendsto_dist (lim 1)) ((eventually_map.1 far).mono fun n l => ?_)))⟩
  dsimp only
  grw [ψ.dist_eq, show conjLine 1⁻¹ X = X from Line.ext map_refl rfl, ← dist_valueStack_ge (W0 n), l]

end LanglandsGroupTheory.AnyScale.Fields
