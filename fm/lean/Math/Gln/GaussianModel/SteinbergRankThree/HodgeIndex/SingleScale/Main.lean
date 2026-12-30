import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.SingleScale.StableHulls
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.Powers.Classes

namespace SteinbergRankThree.Hodge
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Family

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} {X : Sys Ω} {ε η r : ℝ}

theorem Variety.IsSharp.tendsto_rad (sharp : V.IsSharp) {X : ℕ → Sys Ω} {κ : ℕ → ℝ} (x : (single sharp).Over X) (z : ∀ᶠ n in (single sharp).𝒰, 0 < κ n)
    (p : 0 < r) : Tendsto (fun n => (X n).rad V.const (κ n) r) (single sharp).𝒰 (𝓝 (meanRadius ((single sharp).hullIn X κ) r)) :=
  (tendsto_meanRadius (x.sourced.isHull z) (tendsto_hullIn x z) p).congr' (z.mono fun n z => by simp [meanRadius, ((X n).mean V.const z).eq])

variable [Complete Ω]

theorem Family.Rational.radius_le {𝓢} {𝓕 : Family V 𝓢} {X} (x : 𝓕.Rational X) (p : 0 < r) : meanRadius (𝓕.hull X) r ≤ √(𝓕.vol X) := by
  refine sub_nonpos.1 (ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat r) ((eventually_gt_atTop 0).mono fun n z => ?_))
  have d : 0 < r / n := by positivity
  have a := (abs_le.1 (x.over.isHull.radius_near d n)).2
  have b := Family.radius_le x d n
  rw [mul_div_cancel₀ _ (by positivity)] at a
  simp only [Ruzsa.radius, add_zero, mul_zero, zero_mul] at b
  linarith

theorem Family.Comparable.radius_le_vol {𝓢} {𝓕 : Family V 𝓢} {X κ} (h : 𝓕.Comparable X κ) (x : 𝓕.Rational X) (z : 0 ≤ r) :
    meanRadius (𝓕.hullIn X κ) r ≤ √(𝓕.vol X) := by
  obtain rfl | p := z.eq_or_lt
  · simp
  refine sub_nonpos.1 (ge_of_tendsto ((tendsto_id.const_mul_atTop two_pos).const_div_atTop (r ^ 2)) ((eventually_ge_atTop r).mono fun b l => ?_))
  rw [id]; linarith [h.radius_le p l, x.radius_le (p.trans_le l)]

namespace Variety.IsSharp

theorem exists_radius (sharp : V.IsSharp) (x : V.Finite X) (w : 0 < η) (e : 0 < ε) : ∀ᶠ p in (single sharp).pads (η * (single sharp).unit ·),
    (single sharp).Comparable (fun n => (p n).1 * X) (fun n => (p n).2) ∧ ∃ b, ∃ c > b,
      (∀ r ≥ 0, meanRadius ((single sharp).hullIn (fun n => (p n).1 * X) fun n => (p n).2) r ≤ b) ∧
        ∀ᶠ n in (single sharp).𝒰, c ≤ √(V.cls ((p n).1 * X) ⬝ V.cls ((p n).1 * X)) + ε := by
  have r : (single sharp).Rational fun _ => X :=
    ⟨.of_forall fun _ => x.over, fun ε e => (x.covered ε e).imp fun _ h => h.mono fun j h => .of_forall fun _ => ⟨x.over.pow j, by simpa using h⟩⟩
  obtain ⟨⟨C, c⟩, B, b⟩ := And.intro V.pad_width V.exists_norm_cls_le
  filter_upwards [(single sharp).eventually_isPad w, r.isTame.comparable w,
    pads_of_eventually (.of_forall fun n => c _ (mul_pos w ((single sharp).unit_pos n)))] with p pad h c
  replace r : (single sharp).Rational fun n => (p n).1 * X := pad.rational.mul r
  replace h := h _ 1 one_pos (.refl r.over)
  obtain ⟨δ, d, lt⟩ : ∃ δ > 0, √((single sharp).vol fun n => (p n).1 * X) < √((single sharp).vol (fun n => (p n).1 * X) - δ) + ε :=
    ((((continuous_const.sub continuous_id).sqrt.add continuous_const).tendsto 0).eventually_const_lt (by simpa)).exists_gt
  refine ⟨h, _, _, lt, fun _ => h.radius_le_vol r, (vol_le_cls (B := B * (C * η) + ‖V.cls X‖) r (c.mono fun n ⟨c, _⟩ => ?_) d).mono fun n l => ?_⟩
  · exact ⟨.mul (.of_width c) x, by grw [cls_mul (.of_width c) x, norm_add_le, b _ _ c]; simp⟩
  · grw [← l]; simp

theorem eventually_rad_le (sharp : V.IsSharp) (x : V.Finite X) (w : 0 < η) (p : 0 < r) (e : 0 < ε) :
    ∀ᶠ p in V.pads η, (p.1 * X).rad V.const p.2 r ≤ √(V.cls (p.1 * X) ⬝ V.cls (p.1 * X)) + ε :=
  sharp.of_pads ((sharp.exists_radius x w e).mono fun _ ⟨h, _, _, lt, a, b⟩ => by
    filter_upwards [(sharp.tendsto_rad h.over h.pos p).eventually_le_const ((a r p.le).trans_lt lt), b] with _ using le_trans)

theorem sum_hull_le (sharp : V.IsSharp) (x : V.Finite X) {η : ℝ} (n : 0 < η) (e : 0 < ε) {α : Type} {s : Finset α} {c Λ : α → ℝ}
    (c0 : ∀ a ∈ s, 0 ≤ c a) (l : ∀ a ∈ s, 0 ≤ Λ a) (root : ∀ u ≥ 0, ∑ a ∈ s, c a * min u (Λ a) ≤ √u) :
    ∀ᶠ p in V.pads η, ∑ a ∈ s, c a * ((p.1 * X).hull V.const (p.2 * Λ a) / p.2) ≤ √(V.cls (p.1 * X) ⬝ V.cls (p.1 * X)) + ε :=
  sharp.of_pads ((sharp.exists_radius x n e).mono fun _ ⟨h, _, _, lt, a, b⟩ => by
    filter_upwards [(tendsto_finsetSum s fun a m => (tendsto_hullIn h.over h.pos (l a m)).const_mul (c a)).eventually_le_const
      (((isHull_hullIn h.over.sourced h.pos).sum_le c0 l root a).trans_lt lt), b] with _ a b
    simpa using a.trans b)

set_option linter.unusedVariables false in
theorem bogomolov (sharp : V.IsSharp) (tame : V.IsTame) (x : V.Finite X) {η u L : ℝ} (n : 0 < η) (z : 0 < u) (l : 1 ≤ L) (e : 0 < ε) :
    ∀ᶠ p in V.pads η, L * (p.1 * X).hull V.const (p.2 * u) + (p.1 * X).hull V.const (p.2 * (u * L ^ 2)) ≤
      (L + 1) * p.2 * (√(u * (V.cls (p.1 * X) ⬝ V.cls (p.1 * X))) + ε) := by
  obtain ⟨a, a0, rfl⟩ : ∃ a > 0, a ^ 2 = u := ⟨_, Real.sqrt_pos.2 z, Real.sq_sqrt z.le⟩
  have L0 := one_pos.trans_le l
  filter_upwards [V.pad_over n, sharp.sum_hull_le (s := .univ) (c := fun i => cond i L 1 / ((L + 1) * a)) (Λ := (cond · (a ^ 2) (a ^ 2 * L ^ 2))) x n
    (div_pos e a0) (by rintro (_ | _) - <;> simp only [cond] <;> positivity) (by rintro (_ | _) - <;> simp only [cond] <;> positivity) fun u u0 => by
      obtain ⟨s, s0, rfl⟩ : ∃ s ≥ 0, s ^ 2 = u := ⟨_, u.sqrt_nonneg, Real.sq_sqrt u0⟩
      suffices L * min (s ^ 2) (a ^ 2) + min (s ^ 2) (a ^ 2 * L ^ 2) ≤ (L + 1) * a * s by
        simp only [Fintype.sum_bool, cond, Real.sqrt_sq s0]
        linear_combination (norm := (apply le_of_eq; field)) this / ((L + 1) * a)
      obtain h | h := le_total s a
      · grw [min_le_left, min_le_left]; linear_combination (L + 1) * s * h
      grw [min_le_right _ (a ^ 2)]
      obtain k | k := le_total s (a * L)
      · grw [min_le_left]; nlinarith
      · grw [min_le_right]; linear_combination (L + 1) * a * k] with p ⟨_, k⟩ h
  simp only [Fintype.sum_bool, cond] at h
  rw [Real.sqrt_mul z.le, Real.sqrt_sq a0.le]
  linear_combination (norm := (apply le_of_eq; field)) (L + 1) * a * p.2 * h

end Variety.IsSharp
end SteinbergRankThree.Hodge
