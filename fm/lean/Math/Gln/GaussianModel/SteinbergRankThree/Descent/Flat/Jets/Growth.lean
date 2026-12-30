import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Jets.Growth.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Hulls.HullGrowth

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Hodge.Family Hodge.Growth Filter Topology

variable {G : HaarGroup} {d r w : ℝ}

theorem Surface.Var.degree_le_of_width {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed]
    {𝓕 : Family v.variety} {X : ℕ → Sys Ω} (h : ∀ᶠ n in 𝓕.𝒰, v.variety.Width (X n) (w * 𝓕.unit n)) : v.H ⬝ 𝓕.proj X ≤ w :=
  degree_le v.tower.nef_H v.tower.H_dot_H (.of_width h) (h.mono fun _ x => ⟨.of_width x, v.tower.degree_le x⟩)

namespace Descent.Base
variable {F : Base G} {𝓕 : Family F.V} {X Z : ℕ → Sys F.Ω} {ξ : F.SurfaceClass}

theorem gauge (nef : Variety.Nef ξ) (one : ξ ⬝ ξ = 1) : Gauge ξ := by
  obtain ⟨C, p, h⟩ := F.v.tower.exists_norm_le
  exact ⟨F.v.tower.isSharp, Compare.isTame F, nef, one, ‖ξ‖ * C, fun X w x => by
    grw [le_abs_self (ξ ⬝ _), abs_dot_le, h X, F.v.tower.degree_le x, mul_assoc]⟩

theorem exists_le_hull (x : 𝓕.Rational X) (l : d < F.H ⬝ 𝓕.proj X) : ∃ R ≥ 0, ∀ᶠ w : ℝ in atTop, ∀ P, 𝓕.Rational P → ∀ δ ∈ Set.Icc (0 : ℝ) 1,
    w ^ 2 - 2 * w * δ ≤ 𝓕.hull P (w ^ 2) → F.H ⬝ 𝓕.proj P ≤ w + δ → w ^ 2 + 2 * w * (d - 4 * δ) ≤ 𝓕.hull (P * X) ((w + R) ^ 2) :=
  (gauge F.v.tower.nef_H F.v.tower.H_dot_H).le_hull x l

theorem exists_le_hullAt (x : 𝓕.Rational X) (l : d < F.H ⬝ 𝓕.proj X) : ∃ R, ∀ᶠ w : ℝ in atTop, w ^ 2 + 2 * w * d ≤ 𝓕.hullAt X w ((w + R) ^ 2) := by
  obtain ⟨δ, δ0, δ1, small⟩ := ((eventually_le_nhds one_pos).and (eventually_lt_nhds (show 0 < (F.H ⬝ 𝓕.proj X - d) / 5 by linarith))).exists_gt
  obtain ⟨R, -, h⟩ := exists_le_hull (d := d + 5 * δ) x (by linarith)
  refine ⟨R, (h.and (eventually_gt_atTop 0)).mono fun w ⟨h, w0⟩ => le_of_not_gt fun lt => ?_⟩
  have z (n : ℕ) := mul_pos w0 (𝓕.unit_pos n)
  have := 𝓕.neBot_pads z
  obtain ⟨p, ⟨o, pos⟩, wide, full, one, own, slow⟩ := ((𝓕.pads_over z).and <|
    (pads_of_eventually (.of_forall fun n => Pads.Thin.eventually_width F _ (mul_pos δ0 (𝓕.unit_pos n)))).and <| (𝓕.pad_full w0).and <|
    (Pads.hullIn_pad .one w0).and <| (Pads.hullIn_pad x.over w0).and <| pads_of_eventually (eventually_term_lt x.over.sourced w0 (sq_nonneg _) lt)).exists
  simp only [Pi.one_apply, mul_one, ← add_mul] at one wide
  have := (h _ (.of_width wide) δ ⟨δ0.le, δ1⟩ (by linarith [one _ (sq_nonneg w), mul_pos w0 δ0]) (Surface.Var.degree_le_of_width wide)).trans <|
    (own _ (sq_nonneg _)).ge.trans (le_of_tendsto (tendsto_hullIn (o.mul x.over) pos (sq_nonneg _)) (slow.mono fun _ => le_of_lt))
  linarith [mul_pos w0 δ0]

theorem le_dot_proj_of_mix {s : ℕ → Set (Sys F.Ω)} (z : 𝓕.Rational Z) (nef : Variety.Nef ξ)
    (mix : ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℝ) (X : ι → Sys F.Ω), (∀ i, 0 ≤ p i ∧ X i ∈ s n) ∧ ∑ i, p i = 1 ∧
      ∀ M : Sys F.Ω, M.Over F.v.const ⊤ → ∀ Λ ≥ 0, ∑ i, p i * (X i * M).hull F.v.const Λ ≤ (Z n * M).hull F.v.const Λ + ε * Λ)
    (ne : ∀ n, (s n).Nonempty) (h : ∀ X, (∀ n, X n ∈ s n) → 𝓕.Rational X ∧ F.H ⬝ 𝓕.proj X ≤ d ∧ r ≤ ξ ⬝ 𝓕.proj X) : r ≤ ξ ⬝ 𝓕.proj Z := by
  have H : Variety.Nef F.H := F.v.tower.nef_H
  by_contra! lt
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt (sub_pos.2 lt) (F.H ⬝ 𝓕.proj Z)
  have big : 0 < (ξ + ε • F.H) ⬝ (ξ + ε • F.H) := by
    have := nef.dot_nonneg nef; have := nef.dot_nonneg H; have := H.dot_nonneg nef
    simp only [add_dot, dot_add, smul_dot, dot_smul, show F.H ⬝ F.H = 1 from F.v.tower.H_dot_H]; positivity
  obtain ⟨t, t0, one⟩ : ∃ t > 0, t * t = ((ξ + ε • F.H) ⬝ (ξ + ε • F.H))⁻¹ := ⟨_, Real.sqrt_pos.2 (inv_pos.2 big), Real.mul_self_sqrt (by positivity)⟩
  have := (gauge ((nef.add (H.smul e.le)).smul t0.le) (by rw [smul_dot, dot_smul, ← mul_assoc, one, inv_mul_cancel₀ big.ne'])).le_of_mix (r := t * r) z mix ne
    fun X m => ⟨(h X m).1, by
      simp only [smul_dot, add_dot]; linear_combination t * ((h X m).2.2 + ε * degree_nonneg H (h X m).1)⟩
  simp only [smul_dot, add_dot] at this
  linarith [le_of_mul_le_mul_left this t0]

end Descent.Base
end SteinbergRankThree
