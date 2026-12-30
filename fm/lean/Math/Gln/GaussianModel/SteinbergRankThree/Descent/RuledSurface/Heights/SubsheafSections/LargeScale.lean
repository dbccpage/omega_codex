import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Heights.SubsheafSections.SectionCount
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Heights.Semicontinuous.Main
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Untwisting.Main
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.DimensionCount.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Boxes.FineLineBundles

namespace SteinbergRankThree.Descent.Base
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Hodge.Variety Filter Topology RankTwoForms.Slopes
variable {G : HaarGroup} {B : Base G} {Φ : B.Flow} {N : B.SurfaceClass} {y w ε Λ : ℝ}

theorem Flow.IsNull.steady (h : Φ.IsNull N) : Steady N := fun 𝓕 u X Y ζ ε unit x y c le e => by
  have near := ((continuous_id.hodgeDot continuous_const (g := fun _ => ζ)).tendsto _ |>.comp (B.tendsto_near N)).eventually_const_le
    (u := N ⬝ ζ - ε / 2) (by simpa)
  have := B.near_neBot h.nef
  simpa [sub_sub] using h.eventually_le_dot (m := u) (by simp [← unit, (𝓕.unit_pos _).ne']) x y c
    (((B.near_finite N).and near).mono fun W w => w.2.trans (le W w.1)).frequently (half_pos e)

theorem Flow.IsNull.exists_slender (h : Φ.IsNull N) (y0 : 0 < y) (e : 0 < ε) (C : ℝ) : ∃ k > (0 : ℝ), ∃ r > (0 : ℝ), ∃ X Z, B.V.Finite X ∧ B.V.Finite Z ∧
    letI x := B.V.cls X; letI z := B.V.cls Z
    0 < x ⬝ x ∧ N ⬝ x < y + ε ∧ C < B.H ⬝ x ∧ 2 * (B.H ⬝ x) * (y - ε) < x ⬝ x ∧
      0 < z ⬝ z ∧ k * ((x + r • z) ⬝ (x + r • z)) < r * (x ⬝ x) ∧ y < k * (N ⬝ z) + ε := by
  obtain ⟨k, lo, hi⟩ := exists_between (max_lt y0 (sub_lt_self y e))
  rw [max_lt_iff] at lo
  obtain ⟨r, r0, gap⟩ := ((eventually_gt_atTop 0).and (eventually_gt_atTop ((k * y + 1) / (y - k)))).exists
  obtain ⟨t, t0, c, l, l'⟩ := ((eventually_gt_atTop 0).and <| (eventually_gt_atTop C).and <| (eventually_gt_atTop (y ^ 2 / ε)).and
    (eventually_gt_atTop (k * (y + r) ^ 2))).exists
  rw [div_lt_iff₀ (by linarith)] at l gap
  have := B.near_neBot ((B.v.tower.nef_H.smul y0.le).add (h.nef.smul t0.le)); have := B.near_neBot B.v.tower.nef_H
  have d := (dot_comm ..).trans h.degree
  refine ⟨k, lo.1, r, r0, Prod.exists'.1 (Eventually.exists (f := B.near (y • B.H + t • N) ×ˢ B.near B.H) <|
    ((B.near_finite _).prod_inl _).and <| ((B.near_finite _).prod_inr _).and <|
    (((B.tendsto_near _).comp tendsto_fst).prodMk_nhds ((B.tendsto_near _).comp tendsto_snd)).eventually
      (p := fun (x, z) => 0 < x ⬝ x ∧ N ⬝ x < y + ε ∧ C < B.H ⬝ x ∧ 2 * (B.H ⬝ x) * (y - ε) < x ⬝ x ∧
        0 < z ⬝ z ∧ k * ((x + r • z) ⬝ (x + r • z)) < r * (x ⬝ x) ∧ y < k * (N ⬝ z) + ε) ?_)⟩
  simp only [eventually_and]
  and_intros <;> refine ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_ <;> simp [h.degree, h.null, d] <;>
    linarith [mul_pos y0 t0, mul_pos y0 e, sq_nonneg y, mul_pos r0 (mul_pos y0 y0), mul_lt_mul_of_pos_left gap t0, lo.2]

theorem Flow.IsNull.exists_large (h : Φ.IsNull N) (w0 : 0 ≤ w) (y0 : 0 < y) (l : y ≤ Λ) (e : 0 < ε) : ∃ m > (0 : ℝ),
    ∀ Z, B.V.Sheaf Z → B.H ⬝ B.V.poles Z ≤ m * w * (1 - rk Z) → ∃ A S, Counts N Z A S (m * y) (m * Λ) (5 * (m * (3 * ε))) := by
  have l0 := y0.trans_le l
  obtain ⟨k, k0, r, r0, X, W, x, fW, big, deg, wide, vol, bigW, cut, long⟩ := h.exists_slender y0 e (Λ * (w + 1) / ε)
  generalize slope : B.H ⬝ B.V.cls X = c at wide vol
  have c0 : 0 < c := wide.trans' (by positivity)
  rw [div_lt_iff₀ e] at wide
  obtain ⟨δ, d, dN, dH⟩ := exists_small ((small (‖N‖ * ·) (ε := ε)).and (small (‖B.H‖ * ·) (ε := 1)))
  have L0 : 0 ≤ 2 * c * Λ := by positivity
  have E0 : 0 < 2 * c * ε := by positivity
  obtain ⟨η, η0, η1, count⟩ := exists_small ((small (2 * ·) (ε := ε)).and
    (eventually_rawHull_le₂ (w := w + 1) B.v.tower.isSharp x h.nef B.v.tower.nef_H big (by simp) h.degree slope L0 E0))
  obtain ⟨m, ⟨O, o, no, raisesSlopes_quotient⟩, m0, count⟩ := ((h.steady.frequently_raisesSlopes_quotient (y := y) (ε := 3 * ε) h.nef x fW bigW k0 r0 cut
    (by linarith) l0.le (by positivity) d).and_eventually ((eventually_gt_atTop 0).and count)).exists
  replace m0 : (0 : ℝ) < m := by simpa
  have dO (a : B.SurfaceClass) : a ⬝ B.V.cls O ≤ ‖a‖ * δ * m := by grw [le_abs_self (a ⬝ _), abs_dot_le, no, mul_assoc]
  refine ⟨m, m0, fun Z z hZ => ?_⟩
  have other := eventually_imp_distrib_left.2 fun t : Z ≠ ⊤ => count _ ((z.finite t).mul o) <| by
    have r := (z.finite t).over.pos
    rw [poles, chern, dot_smul, show 1 - rk Z = (Maass.sys ⊤ Z).rank by simp [exc], mul_comm, mul_le_mul_iff_left₀ r] at hZ
    rw [cls_mul (z.finite t) o, dot_add]
    linear_combination hZ + dO B.H + (m : ℝ) * dH
  have := B.V.pads_neBot (mul_pos η0 m0)
  obtain ⟨C, width⟩ := B.V.pad_width
  obtain ⟨⟨p, κ⟩, ⟨f, κ0⟩, narrow, ⟨-, full⟩, other⟩ := ((width _ (mul_pos η0 m0)).and <| .and
    (((continuous_const.hodgeDot continuous_id (f := fun _ => N)).tendsto _ |>.comp (B.v.tower.tendsto_pads (mul_pos η0 m0))).eventually_le_const
      (u := ε * m) (by simp [dot_comm N, h.degree]; nlinarith)) <| (count O o (by linear_combination dO B.H + (m : ℝ) * (dH + w0))).and other).exists
  replace f := Polarised.Finite.of_width f
  dsimp only [Function.comp_apply, id] at *
  have error : 2 * c * Λ * (w + 1) / c ≤ 4 * c * ε := by field_simp; linarith
  obtain ⟨M, A, A', eq, comp, u⟩ := raisesSlopes_quotient p f
  refine comp.exists_counts (κ := κ * m * (2 * c)) eq h.nef z ((f.mul o).mul (x.pow m)) (by positivity) (by positivity) (by positivity) u ?_ (fun Y s => ?_) fun t => ?_
  · rw [cls_mul (f.mul o) (x.pow m), cls_mul f o, cls_pow x, dot_add, dot_add, dot_smul]
    linear_combination narrow + dO N + (m : ℝ) * (dN + deg.le)
  · have k := full Y s; have r := (p * O * X ^ m).rank_nonneg
    grw [← show 2 * c * (y - 3 * ε) ≤ min _ _ from le_min (vol.le.trans' (by gcongr; linarith)) (show _ ≤ 2 * c * Λ by gcongr; linarith), error] at k
    field_simp at k; linarith
  · rw [show Maass.sys ⊤ Z * (p * O * X ^ m) = p * (Maass.sys ⊤ Z * O) * X ^ m by ac_rfl]
    have r := (p * (Maass.sys ⊤ Z * O) * X ^ m).rank_nonneg
    grw [show κ * m * (2 * c) * (m * Λ) = κ * m ^ 2 * (2 * c * Λ) by ring, (other t).1, error]
    exact le_of_eq (by field_simp; ring)

end SteinbergRankThree.Descent.Base
