import Gln.GaussianModel.SteinbergRankThree.Frames.Degrees.Basic

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P}
  (v : S.Var) [v.Pointed] {ε : ℝ}

variable {v} in
theorem Width.degLe {X w} (x : v.Width ⊥ X w) : v.DegLe X w := degLe_of_wide (x.over.mono le_rfl (v.fieldAt_le_field _)) fun δ p D _ W => by
  obtain ⟨η, pos, l, big⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop W).and (eventually_ge_atTop ((w ^ 2 + 1) / δ)))).exists
  obtain ⟨T, m, rfl⟩ := v.exists_frame pos
  have h := x.hull_le v.tower.small pos (ε := 1 / (1 + (T.width + D) ^ 2)) (by positivity)
  rw [Level.thin_bot] at h
  refine ⟨T, m, l, h.frequently.mono fun α h => ?_⟩
  linarith [h T m rfl _ (sq_nonneg (T.width + D)), (div_le_iff₀ p).1 big, mul_pos pos p, one_div_mul_cancel (a := 1 + (T.width + D) ^ 2) (by positivity)]

theorem exists_hull_narrow (e : 0 < ε) : ∃ δ > 0, ∀ w₀ > 0, ∀ᶠ β in thin G, ∀ᶠ w : ℝ in atTop, ∀ T ∈ v.frames, T.width = w →
    ∀ T₀ ∈ v.frames, T₀.width = w₀ → ∀ {X}, v.DegLe X (δ * w) → ∀ᶠ α : Profile G in thin G,
      α.area * (v.pad T₀ α * (v.pad T β * X)).hull v.const (4 * w ^ 2 / α.area) ≤ (1 + ε) * w ^ 2 ∧
        (1 - ε) * w ^ 2 ≤ α.area * (v.pad T₀ α * (v.pad T β * X)).hull v.const (w ^ 2 / α.area) := by
  refine ⟨ε / 71, by positivity, fun w₀ p => ?_⟩
  obtain ⟨T', m', rfl⟩ := v.exists_frame p
  filter_upwards [S.thin_fits (v.subset m'), thin_ne_zero] with β b z
  filter_upwards [eventually_ge_atTop T'.width, eventually_ge_atTop (T'.width / (ε / 71))] with w l big
  rintro T m rfl T₀ m₀ e₀ X x
  rw [div_le_iff₀ (by positivity)] at big
  have q := p.trans_le l
  have f : S.Fits T β := ⟨v.subset m, b.small, b.wide.trans l⟩
  have err : 0 < ε / 71 * T.width ^ 2 := by positivity
  have lo := Leaves.le_hull (v := v) (U := ⊥) (ι := Unit) v.tower.small p ⟨fun _ => m, fun _ => f, fun _ => Level.bot_fixes, fun _ => z⟩
    rfl rfl (by simpa using b.wide) err
  simp only [Level.thin_bot, Fintype.sum_unique, Fintype.prod_unique] at lo
  filter_upwards [lo, ((width_pad m f z Level.bot_fixes).degLe.mul x).hull_le_of_le m₀ (r := 2 * T.width) q (by linarith) err, thin_ne_zero] with α lo hi n
  have a := Divisor.area_pos.2 n
  specialize lo T₀ m₀ e₀ _ (sq_nonneg T.width)
  grw [min_eq_left (by gcongr; linarith), b.wide,
    Sys.hull_le_mul v.rich (Sys.source_mem_mul (v.source_pad m₀ α) (v.source_pad m β)) x.over (by positivity), mul_assoc (v.pad ..)] at lo
  rw [mul_div_cancel_right₀ _ q.ne', e₀, show (2 * T.width) ^ 2 = 4 * T.width ^ 2 by ring] at hi
  constructor
  · linear_combination hi + 2 * lo + 6 * T.width * b.wide + 28 * T'.width * l + 65 * T.width * big
  · linear_combination lo + 14 * T'.width * l + 28 * T.width * big + 42 * err

end SteinbergRankThree.Surface.Var
