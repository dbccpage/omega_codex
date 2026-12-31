import Gln.Reciprocity.FontaineMazur.Local.Tower
import Gln.Reciprocity.FontaineMazur.Local.Fibres.Gauge

noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace FontaineMazurTheory.Local

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω]
  {Λ : DepthSpace} {G : Ground Λ} (T : Tower K Ω G)

theorem Lipschitz.volume_ball_ne_top (g : Gauge K) (x : Pt K) (r : ℝ) : volume (g.ball x r) ≠ ⊤ :=
  measure_ne_top_of_subset (fun _ h => Gauge.u_mem_of_dist_le (le_of_lt h)) (isCompact_u_mem _ _).measure_ne_top

theorem Lipschitz.doubling_mono {g : Gauge K} {a b : ℝ} (h : g.Doubling a) (le : a ≤ b) : g.Doubling b :=
  fun r pos small => (h r pos small).trans (mul_le_mul_of_nonneg_right le measureReal_nonneg)

theorem Tower.exists_doubling : ∃ c : ℝ, 2 ≤ c ∧ ∀ N M, (T.gauge N M).Doubling c := by
  obtain ⟨t, ht⟩ := (isCompact_closedBall ((0, 0) : ℝ × type_of% (SheetGroup.vector T.rep 1)) 2).elim_finite_subcover
    (fun c => Metric.ball c (1 / 4)) (fun _ => Metric.isOpen_ball) fun c _ => mem_iUnion.2 ⟨c, by simp⟩
  refine ⟨max 2 t.card, le_max_left .., fun N M => Lipschitz.doubling_mono (fun r pos small => ?_) (le_max_right ..)⟩
  set g := T.gauge N M
  let a (x : Pt K) : ℝ := ((1 + M) / r) • x.u
  let b (x : Pt K) := (M / r : ℝ) • (SheetGroup.vector T.rep x.sheet - SheetGroup.vector T.rep 1)
  have mem {x} (hx : x ∈ g.ball 1 (2 * r)) : T.gal x.sheet ∈ N := by
    by_contra no
    simp only [Gauge.ball, Gauge.dist, mem_setOf_eq, inv_one, one_mul, g, gauge_len, if_neg no] at hx
    have := T.lieDist_nonneg x.sheet 1
    have : 0 ≤ (1 + M) * |x.u| + M * T.lieDist x.sheet 1 := by positivity
    linarith
  have eq {x y : Pt K} (hx : T.gal x.sheet ∈ N) (hy : T.gal y.sheet ∈ N) :
      g.dist x y = r * (dist (a y) (a x) + dist (b y) (b x)) := by
    have h : T.gal (x⁻¹ * y).sheet ∈ N := by simpa using mul_mem (inv_mem hx) hy
    have k : T.lieDist (x⁻¹ * y).sheet 1 = T.lieDist y.sheet x.sheet := by
      rw [← T.lieDist_mul_left _ _ x.sheet]; simp
    have u : (x⁻¹ * y).u = y.u - x.u := by simp; ring
    simp only [Gauge.dist, g, gauge_len, if_pos h, k, u, a, b, dist_smul₀, dist_sub_right]
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), Real.dist_eq, lieDist]
    field_simp
    ring
  let B c := {x ∈ g.ball 1 (2 * r) | dist (a x, b x) c < 1 / 4}
  have cover : g.ball 1 (2 * r) = ⋃ c ∈ t, B c := by
    refine subset_antisymm (fun x hx => ?_) (iUnion₂_subset fun _ _ _ h => h.1)
    have lt : g.dist 1 x < 2 * r := hx
    rw [eq (by simp) (mem hx), show a 1 = 0 by simp [a], show b 1 = 0 by simp [b]] at lt
    have ha : 0 ≤ dist (a x) 0 := dist_nonneg
    have hb : 0 ≤ dist (b x) 0 := dist_nonneg
    obtain ⟨c, hc, near⟩ := mem_iUnion₂.1 (@ht (a x, b x) (by
      rw [Metric.mem_closedBall, Prod.dist_eq]; exact max_le (by nlinarith) (by nlinarith)))
    exact mem_iUnion₂.2 ⟨c, hc, hx, near⟩
  rw [cover, ← nsmul_eq_mul]
  refine (measureReal_biUnion_finset_le ..).trans (Finset.sum_le_card_nsmul _ _ _ fun c _ => ?_)
  obtain e | ⟨x, hx⟩ := (B c).eq_empty_or_nonempty
  · simp [e]
  rw [measureReal_def _ (g.ball 1 r), ← g.volume_ball x]
  refine measureReal_mono (fun y hy => ?_) (Lipschitz.volume_ball_ne_top _ _ _)
  have lt : dist (a y, b y) (a x, b x) < 1 / 2 := by linarith [dist_triangle_right (a y, b y) (a x, b x) c, hx.2, hy.2]
  rw [Prod.dist_eq, max_lt_iff] at lt
  change g.dist x y < r
  rw [eq (mem hx.1) (mem hy.1)]
  nlinarith [lt.1, lt.2]

end FontaineMazurTheory.Local
