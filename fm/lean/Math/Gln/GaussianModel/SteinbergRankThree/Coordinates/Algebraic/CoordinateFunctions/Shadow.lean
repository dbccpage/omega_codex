import Gln.GaussianModel.Foundations.Nullstellensatz.Shadow.Defs
import Gln.GaussianModel.MaassForms.RichFields.Cancellation

namespace SteinbergRankThree.Coordinates.CoordinateFunctions
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass Set MeasureTheory Lin.Sub
open _root_.GaussianFoundations.Flag hiding IsLat

variable {K : Lin} [Tensor K] {P : K.Sub Unit → Prop} {d d' : K.Sub Unit → ℝ} {y z : GaussianFoundations.Flag (K.Sub Unit)} {c δ : ℝ} {S T : Set Site}
  {I N E X : K.Sub Unit}

theorem lawSupportedIn_smul₂ (h : y.LawSupportedIn (Icc 0 1)) (m : c ∈ Icc 0 1) : (c • y).LawSupportedIn (Icc 0 1) := by
  rw [y.smul_eq m.1]; exact h.comp _ measurableSet_Icc fun x k => unitInterval.mul_mem m k

theorem isShadow_congr (h : IsShadow P d y) (t : P ⊤) (e : ∀ X, P X → d' X = d X) : IsShadow P d' y :=
  ⟨h.mem, fun p => e _ p ▸ h.le p, fun t => e _ (h.mem t) ▸ h.eq t, e _ t ▸ h.mean⟩

theorem pair_le_add (h : IsShadow P d y) (h' : IsShadow P d' z) (s : y.LawSupportedIn (Icc 0 1)) (l : ∀ X, P X → d X ≤ d' X + δ) :
    y.pair y ≤ z.pair y + δ := by
  have i : Integrates ((Ioc 0 1).indicator fun _ => δ) δ := ⟨by simp [integrable_indicator_iff], by simp⟩
  refine (y.integrates_pair y).le ((z.integrates_pair y).add i) fun t => ?_
  obtain ⟨top, bot⟩ := lawSupportedIn_Icc_iff.1 s
  obtain a | a := le_or_gt t 0
  · simp [a, a.not_gt, top_unique (top ▸ y.antitone a)]
  obtain b | b := le_or_gt t 1
  · simpa [a, b, a.not_ge, ← h.eq] using (l _ (h.mem t)).trans (add_le_add (h'.le (h.mem t)) le_rfl)
  simp [a.not_ge, b.not_ge, bot t b]

theorem dist_le_sqrt (h : IsShadow P d y) (h' : IsShadow P d' z) (s : y.LawSupportedIn (Icc 0 1)) (s' : z.LawSupportedIn (Icc 0 1))
    (l : ∀ X, P X → |d X - d' X| ≤ δ) : dist y z ≤ √(2 * δ) := by
  have a := pair_le_add (δ := δ) h h' s fun X p => by linarith [le_of_abs_le (l X p)]
  have b := pair_le_add (δ := δ) h' h s' fun X p => by linarith [neg_le_of_abs_le (l X p)]
  refine Real.le_sqrt_of_sq_le ((dist_sq_le y z).trans ?_)
  rw [d2_sq, show rk (⊤ : K.Sub Unit) = 1 by simp]
  linarith [y.pair_comm z, y.pair_self, z.pair_self]

variable [Complete K]

theorem isShadow_smul (T : Set Site) (I : K.Sub Unit) (p : 0 ≤ c) : IsShadow (On T ·) (fun X => c * rk (I ⊓ X)) (c • shadow T (ind I)) := by
  simpa only [meanOn_ind] using (isShadow_shadow (Shadow.lawSupportedIn_ind I) T).smul (isLat_class _) (by simp) p

theorem map_shadow {K' : Lin} [Tensor K'] [Complete K'] (j : SitedFieldEmbedding K K') (T) (c : ℝ) (I : K.Sub Unit) (t) :
    j ((c • shadow T (ind I)) t) = (c • shadow T (ind (j I))) t := by
  have := congrArg (c • ·) (shadow_img (Shadow.lawSupportedIn_ind I) j T)
  simp only [img, ← Flag.map_smul] at this
  simpa [-Flag.map_smul] using (DFunLike.congr_fun this t).symm

theorem shadow_mem {k : SubField K} (i : k I) (T) (c : ℝ) (t) : k ((c • shadow T (ind I)) t) := by
  obtain ⟨I, rfl⟩ := k.exists_incl i
  rw [← map_shadow]; exact k.incl_mem _

theorem exists_down [IsRich K] (s : S.Countable) (t : T.Countable) (d : Disjoint S T) (n : On S N) (e : On S E) (x : On (S ∪ T) X) (ne : N ≤ E) (xe : X ≤ E) :
    ∃ I : K.Sub Unit, ∀ {K' : Lin} [Tensor K'] [Complete K'] (j : SitedFieldEmbedding K K') Y, On T Y → exc (j X) (j N ⊔ Y) = (rk E - rk N) * exc (j I) Y := by
  obtain rfl | l := ne.eq_or_lt
  · exact ⟨⊥, fun j Y _ => by simpa using le_sup_of_le_left (j.mono xe)⟩
  obtain ⟨c, new⟩ := exists_cancel l s n e t
  refine ⟨c.down X, fun j Y y => ?_⟩
  have := c.disjoint
  rw [c.map_down, (c.map j).excess_down_left_eq_div (j.on (On.mono x (by rw [c.map_new]; grind))) (On.mono y (by rw [c.map_new]; grind)), pow_unit, pow_unit,
    inf_of_le_left (j.mono xe), sup_comm, j.rk_eq, j.rk_eq, mul_div_cancel₀ _ c.pos.ne']

end SteinbergRankThree.Coordinates.CoordinateFunctions
