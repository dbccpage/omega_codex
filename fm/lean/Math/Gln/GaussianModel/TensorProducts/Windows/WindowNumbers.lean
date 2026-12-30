import Gln.GaussianModel.TensorProducts.Windows.Depth
import Gln.GaussianModel.TensorProducts.Windows.Period.Main

noncomputable section
namespace GaussianTensorProducts.Window
open Grand Grand.𝔸 MeasureTheory Filter Topology FormsAsCovers.Boundary
open FormsAsCovers.Boundary.Bars (bumpMass)
open FormsAsCovers.Tube (points enter fibre)
open scoped RealInnerProductSpace ENNReal

variable {n j : ℕ} {c : Chain n} {δ ε x s d top D a b r cap : ℝ} {v v' l : Fin n → Euc (Fin n)} {t : Fin n → Fin n → 𝔸} {i : Fin n} {w : Euc (Fin n)}

theorem comb_congr (e : ∀ i : Fin n, i < j → v i = v' i) {a : Fin n → ℝ} (z : ∀ i : Fin n, j ≤ i → a i = 0) : ∑ i, a i • v i = ∑ i, a i • v' i :=
  Finset.sum_congr rfl fun i _ => (le_or_gt j i).elim (fun l => by simp [z i l]) fun l => by rw [e i l]

theorem Integral.earlier (h : Integral c v j i b) (l : a ≤ b) : Integral c v j i a := fun y z m => h y z (trace_monotone c l m)

variable (c v j s i) in
def reach : ℝ≥0∞ := ⨆ (r) (_ : Integral c v j i r), c.fwd.green s r (cell v j)

theorem reach_congr (e : ∀ i : Fin n, i < j → v i = v' i) : reach j c s v i = reach j c s v' i := by
  have : cell v j = cell v' j := Set.ext fun _ => and_congr_right' (exists_congr fun _ => and_congr_right' (and_congr_right fun z => by rw [comb_congr e z]))
  exact iSup_congr fun r => iSup_congr_Prop (forall₂_congr fun _ z => by rw [comb_congr e z]) fun _ => by rw [this]

def closing (cap : ℝ) (c : Chain n) (x : ℝ) (j : ℕ) (t : Fin n → Fin n → 𝔸) (i : Fin n) : ℝ :=
  letI b := reach j c (c.radius 1 x) (real <| t ·) i; if b = ⊤ then |cap| else b.toReal

theorem closing_nonneg : 0 ≤ closing cap c x j t i := by unfold closing; split <;> positivity

theorem Frame.real_add (f : Frame δ ε j v l) (h : a ≤ b) (k : b ≤ r) :
    (c.fwd.green a r).real (cell v j) = (c.fwd.green a b).real (cell v j) + (c.fwd.green b r).real (cell v j) := by
  rw [← c.fwd.add h k, measureReal_add_apply (f.cell_ne_top _ _ _) (f.cell_ne_top _ _ _)]

theorem Frame.real_mono (f : Frame δ ε j v l) (h : r ≤ a) (k : b ≤ s) : (c.fwd.green a b).real (cell v j) ≤ (c.fwd.green r s).real (cell v j) :=
  ENNReal.toReal_mono (f.cell_ne_top _ _ _) (c.fwd.green_mono h k _)

theorem Frame.continuous_real (f : Frame δ ε j v l) (c : Chain n) (a) : Continuous fun b => (c.fwd.green a b).real (cell v j) := by
  obtain ⟨C, -, h⟩ := Bars.exists_real_le' (Chain.isCompact_box (ι := Fin n) (∑ i, ‖v i‖) 1)
  have key (b r) : dist ((c.fwd.green a r).real (cell v j)) ((c.fwd.green a b).real (cell v j)) ≤ C * dist (bumpMass c r) (bumpMass c b) := by
    wlog le : b ≤ r generalizing b r with s
    · simpa only [dist_comm] using s r b (le_of_not_ge le)
    have k := (measureReal_mono (f.cell_subset j) (Chain.isCompact_box ..).measure_ne_top).trans (h c le)
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (f.real_mono le_rfl le)), abs_of_nonneg (sub_nonneg.2 (Bars.bumpMass_mono c le))]
    obtain o | o := le_total a b
    exacts [by linarith [f.real_add (c := c) o le], (sub_le_self _ measureReal_nonneg).trans ((f.real_mono o le_rfl).trans k)]
  exact continuous_iff_continuousAt.2 fun b => tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (key b)
    ((((Bars.continuous_bumpMass c).dist continuous_const).const_mul C).tendsto' _ _ (by simp)))

namespace Framed
variable (h : Framed j c δ ε x s d D v l t)
include h

protected theorem pos : 0 < D := by linarith [h.long, mul_pos (pace_pos_of_rank (n := n)) (sub_pos.2 (Bars.strictMono_reparam c h.lt))]

theorem simple (o : Over c top) (r) : c.Atomic r := h.isFlagBasis.simple o h.pos r

theorem low (m : w ∈ trace c d) (b : n * (skew n * ‖w‖ * ε) ≤ 1 / 10) (k : ∀ i : Fin n, j ≤ i → |w i| ≤ 7 / 10) : ∀ i : Fin n, j ≤ i → h.co w i = 0 :=
  h.co_eq_zero (fun i l => h.alive i l w m) b k

theorem mem_span (cut : IsCut c x) (lt : a < x) (m : w ∈ points c a) (b : n * (skew n * ‖w‖ * ε) ≤ 1 / 10) (k : ∀ i : Fin n, j ≤ i → |w i| ≤ 7 / 10) :
    w ∈ span j t := by
  obtain ⟨r, early, A, rfl⟩ := h.radius.exists_lt cut lt
  rw [points_time A] at m
  have z := h.low (trace_monotone c (early.trans h.lt).le m) b k
  rw [← h.sum_co w] at m ⊢
  refine sum_mem fun i _ => (le_or_gt j i).elim (fun l => by simp [z i l]) fun l => ?_
  obtain ⟨d, e⟩ := h.isFlagBasis.before i early _ z m
  rw [e, Int.cast_smul_eq_zsmul, h.first i l]
  exact (span j t).zsmul_mem (AddSubgroup.subset_closure ⟨i, l, rfl⟩) _

theorem lt_closing (A : c.Atomic s) (le : j < n → D ≤ cap) (p : 0 ≤ b) (lt : b < D) :
    b < closing cap c x j t i ↔ ∃ r, Integral c v j i r ∧ b < (c.fwd.green s r).real (cell v j) := by
  trans .ofReal b < reach j c s v i
  swap
  · simp only [reach, lt_iSup_iff, exists_prop, ENNReal.ofReal_lt_iff_lt_toReal p (h.cell_ne_top _ _ _), Measure.real]
  rw [closing, ← h.radius.time A, A.radius_time 1, ← reach_congr h.first]
  split_ifs with e
  swap
  · exact (ENNReal.ofReal_lt_iff_lt_toReal p e).symm
  refine iff_of_true (lt.trans_le ((le (not_le.1 fun full => ?_)).trans (le_abs_self _))) (e ▸ ENNReal.ofReal_lt_top)
  obtain ⟨ξ, val⟩ := h.exists_covector i
  obtain ⟨r, no⟩ := (c.mirror.eventually_disjoint_stab ((Chain.isCompact_box (ι := Fin n) ‖ξ‖ 1).inter_right (isClosed_eq 𝔸.continuous_real (continuous_const (y := ξ))))
    fun m => by simpa [← m.2.out, h.co_self] using val (v i)).exists
  refine h.cell_ne_top (c := c) s (-r) j (top_unique (e.ge.trans (iSup₂_le fun a int => c.fwd.green_mono le_rfl (not_lt.1 fun l => ?_) _)))
  obtain ⟨η, m, k, rfl⟩ := exists_character (c := c) (r := -r) (v := ξ) fun w m => val w ▸ int.earlier l.le _ (by omega) ((h.sum_co w).symm ▸ m)
  exact no η (neg_neg r ▸ (h.isFlagBasis.sharp _).mem_stab m) ⟨⟨le_rfl, k⟩, rfl⟩

theorem exists_closing (cut : IsCut c x) (A : c.Atomic s) (le : j < n → D ≤ cap) (p : 0 < D) : ∃ i : Fin n, i < j ∧ closing cap c x j t i = 0 := by
  obtain ⟨w, m, ne, b⟩ := cut.dirty (h.radius.time A ▸ A.time_mem 1)
  rw [← h.radius.time A, points_time A] at m
  have z := h.low (trace_monotone c h.lt.le m) (by
    have := h.small.nonneg; have := skew_pos (n := n)
    calc _ ≤ (n + 1) * (skew n * ((n + 1) * 1) * ε) := by gcongr; exacts [by simp, (norm_le_of_abs b).trans (by gcongr <;> norm_num)]
      _ ≤ _ := by linarith [h.small.skew]) fun i _ => (b i).trans (by norm_num)
  by_contra! no
  rw [← h.sum_co w] at m b ne
  simp [h.rows.eq_zero h.small z (fun i l => by
    obtain ⟨r, int, pos⟩ := (h.lt_closing A le le_rfl p).1 (closing_nonneg.lt_of_ne' (no i l))
    exact int.earlier (not_lt.1 fun l => by simp [c.fwd.eq_zero l.le] at pos) _ z m) b] at ne

theorem real_early (z : c.z = 0) (A : c.Atomic s) (lt : a < s) : (c.fwd.green a s).real (cell v j) = x - c.time 1 a := by
  rw [← h.radius.time A]
  refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[<] s) ((h.continuous_real c a).continuousWithinAt)
    ((FormsAsCovers.Tube.continuousAt_time z A).continuousWithinAt.sub_const _) ?_
  filter_upwards [Ioo_mem_nhdsLT lt] with r m
  rw [(FormsAsCovers.Tube.latticeParameter_box_zero z 1).sub (A.mono m.2.le) m.1.le, FormsAsCovers.Tube.box_eq]
  refine measureReal_congr ((h.isFlagBasis.sharp r a).mono fun u mem => propext ⟨fun ⟨int, y, b, z, e⟩ => ⟨?_, int⟩, fun k => ⟨k.2, 0, by simp [k.1]⟩⟩)
  refine e.symm.trans (Finset.sum_eq_zero fun i _ => smul_eq_zero_of_left ?_ _)
  obtain ⟨d, k⟩ := h.isFlagBasis.before i m.2 y z (mem_trace.2 ⟨u, mem, int, e.symm⟩)
  rw [← Int.fract_eq_self.2 (b i), k, Int.fract_intCast]

theorem exists_opens (z : c.z = 0) (cut : IsCut c x) (A : c.Atomic s) (lt : i < j) :
    ∃ o < s, (∀ a, v i ∈ trace c a ↔ o ≤ a) ∧ (c.fwd.green o s).real (cell v j) = opens c x (t i) := by
  obtain ⟨r, early, born⟩ := h.isFlagBasis.born
  obtain ⟨R, l⟩ := h.radius.lt_iff.1 early
  have key {y} := FormsAsCovers.Tube.mem_points_iff (t := y) (fun e => by simpa [e] using congrFun (h.co_self i) i) ((points_time R).ge (born i lt))
  obtain ⟨o, less, O, e⟩ := h.radius.exists_lt cut ((key.1 ((points_time R).ge (born i lt))).trans_lt l)
  refine ⟨o, less, fun a => ⟨fun m => not_lt.1 fun l => ?_, fun l => trace_monotone c l ((points_time O).le (key.2 e.ge))⟩, by
    rw [h.real_early z A less, e, h.first i lt, opens]⟩
  exact ((FormsAsCovers.Tube.time_lt z (O.mono l.le) O).2 l).not_ge (e.trans_le (key.1 ((points_time (O.mono l.le)).ge m)))

theorem longer_iff (z : c.z = 0) (cut : IsCut c x) (A : c.Atomic s) (le : j < n → D ≤ cap) (rank : i < j) (lt : b < D) :
    Longer c v j i b ↔ b < opens c x (t i) + closing cap c x j t i := by
  obtain ⟨o, early, mem, e⟩ := h.exists_opens z cut A rank
  obtain k | k := lt_or_ge b (opens c x (t i))
  · obtain ⟨r, l, m⟩ := (((h.continuous_real c o).tendsto s).eventually_const_lt (e ▸ k)).exists_lt
    exact iff_of_true ⟨o, r, (mem o).2 le_rfl, h.isFlagBasis.before i l, m⟩ (lt_add_of_lt_of_nonneg k closing_nonneg)
  rw [← sub_lt_iff_lt_add', h.lt_closing A le (sub_nonneg.2 k) ((sub_le_self _ (e ▸ measureReal_nonneg)).trans_lt lt)]
  refine ⟨fun ⟨a, r, m, int, long⟩ => ⟨r, int, ?_⟩, fun ⟨r, int, long⟩ => ⟨o, r, (mem o).2 le_rfl, int, ?_⟩⟩
  · replace long := long.trans_le (h.real_mono ((mem a).1 m) le_rfl)
    linarith [h.real_add (c := c) (r := r) early.le (not_lt.1 fun l => by linarith [h.real_mono (c := c) (le_refl o) l.le])]
  linarith [h.real_add (c := c) (r := r) early.le (not_lt.1 fun l => k.not_gt (by simpa [c.fwd.eq_zero l.le] using long))]

theorem twice (o : Over c top) (cut : IsCut c x) (le : j < n → D ≤ cap) (under : D ≤ top) (rank : i < j) (lt : opens c x (t i) + closing cap c x j t i < D) :
    ∃ k : Fin n, k < j ∧ k ≠ i ∧ opens c x (t k) + closing cap c x j t k ≤ opens c x (t i) + closing cap c x j t i := by
  by_contra! no
  have key {k : Fin n} (l : k < j) := h.longer_iff o.sharp.1 cut (h.simple o s) le l lt
  exact (under.trans (h.isFlagBasis.le_window o rank (fun l => ((key rank).1 l).false) (fun k l ne => (key l).2 (no k l ne)) lt)).not_gt lt

end Framed
end GaussianTensorProducts.Window
