import Gln.Reciprocity.FontaineMazur.Local.Lattice.Hypotheses
import Gln.Reciprocity.FontaineMazur.Local.Fibres.SharpCells.Defs

noncomputable section

open Real MeasureTheory Set CatZeroCone EuclideanCone
open scoped RealInnerProductSpace NNReal

namespace FontaineMazurTheory.Local.Lattice.Scheme

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {T : Sites K Λ} {G : Ground Λ} {V : Type} [Fintype V]
  {δ : Λ} {R ε : ℝ}

theorem abs_pairing_sub_le_dist (hδ : 0 ≤ δ) (u x y : RealFiltration G.Sub) :
    |pairing δ u x - pairing δ u y| ≤ ‖u‖ * dist x y * size δ :=
  (abs_pairing_sub_le hδ u u x y).trans_eq (by rw [dist_self]; ring)

theorem abs_pairing_sub_le_defect (hδ : 0 ≤ δ) {u : RealFiltration G.Sub} (le : ‖u‖ ≤ R) (x y) :
    |pairing δ u x - pairing δ u y| ≤ size δ / 8 + 4 * R ^ 2 * defect δ x y := by
  have h := pairing_four_points hδ u 0 x y
  have a := size_nonneg hδ
  have b := defect_nonneg hδ x y
  simp only [pairing_zero_left hδ, sub_zero, add_zero, show dist u 0 = ‖u‖ from rfl] at h
  grw [h, le]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, sq_sqrt (by positivity)]
  nlinarith [sq_nonneg (size δ / 8 - 4 * R ^ 2 * defect δ x y)]

theorem sum_le_of_agreesOn {f : V → T.Place → ℝ} (nonneg : ∀ k v, 0 ≤ f k v) (int : ∀ k, Integrable (f k))
    (disj : ∀ {k l v}, f k v ≠ 0 → f l v ≠ 0 → k = l) {h : RealFiltration G.Sub} {F F' : T.Place → RealFiltration G.Sub}
    (agrees : T.AgreesOn (∑ k, f k) h F' ε) (hε : 0 ≤ ε) (hR : 1 ≤ R) (small : 200 * R ^ 4 * ε ≤ 1)
    (near : ∀ k v, f k v ≠ 0 → dist (F v) (F' v) ≤ ε ∧ dist h (F v) ≤ 2 * R) {u : V → RealFiltration G.Sub}
    (hu : ∀ k, ‖u k‖ ≤ R) {Ψ : V → Λ → ℝ} {a : ℝ} (zero : ∀ k, Ψ k 0 = 0)
    (add : ∀ k {δ δ'}, δ ⊓ δ' = 0 → Ψ k (δ + δ') ≤ Ψ k δ + Ψ k δ')
    (le : ∀ k v, f k v ≠ 0 → ∀ δ, 0 ≤ δ → Ψ k δ ≤ a * size δ + |pairing δ (u k) h - pairing δ (u k) (F v)|) :
    ∑ k, Ψ k (T.chart (f k)) ≤ (a + 1 / 4) * ∑ k, size (T.chart (f k)) := by
  classical
  obtain ⟨s, B, apart, most, each⟩ := agrees
  let d k (B : Set T.Place) := T.chart (B.indicator (f k))
  have pos k {B} (m : MeasurableSet B) : 0 ≤ d k B := T.chart.indicator_nonneg (int k) (nonneg k) m
  have total : Integrable (∑ k, f k) := integrable_finset_sum' _ fun k _ => int k
  have sizes {B} (m : MeasurableSet B) : ∑ k, size (d k B) = ∫ v in B, (∑ k, f k) v := by
    simp only [Finset.sum_apply, d, T.chart.size_indicator (int _).integrableOn m]
    exact (integral_finset_sum _ fun k _ => (int k).integrableOn).symm
  have or k B : d k B = 0 ∨ ∃ v ∈ B, f k v ≠ 0 := or_iff_not_imp_right.2 fun n => by
    push Not at n
    simp only [d, show B.indicator (f k) = 0 from funext fun v => indicator_apply_eq_zero.2 (n v), Chart.map_zero]
  have union {B B'} (m : MeasurableSet B) (m' : MeasurableSet B') (e : Disjoint B B') :
      ∑ k, Ψ k (d k (B ∪ B')) ≤ ∑ k, Ψ k (d k B) + ∑ k, Ψ k (d k B') := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    simp only [d, indicator_union_of_disjoint e, T.chart.fun_add ((int k).indicator m) ((int k).indicator m')]
    exact add k (T.chart.inf_eq_zero ((int k).indicator m) ((int k).indicator m')
      (indicator_inf_indicator_eq_zero (nonneg k) (nonneg k) e))
  have any {B} (m : MeasurableSet B) : ∑ k, Ψ k (d k B) ≤ (a + R * (2 * R)) * ∫ v in B, (∑ k, f k) v := by
    rw [← sizes m, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    obtain e | ⟨v, -, ne⟩ := or k B
    · simp [e, zero]
    have := size_nonneg (pos k m)
    grw [le k v ne _ (pos k m), abs_pairing_sub_le_dist (pos k m), hu k, (near k v ne).2, add_mul]
  have r₂ : R ^ 2 * ε ≤ 1 / 200 := by nlinarith [pow_le_pow_right₀ hR (show 2 ≤ 4 by norm_num)]
  have r₁ : R * ε ≤ 1 / 200 := by nlinarith [le_self_pow₀ hR two_ne_zero]
  have ge B : 0 ≤ ∫ v in B, (∑ k, f k) v := integral_nonneg (Finset.sum_nonneg fun k _ => nonneg k)
  have good i (hi : i ∈ s) : ∑ k, Ψ k (d k (B i)) ≤ (a + 1 / 5) * ∫ v in B i, (∑ k, f k) v := by
    obtain ⟨m, -, close, small⟩ := each i hi
    have one k : Ψ k (d k (B i)) ≤ (a + 1 / 7) * size (d k (B i)) + 4 * R ^ 2 * defect (d k (B i)) h (F' i) := by
      obtain e | ⟨v, mem, ne⟩ := or k (B i)
      · simp [e, zero, defect]
      have := size_nonneg (pos k m)
      grw [le k v ne _ (pos k m), abs_sub_le _ (pairing (d k (B i)) (u k) (F' i)), abs_pairing_sub_le_defect (pos k m) (hu k) h,
        abs_pairing_sub_le_dist (pos k m), hu k, dist_triangle_right _ _ (F' v), (close v mem).2, (near k v ne).1]
      nlinarith
    have ap := T.chart.apart (s := .univ) (fun k _ => (int k).indicator m) (fun k _ v => indicator_nonneg (fun v _ => nonneg k v) v)
      fun k _ l _ ne v => by by_contra! n; exact ne (disj (indicator_apply_ne_zero.1 n.1).2 (indicator_apply_ne_zero.1 n.2).2)
    have eq : ∑ k, defect (d k (B i)) h (F' i) = defect (T.chart ((B i).indicator (∑ k, f k))) h (F' i) := by
      rw [Finset.indicator_sum, T.chart.map_sum fun k _ => (int k).indicator m]
      simp only [defect, pairing_sum_depth ap.nonneg ap.disjoint, size_sum, Finset.sum_sub_distrib, Finset.sum_mul, d]
    grw [Finset.sum_le_sum fun k _ => one k, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, eq, small, sizes m]
    nlinarith [ge (B i)]
  have meas {t} (sub : t ⊆ s) : MeasurableSet (⋃ i ∈ t, B i) := Finset.measurableSet_biUnion _ fun i hi => (each i (sub hi)).1
  have all : ∑ k, Ψ k (d k (⋃ i ∈ s, B i)) ≤ (a + 1 / 5) * ∑ i ∈ s, ∫ v in B i, (∑ k, f k) v := by
    refine Finset.induction_on' s (by simp [d, zero]) fun i t hi sub out ih => ?_
    grw [Finset.set_biUnion_insert, union (each i hi).1 (meas sub)
      (disjoint_iUnion₂_right.2 fun j hj => apart hi (sub hj) fun e => out (e ▸ hj)), good i hi, ih, Finset.sum_insert out, mul_add]
  rw [← integral_biUnion_finset s (fun i hi => (each i hi).1) apart fun _ _ => total.integrableOn] at all most
  have m := meas subset_rfl
  have split := union m m.compl disjoint_compl_right
  have whole := sizes .univ
  rw [union_compl_self] at split
  simp only [show ∀ k, d k univ = T.chart (f k) by simp [d], Measure.restrict_univ] at split whole
  grw [split, all, any m.compl, whole]
  rw [← integral_add_compl m total] at most ⊢
  nlinarith [ge (⋃ i ∈ s, B i), ge (⋃ i ∈ s, B i)ᶜ, mul_le_mul_of_nonneg_left most (sq_nonneg R)]

open Registers

variable [Registers G] {A : Type} [Finite A] [Nonempty A]

theorem filt_bary {d : V → Λ} (h : Depth.Apart .univ d) (z : V → G.points.Point A) :
    Point.filt (bary h z) = (totalSize d)⁻¹.toNNReal • barycentre .univ d fun k => Point.filt (z k) := by
  rw [bary, Point.filt_smul, Point.filt_gradient]

theorem norm_bary_le {d : V → Λ} (h : Depth.Apart .univ d) {z : V → G.points.Point A} (hR : 0 ≤ R) (le : ∀ k, ‖z k‖ ≤ R) :
    ‖bary h z‖ ≤ R := by
  have pos k := size_nonneg (h.nonneg k (Finset.mem_univ _))
  have t : 0 ≤ totalSize d := Finset.sum_nonneg fun k _ => pos k
  rw [← Point.norm_filt, filt_bary, EuclideanCone.norm_smul, Real.coe_toNNReal _ (by positivity)]
  refine inv_mul_le_of_le_mul₀ t hR ((norm_barycentre_le h _).trans ?_)
  rw [totalSize, Finset.sum_mul]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (by simpa using le k) (pos k)

theorem isFibre_of_agreesOn (C : Probe T V) {h : Point G A} {F : T.Place → Point G A} {F' : T.Place → RealFiltration G.Sub}
    {B : ℝ} (shallow : T.AgreesOn (∑ k, C.fn k) h.filt F' ε) (deep : T.AgreesOn (∑ k, R ^ 2 • C.fn k) h.filt F' ε)
    (hε : 0 ≤ ε) (hR : 1 ≤ R) (small : 200 * R ^ 4 * ε ≤ 1) (hB : B ≤ R ^ 2) (pos : 0 < totalSize C.depth)
    (height : HtLE h.filt (totalSize C.depth / 4))
    (near : ∀ k v, C.fn k v ≠ 0 → dist (F v).filt (F' v) ≤ ε ∧ dist h.filt (F v).filt ≤ 2 * R) : C.IsFibre B h F := by
  have ge k : 0 ≤ C.depth k := C.apart.nonneg k (Finset.mem_univ _)
  have norm {u : Point G A} (le : ‖u‖ ^ 2 ≤ B) : ‖u.filt‖ ≤ R := le_of_sq_le_sq (by simpa using le.trans hB) (by positivity)
  refine ⟨fun u m hu le => ?_, fun u w e _ hu le => ?_⟩
  · have R₂ : 0 < R ^ 2 := by positivity
    have key := sum_le_of_agreesOn (f := fun k => R ^ 2 • C.fn k) (fun k v => mul_nonneg R₂.le (C.nonneg k v))
      (fun k => (C.integrable k).smul _) (fun a b => C.disjoint (right_ne_zero_of_mul a) (right_ne_zero_of_mul b)) deep hε hR small
      (fun k v ne => near k v (right_ne_zero_of_mul ne)) (fun k => norm (hu k)) (a := -m)
      (Ψ := fun k δ => -pairing δ (Point.filt (u k)) h.filt) (by simp) (fun k _ _ e => by rw [pairing_add_depth e, neg_add])
      fun k v ne δ hδ => by
        have := inner_le_pairing hδ (Point.filt (u k)) (F v).filt
        rw [Point.inner_filt] at this
        nlinarith [le k v (right_ne_zero_of_mul ne), size_nonneg hδ,
          neg_le_abs (pairing δ (Point.filt (u k)) h.filt - pairing δ (Point.filt (u k)) (F v).filt)]
    have swap k : pairing (R ^ 2 • C.depth k) (Point.filt (u k)) h.filt ≤
        R ^ 2 * (pairing (C.depth k) h.filt (Point.filt (u k)) + size (C.depth k) / 2) := by
      have := pairing_swap (smul_nonneg R₂.le (ge k)) h.filt (Point.filt (u k)) (inv_nonneg.2 R₂.le)
      rw [inv_smul_smul₀ R₂.ne', size_smul, Point.norm_filt] at this
      field_simp at this
      nlinarith [(hu k).trans hB, size_nonneg (ge k)]
    have sum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => swap k
    simp only [T.chart.map_smul _ (C.integrable _), size_smul, ← Finset.mul_sum, Finset.sum_neg_distrib,
      Finset.sum_add_distrib, ← Finset.sum_div] at key sum
    have test := (isBarycentre_barycentre C.apart fun k => Point.filt (u k)).le_inner height
    rw [← Point.inner_filt, filt_bary, EuclideanCone.inner_smul_right, Real.coe_toNNReal _ (by positivity), le_inv_mul_iff₀ pos]
    refine le_trans (le_of_mul_le_mul_left ?_ R₂) test
    simp only [totalSize, Probe.depth] at *
    linarith
  · have key := sum_le_of_agreesOn C.nonneg C.integrable C.disjoint shallow hε hR small near (fun k => norm (hu k)) (a := e)
      (Ψ := fun k δ => |pairing δ (Point.filt (u k)) h.filt - pairing δ (Point.filt (u k)) (Point.filt (w k))|) (by simp)
      (fun k _ _ e => by simp only [pairing_add_depth e, add_sub_add_comm, abs_add_le]) fun k v ne δ hδ => by
        have := size_nonneg hδ
        grw [abs_sub_le _ (pairing δ (Point.filt (u k)) (F v).filt), abs_pairing_sub_le_dist hδ _ (F v).filt, Point.norm_filt,
          Point.dist_filt, dist_comm, le k v ne, add_comm]
    refine le_trans (le_of_eq ?_) (((div_le_iff₀ pos).2 key).trans (by linarith))
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    obtain z | p := (ge k).eq_or_lt
    · simp [share, ← z]
    have := size_pos p
    rw [G.pairingAt_pair p, G.pairingAt_pair p, ← sub_div, abs_div, abs_of_pos this, share]
    field_simp

end FontaineMazurTheory.Local.Lattice.Scheme
