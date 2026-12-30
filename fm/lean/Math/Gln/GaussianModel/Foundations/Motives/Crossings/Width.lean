import Gln.GaussianModel.Foundations.Motives.Crossings.ProfileOrders

noncomputable section
namespace GaussianFoundations.Crossings
open Filter Topology Rules Square Sheaf GaussianFoundations.Cross Places Graphs MeasureTheory Set Lin.Sub
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {B C : Z → ℝ} {a : ℝ} {j k : ℕ} {v : L.Place} {ι κ : Type} [Finite ι] [Finite κ]

theorem excAt_map {f : Mat ι κ} (i : (ker f : L.Sub ι) = ⊥) (X Y : L.Sub ι) (v a) : excessAtDepth (X.map f) (Y.map f) v a = excessAtDepth X Y v a := by
  refine isClosed_induction_of_bdl X (isClosed_eq (by fun_prop) (by fun_prop)) fun X x => ?_
  refine isClosed_induction_of_bdl Y (isClosed_eq (by fun_prop) (by fun_prop)) fun Y y => ?_
  have r (X : L.Sub ι) : rk (X.map f) = rk X := by simpa [i, rk_bot] using rk_exact f X
  have t (F : L.Sheaf ι) := tail_map_of_neutral f (F := F) (Class.top _) (by simp) (by simp [← sheaf_ker, i]) v a
  have s {X : L.Sub ι} (x : Bdl X) : sheaf (X.map f) = (sheaf X).map f := by
    have le := (sheaf_mono (Bdl.map Bdl.top) (Lin.Sub.map_mono (f := f) (le_top (a := X)))).trans (sheaf_map f (Class.top _)).le
    rw [← inf_eq_right.2 le, ← Lin.Sub.map_inf_comap, sheaf_top, top_inf_eq, ← sheaf_comap _ (Bdl.map x), Lin.Sub.comap_map, i, sup_bot_eq]
  rw [excAt_eq_sub (Bdl.map x) (Bdl.map y), excAt_eq_sub x y, s x, s y, ← Lin.Sub.map_sup, t, exc, ← Lin.Sub.map_sup, r, r, exc]

theorem Clean.of_sheaf {X Y : L.Sub ι} (x : Bdl X) (y : Bdl Y) (e : sheaf (X ⊔ Y) = sheaf X ⊔ sheaf Y) : Clean X Y v := by
  simp [Clean, excAt_eq_sub x y, ← e, tail_sheaf]

variable {c : Curve L Z} [MovingDivisors c] [Graphs c] [GraphBoxes c]

theorem Approx.curve {f} (h : Approx f B) (k) : Tendsto (fun n => c.K k (f n)) atTop (𝓝 (c.K k B)) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => c.dist_K_le (h.1 n) h.2 _) h.3)

theorem excAt_const (f : Frame c) {X} (x : c.C X) (o : On c.σ.sites X) (b : c.square.Fin B) (v a) :
    excessAtDepth (pack f.Φ X) (f.factor.K B) v a = excessAtDepth X (c.K f.k B) v a / f.k := by
  have i := f.indep (f.off (c.on_K f.k B)); have n := c.C.neutral f.const
  exact (excAt_pack f.packing n (c.C.bundle_of_constant x) (f.packing.bundle_of_bundle_pack n i (f.factor.bundle_kernel_of_finite b)) (f.indep (f.off o)) i v a).trans (by simp)

theorem excTo_widen (l : j ≤ k) (b : IsProfile B) (m : mass B < j) (X : L.Sub (Fin k)) :
    excessUpToDepth (X.comap (.widen l)) (c.K j B) v a ≤ excessUpToDepth X (c.K k B) v a := by
  have clean : Clean (c.σ.T k j) (c.K k B) v := by
    obtain ⟨g, x, fin⟩ := exists_approx c.square b
    obtain ⟨f, rfl, -⟩ := Rules.exists_frame c (l.trans_lt' (mod_cast (mass_nonneg b).trans_lt m)) countable_empty
    refine IsClosed.mem_of_tendsto (s := {Y | Clean _ Y v}) (isClosed_le (by fun_prop) (by fun_prop)) (x.curve _)
      ((x.mass.eventually (gt_mem_nhds m)).mono fun n m => ?_)
    have : exc (pack f.Φ _) (pack f.Φ _) ≤ excessAtDepth (pack f.Φ _) _ v 0 := (clean_T f.factor (fin n) m (Nat.cast_le.2 l) v).symm
    have i := f.indep (f.off (c.σ.on_T f.k j)); have i' := f.indep (f.off (c.on_K f.k (g n)))
    rwa [excAt_const f (c.σ.const_T ..) (c.σ.on_T ..) (fin n), exc, ← f.packing.packs.pack_sup i.base i'.base, f.packing.rk_pack (i.sup_left i'),
      f.packing.rk_pack i', ← sub_div, Nat.card_fin, div_le_div_iff_of_pos_right f.pos] at this
  have e (X : L.Sub (Fin k)) : (X.comap (.widen l)).map (.widen l) = X ⊓ c.σ.T k j := by
    rw [← c.σ.map_T l le_rfl, inf_comm, ← Lin.Sub.map_inf_comap]; simp
  refine le_trans (le_of_eq (congrArg (integral _) (funext fun a => ?_))) (clean.symm.excTo_cut X a)
  rw [← e, ← e, excAt_map (le_bot_iff.1 fun x m => funext fun i => by simpa using congrFun (show (Mat.widen l).app x = 0 from m) (i.castLE l)), c.comap_widen_K]

theorem _root_.GaussianFoundations.Curve.Vanishes.excessUpToDepth_kernel_eq_zero (h : c.Vanishes C B v a) (b : IsProfile B) (q : IsProfile C) (m : mass B < j) :
    excessUpToDepth (c.kernel j C) (c.kernel j B) v a = 0 := by
  obtain ⟨f, rfl, e⟩ := c.exists_frame_eq (w := j) (mod_cast (mass_nonneg b).trans_lt m)
  obtain ⟨k, l, l'⟩ := ((eventually_ge_atTop f.k).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (mass (B ⊔ C)))).exists
  have := excTo_widen (c := c) (v := v) (a := a) l b m (c.K k C)
  rw [c.comap_widen_K, (excTo_eq_zero (X := c.K k C)).2 fun x m => by simpa [h x m] using excAt_curve (c := c) (k := k) .zero b q (by simpa) v x] at this
  refine excTo_eq_zero.2 fun x m => (mul_eq_zero.1 ?_).resolve_left f.pos.ne'
  rw [Curve.kernel, Curve.kernel, e, excAt_frame f q b, excTo_eq_zero.1 (this.antisymm (excessUpToDepth_nonneg ..)) x m]

end GaussianFoundations.Crossings
