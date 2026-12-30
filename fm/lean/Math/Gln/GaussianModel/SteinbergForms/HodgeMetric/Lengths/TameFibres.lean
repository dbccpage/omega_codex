import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.ThinGenericFibre
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.GenericImage
import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.Defs02

noncomputable section

namespace SteinbergForms.Cover
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Filling Lin.Sub Lengths HodgeMetricFramesVote Tame
open SteinbergRankThree (Bop)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Γ P ι : Type} [Group Γ] [Fintype ι] {G : DimGroup} [MulAction G P] {Y : Fibre n K}
  {V : Variety K G P} {pt : Y.Pt → P} {D E : Filling.Divisor n} {T : Y.Toric Γ} {v : V.Var} {φ : Mapped T v} {X : K.Sub ι} {t c ε : ℝ} {U : Set Site}

theorem Lengths.ample_wt (p : 0 < t) : (wt n t).Ample := fun _ => by simpa [wt]

section
variable {K : Lin}
omit [SteinbergRankThree.Datum]

def kerOf (B : ι → K.Sub (Unit ⊕ Unit)) : K.Sub ι := (.pi B ⊓ ker (Mat.snd.comp (.sumFst ι))).map (.pull (·, .inl ()))

theorem kerOf_mem (C : Class K) {B : ι → K.Sub _} (h : ∀ j, C (B j)) : C (kerOf B) := by unfold kerOf; in_class

theorem mem_kerOf (f : ι → K.Map Unit Unit) {x} : x ∈ kerOf (f · |>.graph) ↔ ∑ j, f j (fun _ => x j) = 0 := by
  simp only [kerOf, Lin.Sub.mem_map, Lin.Sub.mem_inf, Lin.Sub.mem_pi, Lin.Map.mem_graph]
  exact ⟨fun ⟨z, ⟨a, b⟩, e⟩ => by simpa [← e, a, funext_iff] using b,
    fun h => ⟨fun p => p.2.elim (fun _ => x p.1) (f p.1 fun _ => x p.1), ⟨by simp, by simpa [funext_iff] using h⟩, by simp⟩⟩

theorem dist_kerOf [Ranked K] (A B : ι → K.Sub _) : dist (kerOf A) (kerOf B) ≤ ∑ j, dist (A j) (B j) := by unfold kerOf; grw [dist_map_le, dist_inf_inf]; simp

end

theorem dist_kerOf_emb {N : SubField K} (σ : PartialFieldEmb N K) (f : ι → Bop K) {B : ι → K.Sub _} (h : ∀ j, N (B j)) :
    dist (rowOf f).ker (σ (kerOf B)) ≤ ∑ j, dist (Bop.val (f j)).graph (σ (B j)) := by
  rw [show σ (kerOf B) = kerOf (σ <| B ·) by simp (disch := (intros; in_class)) [kerOf],
    show (rowOf f).ker = kerOf fun j => (Bop.val (f j)).graph by ext; simp [mem_kerOf]]
  exact dist_kerOf ..

variable (φ) in
theorem Mapped.exists_expr (x : v.field X) (u : U.Countable) (o : On Uᶜ X) (p : 0 < ε) : ∃ (k : ℕ) (N : Fin k → Frame K G P) (ψ : _) (R : K.Sub (_ ⊕ ι)),
    (∀ i, V.Fits (N i) (ψ i)) ∧ (∀ i, Disjoint U (N i).sites) ∧ On Uᶜ R ∧ ∀ y, dist (φ.emb y X) (R.relImage (Frame.block N ψ (φ.pt y))) ≤ ε := by
  obtain ⟨_, h, -⟩ := v.exists_values x (on_univ X)
  obtain ⟨k, N, ψ, R, m, c, d, -⟩ := v.exists_expr_values h p
  obtain ⟨A, a, r, sub⟩ := Site.exists_large ((eventually_on R).and (eventually_all.2 fun i => Site.eventually_subset (N i).countable))
  obtain ⟨B, l, b, o⟩ := On.exists_countable o
  obtain ⟨g, fix, off⟩ := exists_perm_disjoint b a u (Set.subset_compl_iff_disjoint_left.1 l)
  refine ⟨k, fun i => (N i).move g, ψ, perm g R, fun i => ⟨V.move_mem (m i).2.mem g, (m i).2.small, (m i).2.wide⟩, fun i => off.mono_right (Set.image_mono (sub i)),
    On.compl (On.image r g) off, fun y => ?_⟩
  have b := v.field_block (m · |>.1) ψ
  rw [← (φ.emb y).dist_eq x (v.field.relImage (v.const_le c) b), PHom.map_relImage _ (v.const_le c) b, φ.emb_const y c, ← (perm g).dist_eq,
    On.fixed ((φ.emb y).on x o) fix] at d
  simpa [Frame.block, v.field_K, φ.emb_K (φ.generic y), m] using d.le

namespace Framed

@[simps] def kernels (F : Framed Y V pt) : Kernels Y where
  Cell := Cell G
  thin := G.thin
  ν ψ := F.degree * ψ.area
  Z y ψ t := F.Z (wt n t) (pt y) ψ
  pos := Cell.thin_ne_zero.mono fun _ z => mul_pos F.degree_pos (Cell.area_pos.2 z)
  on _ _ _ := F.on ..
  le _ _ _ := F.le ..
  stable _ _ _ _ _ p l a := F.stable a (ample_wt p) (ample_wt (p.trans_le l)) ..
  exc_le p := .of_forall fun _ _ => F.excess_frame_Z_le_degree_mul_area (ample_wt p) ..

theorem exists_diagonal (F : Framed Y V pt) {N} (m : N ∈ V.full.frames) (alg : Algebraic Y pt N) (d : Disjoint Y.sites N.sites) (ample : D.Ample)
    (lt : G.vol (F.width (Divisor.deg D) + N.width) < c * G.vol N.width) : ∀ᶠ ψ : Cell G in G.thin, ∃ χ,
      exc (Y.frame D ⊓ N.space.pow _) (mixed Y pt D N χ) ≤ c * (F.degree * ψ.area) * rk N.space ∧
      ∀ᶠ β in G.thin, ∀ x, mixed Y pt D N χ ≤ Y.frame D ⊓ (N.K x β).pow _ ⊔ F.Z D x ψ ⊓ N.space.pow _ := by
  obtain ⟨δ, p, -, small⟩ := exists_small (fun δ => G.vol (F.width (Divisor.deg D) + N.width) * (1 + δ)) (by simpa using lt)
  have t := ((by fun_prop : Continuous fun w => G.vol (F.width (Divisor.deg D) + N.width + V.bound • w) * (1 + δ)).tendsto 0).comp (Cell.tendsto_peak_thin (G := G))
  obtain ⟨W, w, η, q, thin⟩ := Cell.eventually_thin.1 (Cell.tendsto_star_thin.eventually ((F.thin_fits ample).and ((V.full.thin_fits m).and
    (t.eventually_le_const (u := c * G.vol N.width) (by simpa using small)))))
  filter_upwards [Cell.thin_support (interior_mem_nhds.2 w), Cell.thin_peak_le (w := fun _ => η / 2) fun _ => half_pos q, Cell.thin_ne_zero] with ψ s peak z
  replace z := Cell.area_pos.2 z
  obtain ⟨χ, i, s, low, area⟩ := ψ.exists_outside (subset_interior_iff_mem_nhdsSet.1 s) (lt_min (half_pos q) (mul_pos p z))
  obtain ⟨f, f', vol⟩ := thin χ (Cell.area_pos.1 (z.trans_le (Cell.area_mono i.le))) s fun k => by grw [low, peak k, min_le_left, add_halves]
  refine ⟨χ.star, (F.excess_mixed_mem_volume_interval alg d f f').2.trans ?_, i.inGraphs.mono fun β i x => (F.mixed_le_box alg d f f' (inGraphs_star.2 i) x).trans (sup_comm ..).le⟩
  have := F.degree_pos; have := N.unit_pos
  have := G.vol_pos (((F.width_pos ample).add (N.width_pos · |>.le)).add (smul_nonneg V.bound_pos.le χ.star.peak_nonneg))
  grw [Cell.area_star, area, min_le_right, N.rk_space]
  simp only [Function.comp] at vol
  linear_combination F.degree * N.unit * ψ.area * vol

theorem kernels_over (F : Framed Y V pt) (k : V.Ground) : F.kernels.Over k pt where
  exc_eq p := (F.thin_fits (ample_wt p)).mono fun _ f => .of_forall fun _ => F.excess_frame_Z_eq_degree_mul_area f _
  diagonal {Q} m d ε p := by
    have alg := F.algebraic (k.subset m)
    have t := (by fun_prop : Continuous fun t : ℝ => G.vol (t • F.width 1 + Q.width)).tendsto 0
    filter_upwards [self_mem_nhdsWithin, (t.mono_left nhdsWithin_le_nhds).eventually_lt_const (u := (1 + ε) * G.vol Q.width)
      (by simpa [G.vol_pos Q.width_pos])] with t p l
    exact (F.exists_diagonal ⟨Q, k.subset m, .refl Q⟩ alg d.symm (ample_wt p) (by simpa [wt] using l)).mono fun ψ ⟨χ, a, b⟩ =>
      ⟨_, alg.mixed_le d.symm _ χ, Set.union_comm .. ▸ alg.on_mixed d.symm .., a, b.mono fun _ b => .of_forall fun _ => b _⟩

variable (F : Framed Y V φ.pt) {w : Y.Vertex} (good : w.mean ∈ φ.good) (gen : Tendsto φ.pt w.mean.ae V.generic)
include good gen

theorem thin_excess_range_act_sum_le (u : D.Ample) (u' : E.Ample) {a : ι → Y.Pt → Bop K} (acts : ∀ i, Y.Acts D E (a i)) (x : v.field X) (o : On Y.sitesᶜ X)
    (lt : (w.mean fun y => exc (ev (.of fun i (_ : Unit) => a i) y).range (φ.emb y X)) < c) :
    ∀ᶠ α : Cell G in G.thin, ∀ᶠ y in w.mean.ae, ∀ f : ι → Bop K, (∀ i, (f i).On Y.sitesᶜ) →
      exc (Y.act D E (∑ i, (fun _ => f i) * a i)).range (F.Z E (φ.pt y) α) ≤ (c + rk ((rowOf f).image (φ.emb y X))) * (F.degree * α.area) := by
  replace lt : (Y.gauss.mean fun y => exc (ev (.of fun i (_ : Unit) => a i) y).range (φ.emb y X)) < c := by
    simpa only [exc, Weight.map_sub, (φ.approx x).mean_rk_eq w _ good φ.chow.le,
      ((Approx.range (g := .of fun i (_ : Unit) => a i) fun i _ => (acts i).1).sup (φ.approx x)).mean_rk_eq w _ good φ.chow.le] using lt
  obtain ⟨ε, p, small⟩ := exists_pos_mul_lt (sub_pos.2 lt) 2
  obtain ⟨k, N, ψ, R, fit, d, off, near⟩ := φ.exists_expr x Y.countable o p
  refine (F.thin_excess_column_le u u' acts fit d off (c := c - ε) ?_).mono fun α h => (gen.eventually h).mono fun y h f o =>
    (h f o).trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg F.degree_pos.le α.area_nonneg))
  · grw [Y.gauss.mean.mono fun y => (excess_triangle₄ (ev (.of fun i (_ : Unit) => a i) y).range ..).trans (add_le_add le_rfl ((excess_le_dist₂ ..).trans (near y)))]
    simp only [Weight.map_add, Weight.const, Weight.IsMean.mass_eq]; linarith
  grw [rk_le_rk_add_excess _ ((rowOf f).image (φ.emb y X)), Lin.Map.excess_image_le₄, excess_le_dist₂, dist_comm, near]; linarith

theorem values : F.kernels.Values w {A | ∃ X, v.field X ∧ (φ.emb · X) = A} := fun J _ s t ε p l e => by
  obtain ⟨δ, q, small⟩ := exists_pos_mul_lt e (2 * Fintype.card J + 2)
  refine ⟨δ, q, fun f a h acts rank => ?_⟩
  simp only [Set.mem_ofPred_eq, exists_exists_and_eq_and] at h
  choose off X x o near using h
  obtain ⟨y⟩ := w.mean.nonempty
  replace o j : On Y.sitesᶜ (X j) := (o j y).imp fun _ h => ⟨h.1, h.2.1, fun g f => by
    rw [← dist_eq_zero, ← (φ.emb y).dist_eq (v.field.perm_mem g (x j)) (x j), (φ.emb y).map_perm g (x j), h.2.2 g f, dist_self]⟩
  let k := kerOf (K := K) (ι := J)
  have close : (w.mean fun y => dist (rowOf (f · y)).ker (φ.emb y (k X))) ≤ Fintype.card J * δ := by
    refine (w.mean.mono (g := fun y => ∑ j, dist (Bop.val (f j y)).graph (φ.emb y (X j))) fun y => ?_).trans (by grw [Weight.map_sum, near]; simp)
    exact dist_kerOf_emb _ _ x
  filter_upwards [Cell.thin_ne_zero, F.thin_excess_range_act_sum_le good gen (ample_wt p) (ample_wt (p.trans l)) acts (X := k X) (c := (Fintype.card J + 2) * δ) (kerOf_mem _ x)
    (kerOf_mem _ o) (by
      refine (w.mean.mono (g := fun y => ((∑ j, f j * a j) y).rank + dist (rowOf (f · y)).ker (φ.emb y (k X))) fun y => ?_).trans_lt
        (by rw [Weight.map_add]; exact (add_le_add rank close).trans_lt (by linarith))
      refine (excess_triangle₄ _ (rowOf (f · y)).ker _).trans (add_le_add ?_ (excess_le_dist₂ ..))
      rw [← Lin.Map.rk_image, ← Lin.Map.image_comp]
      exact (congrArg (fun f => rk (Lin.Map.range f)) (by ext; simp)).le)] with α z h
  have ν := mul_pos F.degree_pos (Cell.area_pos.2 z)
  refine (w.mean.mono_ae (g := fun y => ((Fintype.card J + 2) * δ + dist (rowOf (f · y)).ker (φ.emb y (k X))) * (F.degree * α.area))
    (Eventually.mono h fun y h => (h _ (off · y)).trans (by grw [Lin.Map.rk_image, excess_le_dist₂, dist_comm]))).trans ?_
  simp only [Weight.mul_const, Weight.map_add, Weight.const, Weight.IsMean.mass_eq]
  exact mul_le_mul_of_nonneg_right (by linarith) ν.le

end SteinbergForms.Cover.Framed
