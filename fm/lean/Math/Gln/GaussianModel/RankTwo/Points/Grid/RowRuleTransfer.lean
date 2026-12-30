import Gln.GaussianModel.RankTwo.Points.Grid.RowBezoutBound
import Gln.GaussianModel.RankTwo.Points.Grid.Existence
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Basic

namespace RankTwoForms.Points.Grid
open GaussianFoundations Maass Planes Filter ValuedField Finset Topology

theorem lenAt_le_add_excess {K : Lin} [Tensor K] [ValuedField K] {α : Type} {s : Finset α} {Θ} {Y : K.Mod Unit} (l : Y ≤ ball 0) (p : 0 ≤ Θ)
    (E E' : α → K.Sub Unit) : lenAt s Θ Y E ≤ lenAt s Θ Y E' + ∑ k ∈ s, Θ * exc (E' k) (E k) := by
  have := ball_le_inf s Θ E; have := ball_le_inf s Θ E'
  refine (len_triangle _ (ball 0 ⊓ s.inf fun k => ball Θ ⊔ sub (E' k)) _).trans (add_le_add (by rw [inf_comm, len_inf_of_le l]; rfl) ?_)
  refine (len_finsetInf_le _ _ _).trans (sum_le_sum fun k m => ?_)
  rw [← lat_sup_sub, ← len_twist_eq_fibreRank _ p]
  refine (len_mono_left (Y := lat (E' k) ⊔ ball Θ) ?_ _).trans ((len_sup_of_le le_sup_left).trans_le (len_mono le_sup_left ?_))
  · grw [inf_le m, inf_comm, sup_inf_assoc_of_le _ (ball_le_ball p), sup_comm]; rfl
  · rw [Hom.map_sup, twist_sub, twist_lat]; exact sup_le_sup_right inf_le_right _

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} {Λ : Planes.Levels W} {a : ℝ} {X V : Samp F.K F.Pt}

theorem ColumnRule.move (h : ColumnRule F Λ X a) (g) : ColumnRule F (Λ.move g) X a := fun N A ⟨_, o, k, le, e⟩ Θ p v q η r D d => by
  have on {Z : F.K.Sub Unit} (h : On (Λ.move g).sitesᶜ Z) : On Λ.sitesᶜ (perm g⁻¹ Z) := by
    convert On.image h g⁻¹; rw [Set.image_compl_eq (Equiv.bijective _)]; simp [Set.image_image]
  have this (M n) : columnLen F Λ M (n := n) (fun z => perm g⁻¹ (A z)) (perm g⁻¹ N) Θ v D = columnLen F (Λ.move g) M A N Θ v D := by
    ext l y x; refine congrArg (M * · : ℝ → ℝ) (.trans ?_ (len_move g⁻¹ ..)); simp [← perm_mul]
  simpa only [this] using h (N := perm g⁻¹ N) (A := fun z => perm g⁻¹ (A z))
    ⟨inferInstance, on o, fun z => on (k z), fun z => by gcongr; exact le z, by simpa⟩ Θ p v q η r D d

theorem ColumnRule.rowBound (h : ColumnRule F (levels W) X a) : F.grids.swap.RowBound X a := rowBound_swap (eventually_map.2 (.of_forall h.move))

theorem rowRule (h : F.grids.RowBound X a) (rank : F.w V.rank = F.w X.rank) {g} (source : perm g V.source = X.source)
    (near : (F.w fun z => dist (X.kernel z) (perm g (V.kernel z))) = 0) : RowRule F (levels W) V a := by
  rintro N A ⟨_, o, k, le, rfl⟩ Θ p η q
  obtain ⟨g', e, e'⟩ := Samp.exists_perm N A
  simp only [e, e', inf_of_le_right (le _), ← perm_mul] at source near; generalize g * g' = g at source near
  obtain ⟨T, c, o', k'⟩ := exists_common_sites N A; obtain ⟨S, s, o'', k''⟩ := exists_common_sites X.source X.kernel
  obtain ⟨Λ, h, d⟩ := ((eventually_grid.1 (h Θ p _ (half_pos q))).and (eventually_disjoint s)).exists
  have := freshPerms_neBot Set.countable_empty
  obtain ⟨u, h, d'⟩ := (eventually_map.1 (h.and (eventually_disjoint (s.union ((c.image g).union Λ.finite.countable))))).exists
  rw [Set.disjoint_union_right, Set.disjoint_union_right] at d'; obtain ⟨d', far, apart⟩ := d'
  obtain ⟨v, vu, vg⟩ := Site.exists_glue₂ (T := (levels W).sitesᶜ ∩ T) (levels W).finite.countable (c.mono Set.inter_subset_right) u g
    (disjoint_compl_right.mono_right Set.inter_subset_left) (far.mono_right (Set.image_mono Set.inter_subset_right))
  have copy (M n l y x) : rowLen F (levels W) M (n := n) A (lat N) Θ l y x = rowLen F ((levels W).move u) M (fun z => perm g (A z)) (lat X.source) Θ l y x := by
    refine congrArg (M * · : ℝ → ℝ) ((len_move v ..).symm.trans ?_)
    simp [On.congr (On.inter o o') vg, fun z => On.congr (On.inter (k z) (k' z)) vg, fun c => On.congr (on_zeros F (levels W) (fun _ => M) c n) vu, source]
  filter_upwards [h, eventually_gt_atTop 0] with M h pos
  filter_upwards [h, eventually_gt_atTop 0, (tendsto_const_div_atTop_nhds_zero_nat (M * (4 * M) : ℝ)).eventually_le_const (half_pos q)] with n h pos' small
  obtain ⟨E⟩ := HasModels.out (F := F) apart.symm pos pos'; have r : Fin n := ⟨0, pos'⟩
  have : (drawMean F fun ω => rowLen F (levels W) M A (lat N) Θ ω.1.1 (ω.rows n r) (ω.cols n)) ≤ drawMean F fun ω =>
      E.grid.rowLen X.kernel (lat X.source) Θ r ω + (η / 2 + M * ∑ c, Θ * dist (X.kernel (ω.pt n r c)) (perm g (A (ω.pt n r c)))) := by
    refine Weight.mono_ae _ ?_ ((Bdd.const _).mul (bdd_lenAt (lat_le_ball _) p _)) (((Bdd.const _).mul ?_).add (by fun_prop))
    swap; simp only [Component.Grid.van, Component.Cone.van, inf_singleton]; exact bdd_lenAt (lat_le_ball _) p _
    filter_upwards [E.ae_row (A := X.kernel) r p (lat_le_ball X.source) (by sites) (by sites)] with ω h
    have top : (((levels W).move u).frame M).polys Unit 1 = ⊤ := Acts.polys_eq_top _ (by simp)
    rw [copy, rowLen, ← Grid.lenAt]; simp only [zeros, Acts.kernel, top, top_inf_eq]
    grw [lenAt_le_add_excess (lat_le_ball _) p _ fun c => F.explicit (((levels W).move u).frame M) Unit (n : ℝ)⁻¹ (fun i => (ω.pt n r c i).2) ⊔ X.kernel (ω.pt n r c)]
    rw [mul_add, ← add_assoc]; refine add_le_add (by linarith [(abs_le.1 h).1]) ?_
    gcongr _ * ∑ c, _ * ?_; exact (excess_sup_sup ..).trans (by simpa [Far.explicit] using excess_le_dist₂ ..)
  rw [drawMean_apply F fun l y => rowLen F (levels W) M A (lat N) Θ l (y r)] at this
  simp only [fun l => F.slope.pow_eval (fun y => F.slope.pow n (rowLen F (levels W) M A (lat N) Θ l y)) r, Weight.map_add, Weight.const_mul, Weight.map_sum,
    drawMean_pt F r _ fun z => dist (X.kernel z) (perm g (A z)), near, Weight.const, Weight.IsMean.mass_eq, mul_zero, sum_const_zero] at this
  rw [rank]; linarith [h E r]

end RankTwoForms.Points.Grid
