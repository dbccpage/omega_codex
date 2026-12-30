import Gln.GaussianModel.SteinbergForms.Frames.Shadows.Actions

noncomputable section

namespace SteinbergForms.Variety.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory Jets Cell

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {ι κ : Type} [Finite ι] [Finite κ]
  {S : Variety Ω G P} (v : S.Var) {T T' : Frame Ω G P} {E E' α ψ : Cell G} {A B X Y Z : Ω.Sub ι} {N C Q : Ω.Sub Unit} {R : Set Site} {ε σ τ : ℝ}

theorem le_excess_jets (m : T ∈ v.frames) (e : S.Fits T E) (z : v.Spans T Z B) (y : On T.sitesᶜ Y) {c : ℝ} (h : ∀ u ∈ E.supp, c ≤ exc Y (v.act u B)) :
    T.unit * E.area * c ≤ exc (Y ⊓ T.space.pow ι) (v.jets T E B) := by
  rw [v.jets_of_spans m e z, excess_sup_eq_sub₄, z.excess_eq_of_spans m e]
  refine le_of_small (f := fun ε => T.unit * E.area * (c + rk B - 2 * ε)) (g := fun _ => exc (Y ⊓ T.space.pow ι ⊔ Z) ((T.K v.pt E).pow ι)) fun ε p => ?_
  obtain ⟨B', b, near, s⟩ := z.layers p
  have a : v.field B := z.dom.1
  refine thin_layer_induction (Cell.zero_le E) (p := fun E => T.unit * E.area * (c + rk B - 2 * ε) ≤ exc (Y ⊓ T.space.pow ι ⊔ Z) ((T.K v.pt E).pow ι))
    (by simp) ?_
  filter_upwards [s, Cell.thin_support (Metric.tendsto_nhds.1 ((v.act.continuous a).tendsto 1) ε p)] with α s w D D' u _ le l sub ih
  obtain rfl | lt := le.eq_or_lt
  · exact ih
  obtain ⟨g, n, n'⟩ : ∃ g ∈ α.supp, g * u ∈ E.supp := by
    obtain ⟨⟨g, b⟩, i, o⟩ := SetLike.exists_of_lt lt
    obtain ⟨δ, d, j⟩ := exists_add_mem i
    exact ⟨g * u⁻¹, mem_supp (mem_about.1 (sub ((Cell.mem_sub (b := fun _ => δ)).2 ⟨fun _ => d, b, Cell.pos i, o, j⟩))), by simpa using mem_supp (l i)⟩
  have low : c + rk B - 2 * ε ≤ rk (Y ⊔ v.act u B') := by
    have h := h (g * u) n'
    have w : dist (v.act g B) (v.act 1 B) < ε := w n
    have r := rk_le_rk_add_excess (Y ⊔ v.act (g * u) B) (Y ⊔ v.act u B')
    rw [v.act.one_apply a] at w
    rw [exc, PartialRankEmbedding.rk_eq _ a] at h
    have x : exc (v.act (g * u) B) (v.act u B') ≤ ε + ε := by
      grw [v.act.mul_apply g u a, (v.act u).exc_apply_apply (v.act.mem g a) b.1, excess_triangle₄ _ B, near, excess_le_dist₂, w]
    grw [excess_sup_sup, excess_self₃, x] at r
    linarith
  have k := T.K_anti v.pt le
  have k' := Lin.Sub.pow_mono (κ := ι) k
  have o : On T.sitesᶜ (v.act u B') := (v.dom_act b u).2
  replace s : (Y ⊔ v.act u B') ⊓ (T.K v.pt D).pow ι ≤ Y ⊓ T.space.pow ι ⊔ Z ⊔ (T.K v.pt D').pow ι := by
    grw [sup_inf_pow (Frame.off_indep_K _ _ y) (Frame.off_indep_K _ _ o), s u D _ (e.mono l) sub, T.K_pow_le _ D, sup_assoc]
  have r := rk_mono (le_inf (sup_le le_sup_right s) (sup_le k' inf_le_right))
  rw [rk_layer_pow (Frame.off_indep_K _ _ (Class.sup _ y o)) (Frame.off_indep_K _ _ (Class.sup _ y o)) k, ← excess_of_ge₂ k] at r
  grw [← low, S.excess_kernel_kernel (e.mono l) _ le, ← rk_pow] at r
  · have s := rk_sup_add_inf (Y ⊓ T.space.pow ι ⊔ Z ⊔ (T.K v.pt D').pow ι) ((T.K v.pt D).pow ι)
    rw [sup_assoc _ _ ((T.K v.pt D).pow ι), sup_eq_right.2 k'] at s
    rw [exc] at ih ⊢; linarith
  · exact exc_nonneg ..

theorem area_mul_acts_eq (m : T ∈ v.frames) (f : S.Fits T E) (a : v.dom T A) (y : On T.sitesᶜ Y) (l : E' ≤ E) :
    T.unit * (E.area * v.acts E Y A) = T.unit * (E'.area * v.acts E' Y A) + exc (Y ⊓ T.space.pow ι ⊓ v.jets T E' A) (v.jets T E A) := by
  rw [← mul_assoc, ← mul_assoc, ← v.excess_jets_eq_acts m f a y, ← v.excess_jets_eq_acts m (f.mono l) a y, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_assoc _ (v.jets ..),
    inf_eq_right.2 (le_sup_left.trans (v.jets_of_le m f a l).ge)]
  ring

section
variable (e : S.IsCell E) (a : v.field A)
include e a

theorem exists_frame_acts (Y : Ω.Sub κ) : ∃ T ∈ v.frames, S.Fits T E ∧ v.dom T A ∧ On T.sitesᶜ Y :=
  (v.fresh_mem.and <| (v.fresh_fits e.1).and <| (v.fresh_dom a).and (v.fresh_off Y)).exists

theorem acts_act {g : G} (s : (E.about g).supp ⊆ S.nhd) (y : v.field Y) : v.acts (E.about g) (v.act g Y) A = v.acts E Y A := by
  refine (eventually_const (f := v.fresh)).1 ?_
  filter_upwards [v.fresh_mem, v.fresh_fits e.1, v.fresh_fits s, v.fresh_dom a, v.fresh_dom y] with T m f f' a o
  have n : v.const (T.space.pow ι) := Class.pow _ (v.const_space m)
  rw [v.acts_eq m f a o.2, v.acts_eq m f' a (v.dom_act o g).2, ← (v.act g).exc_apply_apply (Class.inf _ y (v.const_le n)) (v.field_jets m f a), v.act_jets m f a f',
    PHom.map_inf _ y (v.const_le n), v.act_const g n, Cell.area_about]

theorem area_mul_acts_mono (l : E' ≤ E) (Y) : E'.area * v.acts E' Y A ≤ E.area * v.acts E Y A := by
  obtain ⟨T, m, f, a, y⟩ := v.exists_frame_acts e a Y
  exact le_of_mul_le_mul_left (by simp [v.area_mul_acts_eq m f a y l]) T.unit_pos

theorem area_mul_acts_layer (l : E' ≤ E) (y : Y ≤ Z) :
    E.area * v.acts E Y A - E'.area * v.acts E' Y A ≤ E.area * v.acts E Z A - E'.area * v.acts E' Z A := by
  refine (eventually_const (f := v.fresh)).1 ?_
  filter_upwards [v.fresh_mem, v.fresh_fits e.1, v.fresh_dom a, v.fresh_off Y, v.fresh_off Z] with T m f a oY oZ
  refine le_of_mul_le_mul_left ?_ T.unit_pos
  grw [mul_sub, mul_sub, v.area_mul_acts_eq m f a oY l, v.area_mul_acts_eq m f a oZ l, add_sub_cancel_left, add_sub_cancel_left, y]

theorem area_mul_acts_le (l : E' ≤ E) (c : v.const Z) (y : Y ≤ Z) :
    E.area * v.acts E Y A ≤ E'.area * v.acts E' Y A + (E.area - E'.area) * exc Z A := by
  obtain rfl | z := eq_or_ne E' 0
  · simpa [e.pos] using v.acts_le_excess e a c y
  have h := v.area_mul_acts_layer e a l y
  rw [v.acts_const_left e a c, v.acts_const_left (e.mono l z) a c] at h; linarith

theorem le_acts {c : ℝ} (h : ∀ u ∈ E.supp, c ≤ exc Y (v.act u A)) : c ≤ v.acts E Y A := by
  obtain ⟨T, m, f, a, y⟩ := v.exists_frame_acts e a Y
  refine v.dom_induction m (p := fun {ι} _ A => ∀ (Y : Ω.Sub ι) c, On T.sitesᶜ Y → (∀ u ∈ E.supp, c ≤ exc Y (v.act u A)) → c ≤ v.acts E Y A) a
    (fun Z B z Y c y h => ?_) (fun g B b ih Y c y h => ?_) (fun B b t ih Y c y h => ?_) Y c y h
  · exact le_of_mul_le_mul_left (v.excess_jets_eq_acts m f z.dom y ▸ v.le_excess_jets m f z y h) (mul_pos T.unit_pos e.pos)
  · exact v.acts_comap e b.1 g Y ▸ ih _ c (Class.map _ y) fun u p => by simpa only [PHom.map_comap _ g b.1, excess_comap_eq] using h u p
  · refine le_of_small (f := fun ε => c - 2 * ε) (g := fun _ => v.acts E Y A) fun ε p => ?_
    obtain ⟨n, d⟩ := (Metric.tendsto_nhds.1 t ε p).exists
    have k := ih n Y (c - ε) y fun u q => by grw [h u q, excess_triangle₄ _ (v.act u (B n)), (v.act u).exc_apply_apply (b n).1 a.1, excess_le_dist₂ (B n), d, add_sub_cancel_right]
    grw [v.acts_le_add e (b n).1 a.1 Y Y, excess_self₃, excess_le_dist₂, dist_comm, d] at k; linarith

theorem coacts_le_of_margin (e' : S.IsCell E') (f : S.IsCell α) (f' : α.star.supp ⊆ S.nhd) (i : Margin α.star E E') (y : v.field Y)
    (z : v.const Z) (l : Y ≤ Z) {c : ℝ} (h : ∀ u ∈ E'.supp, c ≤ v.acts α (v.act u⁻¹ Y) A) :
    E.area * (exc Z A - v.acts E Y A) ≤ E'.area * (exc Z A - c) := by
  have w := v.fresh_mem.and <| (v.fresh_fits f.1).and <| (v.fresh_fits f').and <| (v.fresh_dom a).and <| (v.fresh_dom y).and (v.fresh_off Z)
  obtain ⟨T, fE, m, f₁, f₂, dA, oY, oZ⟩ := ((v.fresh_fits e.1).and w).exists
  obtain ⟨T', gE, d, m', g₁, g₂, dA', oY', oZ'⟩ := ((v.fresh_fits e'.1).and <| (v.fresh_disjoint T.countable).and w).exists
  have j := v.dom_jets m f₁ dA d dA'.2
  have n : v.const (T.space.pow ι) := Class.pow _ (v.const_space m)
  have t : On T'.sitesᶜ (T.space.pow ι) := Class.pow _ (On.compl T.on_space d)
  have low : T.unit * α.area * c ≤ v.acts E' (Y ⊓ T.space.pow ι) (v.jets T α A) := v.le_acts e' j.1 fun u p => by
    rw [← (v.act u⁻¹).exc_apply_apply (Class.inf _ y (v.const_le n)) (v.act.mem u j.1), v.act.inv_apply_apply u j.1, PHom.map_inf _ y (v.const_le n), v.act_const _ n,
      v.excess_jets_eq_acts m f₁ dA (v.dom_act oY _).2]
    exact mul_le_mul_of_nonneg_left (h u p) (mul_pos T.unit_pos f.pos).le
  have k : exc (Z ⊓ T'.space.pow ι ⊓ T.space.pow ι) (Y ⊓ T'.space.pow ι ⊓ T.space.pow ι ⊔ v.jets T E (A ⊔ (T'.K v.pt α.star).pow ι)) ≤
      exc (Z ⊓ T.space.pow ι ⊓ T'.space.pow ι) (Y ⊓ T.space.pow ι ⊓ T'.space.pow ι ⊔ v.jets T' E' (v.jets T α A)) := by
    grw [← v.jets_jets_le m m' dA dA'.2 ⟨⟨fE, f₁, f₂⟩, ⟨gE, g₁, g₂⟩, i, d⟩, ← sup_inf_assoc_of_le _ inf_le_right, excess_inf_of_le₅ inf_le_right,
      inf_right_comm Z, inf_right_comm Y]
  simp only [excess_sup_eq_sub₄, sup_eq_left.2 (inf_le_inf_right _ (inf_le_inf_right _ l))] at k
  rw [v.exc_jets_sup_pow_eq_mul_area m m' fE g₂ d.symm dA dA'.2 oZ oZ', v.exc_jets_sup_pow_eq_mul_area m m' fE g₂ d.symm dA dA'.2 oY.2 oY'.2, v.excess_jets_eq_acts m fE dA oZ,
    v.excess_jets_eq_acts m fE dA oY.2, v.excess_jets_eq_acts m' gE j (Class.inf _ oZ' t), v.excess_jets_eq_acts m' gE j (Class.inf _ oY'.2 t),
    v.acts_const_left e a z, v.acts_const_left e' j.1 (Class.inf _ z n), v.exc_inf_space_pow_jets_eq m f₁ dA z oZ, α.area_star] at k
  refine le_of_mul_le_mul_left ?_ (mul_pos (mul_pos T.unit_pos T'.unit_pos) f.pos)
  linarith [mul_le_mul_of_nonneg_left low (mul_pos T'.unit_pos e'.pos).le]

end

theorem area_mul_acts_add (e : E.supp ⊆ S.nhd) (e' : E'.supp ⊆ S.nhd) (d : Disjoint E E') (a : v.field A) (Y) :
    (E ⊔ E').area * v.acts (E ⊔ E') Y A = E.area * v.acts E Y A + E'.area * v.acts E' Y A := by
  refine (eventually_const (f := v.fresh)).1 ?_
  filter_upwards [v.fresh_mem, v.fresh_fits e, v.fresh_fits e', v.fresh_dom a, v.fresh_off Y] with T m f f' a y
  have g := f.sup f'
  have r := Cell.area_sup d
  have top : T.K v.pt E ⊔ T.K v.pt E' = T.space := eq_of_le_of_rk_le (by simp) <| by
    have h := rk_sup_add_inf (T.K v.pt E) (T.K v.pt E')
    rw [← T.K_sup, S.rk_K f, S.rk_K f', S.rk_K g, r] at h; linarith [T.rk_space]
  have sup {Y : Ω.Sub ι} (y : On T.sitesᶜ Y) : Y ⊓ v.jets T E A ⊔ Y ⊓ v.jets T E' A = Y ⊓ T.space.pow ι :=
    le_antisymm (by grw [v.jets_le, v.jets_le, sup_idem]) (by
      grw [← top, inf_pow_sup (Frame.off_indep_K _ _ y) (Frame.off_indep_K _ _ y), v.K_le_jets T E A, v.K_le_jets T E' A])
  have inf : v.jets T (E ⊔ E') A = v.jets T E A ⊓ v.jets T E' A :=
    eq_of_le_of_rk_le (le_inf (le_sup_left.trans (v.jets_of_le m g a le_sup_left).ge) (le_sup_left.trans (v.jets_of_le m g a le_sup_right).ge)) <| by
      have h := rk_sup_add_inf (v.jets T E A) (v.jets T E' A)
      have t := sup (Class.top _)
      simp only [top_inf_eq] at t
      simp only [t, v.rk_jets m f a, v.rk_jets m f' a, v.rk_jets m g a, rk_pow, S.rk_K f, S.rk_K f', S.rk_K g, r, T.rk_space] at h ⊢; linarith
  refine mul_left_cancel₀ T.unit_pos.ne' ?_
  simp only [mul_add, ← mul_assoc]
  simp only [← v.excess_jets_eq_acts m f a y, ← v.excess_jets_eq_acts m f' a y, ← v.excess_jets_eq_acts m g a y, excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 (v.jets_le T _ A)]
  rw [inf, inf_inf_distrib_left, ← sup y]
  linarith [rk_sup_add_inf (Y ⊓ v.jets T E A) (Y ⊓ v.jets T E' A)]

theorem area_mul_acts_sum {I : Type*} {s : Finset I} {E : I → Cell G} (e : ∀ i ∈ s, (E i).supp ⊆ S.nhd) (d : (s : Set I).PairwiseDisjoint E)
    (a : v.field A) (Y) : (s.sup E).area * v.acts (s.sup E) Y A = ∑ i ∈ s, (E i).area * v.acts (E i) Y A := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s n ih =>
    have e' (j) (h : j ∈ s) := e j (Finset.mem_cons_of_mem h)
    rw [Finset.sup_cons, Finset.sum_cons, ← ih e' (d.subset (by simp)), v.area_mul_acts_add (e i (by simp)) _ _ a]
    · exact Finset.sup_induction (p := fun E : Cell G => E.supp ⊆ S.nhd) (by simp) (fun _ p _ q => supp_sup_eq .. ▸ Set.union_subset p q) e'
    · exact Finset.disjoint_sup_right.2 fun j h => d (by simp) (by simp [h]) (by grind)

theorem tendsto_acts_thin (a : v.field A) : Tendsto (v.acts · A A) G.thin (𝓝 0) := by
  obtain ⟨T, m, d⟩ := (v.fresh_mem.and (v.fresh_dom a)).exists
  refine Metric.tendsto_nhds.2 fun ε p => ?_
  filter_upwards [v.thin_dist_jets m d (mul_pos T.unit_pos p), S.thin_fits (v.subset m), Cell.thin_ne_zero] with α h f z
  rw [v.dist_jets_mark m f d] at h
  rw [Real.dist_0_eq_abs, abs_of_nonneg (v.acts_nonneg ..)]
  nlinarith [mul_pos T.unit_pos (Cell.area_pos.2 z)]

variable {v} in
theorem Vanishes.acts_eq_zero (h : v.Vanishes E Y A) (e : S.IsCell E) : v.acts E Y A = 0 := by
  obtain ⟨T, m, f, a, y⟩ := v.exists_frame_acts e h.1 Y
  rw [v.acts_eq m f a y, excess_eq_zero₂.2 (h.le_jets m f a.2), zero_div]

end SteinbergForms.Variety.Var
