import Gln.GaussianModel.SteinbergForms.Frames.ThickPoints.Isotropy

namespace SteinbergForms

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory Cell Function Jets
open scoped Pointwise

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {ε δ η : ℝ} {V : Set G}
  {α β κ E : Cell G} {Y A : Ω.Sub Unit}

theorem plateau_slopes (e : 0 < ε) : ∀ᶠ f : Profile G in SteinbergRankThree.plateau G 1,
    volume.real (tsupport f \ {u | f u = 1}) ≤ ε * (cube f).area ∧ volume.real (tsupport f) < (1 + ε) * (cube f).area := by
  filter_upwards [((SteinbergRankThree.tendsto_share_plateau (G := G) (t := 1)).const_mul (1 + ε)).eventually_const_lt (u := 1) (by simpa)] with f l
  have m : MeasurableSet {u | f u = 1} := (isClosed_eq f.continuous continuous_const).measurableSet
  have a : volume.real {u | f u = 1} ≤ (cube f).area := by
    have k := measureReal_prod_prod (μ := volume) (ν := G.orders) {u | f u = 1} {a | a.Pos ∧ ∀ i, a i < (1 : Width) i}
    rw [measureReal_def G.orders, G.orders_box zero_le_one, G.vol_one, ENNReal.toReal_ofReal zero_le_one, mul_one] at k
    rw [← k]
    exact measureReal_mono (fun _ h => ⟨h.2.1, fun i => (h.2.2 i).trans_eq h.1.symm⟩) (cube f).finite
  rw [← mul_div_assoc, one_lt_div (measureReal_nonneg.lt_of_ne' fun z => by norm_num [z] at l)] at l
  rw [measureReal_sdiff (s₁ := tsupport f) (s₂ := {u | f u = 1}) (fun _ h => subset_tsupport _ (h.trans_ne one_ne_zero)) m f.hasCompactSupport.measure_ne_top]
  constructor <;> nlinarith

theorem exists_bump {K : Set G} (c : IsCompact K) (o : IsOpen V) (s : K ⊆ V) : ∃ f : Profile G, (∀ u ∈ K, f u = 1) ∧ tsupport f ⊆ V ∧ ∀ u, f u ≤ 1 :=
  have ⟨f, a, b, c, d⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen c o s
  ⟨.ofFun f (fun u => (d u).1) f.continuous b, a, c, fun u => (d u).2⟩

theorem Cell.peak_cube_le {f : Profile G} (l : ∀ u, f u ≤ 1) : (cube f).peak ≤ 1 := peak_le zero_le_one fun u _ m i => (m.2 i).le.trans (l u)

theorem plateau_outside (e : 0 < ε) (n : V ∈ 𝓝 1) : ∀ᶠ f : Profile G in SteinbergRankThree.plateau G 1,
    ∃ g : Profile G, (∀ᶠ w in 𝓝 1, ∀ u ∈ tsupport f, g (u * w) = 1) ∧ tsupport g ⊆ V ∧ (cube g).area ≤ (1 + ε) * (cube f).area := by
  filter_upwards [plateau_slopes e, SteinbergRankThree.plateau_support (interior_mem_nhds.2 n)] with f ⟨_, l⟩ s
  obtain ⟨O, a, o, b⟩ := (tsupport f).exists_isOpen_lt_of_lt (μ := volume) _ ((ENNReal.lt_ofReal_iff_toReal_lt f.hasCompactSupport.measure_ne_top).2 l)
  obtain ⟨K, k, i, j⟩ := exists_compact_between f.hasCompactSupport (o.inter isOpen_interior) (Set.subset_inter a s)
  obtain ⟨W, w, h⟩ := compact_open_separated_mul_right f.hasCompactSupport isOpen_interior i
  obtain ⟨g, one, t, le⟩ := exists_bump k (o.inter isOpen_interior) j
  refine ⟨g, mem_of_superset w fun _ x _ y => one _ (interior_subset (h (Set.mul_mem_mul y x))), fun _ m => interior_subset (t m).2, ?_⟩
  grw [area_le, G.vol_mono (peak_nonneg _) (peak_cube_le le), G.vol_one, one_mul]
  exact ENNReal.toReal_le_of_le_ofReal (measureReal_nonneg.trans l.le) ((measure_mono fun _ m => (t (supp_cube_subset _ m)).1).trans b.le)

omit [IsRich Ω] in
theorem Variety.K_inf_eq (S : Variety Ω G P) {T x} (f : S.Fits T α) (g : S.Fits T β) : T.K x (α ⊓ β) = T.K x α ⊔ T.K x β := by
  have := rk_sup_add_inf (T.K x α) (T.K x β)
  rw [← T.K_sup, S.rk_K f, S.rk_K g, S.rk_K (f.sup g)] at this
  exact (eq_of_le_of_rk_le (by simp [T.K_anti]) (by linear_combination S.rk_K (f.mono (inf_le_left (b := β))) x - this - T.unit * area_sup_add_inf α β)).symm

namespace Variety.Var

variable (v : S.Var)

theorem leaves_mix (e : S.IsCell E) (cα : S.IsCell α) (cβ : S.IsCell β) (sβ : β.star.supp ⊆ S.nhd) (sκ : κ.supp ⊆ S.nhd) (i : Margin β α E)
    (h : ∀ u ∈ E.supp, (β.star.about u).supp ⊆ S.nhd ∧ α ⊓ β.star.about u ≤ κ) (a : v.field A) (Y) :
    α.area * β.area * (v.leaves α Y A - v.acts β A A) ≤ κ.area * (E.area * v.leaves E Y A) := by
  obtain ⟨L, l, fE, fβ, fβ', dA, oY⟩ := (v.fresh_mem.and <| (v.fresh_fits e.1).and <| (v.fresh_fits cβ.1).and <| (v.fresh_fits sβ).and <|
    (v.fresh_dom a).and (v.fresh_off Y)).exists
  obtain ⟨R, r, oW⟩ := exists_on (Y ⊓ L.space ⊔ v.jets L E A)
  obtain ⟨T, m, gα, gβ, gβ', gκ, d, dJ, tY, tJ⟩ := (v.fresh_mem.and <| (v.fresh_fits cα.1).and <| (v.fresh_fits cβ.1).and <| (v.fresh_fits sβ).and <|
    (v.fresh_fits sκ).and <| (v.fresh_disjoint (L.countable.union r)).and <| (v.fresh_dom (v.field_jets l fβ dA)).and 
      ((v.fresh_off (Y ⊓ L.space)).and (v.fresh_off (v.jets L E A)))).exists
  obtain ⟨C, -, oC, -, gen, rC⟩ := v.exists_compl_K m gκ (L.countable.union r) d
  replace d := d.mono_right Set.subset_union_left
  have lC : C ≤ T.space := gen ▸ le_sup_right
  have sub {N X : Ω.Sub Unit} (l : X ≤ N) (J) : exc N (X ⊔ J) = exc N J - exc X J := by simp [exc, ← sup_assoc, l]
  have key {T E} {A Y N : Ω.Sub Unit} (m : T ∈ v.frames) (f : S.Fits T E) (a : v.dom T A) (y : On T.sitesᶜ Y) (c : v.const N) (n : On T.sitesᶜ N) (l : Y ≤ N) :
      exc (N ⊓ T.space) (Y ⊓ T.space ⊔ v.jets T E A) = T.unit * E.area * (exc N A - v.acts E Y A) := by
    rw [sub (by gcongr), mul_sub, ← v.excess_jets_eq_acts m f a y, ← v.exc_inf_space_pow_jets_eq m f a c n, pow_unit]
  have top {E} (f : S.Fits L E) {Y} (y : On L.sitesᶜ Y) := top_inf_eq L.space ▸ key l f dA y (Class.top _) (Class.top _) le_top
  have count := key m gα dJ tY (v.const_space l) (On.compl L.on_space d) inf_le_right
  have deep : v.jets L E A ⊓ T.space ≤ v.jets T α (v.jets L β A) := by simpa using (v.vanishes_jets l fE fβ i dA).le_jets m gα dJ.2
  have diag := v.jets_mono m gα (v.dom_K l d β) dJ (by simpa using v.K_le_jets L β A)
  rw [v.jets_K m gα l d gβ fβ] at diag
  have lN : Y ⊓ L.space ⊓ T.space ⊔ v.jets T α (v.jets L β A) ≤ T.space := by simpa using v.jets_le T α (v.jets L β A)
  have lW : (Y ⊓ L.space ⊔ v.jets L E A) ⊓ T.space ≤ Y ⊓ L.space ⊓ T.space ⊔ v.jets T α (v.jets L β A) := by
    have k := T.mark_sup v.pt α tY tJ
    simp only [Frame.mark, pow_unit] at k
    exact le_sup_right.trans (k.le.trans (by clear * - diag deep; order))
  replace deep := (inf_le_inf_right _ (by simpa using v.K_le_jets L E A : L.K v.pt E ≤ v.jets L E A)).trans (deep.trans (le_sup_right (a := Y ⊓ L.space ⊓ T.space)))
  replace diag := diag.trans (le_sup_right (a := Y ⊓ L.space ⊓ T.space))
  generalize Y ⊓ L.space ⊓ T.space ⊔ v.jets T α (v.jets L β A) = N at *
  have span : L.space ⊓ T.space ≤ L.space ⊓ C ⊔ N := by
    have c : On L.sitesᶜ C := On.mono oC (by simp)
    have k := On.compl (T.on_K v.pt α) d.symm
    have x := key l fE (v.dom_K m d.symm β.star) (Class.sup _ c k) (v.const_space m) (On.compl T.on_space d.symm) (by simpa)
    have y := v.le_acts (Y := C ⊔ T.K v.pt α) (c := exc T.space (T.K v.pt β.star)) e (v.field_K m β.star) fun u s => by
      have f : S.Fits T (β.star.about u) := ⟨gα.1, (h u s).1, by simpa using gβ.3⟩
      rw [v.act_K u m, T.K_smul, S.exc_K gβ', ← area_about u, ← S.exc_K f v.pt]
      exact sub_le_sub_right (rk_mono (sup_le (by grw [sup_assoc, ← S.K_inf_eq gα f, (h u s).2, sup_comm, gen]) le_sup_right)) _
    have z := excess_eq_zero₂.1 ((x.trans_le (mul_nonpos_of_nonneg_of_nonpos (mul_pos L.unit_pos e.pos).le (sub_nonpos.2 y))).antisymm (exc_nonneg ..))
    have w := L.mark_sup v.pt E c k
    simp only [Frame.mark, pow_unit] at w
    rw [v.jets_K l fE m d.symm fβ' gβ', Frame.D_star] at z
    calc _ ≤ (L.space ⊓ C ⊔ N ⊔ L.K v.pt E) ⊓ T.space := by clear * - z w diag; order
      _ ≤ _ := by rw [sup_inf_assoc_of_le _ (sup_le (inf_le_of_right_le lC) lN)]; clear * - deep; order
  have upper : exc (L.space ⊓ T.space) N ≤ L.unit * E.area * v.leaves E Y A * (T.unit * κ.area) := by
    rw [leaves, ← top fE oY, ← rC, ← excess_inf_eq_mul_rk₂ (On.inl L.on_space) (On.inr oW) oC, ← Jets.excess_inf_of_le₅ (inf_le_of_right_le lC)]
    grw [span, Jets.excess_sup_self₈, lW]
  have f := v.field.sup a (v.field_K l β)
  have n := v.const_le (v.const_space l)
  have h₁ := v.acts_sup_add_inf cα f n (Y ⊓ L.space) L.space
  have h₂ := v.acts_mul cα a (v.const_space l) (v.field_K l β) oY dA.2 (by simpa using L.on_space) (by simpa using L.on_K ..)
  have h₃ := v.acts_le_add cα dJ.1 (v.field.inf f n) (Y ⊓ L.space) (Y ⊓ L.space)
  have h₄ : exc (L.mark v.pt β A) (v.jets L β A) ≤ L.unit * β.area * v.acts β A A := by
    grw [Frame.mark, excess_sup_le₂, excess_eq_zero₂.2 (v.K_le_jets ..), v.excess_jets_eq_acts l fβ dA dA.2, zero_add]
  have h₅ := v.exc_inf_space_pow_jets_eq l fβ dA (Class.top _) (Class.top _)
  simp only [Frame.mark_eq, pow_unit, top_inf_eq, inf_right_idem, v.acts_const_left cα n (v.const_space l), excess_self₃, S.exc_K fβ] at h₁ h₂ h₃ h₄ h₅
  have := cα.pos; have := T.unit_pos
  refine le_of_mul_le_mul_left ?_ (mul_pos T.unit_pos L.unit_pos)
  rw [leaves]
  linear_combination upper - count + T.unit * α.area * (h₁ + h₂ + h₃ + h₄ - h₅ + v.acts_nonneg α (Y ⊓ L.space ⊔ L.space) (A ⊔ L.K v.pt β ⊔ L.space))

theorem eventually_acts_le_add_of_factors {T : Width} {i} (p : T.Pos) (a : v.field A) (h : ∀ᶠ E in G.rod i (T i), v.acts E Y A ≤ ε)
    (k : ∀ᶠ E in G.rod i.rev (T i.rev), v.acts E A A ≤ δ) (e : 0 < η) : ∀ᶠ E in G.plateau T, v.acts E Y A ≤ ε + δ + η := by
  have vT := G.vol_pos p
  have t := ((by fun_prop : Continuous fun b : ℝ => (G.vol (T + fun _ => b) * (1 + b) ^ 2 - G.vol T) * exc ⊤ A).tendsto' 0 0
    (by simp [← Pi.zero_def])).eventually_le_const (mul_pos vT e)
  obtain ⟨b, ⟨h, k⟩, small, (z : 0 < b)⟩ := (((eventually_bind.1 h).and (eventually_bind.1 k)).and ((t.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  have pos j : Width.Pos (update (fun _ => b) j (T j)) := fun l => by rw [update_apply]; split; exacts [p j, z]
  have q : Width.Pos (T + fun _ => b) := p.add fun _ => z.le
  obtain ⟨V, n, -, inv, mul⟩ := exists_closed_nhds_one_inv_eq_mul_subset S.nhd_mem
  have sub : V ⊆ S.nhd := (Set.subset_mul_left _ (mem_of_mem_nhds n)).trans mul
  rw [eventually_plateau] at h k ⊢
  filter_upwards [k, plateau_outside z n, SteinbergRankThree.plateau_bounds, eventually_plateau.1 ((S.plateau_isCell (pos i.rev)).and (plateau_support n))]
    with f k ⟨g, one, s, area⟩ ⟨_, le⟩ ⟨cβ, sβ⟩
  have := SteinbergRankThree.plateau_neBot (G := G) one_pos
  obtain ⟨f', ⟨h, g', one', s', area'⟩, tiny, ⟨-, le'⟩, cα⟩ := ((h.and (plateau_outside z S.nhd_mem)).and
    ((SteinbergRankThree.plateau_support one).and (SteinbergRankThree.plateau_bounds.and (eventually_plateau.1 (S.plateau_isCell (pos i)))))).exists
  have l : T • cube f ≤ (T + fun _ => b) • cube g := le_scale_cube (fun u m => by simpa using one.self_of_nhds u (supp_cube_subset _ (supp_scale_subset _ _ m))) q
    (by grw [peak_scale p, mul_le_of_le_one_right p.le (peak_cube_le le)]; exact le_add_of_nonneg_right fun _ => z.le)
  replace s := ((supp_scale_subset (T + fun _ => b) _).trans (supp_cube_subset g)).trans s
  have vb := G.vol_pos (w := fun _ => b) fun _ => z
  have af := pos_of_mul_pos_right (area_scale (pos _) _ ▸ cβ.pos) (G.vol_pos (pos _)).le
  have af' := pos_of_mul_pos_right (area_scale (pos _) _ ▸ cα.pos) (G.vol_pos (pos _)).le
  have cE : S.IsCell _ := ⟨s.trans sub, area_pos.1 (((mul_pos vT af).trans_eq (area_scale p _).symm).trans_le (area_mono l))⟩
  replace sβ := (supp_star_eq _).le.trans ((Set.inv_subset_inv.2 sβ).trans inv.le)
  have mem {j f u c} (l : ∀ u, (f : Profile G) u ≤ 1) (m : (u, c) ∈ update (fun _ => b) j (T j) • cube f) : u ∈ tsupport f ∧ ∀ l, c l < update (fun _ => b) j (T j) l :=
    ⟨supp_cube_subset _ (supp_scale_subset _ _ (mem_supp m)), fun i => (((mem_scale_cube (pos j)).1 m).2 i).trans_le (mul_le_of_le_one_right (pos j i).le (l u))⟩
  have main := v.leaves_mix (κ := (fun _ => b : Width) • cube g') cE cα cβ (sβ.trans sub) (((supp_scale_subset ..).trans (supp_cube_subset _)).trans s')
    (fun u w c d x y => (mem_scale_cube q).2 ⟨(Cell.pos x).add (Cell.pos y).le, fun j => (add_lt_add ((mem le x).2 j) ((mem le' y).2 j)).trans_eq <| by
      rw [tiny (mem le' y).1 u (mem le x).1]; clear * -; fin_cases i <;> fin_cases j <;> simp [add_comm]⟩)
    (fun u m => ⟨fun w x => mul (by simpa using Set.mul_mem_mul (sβ ((supp_about_eq ..).le x)) (s m)), le_def.2 fun w c ⟨x, y⟩ => ?_⟩) a Y
  · have mono := v.area_mul_acts_mono cE a l Y
    have eq : G.vol (update (fun _ => b) i (T i)) * G.vol (update (fun _ => b) i.rev (T i.rev)) = G.vol (fun _ => b) * G.vol T := by
      clear * -; fin_cases i <;> simp [DimGroup.vol] <;> ring
    have lo := sub_nonneg.2 (v.acts_le_excess cE a (Class.top _) (le_top (a := Y)))
    replace main := main.trans (mul_le_mul_of_nonneg_right ((area_scale (fun _ => z) _).trans_le (mul_le_mul_of_nonneg_left area' vb.le)) (mul_nonneg cE.pos.le lo))
    rw [area_scale (pos _), area_scale (pos _), mul_mul_mul_comm, eq, mul_mul_mul_comm, mul_assoc, mul_comm (1 + b), ← mul_assoc _ _ (1 + b), mul_assoc _ (1 + b)] at main
    replace main := le_of_mul_le_mul_left main (mul_pos vb af')
    have hi := mul_nonneg cE.pos.le (v.acts_nonneg ((T + fun _ => b) • cube g) Y A)
    simp only [leaves, area_scale q, area_scale p] at main mono hi
    have := G.vol_pos q; have := exc_nonneg ⊤ A
    exact le_of_mul_le_mul_left (by
      linear_combination main + mono + b * hi + (cube f).area * (small + G.vol T * (h + k)) + G.vol (T + fun _ => b) * (1 + b) * exc ⊤ A * area) (mul_pos vT af)
  refine (mem_scale_cube fun _ => z).2 ⟨Cell.pos x, fun j => ?_⟩
  rw [← mul_one w, one'.self_of_nhds w (mem le' x).1, mul_one]
  obtain rfl | n := eq_or_ne j i
  · exact ((mem le (mem_star.1 (mem_about.1 y))).2 j).trans_eq (update_of_ne (by grind) ..)
  · exact ((mem le' x).2 j).trans_eq (update_of_ne n ..)

end Variety.Var

end SteinbergForms
