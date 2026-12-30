import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.FormulaToSplitting

noncomputable section
namespace SteinbergForms.Cycle.Split
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset
open Minors.Modules (hang on_hang on_D le_hang)
seal Finset.inf Finset.sup

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P ι : Type} [MulAction G P] [Fintype ι] {ε v : ℝ} {U R : Set Site}
  {S : Variety Ω G P} {F : S.Ground} {Y : Sheaf Ω G P ι} {M N : Tuple Ω G P ι} {A : Cell G} {s : Finset P} {Z T : Frame Ω G P}
set_option linter.unusedSectionVars false

variable (Ω P) in
theorem exists_shape {p : Cell G → Prop} (h : ∀ᶠ A in G.thin, p A) :
    ∃ A, p A ∧ ∀ᶠ α in G.thin, ∀ T Z : Frame Ω G P, T.space ⊓ Z.space ⊓ ⨅ x, T.box Z x A A ≤ T.D Z α := by
  obtain ⟨A, h, a, one⟩ := exists_centre h
  refine ⟨A, h, ?_⟩
  obtain ⟨W, n, div⟩ := exists_nhds_split_inv ((A.isOpen.preimage (Continuous.prodMk_left a)).mem_nhds one)
  filter_upwards [Cell.thin_le_cell one, Cell.thin_support (inv_mem_nhds_one G n), Cell.thin_peak_le (Cell.pos one)] with α le supp peak T Z
  refine Frame.le_D.2 ⟨inf_le_left, fun x B C i => ?_⟩
  obtain rfl | ⟨u, b, m⟩ := (eq_or_ne B 0).imp_right Cell.ne_zero.1; · exact inf_le_left.trans (Frame.box_zero_left ..).ge
  obtain rfl | ⟨w, c, k⟩ := (eq_or_ne C 0).imp_right Cell.ne_zero.1; · exact inf_le_left.trans (Frame.box_zero_right ..).ge
  refine inf_le_of_right_le (iInf_le_of_le (u • x) ((Frame.box_smul ..).trans_le (Frame.box_anti _ _ _ (fun ⟨g, e⟩ l => ?_) fun ⟨g, e⟩ l => ?_)))
  · have := div _ (supp (Cell.mem_supp (i _ _ _ _ l k))) _ (supp (Cell.mem_supp (i _ _ _ _ m k)))
    simpa using Cell.mem_of_le (ψ := A) (u := g * u⁻¹) (by simpa [div_eq_mul_inv, mul_assoc] using this) (Cell.pos l)
      ((le_add_of_nonneg_right (Cell.pos k).le).trans ((Cell.le_peak (i _ _ _ _ l k)).trans peak))
  · simpa using Cell.mem_of_le (le (i _ _ _ _ m l)) (Cell.pos l) (le_add_of_nonneg_left (Cell.pos m).le)

theorem exists_countable (h : Y.LiesOn U) : ∃ V ⊆ U, V.Countable ∧ Y.LiesOn V := have ⟨V, c, l⟩ := Y.exists_liesOn
  ⟨U ∩ V, by simp, c.mono (by simp), fun i => Set.subset_inter (h.frame i) (l.frame i), On.inter h.rel l.rel⟩

variable (A s Z T) in
def boxes : Ω.Sub Unit := Z.space ⊓ s.inf fun x => Z.K x A ⊔ T.K x A

theorem on_boxes (z : Z.sites ⊆ U) (t : T.sites ⊆ U) : On U (boxes A s Z T) :=
  Class.inf _ (On.mono Z.on_space z) (Class.finsetInf _ fun _ _ => Class.sup _ (On.mono (Z.on_K ..) z) (On.mono (T.on_K ..) t))

theorem excess_boxes_le {f : Ω.Map Unit Unit} {X} (K : P → Ω.Sub Unit) (o : On Z.sitesᶜ f.graph) (l : X ≤ Z.space ⊓ s.inf fun x => Z.K x A ⊔ K x)
    (h : ∀ x, exc (f.image (K x)) (T.K x A) ≤ ε) : exc (f.image X) (boxes A s Z T) ≤ #s * ε := by
  have key (x) : exc (f.image (Z.K x A ⊔ K x)) (Z.K x A ⊔ T.K x A) ≤ ε := by
    grw [f.image_sup, excess_sup_sup, excess_eq_zero₂.2 (image_le_self (On.indep_compl (Z.on_K ..) o).symm), h, zero_add]
  refine ((Nearly.sum s fun x _ => nearly_image (key x)).le (by simp)).excess_image_le_of_nearly fun y m p => ?_
  exact ⟨apply_mem (On.indep_compl Z.on_space o).symm (l m).1, mem_finsetInf.2 fun x k => p x k (mem_finsetInf.1 (l m).2 x k)⟩

set_option maxHeartbeats 400000 in
theorem formula_of_splitting {χ E : ι → Cell G} (t : Y.Splitting F v ε {A}) (ov : Y.IsOver F) (u : U.Countable) (lies : Y.LiesOn U) (d : Disjoint U t.sites)
    (o : t.LiesOn M.sitesᶜ) (off : Disjoint M.sites U) (fit : ∀ i, S.Fits (t.M.frame i) A ∧ S.Fits (t.M'.frame i) A)
    (h : ∀ i, (Y.cell i).Margin A (E i) ∧ InGraphs (χ i) A (E i)) :
    Formula F.const M.sites Y.space ({ Y with cell := χ }.null M id 1) (t.C' ⊓ t.M'.space) (Y.space ⊓ Y.rel ⊔ hang t.M' Y.toTuple Y.cell)
      (univ.sup fun i => boxes A s (M.frame i) (t.M'.frame i)) ((Y.unit + Fintype.card ι * (#s * (2 * Y.unit + 1))) * (ε * (rk t.C' * t.M'.unit))) := by
  obtain ⟨sub, oc, -, oφ⟩ := t.lies
  obtain ⟨e, ze, into, fix, ker, null⟩ := exists_onto_null ov t.within.1.mem u lies (by sites) M.countable (by sites [o.M])
  obtain ⟨π, zπ, mem, same⟩ := (roomy_zone F.rich (not_countable_compl ((u.union t.M.countable).union M.countable))).exists_proj ⟨t.const.1, by sites [o.C]⟩
  obtain ⟨σ, zσ, range, -, sect⟩ := (roomy_zone F.rich (not_countable_compl (u.union M.countable))).exists_section (f := t.φ) ⟨t.const.2.2.1, by sites [o.φ]⟩
    ⟨Class.inf _ t.const.1 (t.M.const_space t.within.1.mem), by sites [o.C, o.M, t.M.on_space]⟩ (Class.bot _)
  let g := (t.φ - t.p) * π * e
  have zg : (zone F.const M.sitesᶜ).HasMap g := .comp (.comp (.sub ⟨t.const.2.2.1, o.φ⟩ ⟨t.const.2.2.2, o.p⟩) (zπ.mono (zone_mono (by simp)))) ze
  have keep {X y} (o : On (U ∪ t.M.sites) X) := apply_mem (x := y) (On.indep_compl (On.inl o) zπ.2).symm
  have top (y) := keep (Class.inf _ (On.inl lies.space) (On.inr t.M.on_space)) (into y)
  have kill {X B} (l : X ≤ Y.space ⊓ Y.rel ⊔ hang t.M Y.toTuple Y.cell) : exc (g.image X) B ≤ ε * (Y.unit * (rk t.C' * t.M'.unit)) :=
    ((nearly_image ((excess_le_rk₂ _ B).trans t.fixes)).comp (π * e)).excess_image_le_of_nearly fun y m p => p ⟨mem _, keep (lies.null ..) (null y (l m))⟩
  have kernel (i x) : exc (g.image ((t.M.frame i).K x A)) ((t.M'.frame i).K x A) ≤ _ :=
    (((nearly_image (t.local_φ i x A (by simp) (fit i).1 (fit i).2)).and (nearly_image (t.local_p i x A (by simp) (fit i).1 (fit i).2))).comp (π * e)).excess_image_le_of_nearly
      fun y m ⟨p, q⟩ => have k := keep (On.inr (On.mono (Frame.on_K ..) (t.M.subset_sites i))) (ker i x A y m)
        sub_mem (p ⟨⟨mem _, (top y).2⟩, k⟩) (q ⟨⟨⟨mem _, (top y).2⟩, (top y).1⟩, k⟩)
  have main : exc (g.image ({ Y with cell := χ }.null M id 1 ⊓ t.M.space)) (univ.sup fun i => boxes A s (M.frame i) (t.M'.frame i)) ≤
      (Y.unit + Fintype.card ι * (#s * (2 * Y.unit + 1))) * (ε * (rk t.C' * t.M'.unit)) := by
    have ind {X} (h : On (U ∪ M.sites) X) : Indep (Y.space ⊓ M.space ⊓ X) t.M.space := by sites [lies.space, M.on_space, t.M.on_space, o.M]
    have k (i) := ind (on_D (ψ := χ i) (le_sup_of_le_right (M.subset_sites i)) (le_sup_of_le_left (lies.frame i)))
    rw [Sheaf.null_id, Indep.sup_inf (ind (On.inl lies.rel)) ((Apart _).finsetSup fun i _ => k i), finsetSup_inf k, g.image_sup]
    have box (i x) : exc (g.image (hang t.M Y.toTuple Y.cell ⊔ (t.M.frame i).K x A)) ((t.M'.frame i).K x A) ≤ (2 * Y.unit + 1) * (ε * (rk t.C' * t.M'.unit)) := by
      grw [g.image_sup, excess_sup_le₂, kill le_sup_right, kernel]; linarith
    rw [add_mul, mul_left_comm Y.unit, mul_assoc (Nat.cast _), mul_assoc (Nat.cast _)]
    refine (excess_sup_le₂ ..).trans (add_le_add (kill fun y h => inl ⟨h.1.1.1, h.1.2⟩) (quotRank_image_sup_le fun i =>
      excess_boxes_le _ (On.mono zg.2 (Set.compl_subset_compl.2 (M.subset_sites i))) ?_ (box i)))
    have ind {X} (h : On (U ∪ M.sites) (X : Ω.Sub Unit)) : Indep X t.M.space := by sites [t.M.on_space, o.M]
    refine le_inf (fun y h => Frame.D_le_left _ _ _ h.1.2) (Finset.le_inf fun x _ => ?_)
    have slide := S.le_D_sup (A := 0) (t.fits i).1 (ov.fits i) (d.symm.mono ((t.M.subset_sites i).trans (le_sup_left.trans sub)) (lies.frame i))
      (fit i).1 x (by simpa using (h i).1)
    refine (inf_le_inf_right _ (inf_le_right.trans ((Frame.D_le_box _ _ x (h i).2).trans (sup_le_sup inf_le_left inf_le_right)))).trans ?_
    rw [Indep.sup_inf (ind (On.inr (On.mono (Frame.on_K ..) (M.subset_sites i)))) (ind (On.inl (On.mono (Frame.on_K ..) (lies.frame i))))]
    rw [Frame.K_zero, inf_comm] at slide
    exact sup_le_sup inf_le_left ((inf_le_inf_left _ (t.M.space_le i)).trans (slide.trans (sup_le_sup (le_hang t.M Y.toTuple Y.cell i) inf_le_left)))
  refine ⟨g * σ, zg.comp (zσ.mono (zone_mono (by simp))), (Nearly.of_forall (fun _ => trivial) ((exc_nonneg ..).trans main)).excess_image_le_of_nearly fun y l _ => ?_,
    ((nearly_image main).comp σ).excess_image_le_of_nearly fun y l p => p ⟨apply_mem (On.indep_compl
      (Sheaf.LiesOn.null (Y := { Y with cell := χ }) M id 1 ⟨lies.frame, lies.rel⟩) zσ.2).symm l.2, (range y).2⟩⟩
  have m := apply_mem (On.indep_compl (On.inl lies.space) zσ.2).symm l.2
  have eq := sub_eq_zero.1 (mem_bot.1 (sect y (inr (t.onto.ge l.1))))
  refine mem_of (mem_of_eq (A := Y.null t.M' id 1) (t.into (Lin.Map.mem_image.2 ⟨σ y, ⟨range y, m⟩, rfl⟩)).2
    (by simp [g, fix _ ⟨m, (range y).2⟩, same _ (range y).1, ← eq])) ?_
  rw [Sheaf.null_id]; exact sup_le_sup (inf_le_inf_right _ inf_le_left) (sup_mono_fun fun _ _ => inf_le_right)

set_option maxHeartbeats 600000 in
theorem lifts_of_isBundle [S.Smooth] {w : ℝ} (b : Y.IsBundle F v) (one : 1 ≤ v) (hi : v ≤ w) (lies : Y.LiesOn (M.sites ∪ N.sites)ᶜ) (d : Disjoint M.sites N.sites)
    (n : ∀ i, N.frame i ∈ F.frames ∧ ∀ a, (N.frame i).width a ∈ Set.Icc (2 * v) w) : Lifts Y F M N := fun χ inside => by
  choose δ pos lower using fun i => (inside i).exists_between
  have pb := S.bound_pos
  obtain ⟨A, ⟨margin, supp, peak⟩, thin⟩ := exists_shape Ω P ((eventually_all.2 fun i => (lower i).margin_right.and (Cell.thin_inGraphs (χ i) (pos i))).and
    ((Cell.thin_support S.nhd_mem).and (Cell.thin_peak_le (w := fun _ => v⁻¹ / S.bound) (Width.pos_const.2 (by positivity)))))
  filter_upwards [thin] with α cuts η pos
  obtain ⟨ρ, bare⟩ := exists_bare G ι w
  obtain ⟨e₁, p₁, s₁⟩ := exists_pos_mul_lt (a := η / 8) (by positivity) (Fintype.card ι)
  obtain ⟨s, cuts⟩ := (eventually_all.2 fun i => ((Continuous.tendsto' (f := fun X => exc ((N.frame i).space ⊓ (M.frame i).space ⊓ X) ((N.frame i).D (M.frame i) α))
    (by fun_prop) _ _ (excess_eq_zero₂.2 (cuts _ _))).comp (tendsto_finsetInf _)).eventually (ge_mem_nhds p₁)).exists
  obtain ⟨e₂, p₂, s₂⟩ := exists_pos_mul_lt (a := η / 8) (by positivity) (Fintype.card ι * #s + 1)
  obtain ⟨ε, p₃, s₃⟩ := exists_pos_mul_lt (half_pos pos) ((Y.unit + Fintype.card ι * (#s * (2 * Y.unit + 1))) * (ρ * N.unit))
  obtain ⟨U, off, u, lies⟩ := exists_countable lies
  obtain ⟨t, R, r, sub, dis, o⟩ := (b.split ε p₃ {A}).some.exists_off lies u (M.countable.union N.countable) (Set.subset_compl_iff_disjoint_left.1 off)
  have ly : Y.LiesOn (U \ t.sites) := ⟨fun i => Set.subset_inter (lies.frame i) (t.apart.frame i), On.inter lies.rel t.apart.rel⟩
  have fit {T : Tuple Ω G P ι} (h : T.Within F v) (i) : S.Fits (T.frame i) A := ⟨F.subset (h.mem i), supp, fun a => ((le_div_iff₀' pb).1 (peak a)).trans (h.width i a).1⟩
  have form := formula_of_splitting (s := s) (M := M) t b.isOver (u.mono Set.sdiff_subset) ly Set.disjoint_sdiff_left (o.mono (by sites)) (by sites)
    (fun i => ⟨fit t.within.1 i, fit t.within.2 i⟩) margin
  have wide (i a) : ((N.frame i).width - (t.M'.frame i).width) a ∈ Set.Icc v w := by
    have := (n i).2 a; have := (t.within.2.width i a).2; have := (t.M'.frame i).width_pos a; simp only [Set.mem_Icc, Pi.sub_apply] at *; constructor <;> linarith
  obtain ⟨L, ml, wl, dl⟩ := F.exists_tuple (r.union (M.countable.union N.countable)) fun i a => (one_pos.trans_le one).trans_le (wide i a).1
  have inv : w⁻¹ ≤ v⁻¹ := inv_anti₀ (by positivity) hi
  have om := o.M'; have sy := ly.sites; have oc := o.C'; obtain ⟨st, -, oc', -⟩ := t.lies
  obtain ⟨-, a, c, f, za, zc, zf, -, pc, ratio, range, onto, -, -, diag, ker⟩ := (bare (F := F) (U := R \ t.M'.sites ∪ M.sites) (M := t.M') (N := L) (M' := N) (Y := Y.toTuple)
    ⟨(r.mono Set.sdiff_subset).union M.countable, fun i => ⟨t.within.2.mem i, ml i, (n i).1⟩, ⟨by sites, by sites, by sites⟩, fun i a =>
      ⟨Set.Icc_subset_Icc inv hi (t.within.2.width i a), wl i ▸ Set.Icc_subset_Icc_left (inv.trans ((inv_le_one_of_one_le₀ one).trans one)) (wide i a)⟩, by simp [wl]⟩
    (by sites) (fun i => le_inf (fun a => ((t.fits i).2.wide a).trans ((t.within.2.width i a).2.trans (wl i ▸ (wide i a).1))) (t.fits i).2.wide) {A} e₂ p₂).exists
  obtain ⟨V, cv, big, va, vc, vf⟩ := Site.exists_large ((Site.eventually_subset (r.union (M.countable.union N.countable))).and ((eventually_on a).and
    ((eventually_on c).and (eventually_on f.graph))))
  have oa : On _ _ := za.2; have oz : On _ _ := zc.2; have of : On _ _ := zf.2; have o₁ := t.M'.on_space; have on := N.on_space
  have rel := Class.inf _ ly.space ly.rel; have null := Sheaf.LiesOn.null (Y := { Y with cell := χ }) M id 1 ⟨ly.frame, ly.rel⟩
  have h₁ := on_hang (T := t.M') (Z := Y.toTuple) (ψ := Y.cell) Set.subset_union_left Set.subset_union_right
  have h₂ := on_hang (T := N) (Z := Y.toTuple) (ψ := Y.cell) Set.subset_union_left Set.subset_union_right
  have box : On (M.sites ∪ t.M'.sites) (univ.sup fun i => boxes A s (M.frame i) (t.M'.frame i)) :=
    Class.finsetSup _ fun i _ => on_boxes (le_sup_of_le_left (M.subset_sites i)) (le_sup_of_le_right (t.M'.subset_sites i))
  obtain ⟨g, zg, -, times⟩ := exists_times (U := U \ t.sites ∪ M.sites) (V := V \ (R ∩ (t.sites \ t.M'.sites))) (c := t.C') (φ := f) F.rich (cv.mono Set.sdiff_subset)
    (by sites) ⟨zf.1, by sites⟩ (by sites) ⟨t.const.2.1, by sites⟩
  have eq : rk (c ⊓ t.C') = rk c * rk t.C' := Indep.rk_inf (by sites)
  have pt := t.pos; have pu := t.M'.unit_pos; have py := Y.unit_pos
  have le₂ : e₂ * rk c ≤ η / 4 * rk c := mul_le_mul_of_nonneg_right (by nlinarith [show (0 : ℝ) ≤ Fintype.card ι * #s by positivity]) pc.le
  refine ⟨_, c ⊓ t.C', u.mono Set.sdiff_subset, ly, ⟨Class.inf _ zc.1 t.const.2.1, by sites⟩, eq ▸ mul_pos pc pt, ((form.mul (C := a) (r.union M.countable) (by simp)
    ⟨by sites [ly.space], by sites, by sites, by sites, by sites⟩ (by sites)).push (δ := η / 4 * rk c * rk t.C') F.rich ((u.mono Set.sdiff_subset).union M.countable) (by simp)
      (On.inl ly.space) null zg ⟨Class.inf _ (Class.inf _ t.const.2.1 (t.M'.const_space t.within.2.mem)) za.1, by sites⟩ ?_ ?_ ?_).le ?_⟩
  · rw [inf_right_comm c, show t.C' ⊓ t.M'.space ⊓ a = a ⊓ t.M'.space ⊓ t.C' by ac_rfl]
    grw [(times (by sites) (by sites)).2, onto, le₂]
  · grw [(times (by sites) (by sites)).1, f.image_sup, excess_sup_sup, excess_eq_zero₂.2 (image_le_self (by sites)), diag, zero_add, le₂]
  · refine (times (by sites) (on_hang (by sites) (by sites))).1.trans (mul_le_mul_of_nonneg_right
      ((quotRank_image_sup_le (ε := #s * (e₂ * rk c) + e₁ * rk c) fun i => ?_).trans (by nlinarith)) pt.le)
    have m := M.subset_sites i; have k := N.subset_sites i
    have cut := mul_le_mul_of_nonneg_right (cuts i) pc.le
    rw [Function.comp_apply, ← excess_inf_eq_mul_rank (Class.inf _ (Class.inf _ (On.inl (Frame.on_space _)) (On.inr (Frame.on_space _))) (Class.finsetInf _ fun _ _ => Frame.on_box ..))
      (Frame.on_D ..) (by sites)] at cut
    refine ((nearly_image (excess_boxes_le (Z := M.frame i) _ (by sites) le_rfl fun x => ker i x A (by simp) (fit t.within.2 i))).and ((nearly cut).comp f)).excess_image_le_of_nearly
      fun y l ⟨p, q⟩ => ?_
    have z := apply_mem_of_range range y
    refine q ⟨Lin.Sub.mem_inf.2 ⟨⟨N.space_le i z.2, (p l).1⟩, mem_finsetInf.2 fun x j => ?_⟩, z.1⟩
    exact mem_of (inf_sup_le' (Frame.on_space _) (Frame.on_K _ x A) (On.compl (Frame.on_space _) (d.symm.mono k m)) (On.compl (Frame.on_K _ x A) (d.symm.mono k m))
      ⟨⟨N.space_le i z.2, (p l).1⟩, (sup_comm ((M.frame i).K x A) _).le (mem_finsetInf.1 (p l).2 x j)⟩)
        (sup_le_sup (inf_le_inf_right _ inf_le_right) (inf_le_inf_right _ inf_le_left))
  grw [eq, (le_div_iff₀ pu).2 ratio]
  field_simp; nlinarith

variable (G ι) in
theorem exists_given (v : ℝ) : ∃ w : ℝ, ∀ t : ℝ, ∃ v', ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction G P] {S : Variety Ω G P}
    [S.Smooth] {F₀ F : S.Ground} {Y : Sheaf Ω G P ι}, F₀.GroundFieldLe F → Y.IsBundle F v → ∀ M M' : Tuple Ω G P ι, Disjoint M.sites M'.sites →
      Y.LiesOn (M.sites ∪ M'.sites)ᶜ → (∀ i, M.frame i ∈ F₀.frames ∧ M'.frame i ∈ F₀.frames ∧
        ∀ a, w ≤ (M.frame i).width a ∧ (M.frame i).width a + w ≤ (M'.frame i).width a ∧ (M'.frame i).width a ≤ t) →
      ∀ ε > 0, ∀ cells, ∃ s : Y.Splitting F v' ε cells, s.M = M ∧ s.M' = M' ∧ min M.unit M'.unit ≤ v' * (rk s.C' * M'.unit) ∧
        F₀.const s.C ∧ F₀.const s.C' ∧ F₀.const s.φ.graph := by
  obtain ⟨u, le, one⟩ := exists_ge_ge v 1
  refine ⟨2 * u, fun t => ?_⟩
  obtain ⟨w, lt, lu⟩ := exists_ge_ge t u
  refine (exists_size G ι w).imp fun v' size Ω _ _ _ P _ S _ F₀ F Y l b M M' d lies h => ?_
  replace b := b.mono (F₁ := F) ⟨le_rfl, le_rfl⟩ le
  choose m m' wide using h
  have bound (i a) : (M.frame i).width a ∈ Set.Icc (2 * u) w ∧ ((M'.frame i).width - (M.frame i).width) a ∈ Set.Icc (2 * u) w := by
    have := wide i a; simp only [Set.mem_Icc, Pi.sub_apply]; and_intros <;> linarith
  obtain ⟨U, off, c, lies⟩ := exists_countable lies
  obtain ⟨N, n, e, dis⟩ := F₀.exists_tuple (c.union (M.countable.union M'.countable)) fun i a => lt_of_lt_of_le (by positivity) (bound i a).2.1
  simp only [← e] at bound
  have inv : Set.Icc (2 * u) w ⊆ Set.Icc w⁻¹ w := Set.Icc_subset_Icc_left (by linarith [inv_le_one_of_one_le₀ (one.trans lu)])
  exact size (N := N) (one.trans lu) ⟨c, fun i => ⟨m i, n i, m' i⟩, ⟨by sites, by sites, by sites⟩, fun i a => (bound i a).imp (inv ·) (inv ·), by simp [e]⟩ l b.isOver lies
    (fun i a => (b.spare i a).trans_le <| have := (b.within.width i a).2; le_min (by linarith [(bound i a).2.1]) (le_min (by linarith [(bound i a).1.1]) le_rfl))
    (lifts_of_isBundle b one lu (lies.mono (by sites)) (by sites) fun i => ⟨l.frames (n i), fun a => (bound i a).2⟩)

end SteinbergForms.Cycle.Split
