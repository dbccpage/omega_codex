import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.FrameMultiple

noncomputable section

namespace SteinbergForms.Cover
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Hall RankTwoForms Filter Topology Filling Lin.Sub Lengths

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {P : Type} {G : DimGroup} [MulAction G P] {Y : Fibre n K} {V : Variety K G P}
  {pt : Y.Pt → P} {D E : Filling.Divisor n} {N : Frame K G P} {ψ χ α β : Cell G} {a : Y.Pt → SteinbergRankThree.Bop K} {A : Y.Pt → K.Sub Unit} {B : K.Sub Unit} {U : Set Site}

namespace Lengths.Reads

theorem on_sections (r : Reads Y A B) (u : U.Countable) (o : ∀ y, On U (A y)) : On (Y.sites ∪ U) (sections Y D A) :=
  On.of_tendsto r.tendsto_sections (.of_forall fun s => Class.inf _ (On.inl (Y.on_frame D)) (Class.HasMap.preimage (On.inl (on_sites_testObject Y s D)) (Class.pow _ (r.on u o))))

theorem act_sections (r : Reads Y A B) (h : Y.Acts D E a) (i : ∀ y, Indep (SteinbergRankThree.Bop.val (a y)).graph (A y)) :
    (Y.act D E a).image (sections Y D A) ≤ sections Y E A := ge_of_tendsto' r.tendsto_sections fun s => le_inf (h.image_le _) <| by
  grw [← Lin.Map.image_le_iff, ← Lin.Map.image_comp, testObject_act s h, Lin.Map.image_comp, r.image_sections, r.stable ⟨⟨_, h.1⟩, h.2⟩ i]

theorem preimage_sections (r : Reads Y A B) (l : D ≤ E) : Y.frame D ⊓ (Y.act D E 1).preimage (sections Y E A) = sections Y D A :=
  le_antisymm (ge_of_tendsto' r.tendsto_sections fun s => inf_le_inf_left _ (by
    grw [Lin.Map.image_le_iff.1 (r.image_sections s), ← Lin.Map.preimage_comp, testObject_act s (.one l)]; simp))
    (le_inf inf_le_left (Lin.Map.image_le_iff.1 (r.act_sections (.one l) fun _ => On.indep_compl (S := ∅) (by simpa using! Class.HasMap.one) (by simp))))

end Lengths.Reads

theorem Algebraic.on_mixed (h : Algebraic Y pt N) (d : Disjoint Y.sites N.sites) (D ψ) : On (Y.sites ∪ N.sites) (mixed Y pt D N ψ) :=
  (h.reads d ψ).on_sections N.countable fun _ => N.on_K ..

theorem Algebraic.mixed_le (h : Algebraic Y pt N) (d : Disjoint Y.sites N.sites) (D ψ) : mixed Y pt D N ψ ≤ Y.frame D ⊓ N.space.pow _ :=
  (h.reads d ψ).sections_le (On.compl N.on_space d) fun _ => N.K_le ..

namespace Framed

variable (F : Framed Y V pt)

structure Fits (D : Filling.Divisor n) (ψ : Cell G) : Prop where
  ample : D.Ample
  small : ψ.supp ⊆ V.nhd
  wide : V.bound • ψ.peak ≤ F.width (Divisor.deg D)

theorem width_pos (h : D.Ample) : (F.width (Divisor.deg D)).Pos := have ⟨_, _, p, e⟩ := F.diagonal; e _ ▸ fun k => mul_pos (p k) (h _)

theorem thin_fits (h : D.Ample) : ∀ᶠ ψ in G.thin, F.Fits D ψ :=
  have ⟨_, m, e⟩ := V.exists_frame (F.width_pos h); (V.thin_fits m).mono fun _ f => ⟨h, f.small, e ▸ f.wide⟩

theorem degree_pos : 0 < F.degree :=
  have a : (Divisor.poles n 1).Ample := by simp [Divisor.Ample]
  pos_of_mul_pos_left (F.rk_frame a ▸ rk_frame_pos Y a) (G.vol_pos (F.width_pos a)).le

structure IsFrame (p : MultipliedEmbedding Y.sites (Y.frame D)) (R : Frame K G P) : Prop where
  mem : R ∈ V.full.frames
  width : R.width = F.width (Divisor.deg D)
  sites : R.sites = Y.sites ∪ p.sites
  space : R.space = p.app (Y.frame D)
  K (x ψ) : R.K x ψ = p.app (F.Z D x ψ)
  unit : R.unit = F.degree * rk p.Q
  diagonal : ∀ {N ψ}, Algebraic Y pt N → Disjoint R.sites N.sites → F.Fits D ψ → V.full.Fits N ψ → R.D N ψ = p.app (mixed Y pt D N ψ)

theorem exists_isFrame (h : D.Ample) (p : MultipliedEmbedding Y.sites (Y.frame D)) : ∃ R, F.IsFrame p R := by
  obtain ⟨R, m, w, s, sp, k, d⟩ := F.exists_frame h p
  refine ⟨R, m, w, s, sp, k, mul_right_cancel₀ (G.vol_pos R.width_pos).ne' ?_, fun a o f => d _ _ a o ⟨m, f.small, f.wide.trans w.ge⟩⟩
  rw [← R.rk_space, sp, p.rk_app le_rfl (On.compl (Y.on_frame D) p.disjoint.symm), F.rk_frame h, w, mul_right_comm]

theorem exists_off (h : D.Ample) (u : U.Countable) : ∃ (p : MultipliedEmbedding Y.sites (Y.frame D)) (R : _), F.IsFrame p R ∧ Disjoint (Y.sites ∪ U) p.sites :=
  have ⟨p, d⟩ := exists_packer (Y.frame D) Y.countable (Y.countable.union u); have ⟨R, k⟩ := F.exists_isFrame h p; ⟨p, R, k, d⟩

variable {F} in
theorem IsFrame.fits {p R} (h : F.IsFrame (D := D) p R) (f : F.Fits D ψ) : V.full.Fits R ψ := ⟨h.mem, f.small, f.wide.trans h.width.ge⟩

theorem exists_inj (h : D.Ample) : ∃ (p : MultipliedEmbedding Y.sites (Y.frame D)) (R : _), F.IsFrame p R ∧
    ∀ {X Z}, X ≤ Y.frame D → Z ≤ Y.frame D → On Y.sites X → On Y.sites Z → p.app X = p.app Z → X = Z := by
  obtain ⟨p, R, k, -⟩ := F.exists_off h Set.countable_empty
  exact ⟨p, R, k, fun a b x z e => by simpa [e, p.pos.ne'] using (p.dist_app a b (On.compl x p.disjoint.symm) (On.compl z p.disjoint.symm)).symm⟩

theorem Z_zero (h : D.Ample) (x) : F.Z D x 0 = Y.frame D :=
  have ⟨_, R, k, i⟩ := F.exists_inj h; i (F.le ..) le_rfl (F.on ..) (Y.on_frame D) (by rw [← k.K, R.K_zero, k.space])

theorem Z_sup (h : D.Ample) (x ψ χ) : F.Z D x (ψ ⊔ χ) = F.Z D x ψ ⊓ F.Z D x χ :=
  have ⟨p, R, k, i⟩ := F.exists_inj h
  i (F.le ..) (inf_le_of_left_le (F.le ..)) (F.on ..) (Class.inf _ (F.on ..) (F.on ..)) (by simp only [p.app_inf (F.le ..) (F.le ..), ← k.K, R.K_sup])

theorem Z_smul (h : D.Ample) (g : G) (x ψ) : F.Z D (g • x) ψ = F.Z D x (ψ.about g) :=
  have ⟨_, R, k, i⟩ := F.exists_inj h; i (F.le ..) (F.le ..) (F.on ..) (F.on ..) (by simp only [← k.K, R.K_smul])

theorem Z_anti (h : D.Ample) (x) (l : ψ ≤ χ) : F.Z D x χ ≤ F.Z D x ψ := inf_eq_left.1 (by rw [← F.Z_sup h, sup_eq_left.2 l])

theorem excess_le_degree_mul_area_sub (h : D.Ample) (x) (l : ψ ≤ χ) : exc (F.Z D x ψ) (F.Z D x χ) ≤ F.degree * (χ.area - ψ.area) := by
  obtain ⟨p, R, k, -⟩ := F.exists_inj h
  have := R.exc_le x l
  rwa [k.K, k.K, p.excess_app (F.le ..) (F.le ..) (On.compl (F.on ..) p.disjoint.symm) (On.compl (F.on ..) p.disjoint.symm), k.unit, mul_right_comm,
    mul_le_mul_iff_left₀ p.pos] at this

theorem excess_frame_Z_le_degree_mul_area (h : D.Ample) (x) (ψ : Cell G) : exc (Y.frame D) (F.Z D x ψ) ≤ F.degree * ψ.area := by
  simpa [F.Z_zero h] using F.excess_le_degree_mul_area_sub h x (Cell.zero_le ψ)

theorem excess_frame_Z_eq_degree_mul_area (f : F.Fits D ψ) (x) : exc (Y.frame D) (F.Z D x ψ) = F.degree * ψ.area := by
  obtain ⟨p, R, k, -⟩ := F.exists_inj f.ample
  have := V.full.exc_K (k.fits f) x
  rwa [k.K, k.space, p.excess_app le_rfl (F.le ..) (On.compl (Y.on_frame D) p.disjoint.symm) (On.compl (F.on ..) p.disjoint.symm), k.unit, mul_right_comm,
    mul_left_inj' p.pos.ne'] at this

theorem approx {𝓕 : Set (Weight Y.Pt)} (m : ∀ w ∈ 𝓕, w.IsMean) (k : ∀ N ∈ V.frames, HodgeMetricFramesVote.Approx Y 𝓕 fun y => N.K (pt y) ψ) (h : D.Ample) :
    HodgeMetricFramesVote.Approx Y 𝓕 fun y => F.Z D (pt y) ψ := .of_near (fun ε p => by
  obtain ⟨M, mem, -, f, ⟨-, ι, _, W, Θ, -, -, -, rfl⟩, near⟩ := F.near h Set.countable_empty (by simp) {ψ} ε p
  have := Fintype.ofFinite ι
  exact ⟨_, ((HodgeMetricFramesVote.Approx.const' W).inf (k M mem).pow).relImage Θ, fun w i => have := m w i; w.le_const fun y => near ψ (by simp) (pt y)⟩) le_rfl

variable {F} in
theorem IsFrame.algebraic {p R} (k : F.IsFrame (D := D) p R) (h : D.Ample) : Algebraic Y pt R := fun ψ => by
  simp only [k.K]
  exact ((F.approx (by rintro _ rfl; infer_instance) (fun _ m => F.algebraic m ψ) h).inf (.const' _)).relImage _

section
variable (alg : Algebraic Y pt N) (d : Disjoint Y.sites N.sites) (f : F.Fits D ψ) (f' : V.full.Fits N ψ)
include alg d f f'

theorem exists_pair : ∃ (p : MultipliedEmbedding Y.sites (Y.frame D)) (R : _), F.IsFrame p R ∧ Disjoint R.sites N.sites ∧ Disjoint (Y.sites ∪ N.sites) p.sites ∧
    R.D N ψ = p.app (mixed Y pt D N ψ) ∧ ∀ {X B}, On Y.sites X → On N.sites B → p.app X ⊓ B = p.app (X ⊓ B.pow _) := by
  obtain ⟨p, R, k, o⟩ := F.exists_off f.ample N.countable
  have e : Disjoint R.sites N.sites := by rw [k.sites]; venn o d
  exact ⟨p, R, k, e, o, k.diagonal alg e f f', fun x b => (p.app_inf_pow (U := ∅) (On.inl x) (by sites)).symm⟩

theorem mixed_le_box (i : InGraphs ψ α β) (x) : mixed Y pt D N ψ ≤ F.Z D x α ⊓ N.space.pow _ ⊔ Y.frame D ⊓ (N.K x β).pow _ := by
  obtain ⟨p, R, k, -, o, e, mul⟩ := F.exists_pair alg d f f'
  have l := R.D_le_box N x i
  have a := F.on D x α; have b := Y.on_frame D; have u := N.on_space; have v := N.on_K x β; have := alg.on_mixed d D ψ
  rwa [e, Frame.box, k.K, k.space, mul a u, mul b v, ← p.app_sup (by sites) (by sites),
    p.le_iff (X := mixed Y pt D N ψ) inf_le_left (sup_le (inf_le_of_left_le (F.le ..)) inf_le_left) (On.compl this o.symm) (by sites)] at l

theorem Z_le (s : F.Fits D ψ.star) (s' : V.full.Fits N ψ.star) (c : V.full.Fits N β) (m : ψ.star.Margin β α) (x) : F.Z D x α ⊓ N.space.pow _ ≤ mixed Y pt D N ψ ⊔ Y.frame D ⊓ (N.K x β).pow _ := by
  obtain ⟨p, R, k, d', o, e, mul⟩ := F.exists_pair alg d f f'
  have l : R.K x α ⊓ N.space ≤ R.D N ψ ⊔ R.space ⊓ N.K x β := by
    simpa [N.K_zero, inf_comm] using V.full.le_D_sup (A := 0) s' (k.fits s) d'.symm c x (by rwa [Cell.sub_zero])
  have a := F.on D x α; have b := Y.on_frame D; have u := N.on_space; have v := N.on_K x β; have := alg.on_mixed d D ψ
  rwa [e, k.K, k.space, mul a u, mul b v, ← p.app_sup (by sites) (by sites),
    p.le_iff (inf_le_of_left_le (F.le ..)) (sup_le ((alg.mixed_le d ..).trans inf_le_left) inf_le_left) (by sites) (by sites)] at l

theorem K_le (c : F.Fits D α) (m : ψ.Margin α β) (x) : Y.frame D ⊓ (N.K x β).pow _ ≤ mixed Y pt D N ψ ⊔ F.Z D x α ⊓ N.space.pow _ := by
  obtain ⟨p, R, k, d', o, e, mul⟩ := F.exists_pair alg d f f'
  have l : R.space ⊓ N.K x β ≤ R.D N ψ ⊔ R.K x α ⊓ N.space := by
    simpa only [R.K_zero] using V.full.le_D_sup (A := 0) (k.fits f) f' d' (k.fits c) x (by rwa [Cell.sub_zero])
  have a := F.on D x α; have b := Y.on_frame D; have u := N.on_space; have v := N.on_K x β; have := alg.on_mixed d D ψ
  rwa [e, k.K, k.space, mul a u, mul b v, ← p.app_sup (by sites) (by sites),
    p.le_iff inf_le_left (sup_le ((alg.mixed_le d ..).trans inf_le_left) (inf_le_of_left_le (F.le ..))) (by sites) (by sites)] at l

theorem excess_mixed_mem_volume_interval : exc (Y.frame D ⊓ N.space.pow _) (mixed Y pt D N ψ) ∈ Set.Icc
    (F.degree * G.vol (F.width (Divisor.deg D) + N.width - V.bound • ψ.peak) * (N.unit * ψ.area))
    (F.degree * G.vol (F.width (Divisor.deg D) + N.width + V.bound • ψ.peak) * (N.unit * ψ.area)) := by
  obtain ⟨p, R, k, d', o, e, mul⟩ := F.exists_pair alg d f f'
  have lo := V.full.le_excess_diagonal₂ (k.fits f) f' d'; have hi := V.full.excess_diagonal_le₃ (k.fits f) f' d'
  have b := Y.on_frame D; have u := N.on_space; have := alg.on_mixed d D ψ
  rw [e, k.space, mul b u, p.excess_app inf_le_left ((alg.mixed_le d ..).trans inf_le_left) (by sites) (by sites), k.unit, k.width, show V.full.bound = V.bound from rfl] at lo hi
  constructor <;> refine le_of_mul_le_mul_right ?_ p.pos <;> linarith

end

theorem stable (h : Y.Acts D E a) (u : D.Ample) (v : E.Ample) (x ψ) : (Y.act D E a).image (F.Z D x ψ) ≤ F.Z E x ψ := by
  wlog small : ψ.supp ⊆ V.nhd generalizing x ψ
  · rw [← Cell.star_star ψ]
    refine Generation.cell_induction (p := fun ψ => (Y.act D E a).image (F.Z D x ψ.star) ≤ F.Z E x ψ.star) (inv_mem_nhds_one G V.nhd_mem)
      (fun ψ χ a b => ?_) fun g χ s _ => ?_
    · rw [show (ψ ⊔ χ).star = ψ.star ⊔ χ.star by ext; simp, F.Z_sup u, F.Z_sup v]
      exact le_inf (by grw [inf_le_left, a]) (by grw [inf_le_right, b])
    rw [show (g • χ).star = χ.star.about g⁻¹ by ext; simp, ← F.Z_smul u, ← F.Z_smul v]
    exact this _ _ (by simpa [Cell.supp_star_eq, Set.inv_subset] using s)
  refine excess_eq_zero₂.1 (le_antisymm (Stars.le_of_forall_near (f := fun ε => F.degree * ε + F.degree * ε) (fun ε e => ?_) (by fun_prop) |>.trans (by simp)) (exc_nonneg ..))
  obtain ⟨U, c, on⟩ := Y.exists_on h.1
  obtain ⟨N, f, -, d⟩ := V.exists_fits_off (Y.countable.union c) small 0
  obtain ⟨δ, p, low⟩ := ψ.exists_lower_area e
  obtain ⟨χ, out, -, -, high⟩ := ψ.exists_outside univ_mem e
  have alg := F.algebraic f.mem
  replace f := fits_full f
  obtain ⟨α, ⟨fD, fN⟩, ⟨⟨sD, sN⟩, margin'⟩, fE, z, margin⟩ := (((F.thin_fits u).and (V.full.thin_fits f.mem)).and
    ((Cell.tendsto_star_thin.eventually (((F.thin_fits u).and (V.full.thin_fits f.mem)).and out.margin_left)).and
      ((F.thin_fits v).and (Cell.thin_ne_zero.and (ψ.inside_lower p).margin_left)))).exists
  suffices l : (Y.act D E a).image (F.Z D x χ) ≤ F.Z E x (ψ.lower δ) by
    have := F.degree_pos
    grw [excess_triangle₄ _ (F.Z E x (ψ.lower δ)), excess_mono₃ le_rfl l, Lin.Map.excess_image_le₄, F.excess_le_degree_mul_area_sub u x out.le, F.excess_le_degree_mul_area_sub v x (ψ.inside_lower p).le]
    gcongr <;> linarith
  obtain ⟨η, q, large⟩ := α.exists_lower_area (half_pos (Cell.area_pos.2 z))
  have r : 0 < (α.lower η).area := by linarith [Cell.area_pos.2 z]
  have dY : Disjoint Y.sites N.sites := by venn d
  have oa := h.on on; have oN := N.on_space; have oK := N.on_K x ψ; have oZ := F.on D x χ; have oD := Y.on_frame D; have oE := Y.on_frame E
  have oX : On (Y.sites ∪ U) ((Y.act D E a).image (F.Z D x χ)) := Class.HasMap.image oa (On.inl oZ)
  have l := (Y.act D E a).image_mono (F.Z_le alg dY fD fN sD sN f margin' x)
  grw [Lin.Map.image_sup, Twigs.image_inf_pow (by sites) (by sites), Twigs.image_inf_pow (by sites) (by sites), h.image_le (Y.frame D),
    (alg.reads dY α).act_sections h fun y => On.indep (on y) (N.on_K ..) (by venn d)] at l
  have le := h.image_le (F.Z D x χ)
  generalize (Y.act D E a).image (F.Z D x χ) = X at *
  obtain ⟨p, R, k, o⟩ := F.exists_off v (c.union N.countable)
  have d' : Disjoint R.sites N.sites := by rw [k.sites]; venn o d
  have oM := alg.on_mixed dY E α; have oP := p.on_app oX; have oR := k.sites ▸ R.on_K x (ψ.lower δ)
  replace l := p.mono l
  rw [p.app_sup (On.mono oM (by venn o)) (by sites), p.app_inf_pow oX (by sites), p.app_inf_pow (U := ∅) (On.inl oE) (by sites), ← k.diagonal alg d' fE fN, ← k.space] at l
  have s := (Generation.shareLe_diagonal (k.fits fE) fN d' (α.inside_lower q) margin x).le (Q := p.app X) (by sites)
  simp only [Twigs.pow_unit] at s
  grw [← excess_mono₃ (le_inf l inf_le_left) le_rfl, inf_comm, ← Twigs.excess_inf_eq_of_le₂ inf_le_left, inf_comm _ N.space, Twigs.excess_inf_left₄ oN (by sites) (by sites), N.rk_space] at s
  rw [← p.le_iff le (F.le ..) (by sites) (On.compl (F.on ..) p.disjoint.symm), ← k.K, ← excess_eq_zero₂]
  exact le_antisymm (le_of_mul_le_mul_left (by linarith) (mul_pos N.unit_pos r)) (exc_nonneg ..)

end SteinbergForms.Cover.Framed
