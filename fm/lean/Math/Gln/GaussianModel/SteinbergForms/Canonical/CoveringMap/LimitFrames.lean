import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.Target

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Filling Lin.Sub
open SteinbergRankThree (Bop)
open Cover.Lengths (value)
open Filling.Divisor (std deg)
open Lin.Map (mem_image image_le_iff)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply diag_mem)
variable {ι κ : Type} [Finite ι] [Finite κ]

section
variable {K : Lin} [Tensor K] [ValuedField K] {φ : K.Map ι κ} {σ : K.Map κ ι}

structure Map.Splits (φ : K.Map ι κ) (σ : K.Map κ ι) : Prop where
  left : φ.act (ball 0) ≤ ball 0
  right : σ.act (ball 0) ≤ ball 0
  eq (x) : φ (σ (φ x)) = φ x

theorem Map.Splits.onto (h : Map.Splits φ σ) : φ.act (ball 0) = lat φ.range := by
  have e : sub φ.range = φ.act ⊤ := by simp [Lin.Map.range]; rfl
  refine le_antisymm (le_inf (e ▸ act_mono _ le_top) h.left) fun x m => ?_
  obtain ⟨z, -, rfl⟩ := (mem_act _).1 (e.le m.1)
  exact (mem_act _).2 ⟨_, h.right ((mem_act _).2 ⟨_, m.2, rfl⟩), by simpa using congr(sub.onMap $(show φ.comp (σ.comp φ) = φ from Lin.Map.ext h.eq) z)⟩

theorem Map.Splits.isCompl (h : Map.Splits φ σ) (k : Map.Splits σ φ) : IsCompl σ.range φ.ker := .of_le
  (fun x ⟨a, b⟩ => by obtain ⟨z, -, rfl⟩ := mem_image.1 a; rw [← k.eq, show φ (σ z) = 0 by simpa using b]; simp)
  fun x _ => mem_sup.2 ⟨σ (φ x), mem_image.2 ⟨_, mem_top, rfl⟩, x - σ (φ x), by simp [h.eq], by simp⟩

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {G : DimGroup} {P : Type} [MulAction G P] {Y : Fibre n K} {X : Variety K G P} {pt : Y.Pt → P} {D : Filling.Divisor n} {S : Set Site}

theorem Map.exists_pack (F : Cover.Framed Y X pt) {d} (h : Y.dim = d) (ample : D.Ample) (count : S.Countable) : ∃ (R : Frame K G P) (T : _) (Q : _) (φ : K.Map Unit (Fin (d D))) (σ : _),
    (R ∈ X.full.frames ∧ Cover.Algebraic Y pt R ∧ R.width = F.width (deg D) ∧ R.unit = Y.unit * D.volume / G.vol R.width / d D) ∧ R.sites = Y.sites ∪ T ∧ Disjoint S T ∧
    On T Q ∧ On R.sites φ.graph ∧ Map.Splits φ σ ∧ Map.Splits σ φ ∧ σ.range = R.space ∧
    letI π : K.Map (Fin (d D)) (Fin (d D)) := h ▸ Y.act D D 1
    (∀ x, π (π x) = π x) ∧ On Y.sites π.range ∧ φ.range = π.range ⊓ Q.pow _ ∧ ∀ E, letI ρ := (h ▸ Y.gauss.jet D E : K.Map (Fin (d D)) (Fin (d E))).comp φ
      On R.sites ρ.graph ∧ ∀ N ψ, Cover.Algebraic Y pt N → Disjoint R.sites N.sites → X.full.Fits R ψ → X.full.Fits N ψ →
        ρ.image (R.D N ψ) ≤ (value Y fun y => N.K (pt y) ψ).pow _ := by
  subst h
  have : Nonempty (Fin (Y.dim D)) := Fin.pos_iff_nonempty.1 (by simpa using (Y.rk_frame_pos ample).trans_le (rk_le_card _))
  obtain ⟨B⟩ := FilledFibreForms.nonempty_packing (K := K) (ι := Fin (Y.dim D)) (Y.countable.union count)
  let u : K.Map _ Unit := Bop.toMap (.of fun _ => B.u)
  have ou : On (Y.sites ∪ S)ᶜ u.graph := FilledFibreForms.on_toMap fun _ => B.on_u
  have ow : On (Y.sites ∪ S)ᶜ B.map.graph := FilledFibreForms.on_toMap fun i _ => B.on_w i
  obtain ⟨T, t, ou', ow', oq⟩ := Site.exists_large ((eventually_on u.graph).and ((eventually_on B.map.graph).and (eventually_on (Bop.val B.q).graph)))
  have wu (x) : B.map (u x) = diag _ (Bop.val B.q) x := funext fun i => by
    have : u x = ∑ j, Bop.val (B.u j) fun _ => x j := by ext; simp [u, Bop.toMap_apply]
    simp only [B.map_apply, this, map_sum, diag_apply]
    rw [Fintype.sum_eq_single i fun j ne => by simpa using congr(Bop.val $(B.w_u_ne ne.symm) fun _ => x j), ← B.w_u i]; simp
  have uw (x) : u (B.map x) = x := funext fun _ => by simpa [u, Bop.toMap_apply] using congr(Bop.val $B.sum x ())
  have fix {x} : x ∈ (Bop.val B.q).range.pow (Fin (Y.dim D)) ↔ B.map (u x) = x := by
    rw [wu, mem_pow, funext_iff]
    refine forall_congr' fun i => ⟨fun m => ?_, fun e => mem_image.2 ⟨fun _ => x i, mem_top, funext fun _ => by simpa [diag_apply] using e⟩⟩
    obtain ⟨z, -, e⟩ := mem_image.1 m
    simpa [e, diag_apply] using congr(Bop.val $B.q_q z ())
  have one := Frames.Acts.one (Y := Y.toFrames) (le_refl D)
  have oπ : On Y.sites (Y.act D D 1).graph := by simpa using one.on (S := ∅) (by simp)
  have idem (x) : Y.act D D 1 (Y.act D D 1 x) = Y.act D D 1 x := congr($one.comp_one x)
  have comm (x) : B.map (u (Y.act D D 1 x)) = Y.act D D 1 (B.map (u x)) := by
    rw [wu, wu]; exact congr($(diag_comm (On.indep_compl (On.inl oπ) B.on_q)) x).symm
  have back {x} (m : x ∈ Y.frame D ⊓ (Bop.val B.q).range.pow _) : Y.act D D 1 (B.map (u x)) = x := by
    rw [fix.1 m.2]; obtain ⟨z, -, rfl⟩ := mem_image.1 m.1; exact idem z
  let p : Cover.MultipliedEmbedding Y.sites (Y.frame D) := ⟨T ∩ (Y.sites ∪ S)ᶜ, (Bop.val B.q).range, u, t.mono Set.inter_subset_left, by grind,
    Class.HasMap.image (On.inter oq B.on_q) (Class.top _), On.inr (On.inter ou' ou), pos_of_mul_pos_right (one_pos.trans_eq B.rank_q.symm) (by simp),
    bot_unique fun x m => by rw [← back m.1, show u x = 0 by simpa using m.2]; simp only [map_zero, zero_mem]⟩
  obtain ⟨R, is⟩ := F.exists_isFrame ample p
  have oφ : On R.sites ((Y.act D D 1).comp B.map).graph := is.sites ▸ Class.HasMap.comp (On.inl oπ) (On.inr (On.inter ow' ow))
  have int := Y.act_le (D := D) (E := D) (a := 1) (by simpa using Fibre.integral_iff.1 (.one (v := Y.gauss.toList))) .one
  have a : ((Y.act D D 1).comp B.map).act (ball 0) ≤ ball 0 := by grw [act_comp, show B.map.act (ball 0) ≤ ball 0 from Bop.act_toMap_le fun i _ => by simpa using B.norm_w i, int]
  have b : (u.comp (Y.act D D 1)).act (ball 0) ≤ ball 0 := by grw [act_comp, int]; exact Bop.act_toMap_le fun _ i => by simpa using B.norm_u i
  clear_value u
  refine ⟨R, p.sites, p.Q, _, _, ⟨is.mem, is.algebraic ample, is.width, ?_⟩, is.sites, by simp only [p]; grind, p.on_Q, oφ,
    ⟨a, b, by simp only [Lin.Map.comp_apply, comm, idem, uw, implies_true]⟩, ⟨b, a, fun x => by simp only [Lin.Map.comp_apply, ← comm, idem, uw]⟩,
    is.space ▸ le_antisymm (image_le_iff.2 fun x _ => ?_) (image_le_iff.2 fun x m => ?_), idem, Y.on_frame D,
    le_antisymm (image_le_iff.2 fun x _ => ?_) fun x m => mem_image.2 ⟨u x, mem_top, back m⟩,
    fun E => ⟨Class.HasMap.comp (is.sites ▸ On.inl (Y.gauss.on_jet D E)) oφ, fun N ψ alg d f f' => ?_⟩⟩
  · rw [is.unit, ← Y.rk_frame, F.rk_frame ample, ← is.width, mul_div_cancel_right₀ _ (G.vol_pos R.width_pos).ne']
    exact congrArg _ (eq_inv_of_mul_eq_one_right (by simpa using! B.rank_q))
  · exact Lin.Map.mem_preimage.2 (mem_image.2 ⟨B.map (u (Y.act D D 1 x)), ⟨mem_image.2 ⟨_, mem_top, (comm x).symm⟩, fix.2 (by rw [uw])⟩, uw _⟩)
  · exact Lin.Map.mem_preimage.2 (mem_image.2 ⟨_, mem_top, congrArg u (back m)⟩)
  · exact Lin.Map.mem_preimage.2 ⟨mem_image.2 ⟨_, mem_top, rfl⟩, fix.2 ((comm _).trans (by rw [uw]; rfl))⟩
  rw [is.diagonal alg d ⟨ample, f.small, is.width ▸ f.wide⟩ f']
  refine image_le_iff.2 (image_le_iff.2 fun x m => ?_)
  have : x ∈ (Y.gauss.jet D E).preimage _ := (show Cover.mixed Y pt D N ψ ≤ _ from inf_le_right.trans (iInf_le _ E)) m.1
  simp only [Lin.Map.mem_preimage, Lin.Map.comp_apply] at this ⊢
  rwa [back ⟨m.1.1, m.2⟩]
end

variable {I : Type} {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {M : I → ℝ} {V : ValuedProd 𝒰 K M}

theorem _root_.SteinbergForms.Filling.Tends.range_eq [Countable I] {a : ∀ i, (K i).Map ι κ} {b c d} (h : Filling.Tends V a b) (k : Filling.Tends V c d)
    (e : ∀ i x, a i (c i (a i x)) = a i x) : (∀ x, b (d (b x)) = b x) ∧ V.lim (a · |>.range) = b.range := by
  refine ⟨fun x => congr($((h.comp (k.comp h)).unique h (.of_forall fun i => Lin.Map.ext (e i))) x), le_antisymm (fun x m => ?_) (by simpa using h.image_le fun _ => ⊤)⟩
  have := ((Filling.Tends.one.sub (h.comp k)).image_le (a · |>.range)).trans (V.lim_le_lim (Y := fun _ => ⊥) fun i => image_le_iff.2 (image_le_iff.2 fun x _ => by simp [e]))
  exact mem_image.2 ⟨d x, mem_top, .symm (by simpa [sub_eq_zero] using image_le_iff.1 this m)⟩

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {𝒴 : Sequence n V} {G : DimGroup} {Φ : Width →L[ℝ] Width}

theorem Sequence.Maps.packs (m : 𝒴.Maps G Φ) (L : 𝒴.Limit) : (m.target L).Packs (std n <| Φ ·) := fun w pos U u => by
  have := 𝒴.countable
  choose F inv using m.framed
  choose R T Q φ σ is sites off oQ oφ a b space idem oπ range jets using fun i =>
    Map.exists_pack (D := std n (Φ w)) (F i) (L.dim_eq i) (fun k => by simpa using (F i).pull_pos (inv i) pos k) (L.countable.union u)
  have width (i) : (R i).width = w := by simpa [inv] using (is i).2.2.1
  have sub := Set.iUnion_subset_iff.1 L.sites_eq.ge
  have le (i) : (R i).sites ⊆ L.sites ∪ ⋃ i, T i := sites i ▸ Set.union_subset_union (sub i) (Set.subset_iUnion ..)
  obtain ⟨N, lim, wide, -, eq⟩ := m.exists_isLim L (T := R) (L.countable.union (Set.countable_iUnion fun i => (sites i ▸ (R i).countable).mono Set.subset_union_right))
    fun i => ⟨(is i).1, (is i).2.1, width i, width i ▸ 𝒴.unit_eq i ▸ (is i).2.2.2, le i⟩
  obtain ⟨f, tf, left⟩ := Tame.exists_integral (V := V) (.of_forall 𝒴.scaled.pos) inferInstance (.of_forall (a · |>.left))
  obtain ⟨s, ts, right⟩ := Tame.exists_integral (V := V) (.of_forall 𝒴.scaled.pos) inferInstance (.of_forall (a · |>.right))
  have x := tf.range_eq ts (a · |>.eq); have y := ts.range_eq tf (b · |>.eq)
  have z := (L.tends_act (D := std n (Φ w)) (E := std n (Φ w)) (t := 0) (a := fun _ => 1) (by simp) (fun i => ⟨by simpa using Frames.List.Integral.one.vanishes, .one⟩)
    (.one le_rfl) (.of_forall fun _ => by simpa [Goes] using Filling.Tends.one)).range_eq .one idem
  replace off := Set.disjoint_union_left.1 (Set.disjoint_iUnion_right.2 off)
  replace oQ : ∀ᶠ i in 𝒰, On (⋃ i, T i) (Q i) := .of_forall fun i => On.mono (oQ i) (Set.subset_iUnion ..)
  have split : Map.Splits f s := ⟨left, right, x.1⟩
  refine ⟨⟨N, _, V.lim Q, f, ⟨_, lim⟩, wide, off.1, eq, V.on_lim oQ, eq ▸ tf.on (.of_forall fun i => On.mono (oφ i) (le i)), ?_, ?_, R, lim, by simp [eq], fun E =>
    ⟨_, (L.tends_jet E fun _ => Fibre.height_standard ..).comp tf, fun i => by
      rw [Lin.Map.comp_assoc]
      exact ⟨Class.HasMap.comp (on_scalarMap ..) (eq ▸ On.mono (jets i E).1 (le i)), fun N ψ a d f g => by rw [Lin.Map.image_comp, image_scalarMap]; exact (jets i E).2 N ψ a d f g⟩⟩⟩, off.2⟩
  · rw [split.onto, ← x.2, funext range, V.lim_inf_pow off.1 (.of_forall fun i => On.mono (oπ i) (sub i)) oQ, z.2]
  · rw [← lim.space, ← funext space, y.2]; exact split.isCompl ⟨right, left, y.1⟩

end SteinbergForms.Canonical
