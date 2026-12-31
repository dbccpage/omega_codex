import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Lech.GaussLength
import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.LimitFrames
import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Connectedness.NonSplitting

noncomputable section
namespace SteinbergForms.Canonical.Folding.LechKernels
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Filling Lin.Sub
open SteinbergRankThree (Bop)
open Cover.Lengths (value)
open Filling.Divisor (std deg)
open Lin.Map (mem_image image_le_iff)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply diag_mem)
variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {G : DimGroup} {D E : Filling.Divisor n} {S : Set Site} {ψ : Cell G}
set_option linter.unusedSectionVars false

section
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} [MulAction G P] {Y : Fibre n K} {X : Variety K G P} {pt : Y.Pt → P}

def kernel (F : Cover.Framed Y X pt) {d} (h : Y.dim = d) (D) (x : P) (ψ : Cell G) : K.Sub (Fin (d D)) := h ▸ F.Z D x ψ

theorem kernel_spec (F : Cover.Framed Y X pt) {d} (h : Y.dim = d) (D x ψ) : letI π : K.Map (Fin (d D)) (Fin (d D)) := h ▸ Y.act D D 1
    rk (kernel F h D x ψ) = Y.unit * D.volume - exc (Y.frame D) (F.Z D x ψ) ∧ On Y.sites (kernel F h D x ψ) ∧ kernel F h D x ψ ≤ π.range ∧ ∀ x, π (π x) = π x := by
  subst h
  exact ⟨by rw [excess_of_ge₂ (F.le ..), Y.rk_frame, sub_sub_cancel]; rfl, F.on .., F.le .., fun x => congr($((Frames.Acts.one (Y := Y.toFrames) (le_refl D)).comp_one) x)⟩

theorem image_kernel (F : Cover.Framed Y X pt) {d a} (h : Y.dim = d) (k : Y.Acts D E a) (u : D.Ample) (v : E.Ample) (x ψ) :
    (h ▸ Y.act D E a : K.Map (Fin (d D)) (Fin (d E))).image (kernel F h D x ψ) ≤ kernel F h E x ψ := by subst h; exact F.stable k u v ..

theorem length_le_rank {u} (unit : Y.Unital u) (s) : Y.gauss.length 0 1 s ≤ Y.gauss.rank (u * s) := by
  refine (Y.gauss.length_le zero_le_one s).trans ?_
  rw [sub_zero, one_mul]
  refine Y.gauss.mean.mono_ae ((unit.unit.filter_mono Y.gauss.ae_le).mono fun y h => ?_)
  have k := (Bop.val (u y)).rk_ker_add_range
  rw [← Bop.span_lattice, h] at k
  rw [Pi.mul_apply, Bop.rank, Bop.rank, map_mul, show (Bop.val (u y) * Bop.val (s y)).range = (Bop.val (u y)).image (Bop.val (s y)).range from Lin.Map.image_comp ..,
    Lin.Map.rk_image (Bop.val (u y)), excess_eq_rank_sub_rank_inf₂]
  simp at k; linarith [rk_mono (inf_le_right (a := (Bop.val (s y)).range) (b := (Bop.val (u y)).ker)), show rk (Bop.val (u y)).ker = 0 by simp [k]]

variable (Y) in
theorem exists_unit (D) (c : S.Countable) : ∃ r ∈ Y.forms D, Off S r ∧ (∀ᶠ y in Y.gauss.mean.ae, Bop.Deep 0 (r y)) ∧ (D.Ample → ∀ θ ≥ 0, θ ≤ Y.gauss.length 0 θ r) := by
  by_cases p : D.Ample
  · obtain ⟨s, i, o, h⟩ := Y.gauss.exists_full p c
    replace i := i.vanishes.vanishes_power_mul (Y.gauss.height D)
    exact ⟨_, i.mem, .mul .pw o, i.ae.mono fun _ l => Bop.deep_iff.2 (l.trans (by simp)), fun _ θ z => by simpa [Frames.List.length_power_mul, Frames.List.depth] using h θ z⟩
  · exact ⟨0, zero_mem _, .zero, .of_forall fun _ => Bop.deep_iff.2 (by simp), (absurd · p)⟩

theorem exists_pack (F : Cover.Framed Y X pt) {d} (h : Y.dim = d) (ample : D.Ample) (count : S.Countable) : ∃ (R : Frame K G P) (T : _) (Q : _) (φ : K.Map Unit (Fin (d D))) (σ : _),
    (R ∈ X.full.frames ∧ Cover.Algebraic Y pt R ∧ R.width = F.width (deg D) ∧ R.unit = Y.unit * D.volume / G.vol R.width / d D ∧
      ∀ x ψ, φ.image (R.K x ψ) ≤ kernel F h D x ψ) ∧ R.sites = Y.sites ∪ T ∧ Disjoint S T ∧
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
  refine ⟨R, p.sites, p.Q, _, _, ⟨is.mem, is.algebraic ample, is.width, ?_, fun x ψ => ?_⟩, is.sites, by simp only [p]; grind, p.on_Q, oφ,
    ⟨a, b, by simp only [Lin.Map.comp_apply, comm, idem, uw, implies_true]⟩, ⟨b, a, fun x => by simp only [Lin.Map.comp_apply, ← comm, idem, uw]⟩,
    is.space ▸ le_antisymm (image_le_iff.2 fun x _ => ?_) (image_le_iff.2 fun x m => ?_), idem, Y.on_frame D,
    le_antisymm (image_le_iff.2 fun x _ => ?_) fun x m => mem_image.2 ⟨u x, mem_top, back m⟩,
    fun E => ⟨Class.HasMap.comp (is.sites ▸ On.inl (Y.gauss.on_jet D E)) oφ, fun N ψ alg d f f' => ?_⟩⟩
  · rw [is.unit, ← Y.rk_frame, F.rk_frame ample, ← is.width, mul_div_cancel_right₀ _ (G.vol_pos R.width_pos).ne']
    exact congrArg _ (eq_inv_of_mul_eq_one_right (by simpa using! B.rank_q))
  · rw [is.K]
    refine image_le_iff.2 (image_le_iff.2 fun z m => ?_)
    simp only [Lin.Map.mem_preimage, Lin.Map.comp_apply]
    rw [back ⟨F.le _ _ _ m.1, m.2⟩]; exact m.1
  · exact Lin.Map.mem_preimage.2 (mem_image.2 ⟨B.map (u (Y.act D D 1 x)), ⟨mem_image.2 ⟨_, mem_top, (comm x).symm⟩, fix.2 (by rw [uw])⟩, uw _⟩)
  · exact Lin.Map.mem_preimage.2 (mem_image.2 ⟨_, mem_top, congrArg u (back m)⟩)
  · exact Lin.Map.mem_preimage.2 ⟨mem_image.2 ⟨_, mem_top, rfl⟩, fix.2 ((comm _).trans (by rw [uw]; rfl))⟩
  rw [is.diagonal alg d ⟨ample, f.small, is.width ▸ f.wide⟩ f']
  refine image_le_iff.2 (image_le_iff.2 fun x m => ?_)
  have : x ∈ (Y.gauss.jet D E).preimage _ := (show Cover.mixed Y pt D N ψ ≤ _ from inf_le_right.trans (iInf_le _ E)) m.1
  simp only [Lin.Map.mem_preimage, Lin.Map.comp_apply] at this ⊢
  rwa [back ⟨m.1.1, m.2⟩]
end

variable {I : Type} {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {M : I → ℝ} {V : ValuedProd 𝒰 K M} {𝒴 : Sequence n V}
  {Φ : Width →L[ℝ] Width} {m : 𝒴.Maps G Φ} (L : 𝒴.Limit) {d e : Fin 2 → ℝ} {f : L.Pt → Bop V.K}

def Plain (d : Fin 2 → ℝ) (f : L.Pt → Bop V.K) : Prop := f ∈ L.forms (std n d) ∧ Off L.sites f ∧ ∃ a : 𝒴.Fun,
  (∀ i, a i ∈ (𝒴.Y i).forms (std n d) ∧ Off L.sites (a i) ∧ ∀ᶠ y in (𝒴.Y i).gauss.mean.ae, Bop.Deep 0 (a i y)) ∧ ∀ᶠ x in L.large, Goes V (fun i => a i (L.pt x i)) (f x)

theorem exists_plain (h : L.gauss.Integral (std n d) f) (o : Off L.sites f) (pos : Width.Pos e) : ∃ c, 1 ≤ L.gauss.rank c ∧ Plain L e c ∧ Plain L (d + e) (f * c) := by
  have := 𝒴.countable
  obtain ⟨u, p, unit, ou, ⟨⟨A, a, ta⟩, dp⟩, op, gp, k⟩ := L.fraction (J := Unit) L.countable fun _ => ⟨Fibre.integral_iff.1 h, o⟩
  obtain ⟨q, ⟨⟨B, b, tb⟩, dq⟩, oq, gq⟩ := k ()
  simp only [zero_mul] at dp dq
  choose r mr or dr full using fun i => exists_unit (𝒴.Y i) (std n e - A i - (B i - std n d)) L.countable
  have lb (i) := sub_nonneg.2 (b i).1
  obtain ⟨s, ms, os, gs⟩ := L.exists_form (D := std n e) (t := 0) (a := r) ⟨⟨fun _ => std n e, fun i =>
    ⟨le_rfl, (𝒴.Y i).forms_mono ((sub_le_self _ (lb i)).trans (sub_le_self _ (a i).1)) (mr i)⟩, tendsto_const_nhds⟩, by simpa only [zero_mul]⟩ or
  have goes {a : 𝒴.Fun} {g : L.Pt → _} (h : ∀ᶠ x in L.large, Goes V (fun i => a i (L.pt x i)) (g x)) : ∀ᶠ x in L.large, Goes V (fun i => (a i * r i) (L.pt x i)) (g x * s x) :=
    (h.and gs).mono fun _ h => by simp only [Goes, Pi.mul_apply, map_mul]; exact h.1.comp h.2
  have mem : u * s ∈ L.forms (std n e) := L.mul_mem' unit.mem ms
  refine ⟨u * s, ?_, ⟨mem, ou.mul os, _, fun i => ⟨(𝒴.Y i).forms_mono (sub_le_self _ (lb i)) ((𝒴.Y i).mul_mem' (a i).2 (mr i)), (op i).mul (or i),
    ((dp i).and (dr i)).mono fun _ h => h.1.mul h.2⟩, goes gp⟩, L.mul_mem' h.mem mem (map_add ..).symm, o.mul (ou.mul os), fun i => q i * r i, fun i =>
    ⟨(𝒴.Y i).forms_mono (sub_le_self _ (a i).1) ((𝒴.Y i).mul_mem' (b i).2 (mr i) (by rw [map_add]; abel)), (oq i).mul (or i), ((dq i).and (dr i)).mono fun _ h => h.1.mul h.2⟩,
    by rw [← mul_assoc]; exact goes gq⟩
  have one : 1 ≤ L.gauss.length 0 1 s := ge_of_tendsto (L.tendsto_length (gs.filter_mono L.gauss.ae_le) 0 1) <| by
    have t := (ta.const_sub e).sub (tb.sub_const d)
    simp only [map_zero, Divisor.deg_std, sub_self, sub_zero] at t
    filter_upwards [t.eventually (Width.isOpen_pos.mem_nhds pos)] with i z
    simpa [one_le_div (𝒴.scaled.pos i)] using full i (fun k => by simpa using z k) _ (𝒴.scaled.pos i).le
  exact one.trans (length_le_rank unit s)

variable (F : ∀ i, Cover.Framed (𝒴.Y i) (m.X i) (m.pt i)) (inv : ∀ i w, (F i).width (Φ w) = w)

def limit (d : Fin 2 → ℝ) (ψ : Cell G) (y : L.Pt) := V.lim fun i => kernel (F i) (L.dim_eq i) (std n d) (m.pt i (L.pt y i)) ψ

include inv in
theorem exists_limit_pack {w : Width} {U : Set Site} (pos : w.Pos) (u : U.Countable) :
    ∃ p : (m.target L).Pack w (std n (Φ w)), Disjoint U p.sites ∧ ∀ ψ y, p.φ.image (p.R.K y ψ) ≤ limit L F (Φ w) ψ y := by
  have := 𝒴.countable
  choose R T Q φ σ is sites off oQ oφ a b space idem oπ range jets using fun i =>
    exists_pack (D := std n (Φ w)) (F i) (L.dim_eq i) (fun k => by simpa using (F i).pull_pos (inv i) pos k) (L.countable.union u)
  have width (i) : (R i).width = w := by simpa [inv] using (is i).2.2.1
  have sub := Set.iUnion_subset_iff.1 L.sites_eq.ge
  have le (i) : (R i).sites ⊆ L.sites ∪ ⋃ i, T i := sites i ▸ Set.union_subset_union (sub i) (Set.subset_iUnion ..)
  obtain ⟨N, lim, wide, -, eq⟩ := m.exists_isLim L (T := R) (L.countable.union (Set.countable_iUnion fun i => (sites i ▸ (R i).countable).mono Set.subset_union_right))
    fun i => ⟨(is i).1, (is i).2.1, width i, width i ▸ 𝒴.unit_eq i ▸ (is i).2.2.2.1, le i⟩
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
      exact ⟨Class.HasMap.comp (on_scalarMap ..) (eq ▸ On.mono (jets i E).1 (le i)), fun N ψ a d f g => by rw [Lin.Map.image_comp, image_scalarMap]; exact (jets i E).2 N ψ a d f g⟩⟩⟩, off.2,
    fun ψ y => (lim.K y ψ ▸ tf.image_le _).trans (V.lim_le_lim fun i => (is i).2.2.2.2 ..)⟩
  · rw [split.onto, ← x.2, funext range, V.lim_inf_pow off.1 (.of_forall fun i => On.mono (oπ i) (sub i)) oQ, z.2]
  · rw [← lim.space, ← funext space, y.2]; exact split.isCompl ⟨right, left, y.1⟩

theorem limit_le (d ψ y) : limit L F d ψ y ≤ L.frame _ := by
  have := 𝒴.countable
  have k (i) := kernel_spec (F i) (L.dim_eq i) (std n d) (m.pt i (L.pt y i)) ψ
  exact (V.lim_le_lim (k · |>.2.2.1)).trans_eq ((L.tends_act (D := std n d) (E := std n d) (t := 0) (a := fun _ => 1) (by simp)
    (fun i => ⟨by simpa using Frames.List.Integral.one.vanishes, .one⟩) (.one le_rfl) (.of_forall fun _ => by simpa [Goes] using Filling.Tends.one)).range_eq .one (k · |>.2.2.2)).2

variable {L} in
theorem Plain.acts (h : Plain L (e - d) f) : L.Acts (std n d) (std n e) f := ⟨by simpa using h.1, h.2.1⟩

theorem Plain.image_le (h : Plain L (e - d) f) (p : Width.Pos d) (q : Width.Pos e) (ψ y) : (L.act _ _ f).image (limit L F d ψ y) ≤ limit L F e ψ y := by
  have := 𝒴.countable
  obtain ⟨a, k, goes⟩ := h.2.2
  simp only [map_sub] at k
  exact ((L.tends_act (t := 0) (by simp) (fun i => ⟨((𝒴.Y i).gauss.vanishes_iff_ae (k i).1).2 (by simpa [Bop.deep_iff] using (k i).2.2), (k i).2.1⟩) h.acts
    (goes.filter_mono L.gauss.ae_le)).image_le _).trans (V.lim_le_lim fun i => image_kernel _ _ ⟨(k i).1, (k i).2.1.mono (Set.iUnion_subset_iff.1 L.sites_eq.ge i)⟩
      (by simpa [Divisor.Ample] using p ·) (by simpa [Divisor.Ample] using q ·) ..)

include inv

theorem excess_limit {w : Width} (p : w.Pos) (ψ y) : letI e := exc (L.frame _) (limit L F (Φ w) ψ y); letI r := rk (L.frame (std n (Φ 1))) * ψ.area
    e ≤ r ∧ (Suits (m.target L) w ψ → e = r) := by
  have := 𝒴.countable
  have ample (i) {w : Width} (p : w.Pos) : (std n (Φ w)).Ample := fun k => by simpa using (F i).pull_pos (inv i) p k
  have e (i) : rk (L.frame (std n (Φ 1))) = (F i).degree := by simpa [inv, Frames.rk_frame, L.unit_eq, 𝒴.unit_eq] using (F i).rk_frame (ample i Width.pos_one)
  have t := (V.tendsto_rk fun i => kernel (F i) (L.dim_eq i) (std n (Φ w)) (m.pt i (L.pt y i)) ψ).const_sub (𝒴.unit * (std n (Φ w)).volume)
  simp only [(kernel_spec ..).1, 𝒴.unit_eq, sub_sub_cancel] at t
  rw [excess_of_ge₂ (limit_le ..), L.rk_frame, L.unit_eq]
  exact ⟨le_of_tendsto' t fun i => e i ▸ (F i).excess_frame_Z_le_degree_mul_area (ample i p) .., fun s => tendsto_nhds_unique t (tendsto_const_nhds.congr fun i => e i ▸
    ((F i).excess_frame_Z_eq_degree_mul_area ⟨ample i p, s.2.1.trans (m.nhd_eq i).ge, by simpa [m.bound_eq, inv] using s.2.2⟩ _).symm)⟩

theorem image_limit {v w : Width} (s : Suits (m.target L) v ψ) (p : w.Pos) (h : L.Acts (std n (Φ v)) (std n (Φ w)) f) (y) :
    (L.act _ _ f).image (limit L F (Φ v) ψ y) ≤ limit L F (Φ w) ψ y := by
  wlog int : L.gauss.Integral (std n (Φ w - Φ v)) f generalizing f
  · obtain ⟨t, int⟩ := (L.gauss.eventually_integral h.mem).exists
    have o : (Bop.power V.K t).1.On L.sitesᶜ := Bop.on_power ..
    have := this ((Frames.Acts.const o).mul h) (by rwa [map_sub])
    rwa [(Frames.Acts.const o).act_mul h, L.act_const _ o, Lin.Map.comp_assoc, h.one_comp, Lin.Map.image_comp, show Bop.val (Bop.power V.K t).1 = scalarMap t from rfl,
      FilledFibreForms.diag_scalarMap, image_scalarMap] at this
  obtain ⟨i⟩ := 𝒰.nonempty_of_mem univ_mem
  have pos {w} := (F i).pull_pos (inv i) (w := w)
  refine excess_eq_zero₂.1 (le_antisymm ?_ (exc_nonneg ..))
  refine ge_of_tendsto ((((continuous_const (y := rk (L.frame (std n (Φ v))))).sub ((Divisor.continuous_volume (std n (Φ v)) 0).const_mul L.unit)).tendsto' 1 0
    (by simp [L.rk_frame])).mono_left (nhdsWithin_le_nhds (s := .Iio 1))) (mem_of_superset (Ioo_mem_nhdsLT one_pos) fun t ⟨t₀, t₁⟩ => ?_)
  obtain ⟨c, one, a, b⟩ := exists_plain L (e := Φ v - Φ (t • v)) int h.off fun k => by simpa using mul_lt_of_lt_one_left (pos s.1 k) t₁
  rw [sub_add_sub_cancel] at b
  have z := s.1.smul t₀
  have x := a.image_le L F (pos z) (pos s.1) ψ y
  replace b := b.image_le L F (pos z) (pos p) ψ y
  rw [h.act_mul a.acts, Lin.Map.image_comp] at b
  refine (excess_mono₃ le_rfl b).trans ((Lin.Map.excess_image_le₄ ..).trans ?_)
  have l := (Lin.Map.excess_image_le₄ (L.act _ (std n (Φ v)) c) ..).trans (excess_limit L F inv z ψ y).1
  have k := (excess_limit L F inv s.1 ψ y).2 s
  have r := (le_mul_of_one_le_right (rk_nonneg _) one).trans (L.gauss.le_rk_act a.acts)
  rw [excess_of_ge₂ (Lin.Map.image_mono _ (limit_le ..)), a.acts.image_frame] at l; rw [excess_of_ge₂ (limit_le ..)] at k; rw [L.rk_frame] at r
  simp only [Pi.sub_apply, excess_of_ge₂ x, add_zero, ← map_smul]; linarith

end SteinbergForms.Canonical.Folding.LechKernels

namespace SteinbergForms.Canonical
open GaussianFoundations Maass RankTwoForms Filling Folding Folding.LechKernels

theorem Sequence.Maps.nonempty_kernels [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {G : DimGroup} {I : Type} {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)]
    [∀ i, ValuedField (K i)] {M : I → ℝ} {V : ValuedProd 𝒰 K M} {𝒴 : Sequence n V} {Φ : Width →L[ℝ] Width} (m : 𝒴.Maps G Φ) (L : 𝒴.Limit) {σ : PairedFactors.Scales}
    (e : ∀ w, σ.div w = Filling.Divisor.std n (Φ w)) : Nonempty (Folding.Kernels (m.target L) σ) := by
  have := 𝒴.countable
  choose F inv using m.framed
  suffices ∀ div : Width → Filling.Divisor n, div = (.std n <| Φ ·) → ∃ Z : ∀ w, Cell G → L.Pt → V.K.Sub (Fin (L.dim (div w))), (∀ w ψ y, Z w ψ y ≤ L.frame _) ∧
      (∀ w ψ y, On L.sites (Z w ψ y)) ∧ (∀ {w ψ}, Suits (m.target L) w ψ → ∀ y, exc (L.frame _) (Z w ψ y) = rk (L.frame (div 1)) * ψ.area) ∧
      (∀ {v w ψ f}, Suits (m.target L) v ψ → Width.Pos w → L.Acts (div v) (div w) f → ∀ y, (L.act _ _ f).image (Z v ψ y) ≤ Z w ψ y) ∧
      ∀ {w} {U : Set Site}, Width.Pos w → U.Countable → ∃ p : (m.target L).Pack w (div w), Disjoint U p.sites ∧ ∀ ψ y, p.φ.image (p.R.K y ψ) ≤ Z w ψ y from
    let ⟨Z, a, b, c, d, f⟩ := this σ.div (funext e); ⟨Z, a, b, c, d, f⟩
  rintro _ rfl
  exact ⟨fun w => limit L F (Φ w), fun _ => limit_le L F _, fun _ _ _ => V.on_lim (.of_forall fun i => On.mono (kernel_spec ..).2.1 (Set.iUnion_subset_iff.1 L.sites_eq.ge i)),
    fun s y => (excess_limit L F inv s.1 _ y).2 s, image_limit L F inv, exists_limit_pack L F inv⟩

end SteinbergForms.Canonical
