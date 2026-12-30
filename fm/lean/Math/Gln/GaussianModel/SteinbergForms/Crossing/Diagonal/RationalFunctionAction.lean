import Gln.GaussianModel.SteinbergForms.Crossing.Diagonal.ThinFibres
import Gln.GaussianModel.SteinbergForms.Crossing.Sections.PairingLimit

noncomputable section
namespace SteinbergForms.Crossing.Diagonal
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Filling Cover Lin.Sub
open RankTwoForms.ValuedField hiding Lies Apart
open SteinbergRankThree (Bop)
open Filling.Divisor (deg std volume)
open Sections (Mapping)
open Lengths (value Reads)
open HodgeMetricFramesVote (ev Approx)
open Lin.Map (image_le_iff mem_image mem_preimage)

variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {G : DimGroup} {μ : Mapping G Y} {U : Set Site}
  {H H' D D' : Filling.Divisor n} {α : Cell G} {g : G} {p q : Y.Pt → Bop K} {η ε : ℝ}
set_option linter.unusedSectionVars false

theorem ev_pair (y) : ev (.of fun i (_ : Unit) => Sum.elim (fun _ : Unit => p) (fun _ : Unit => q) i) y = (Bop.val (p y)).pair (Bop.val (q y)) := by
  ext _ (_ | _) <;> simp [HodgeMetricFramesVote.ev_apply]

theorem Ratio.perm (h : Ratio μ η p q) (π : Equiv.Perm Site) : Ratio μ η (π • p) (π • q) := let ⟨_, m, l⟩ := h
  ⟨_, (Canonical.Labels.exprs ..).perm π m, l.trans_eq' (congrArg _ (funext fun y => by 
    rw [← (GaussianFoundations.perm π).excess_hom_eq, ← (GaussianFoundations.perm π).rk_eq]; refine congr(exc $(?_) _ + rk $(?_)) <;> simp))⟩

theorem Ratio.exists_off (h : Ratio μ η p q) (u : U.Countable) (a : p ∈ Y.ringOff U) (b : q ∈ Y.ringOff U) : ∃ (κ : Type) (_ : Fintype κ) (T : κ → Frame K G μ.P) (ψ R : _),
    (∀ i, μ.V.Fits (T i) (ψ i) ∧ Disjoint U (T i).sites) ∧ On Uᶜ R ∧ (Y.gauss.mean fun y =>
      letI A := relImage R (Frame.block T ψ (μ.φ.pt y)); exc ((Bop.val (p y)).pair (Bop.val (q y))).range A + rk (A.relImage ⊥)) ≤ η := by
  obtain ⟨_, ⟨κ, _, B, R, rfl⟩, l⟩ := h
  choose N ψ f eq using fun i => (B i).2
  obtain ⟨S, s, o⟩ := GaussianFoundations.exists_on R
  obtain ⟨W, w, lies⟩ := Y.exists_sites (a := (cond · p q)) (Bool.forall_bool.2 ⟨b.1, a.1⟩)
  obtain ⟨π, fix, off⟩ := exists_perm_disjoint (w.mono (Set.sdiff_subset (t := U))) (s.union (Set.countable_iUnion (N · |>.countable))) u Set.disjoint_sdiff_right
  refine ⟨κ, .ofFinite κ, (N · |>.move π), ψ, GaussianFoundations.perm π R, fun i => ⟨(f i).move π, off.mono_right (Set.image_mono fun _ m => .inr (Set.mem_iUnion_of_mem i m))⟩,
    On.compl (On.image (On.inl o) π) off, l.trans_eq' (congrArg _ (funext fun y => ?_))⟩
  rw [← (GaussianFoundations.perm π).excess_hom_eq, ← (GaussianFoundations.perm π).rk_eq, On.fixed (on_range (.pair (f := Bop.val (p y)) (g := Bop.val (q y)) (On.inter (lies true y) (a.2 y)) (On.inter (lies false y) (b.2 y)))) fix]
  refine congr(exc _ $(?_) + rk $(?_)) <;> simp [Frame.block, ← eq]

theorem move_mem {a} (h : a ∈ Y.ringOff U) (u) : a ∘ μ.T.move u ∈ Y.ringOff U := ⟨⟨_, μ.T.move_mem u h.1.choose_spec⟩, fun _ => h.2 _⟩

theorem excess_graph_eq_rank_copair (t : SideOperator K) (A) : exc A t.graph = rk (((-t).copair 1).image A) := by
  rw [Lin.Map.rk_image]; congr 1; ext; simp [Lin.Map.mem_graph, neg_add_eq_zero]

def strain (Z A B : K.Sub Unit) (p p' q q' : SideOperator K) : K.Sub Unit := (q.copair (-q')).image (agree Z A B p p')

theorem strain_le {Z A B : K.Sub Unit} {p p' q q' t : SideOperator K} (h : t.image Z ≤ Z) : strain Z A B p p' q q' ≤ (q - t * p).image A ⊔ (q' - t * p').image B ⊔ Z :=
  image_le_iff.2 <| rel_le_iff.2 fun x y r => have ⟨⟨a, b⟩, z⟩ := rel_agree.1 r; mem_preimage.2 <| Lin.Sub.mem_sup.2
    ⟨_, Lin.Sub.mem_sup.2 ⟨_, mem_image.2 ⟨x, a, rfl⟩, _, mem_image.2 ⟨-y, neg_mem b, rfl⟩, rfl⟩, _, h (mem_image.2 ⟨_, z, rfl⟩), by simp; abel⟩

theorem reads_strain {Z X A B} {p' q' : SideOperator K} (z : Reads Y Z X) (a : On Y.sitesᶜ A) (b : On Y.sitesᶜ B) (h : p ∈ Y.ringOff Y.sites) (k : q ∈ Y.ringOff Y.sites)
    (h' : (On Y.sitesᶜ).HasMap p') (k' : (On Y.sitesᶜ).HasMap q') :
    Reads Y (fun y => strain (Z y) A B (Bop.val (p y)) p' (Bop.val (q y)) q') (strain X A B (Bop.val (Y.gauss.value p)) p' (Bop.val (Y.gauss.value q)) q') := by
  have e (a : Bop K) (v : SideOperator K) : ((Bop.val a).copair (-v)).graph = ((Lin.Map.ofMat (Mat.fst.comp .fst)).pair (.ofMat .snd + v.comp (.ofMat (Mat.snd.comp .fst)))).preimage (ratio 1 a) := by
    rw [show ratio 1 a = (Bop.val a).graph from rel_ext fun _ _ => by rw [Lin.Map.rel_graph]; simp [ratio, Lin.Sub.Rel, Sum.elim_eq_iff]]
    ext; simp [Lin.Map.mem_graph, add_neg_eq_iff_eq_add]; rfl
  have r {p} {v : SideOperator K} (h : p ∈ Y.ringOff Y.sites) (o : (On Y.sitesᶜ).HasMap v) :
      Reads Y (fun y => ((Bop.val (p y)).copair (-v)).graph) ((Bop.val (Y.gauss.value p)).copair (-v)).graph := by
    simp only [e]
    exact (((Y.gauss.value_one ▸ Reads.ratio (one_mem _) h :).comap _).inf (.const (Class.HasMap.pair (.ofMat _) (.add (.ofMat _) (o.comp (.ofMat _)))))).map _
  exact (r k k').relImage ((Reads.const ((On _).prod a b)).inf (((z.comap _).inf (r h h')).map _))

namespace End.Faces
variable {E : End Y H} {E' : End Y H'} (h : E.Faces E') (all : μ.V.frames ⊆ μ.var.frames)
include h all

set_option maxHeartbeats 600000 in
theorem thin_agree {Z u} (turn : Turns μ Z g u) (r : Ratio μ η p q) (pos : 0 < η) (c : U.Countable) (le : E.home ∪ E.spare ⊆ U) (le' : E'.home ∪ E'.spare ⊆ U)
    (a : p ∈ Y.forms (D' - D) ∧ Off U p) (b : q ∈ Y.forms (D' - D) ∧ Off U q) (amp : D.Ample) (l : deg D ≤ deg D') (l' : deg D' ≤ deg H') : ∀ᶠ α in G.thin,
    letI R (p) := agree (E.R H ⊓ E'.fib μ D' α g) (E.R H ⊓ E'.R D') (E.R H ⊓ E'.R D) (E.op (p ∘ μ.T.move u)) (E'.op p)
    exc (R p) (R q) ≤ 6 * η * (rk (E.R H) * E'.mass μ α) := by
  have amp' : D'.Ample := fun k => (amp k).trans_le (l k)
  have s : E.sites ⊆ U := le.trans' (Set.union_subset_union_left _ E.auxiliary_le); have s' : E'.sites ⊆ U := le'.trans' (Set.union_subset_union_left _ E'.auxiliary_le)
  have mem {p S} (a : p ∈ Y.forms (D' - D) ∧ Off U p) (l : S ⊆ U) : p ∈ Y.ringOff S := ⟨⟨_, a.1⟩, a.2.mono l⟩
  obtain ⟨κ, _, T, ψ, R, fits, o, small⟩ := r.exists_off c (mem a le_rfl) (mem b le_rfl)
  let A (x) := relImage R (Frame.block T ψ x)
  have acts : ∀ i, Y.Acts D D' (Sum.elim (fun _ : Unit => p) (fun _ : Unit => q) i) := Sum.rec (fun _ => ⟨a.1, a.2.mono (h.sub.trans s)⟩) fun _ => ⟨b.1, b.2.mono (h.sub.trans s)⟩
  have approx : Approx Y μ.φ.good (A <| μ.φ.pt ·) := (Approx.pi fun i => μ.φ.approx_K (all (fits i).1.mem) _).relImage R
  have gauss : Y.gauss.mean ∈ μ.φ.good := μ.T.vertex_zero ▸ μ.φ.vertex_mem 1 0
  have e₁ := Approx.mean_excess_move μ.T gauss (Approx.range (g := .of fun i (_ : Unit) => Sum.elim (fun _ : Unit => p) (fun _ : Unit => q) i) fun i _ => (acts i).1) approx (μ.φ.map_mem gauss u)
  have e₂ := Approx.mean_rk μ.T gauss (approx.comap .inr) (μ.φ.map_mem gauss u)
  simp only [ev_pair, ← relImage_bot] at e₁ e₂; rw [Weight.map_add] at small
  filter_upwards [μ.framed.thin_excess_column_le (c := 2 * η) amp amp' acts (fits · |>.1) (fun i => (fits i).2.mono_left (h.sub.trans s)) (On.mono o (Set.compl_subset_compl.2 (h.sub.trans s)))
    (by simp only [ev_pair]; linarith [Y.gauss.mean.nonneg fun y => rk_nonneg ((A (μ.φ.pt y)).relImage ⊥)]), μ.framed.thin_fits amp'] with α thin f
  have right {p} (a : p ∈ Y.forms (D' - D) ∧ Off U p) := h.off_right (mem a le') (a.2.mono s)
  have k := reads_strain (h.reads μ D' α g) (On.compl (E'.on_R D') (h.2.mono_left h.sub)) (On.compl (E'.on_R D) (h.2.mono_left h.sub)) (move_mem (μ := μ) (mem a (h.sub.trans s)) u)
    (move_mem (μ := μ) (mem b (h.sub.trans s)) u) (On.mono (right a) (Set.compl_subset_compl.2 h.sub)) (On.mono (right b) (Set.compl_subset_compl.2 h.sub))
  rw [← h.op_eq, ← h.op_eq] at k
  have row {p} (a : p ∈ Y.forms (D' - D) ∧ Off U p) := (h.off_left (move_mem (μ := μ) (mem a le) u)).copair (.neg (On.mono (right a) (Set.compl_subset_compl.2 le_sup_right)))
  have jets := E.excess_inf_jets_eq_rank_mul h.one k (h.reads μ D' α g) ((row b).image ((On _).inf ((On _).prod (h.off_R _) (h.off_R _)) ((row a).preimage (h.off_fib μ D' α g)))) (h.off_fib μ D' α g)
  have m₀ : 0 ≤ E'.mass μ α := mul_nonneg (rk_nonneg _) (mul_nonneg μ.framed.degree_pos.le α.area_nonneg)
  refine le_trans ?_ (jets.trans_le ?_)
  · refine (excess_mono₃ le_rfl (rel_le_iff.2 fun x y r => ?_)).trans ((Twigs.excess_inf_eq_of_le₂ le_rfl).trans_le ((Twigs.excess_preimage₃ (f := (E.op (q ∘ μ.T.move u)).copair (-E'.op q)) _
      (E'.fib μ D' α g ⊓ E.R H)).trans_le (le_of_le_of_eq (excess_mono₃ (le_inf ?_ (Lin.Map.image_mono _ ?_)) le_rfl) (Twigs.excess_inf_eq_of_le₂ inf_le_left))))
    · exact ⟨r.2.1, inf_comm (E.R H) _ ▸ r.1⟩
    · refine image_le_iff.2 (rel_le_iff.2 fun x y r => mem_preimage.2 ?_)
      obtain ⟨⟨c, d⟩, -⟩ := rel_agree.1 r
      simpa [sub_eq_add_neg] using sub_mem (left_jets (move_mem (μ := μ) (mem b le) u) (mem_image.2 ⟨x, c.1, rfl⟩))
        (Const.keeps ⟨E.on_R H, h.2.symm⟩ (mem b le') (b.2.mono s) (mem_image.2 ⟨y, d.1, rfl⟩))
    unfold agree; gcongr <;> exact inf_le_right
  rw [k.excess_eq_gauss_mean (h.reads μ D' α g), mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((Y.gauss.mean.mono_ae (g := fun y => letI y := μ.T.move u y; (2 * (exc ((Bop.val (p y)).pair (Bop.val (q y))).range (A (μ.φ.pt y)) +
    rk ((A (μ.φ.pt y)).relImage ⊥)) + 4 * η) * E'.mass μ α) ?_).trans ?_) (rk_nonneg _)
  swap; · grw [Weight.mul_const, Weight.map_add, Weight.const_mul, Weight.map_add, e₁, e₂, small]; simp; linarith
  filter_upwards [μ.framed.generic.eventually ((μ.V.tendsto_smul_generic g⁻¹).eventually thin), turn.pt] with y thin e
  obtain ⟨t, off, near⟩ := exists_slope (A := A (g⁻¹ • μ.φ.pt y)) c ((On _).relImage o ((On _).pi fun i => On.compl (Frame.on_K ..) (fits i).2)) pos
  have const : (fun _ => t) ∈ E'.ring := ⟨⟨_, Y.const_mem t⟩, fun _ => On.mono off (Set.compl_subset_compl.2 le')⟩
  have diff : q - (fun _ => t) * p ∈ Y.forms (D' - D) ∧ Off U (q - (fun _ => t) * p) := ⟨sub_mem b.1 (Y.mul_mem' (Y.const_mem t) a.1), b.2.sub (.mul (fun _ => off) a.2)⟩
  have x := E'.excess_image_ker_eq_rank_mul_mass μ (g := g) ((diff.2.mono s') (μ.T.move u y)) f l' y
  have z := thin (Sum.elim (fun _ => -t) 1) (Sum.rec (fun _ => Class.HasMap.neg (On.mono off (Set.compl_subset_compl.2 (h.sub.trans s)))) fun _ => Class.HasMap.one)
  rw [show rowOf (Sum.elim (fun _ : Unit => -t) (1 : Unit → _)) = (-Bop.val t).copair 1 by ext; simp, ← excess_graph_eq_rank_copair,
    show ∑ i, _ = q - (fun _ => t) * p by ext1; simp [sub_eq_neg_add]] at z
  have w : (q (μ.T.move u y) - t * p (μ.T.move u y)).rank = exc ((Bop.val (p (μ.T.move u y))).pair (Bop.val (q (μ.T.move u y)))).range (Bop.val t).graph := by
    rw [excess_graph_eq_rank_copair, ← Lin.Map.image_comp, Bop.rank]; congr 2; ext; simp [sub_eq_neg_add]
  have v : Y.Acts D D' _ := ⟨diff.1, diff.2.mono (h.sub.trans s)⟩
  have := E'.excess_push₃ l' (on_range (On.mono (v.on (Off.right (mem diff le').2)) (Set.union_subset E'.sites_subset_compl_spare le_rfl)))
    (On.mono (μ.framed.on D' (g⁻¹ • μ.φ.pt y) α) E'.sites_subset_compl_spare) (v.image_le _) (μ.framed.le ..)
  conv_lhs at this => rw [← v.image_frame, ← E'.op_push (mem diff le') v, push_frame, eq_sub_of_add_eq (op_add (mem diff le') (mul_mem const (mem a le'))).symm,
    sub_add_cancel, op_mul const (mem a le'), E'.op_const (On.mono off (Set.compl_subset_compl.2 (le_sup_left.trans le')))]
  simp only [Pi.sub_apply, Pi.mul_apply, map_sub, map_mul] at x
  grw [strain_le (t := Bop.val t) (by simpa using each_le (E'.on_ker μ y) (On.mono off (Set.compl_subset_compl.2 s'))), excess_sup_le₂, excess_sup_le₂, excess_self₃, this,
    Function.comp_apply, Function.comp_apply, x, w, excess_triangle₄ _ (A (g⁻¹ • μ.φ.pt y)), e]
  have b := mul_le_mul_of_nonneg_right near m₀
  unfold mass at b ⊢; linarith only [b, mul_le_mul_of_nonneg_left z (rk_nonneg E'.Q), mul_nonneg (exc_nonneg
    ((Bop.val (p (μ.T.move u y))).pair (Bop.val (q (μ.T.move u y)))).range (A (g⁻¹ • μ.φ.pt y))) (show 0 ≤ rk E'.Q * (μ.framed.degree * α.area) from m₀)]

omit h all in
theorem tendsto_vol (u : D.Ample) (v : D'.Ample) (c : ℝ) : Tendsto (fun α : Cell G => μ.framed.degree * G.vol (μ.framed.width (deg D) + μ.framed.width (deg D') + c • α.peak))
    G.thin (𝓝 (Y.unit * volume (D + D'))) :=
  (Continuous.tendsto' (f := fun w => μ.framed.degree * G.vol (μ.framed.width (deg D) + μ.framed.width (deg D') + c • w)) (by fun_prop) 0 _
    (by rw [← Y.rk_frame, μ.framed.rk_frame (v.add_left u.nonneg)]; simp)).comp (Cell.tendsto_peak_thin (G := G))

omit all in
theorem val_eq {N} (k : E'.IsFrame μ.framed D N) : E.val μ.φ.pt (N.translate g⁻¹) ((g⁻¹⁻¹ • α).about g⁻¹) = E'.fib μ D α g := by
  unfold fib ker; simp [val, h.one, ← k.kernel, N.K_smul, Cell.translate_about]

theorem thin_count {N} (k : E.IsFrame μ.framed D N) (u : D.Ample) (u' : D'.Ample) (l : deg D ≤ deg H) (l' : deg D' ≤ deg H') (pos : 0 < ε) (g) : ∀ᶠ α in G.thin,
    letI r := exc (E.R D ⊓ E'.R D') (E.R D ⊓ E'.fib μ D' α g)
    r + exc (E.R D ⊓ E'.fib μ D' α g) (E'.val μ.φ.pt (N.translate g) α.star) ≤ E'.mass μ α * E.unit * (volume (D + D') + ε) ∧
      ∀ {F v}, Thick μ F H v → D ≤ F → (∀ a, μ.framed.width (deg D') a ∈ Set.Icc 1 v) → E'.mass μ α * E.unit * (volume (D + D') - ε) ≤ r := by
  obtain ⟨N', k'⟩ := E'.exists_frame μ.framed u' l'
  have conj := Minors.Modules.tendsto_conj g⁻¹
  filter_upwards [conj.eventually ((Sections.eventually_thin_cell_and_star μ.V).and ((μ.framed.thin_fits u).and ((μ.framed.thin_fits u').and
    (((tendsto_vol (μ := μ) u u' (-μ.V.bound)).eventually_const_le (sub_lt_self _ (mul_pos Y.unit_pos pos))).and
      ((tendsto_vol (μ := μ) u u' μ.V.bound).eventually_le_const (lt_add_of_pos_right _ (mul_pos Y.unit_pos pos))))))),
    Cell.tendsto_star_thin.eventually ((μ.framed.thin_fits u).and (μ.framed.thin_fits u'))] with α ⟨slim, f, f', lo, hi⟩ ⟨s, s'⟩
  have alg : Algebraic Y μ.φ.pt (N'.translate g⁻¹) := fun _ => k'.algebraic _
  have d : Disjoint E.sites N'.sites := k'.sites ▸ h.2; have d' : Disjoint E'.sites N.sites := k.sites ▸ h.2.symm
  have b := μ.V.full.excess_diagonal_le₃ (k.fits f) ((k'.fits f').translate g⁻¹) (k.sites ▸ d)
  have c := (k.tie alg d f ((k'.fits f').translate g⁻¹)).trans_le (E.packedFrameDiagonal_le alg d)
  have e := (k'.tie (T := N.translate g) (fun _ => k.algebraic _) d' s' ((k.fits s).translate g)).trans_le ((E'.packedFrameDiagonal_le (T := N.translate g) (ψ := α.star) (fun _ => k.algebraic _) d').trans inf_le_right)
  rw [h.val_eq k'] at c
  rw [show N'.D (N.translate g) α.star = N.D (N'.translate g⁻¹) ((g⁻¹⁻¹ • α).about g⁻¹) by simp [Frame.D_translate_left N, Frame.D_translate_right N, Cell.translate_about]] at e
  have x := exc_eq_exc_sup_add_exc (inf_le_inf_left (E.R D) (h.fib_le μ (D := D') (α := α) (g := g))) (N.D (N'.translate g⁻¹) ((g⁻¹⁻¹ • α).about g⁻¹))
  rw [sup_eq_left.2 c] at x
  simp only [Frame.translate_space, Frame.translate_unit, Frame.translate_width, k.space, k'.space, k.unit, k'.unit, k.width, k'.width, Cell.area_about, Cell.area_translate,
    Variety.full_bound, neg_smul, ← sub_eq_add_neg, ← add_assoc] at b lo
  have m : 0 ≤ rk E.Q * E'.mass μ α := mul_nonneg (rk_nonneg _) (mul_nonneg (rk_nonneg _) (mul_nonneg μ.framed.degree_pos.le α.area_nonneg))
  replace lo := mul_le_mul_of_nonneg_left lo m; replace hi := mul_le_mul_of_nonneg_left hi m
  simp only [mass, unit] at lo hi ⊢
  refine ⟨by grw [← e, ← x, b]; linarith only [hi], fun thick le wide => ?_⟩
  have a := thick.le_excess_translate E le slim.1 all h.one k'.close k'.algebraic (k'.width ▸ wide) d f l g⁻¹
  rw [h.val_eq k', k'.space, ← Twigs.excess_inf_eq_of_le₂ inf_le_left, inf_comm (fib ..), k'.unit, k'.width, Cell.area_about, Cell.area_translate] at a
  linarith only [a, lo]

end End.Faces
end SteinbergForms.Crossing.Diagonal
