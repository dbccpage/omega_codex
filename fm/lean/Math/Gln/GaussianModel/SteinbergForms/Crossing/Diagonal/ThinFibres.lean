import Gln.GaussianModel.SteinbergForms.Crossing.Diagonal.EndAbsorption
import Gln.GaussianModel.SteinbergForms.Crossing.Diagonal.RowApproximateIsomorphism
import Gln.GaussianModel.SteinbergForms.Crossing.Diagonal.RationalMonomials
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.Construction
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.ThinGenericFibre
import Gln.GaussianModel.SteinbergForms.Variety.Generic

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

variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {G : DimGroup} (μ : Mapping G Y) {U : Set Site}
  {H H' D D' : Filling.Divisor n} {α : Cell G} {g : G} {a p q : Y.Pt → Bop K} {η ε : ℝ}
set_option linter.unusedSectionVars false

theorem thin_rank (u : D.Ample) (v : D'.Ample) (h : Y.Acts D D' a) (lt : 1 - η < Y.gauss.rank a) :
    ∀ᶠ α : Cell G in G.thin, ∀ᶠ x in μ.V.generic, (1 - η) * (μ.framed.degree * α.area) ≤ exc (Y.act D D' a).range (μ.framed.Z D' x α) := by
  obtain ⟨c, lo, hi⟩ := exists_between (sub_lt_comm.1 lt)
  have s := Filling.Divisor.ample_std (n := n)
  obtain ⟨t, big, pos⟩ := (((((s.tendsto_volume D).div (s.tendsto_volume D') one_ne_zero).mul_const (Y.gauss.rank a)).eventually_const_lt (u := 1 - c) (by simp; linarith)).and
    (eventually_gt_atTop 0)).exists
  have amp {D : Filling.Divisor n} (h : D.Ample) := (s.smul pos).add_left h.nonneg
  have le (D) : D ≤ D + t • std n 1 := le_add_of_nonneg_right (smul_nonneg pos.le (Divisor.std_nonneg zero_le_one))
  rw [Pi.div_apply, div_div_div_cancel_right₀ (s.smul pos).volume_pos.ne', div_mul_eq_mul_div, lt_div_iff₀ (amp v).volume_pos] at big
  generalize t • std n 1 = E at big amp le
  have k : Y.Acts (D + E) (D' + E) a := .of_mem h.1 h.2
  have fits {D : Filling.Divisor n} (h : D.Ample) := (μ.framed.thin_fits h).and (Cell.tendsto_star_thin.eventually (μ.framed.thin_fits h))
  filter_upwards [μ.framed.eventually_thin_excess_frame_sup_le (c := c) (amp v) (k.image_le ⊤) (by
    have := Y.gauss.le_rk_act k; rw [excess_of_ge₂ (k.image_le ⊤)]; simp only [Y.rk_frame] at this ⊢; linarith [mul_lt_mul_of_pos_left big Y.unit_pos]),
    fits u, fits (amp u), fits (amp v), Cell.thin_ne_zero] with α onto f f₁ f₂ zero
  filter_upwards [onto, μ.framed.eventually_reflect f.1 f₁.1 f.2 f₁.2 (le D) (mul_pos (sub_pos.2 hi) (mul_pos μ.framed.degree_pos (Cell.area_pos.2 zero)))] with x onto inj
  have one (D) := Frames.Acts.one (Y := Y.toFrames) (le D)
  have a₁ := exc_eq_exc_inf_preimage_add_exc_image (μ.framed.stable (one D) u (amp u) x α) (Y.frame D)
  have a₂ := exc_eq_exc_sup_add_exc ((one D).image_le (Y.frame D)) (μ.framed.Z _ x α)
  have a₃ := exc_eq_exc_sup_add_exc (k.image_le ⊤) (μ.framed.Z _ x α)
  have a₄ := (Y.act _ (D' + E) a).excess_image_le₄ (Y.frame _) ((Y.act D (D + E) 1).image (Y.frame D) ⊔ μ.framed.Z _ x α)
  have a₅ := exc_eq_exc_sup_add_exc ((Y.act _ (D' + E) a).image_mono (le_top (a := (Y.act D (D + E) 1).image (Y.frame D)))) (μ.framed.Z _ x α)
  have a₆ := (Y.act D' (D' + E) 1).excess_image_le₄ ((Y.act D D' a).image (Y.frame D)) (μ.framed.Z _ x α)
  grw [Lin.Map.image_sup, μ.framed.stable k (amp u) (amp v), k.image_frame] at a₄
  grw [μ.framed.stable (one D') v (amp v), ← Lin.Map.image_comp, ← (one D').act_mul h, one_mul, ← mul_one a, k.act_mul (one D), Lin.Map.image_comp, mul_one, h.image_frame] at a₆
  rw [μ.framed.excess_frame_Z_eq_degree_mul_area f.1] at a₁; rw [μ.framed.excess_frame_Z_eq_degree_mul_area f₁.1] at a₂; rw [μ.framed.excess_frame_Z_eq_degree_mul_area f₂.1] at a₃
  linarith only [a₁, a₂, a₃, a₄, a₅, a₆, onto, inj]

theorem exists_slope {A : K.Sub (Unit ⊕ Unit)} (u : U.Countable) (o : On Uᶜ A) (p : 0 < ε) : ∃ t : Bop K, t.On Uᶜ ∧ exc A (Bop.val t).graph ≤ rk (A.relImage ⊥) + ε := by
  obtain ⟨a, m, fix, -⟩ := exists_proj_act ⊥ (A.relImage ⊥)
  obtain ⟨b, k, keep, -⟩ := exists_proj_act ⊥ (A.map .fst)
  obtain ⟨f, e⟩ : ∃ f : SideOperator K, f.graph = (1 - a).graph.relComp (A.relComp b.graph) := ⟨.ofGraph _ (top_unique fun x _ => (mem_map_fst.1 (k x)).elim fun y r =>
    mem_map_fst.2 ⟨_, rel_relComp.2 ⟨y, rel_relComp.2 ⟨_, Lin.Map.rel_graph.2 rfl, r⟩, Lin.Map.rel_graph.2 rfl⟩⟩)
    ((relImage_bot ..).symm.trans <| bot_unique fun _ h => by
      obtain ⟨y, r, rfl⟩ := by simpa using h
      simp [fix y (by simpa)]), Lin.Map.graph_ofGraph ..⟩
  obtain ⟨t, near⟩ := Bop.exists_near f p
  obtain ⟨S, l, s, o⟩ := On.exists_countable o; obtain ⟨W, w, lies⟩ := exists_on (Bop.val t).graph
  obtain ⟨π, still, off⟩ := exists_perm_disjoint s w u (Set.subset_compl_iff_disjoint_left.1 l)
  refine ⟨π • t, by simpa using! On.compl (On.image lies π) off, le_of_eq_of_le (b := exc A (Bop.val t).graph) ?_ ?_⟩
  · conv_lhs => rw [← On.fixed o still]
    simp [← Hom.map_graph]
  refine le_trans ?_ (((a.comp (.ofMat .snd)).rk_image_add_le ((Bop.val t - f).comp (-.ofMat .fst)) A).trans
    (add_le_add (rk_mono (image_le_iff.2 fun _ _ => by simp [m, -mem_relImage])) (by rw [Lin.Map.image_comp]; exact (rk_mono (Lin.Map.image_mono _ le_top)).trans near)))
  rw [Lin.Map.rk_image, ← Twigs.excess_inf_eq_of_le₂ le_rfl (A := Lin.Map.ker _)]
  refine excess_mono₃ le_rfl fun x h => ?_
  have : f (x <| .inl ·) = (1 - a) (x <| .inr ·) := Lin.Map.rel_graph.1 (e ▸ rel_relComp.2 ⟨_, rel_relComp.2
    ⟨_, Lin.Map.rel_graph.2 (keep _ (mem_map_fst.2 ⟨_, mem_iff_rel.1 h.2⟩)), mem_iff_rel.1 h.2⟩, Lin.Map.rel_graph.2 rfl⟩)
  have z := (Lin.Sub.mem_inf.1 h).1
  simp [this] at z
  exact mem_iff_rel.2 (Lin.Map.rel_graph.2 (by linear_combination (norm := abel) -z))

namespace End
variable (E : End Y H) (E' : End Y H')

theorem op_const {t : Bop K} (o : t.On E.homeᶜ) : E.op (fun _ => t) = Bop.val t := by
  rw [op, Y.gauss.value_const (On.mono o (Set.compl_subset_compl.2 E.le))]; exact congrArg Bop.val (o.fixed E.fix)

theorem excess_push₃ {X Z} (l : deg D ≤ deg H) (x : On E.spareᶜ X) (z : On E.spareᶜ Z) (a : X ≤ Y.frame D) (b : Z ≤ Y.frame D) : exc (E.push X) (E.push Z) = rk E.Q * exc X Z := by
  have j : (On _).HasMap _ := On.mono (Y.gauss.on_jet D H) E.sites_subset_compl_spare
  rw [← Sections.excess_image_jet_eq l a b, push, push, (perm _).excess_hom_eq, Lin.Map.image_comp, Lin.Map.image_comp, exc, exc, ← Lin.Map.image_sup,
    (E.pack_lat ((On _).sup (j.image x) (j.image z))).2, (E.pack_lat (j.image z)).2, mul_sub]

theorem excess_inf_jets_eq_rank_mul (one : E.π = 1) {A B X Z} (a : Reads Y A X) (b : Reads Y B Z) (x : On E.spareᶜ X) (z : On E.spareᶜ Z) : exc (E.R H ⊓ X) Z = rk (E.R H) * exc X Z := by
  have j := On.mono (on_sites_frameSections (D := H) (H := H)) E.sites_subset_compl_spare
  have k {A X} (a : Reads Y A X) (x : On E.spareᶜ X) : rk (E.R H ⊓ X) = rk (E.R H) * rk X := by
    have := Lengths.Reads.excess_tensor_jets (E := H) a .bot
    rw [E.rk_R le_rfl, show E.R H = E.pack.image (Sections.secs H H Y) by simp [R, one, -Hom.map_image], E.pack_inf j x, (E.pack_lat ((On _).inf j ((On _).pow x))).2,
      show Sections.secs H H Y ⊓ X.pow _ = (X.tens (Y.gauss.jets H)).reindex (.punitProd _) by ext; simp [and_comm, Sections.secs]]
    simp_all [unit, Y.rk_frame, mul_assoc]
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_assoc, k a x, k (a.inf b) ((On _).inf x z), mul_sub]

variable (g α D)

abbrev ker (y : Y.Pt) : K.Sub Unit := E'.push (μ.framed.Z D (g⁻¹ • μ.φ.pt y) α)

def fib : K.Sub Unit := value Y (E'.ker μ D α g)

def mass : ℝ := rk E'.Q * (μ.framed.degree * α.area)

abbrev pair (D' : Filling.Divisor n) : K.Sub Unit × K.Sub Unit := (E.R D ⊓ E'.R D', E.R D ⊓ E'.fib μ D' α g)

variable {g α D}

theorem on_ker (y) : On E'.sites (E'.ker μ D α g y) := by
  simpa only [Set.image_union, E'.image_eq E'.disjoint] using! On.image ((E'.on_emb D).image (On.inl (μ.framed.on ..))) E'.π

theorem ker_le (y) : E'.ker μ D α g y ≤ E'.R D := (E'.push_mono (μ.framed.le ..)).trans_eq E'.push_frame

theorem exc_ker_eq_mass (f : μ.framed.Fits D α) (l : deg D ≤ deg H') (y) : exc (E'.R D) (E'.ker μ D α g y) = E'.mass μ α := by
  rw [← E'.push_frame, E'.excess_push₃ l (On.mono (Y.on_frame D) E'.sites_subset_compl_spare) (On.mono (μ.framed.on ..) E'.sites_subset_compl_spare) le_rfl (μ.framed.le ..), μ.framed.excess_frame_Z_eq_degree_mul_area f, mass]

theorem excess_image_ker_eq_rank_mul_mass {t : Bop K} (o : t.On E'.sitesᶜ) (f : μ.framed.Fits D α) (l : deg D ≤ deg H') (y) : exc ((Bop.val t).image (E'.R D)) (E'.ker μ D α g y) = t.rank * E'.mass μ α := by
  have := Sections.image_diag (E'.on_R D) o (Class.top _)
  simp only [each_unit, pow_top, inf_top_eq, Twigs.pow_unit] at this
  rw [this, ← Twigs.excess_inf_eq_of_le₂ inf_le_right, inf_comm, inf_comm (E'.ker ..), Twigs.excess_inf_left₄ (on_range o) (On.compl (E'.on_R D) disjoint_compl_left) (On.compl (E'.on_ker μ y) disjoint_compl_left), E'.exc_ker_eq_mass μ f l]; rfl

theorem countable_sites : E.sites.Countable := E.countable.mono (Set.union_subset_union_left _ E.auxiliary_le)

structure Faces (E : End Y H) (E' : End Y H') : Prop where
  one : E.π = 1
  disjoint : Disjoint E.sites E'.sites

namespace Faces
variable {E E'} (h : E.Faces E')
include h

theorem sub : Y.sites ⊆ E.sites := by simp [sites, own, h.one]

theorem op_eq (a) : E.op a = Bop.val (Y.gauss.value a) := by simp [op, h.one]

theorem reads (D α g) : Reads Y (E'.ker μ D α g) (E'.fib μ D α g) := by
  refine Approx.reads ?_ E'.countable_sites (h.2.mono_left h.sub) (E'.on_ker μ)
  by_cases a : D.Ample
  · unfold ker; simp only [μ.framed.Z_smul a]
    exact approx_perm ((μ.framed.approx (by simpa using Y.gauss.isMean) (fun _ m => μ.framed.algebraic m _) a).relImage _) _
  convert Approx.const (Y := Y) (𝓕 := {Y.gauss.mean}) (⊥ : K.Sub Unit); simp [ker, push, bot_unique ((μ.framed.le ..).trans (Y.frame_eq_bot a).le)]

theorem reads_R (D) : Reads Y (fun _ => E'.R D) (E'.R D) := .const (On.compl (E'.on_R D) (h.2.mono_left h.sub))

theorem on_fib (D α g) : On (Y.sites ∪ E'.sites) (E'.fib μ D α g) := (h.reads μ D α g).on E'.countable_sites (E'.on_ker μ)

theorem off_fib (D α g) : On E.spareᶜ (E'.fib μ D α g) := On.mono (h.on_fib μ D α g) (Set.union_subset E.sites_subset_compl_spare (h.2.mono_left le_sup_right).subset_compl_left)

theorem off_R (D) : On E.spareᶜ (E'.R D) := On.compl (E'.on_R D) (h.2.mono_left le_sup_right)

theorem fib_le : E'.fib μ D α g ≤ E'.R D := (h.reads μ D α g).mono (h.reads_R D) (E'.ker_le μ)

theorem exc_inf_fib_eq_rk_mul_mass (f : μ.framed.Fits D α) (l : deg D ≤ deg H') : exc (E.R H ⊓ E'.R D) (E.R H ⊓ E'.fib μ D α g) = rk (E.R H) * E'.mass μ α := by
  rw [inf_comm _ (fib ..), Twigs.excess_inf_eq_of_le₂ inf_le_left, E.excess_inf_jets_eq_rank_mul h.one (h.reads_R D) (h.reads μ D α g) (h.off_R D) (h.off_fib μ D α g), (h.reads_R D).excess_eq_gauss_mean (h.reads μ D α g)]
  simp [E'.exc_ker_eq_mass μ f l]

theorem off_left (m : a ∈ E.ring) : (On E.spareᶜ).HasMap (E.op a) := h.op_eq a ▸ On.mono (on_value ⟨m.1, off m⟩ (Off.right m.2)) (Set.union_subset E.sites_subset_compl_spare le_rfl)

theorem left_fib (m : a ∈ E.ring) (o : Off E'.sites a) : (E.op a).image (E'.fib μ D α g) ≤ E'.fib μ D α g :=
  h.op_eq a ▸ (Sections.reads_form ⟨m.1, off m⟩ (h.reads μ D α g)).1.mono (h.reads μ D α g) fun y => by simpa using each_le (E'.on_ker μ y) (o y)

theorem off_right (m : a ∈ E'.ring) (o : Off E.sites a) : (On E.sitesᶜ).HasMap (E'.op a) := Const.off_op (m := ⊥) ⟨Class.bot _, h.2.symm⟩ m o

theorem right_fib (m : a ∈ E'.ring) (o : Off E.sites a) (f : a ∈ Y.forms (D' - D)) (l : deg D ≤ deg D') : (E'.op a).image (E'.fib μ D α g) ≤ E'.fib μ D' α g :=
  ((Reads.const (On.mono (h.off_right m o) (Set.compl_subset_compl.2 h.sub))).relImage (h.reads μ D α g)).mono (h.reads μ D' α g) fun y =>
    (E'.op_push m ⟨f, off m⟩).trans_le <| E'.push_mono <| by
      by_cases u : D.Ample; exacts [μ.framed.stable ⟨f, off m⟩ u (fun k => (u k).trans_le (l k)) _ _, by simp [bot_unique ((μ.framed.le ..).trans (Y.frame_eq_bot u).le)]]

omit h in
theorem both {u : SideOperator K} {A B A' B'} (a : u.image A ≤ A') (b : u.image B ≤ B') : u.image (A ⊓ B) ≤ A' ⊓ B' := le_inf (by grw [inf_le_left, a]) (by grw [inf_le_right, b])

omit h in
theorem left_jets (m : a ∈ E.ring) : (E.op a).image (E.R H) ≤ E.R H := (op_R m m.1.choose_spec le_rfl).trans (E.R_le _)

theorem full_left (m : a ∈ E.ring) (o : Off E'.sites a) (f : μ.framed.Fits D α) (l : deg D ≤ deg H') (r : 1 - η ≤ Y.gauss.rank a) :
    Full (η * (rk (E.R H) * E'.mass μ α)) (E.op a) (E.pair μ H α g E' D) (E.pair μ H α g E' D) := by
  have bot := both (left_jets m) (h.left_fib μ (D := D) (α := α) (g := g) m o)
  refine .of_rank (both (left_jets m) (Const.keeps ⟨E'.on_R D, h.2⟩ m o)) bot (h.exc_inf_fib_eq_rk_mul_mass μ f l) (h.exc_inf_fib_eq_rk_mul_mass μ f l) ?_
  have k := (h.reads_R D).inf (Sections.reads_form ⟨m.1, off m⟩ (h.reads μ D α g)).2
  have x := exc_eq_exc_inf_preimage_add_exc_image bot (E.R H ⊓ E'.R D)
  have y (y) : exc (E'.R D ⊓ (Bop.val (a y)).preimage (E'.ker μ D α g y)) (E'.ker μ D α g y) = (1 - (a y).rank) * E'.mass μ α := by
    have := exc_eq_exc_inf_preimage_add_exc_image (each_le (E'.on_ker μ (D := D) (α := α) (g := g) y) (o y)) (E'.R D)
    rw [each_unit, E'.excess_image_ker_eq_rank_mul_mass μ (o y) f l, E'.exc_ker_eq_mass μ f l] at this; linarith
  rw [← h.op_eq] at k
  have z := E.excess_inf_jets_eq_rank_mul h.one k (h.reads μ D α g) ((On _).inf (h.off_R D) ((h.off_left m).preimage (h.off_fib μ ..))) (h.off_fib μ ..)
  rw [k.excess_eq_gauss_mean (h.reads μ D α g), funext y, Weight.mul_const, Weight.map_sub, ← Twigs.excess_inf_eq_of_le₂ inf_le_left, inf_comm (fib ..)] at z
  have p : 0 ≤ E'.mass μ α := E'.exc_ker_eq_mass μ (g := g) f l Y.gauss.mean.nonempty.some ▸ exc_nonneg ..
  have w : exc (E.R H ⊓ E'.R D ⊓ (E.op a).preimage (E.R H ⊓ E'.fib μ D α g)) _ ≤ _ := z.le.trans' (excess_mono₃ (by grw [inf_assoc, inf_le_right (b := fib ..)]) le_rfl)
  rw [h.exc_inf_fib_eq_rk_mul_mass μ f l] at x; simp only [Weight.const, Weight.IsMean.mass_eq] at w
  linarith [mul_le_mul_of_nonneg_left (show _ ≤ Y.gauss.mean _ from r) (mul_nonneg (rk_nonneg (E.R H)) p)]

theorem thin_full (m : a ∈ E'.ring) (o : Off E.sites a) (f : a ∈ Y.forms (D' - D)) (u : D.Ample) (l : deg D ≤ deg D') (l' : deg D' ≤ deg H') (r : 1 - η < Y.gauss.rank a) (g) :
    ∀ᶠ α in G.thin, Full (η * (rk (E.R H) * E'.mass μ α)) (E'.op a) (E.pair μ H α g E' D) (E.pair μ H α g E' D') := by
  have v : D'.Ample := fun k => (u k).trans_le (l k)
  have acts : Y.Acts D D' a := ⟨f, off m⟩
  filter_upwards [thin_rank μ u v acts r, μ.framed.thin_fits u, μ.framed.thin_fits v] with α big x y
  have j := Const.keeps ⟨E.on_R H, h.2.symm⟩ m o; have s := On.compl (E'.on_R D) h.2
  refine .of_rank (both j (op_R m f (by simp))) (both j (h.right_fib μ m o f l)) (h.exc_inf_fib_eq_rk_mul_mass μ x (l.trans l')) (h.exc_inf_fib_eq_rk_mul_mass μ y l') ?_
  have i := (h.off_right m o).image s
  have k := Reads.const (On.mono i (Set.compl_subset_compl.2 h.sub))
  have e := Twigs.image_inf_pow (On.indep_compl (E.on_R H) (h.off_right m o)).symm (On.indep_compl (E.on_R H) s).symm
  simp only [Twigs.pow_unit, inf_comm _ (E.R H)] at e
  rw [e, show (E.pair μ H α g E' D').2 = _ from inf_comm .., Twigs.excess_inf_eq_of_le₂ inf_le_left,
    E.excess_inf_jets_eq_rank_mul h.one k (h.reads μ D' α g) (On.mono i (Set.compl_subset_compl.2 le_sup_right)) (h.off_fib μ ..), k.excess_eq_gauss_mean (h.reads μ D' α g)]
  refine le_trans (by simp; linarith) (mul_le_mul_of_nonneg_left (Y.gauss.mean.mono_ae (f := fun _ => (1 - η) * E'.mass μ α) ((μ.framed.generic.eventually ((μ.V.tendsto_smul_generic g⁻¹).eventually big)).mono fun y big => ?_)) (rk_nonneg _))
  grw [← E'.push_frame, E'.op_push m acts, acts.image_frame, E'.excess_push₃ l' (on_range (On.mono (acts.on (Off.right m.2)) (Set.union_subset E'.sites_subset_compl_spare le_rfl)))
    (On.mono (μ.framed.on ..) E'.sites_subset_compl_spare) (acts.image_le _) (μ.framed.le ..), ← big, mass, mul_left_comm]
  exact rk_nonneg _

end Faces
end End
end SteinbergForms.Crossing.Diagonal
