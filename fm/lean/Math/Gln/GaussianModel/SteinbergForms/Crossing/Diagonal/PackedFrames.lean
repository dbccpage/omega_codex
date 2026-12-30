import Gln.GaussianModel.SteinbergForms.Crossing.Diagonal.EndFrames
import Gln.GaussianModel.SteinbergForms.Crossing.Sections.PathRelationsRegularShort

noncomputable section
namespace SteinbergForms.Crossing.Diagonal
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Finset Filter Topology Filling Cover Lin.Sub
open RankTwoForms.ValuedField hiding Lies Apart
open SteinbergRankThree (Bop)
open Filling.Divisor (std deg)
open Sections (secs Mapping)
open Lengths (value Reads)
open Lin.Map (image_le_iff)

variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {H D D' : Filling.Divisor n} {a : Y.Pt → Bop K} {U : Set Site}
  {P : Type} {G : DimGroup} [MulAction G P] {V : Variety K G P} {pt : Y.Pt → P} {N T : Frame K G P} {ψ : Cell G} {B : K.Sub Unit}
set_option linter.unusedSectionVars false

theorem approx_perm {𝓕} {B : Y.Pt → K.Sub Unit} (h : HodgeMetricFramesVote.Approx Y 𝓕 B) (g) : HodgeMetricFramesVote.Approx Y 𝓕 fun y => perm g (B y) := fun i ε p => by
  obtain ⟨A, ⟨Φ, e⟩, l⟩ := h i ε p
  have m {a} (h : a ∈ HodgeMetricFramesVote.all Y ∅) : g • a ∈ HodgeMetricFramesVote.all Y ∅ := ⟨h.1.imp fun _ => Y.perm_mem g, Off.perm h.2 (by simp)⟩
  exact ⟨fun y => perm g (A y), ⟨⟨Φ.κ, Φ.μ, Φ.f.map (g • ·), Φ.h.map (g • ·), fun _ _ => m (Φ.f_mem ..), fun _ _ => m (Φ.h_mem ..)⟩,
    fun y => by simp [← e, HodgeMetricFramesVote.Formula.sub, Lengths.ev_smul]⟩, by simpa using l⟩

theorem algebraic_move (h : Algebraic Y pt N) (g) : Algebraic Y pt (N.move g) := fun ψ => approx_perm (h ψ) g

variable (V) in
def Close (N : Frame K G P) : Prop := ∀ U : Set Site, U.Countable → Disjoint N.sites U → ∀ ψ, ∀ ε > 0, ∃ M ∈ V.frames, M.width = N.width ∧ Disjoint U M.sites ∧
  ∃ (ι : Type) (_ : Finite ι) (W : K.Sub ι) (Θ : K.Sub (Unit ⊕ ι)), On (U ∪ M.sites)ᶜ W ∧ On Uᶜ Θ ∧ rk N.space = rk W * rk M.space ∧
    W ⊓ M.space.pow ι ≤ Θ.relImage N.space ∧ ∀ x, exc (Θ.relImage (N.K x ψ)) ((M.K x ψ).pow ι) ≤ ε

theorem Close.move (h : Close V N) (g : Equiv.Perm Site) : Close V (N.move g) := fun U c d ψ ε p => by
  obtain ⟨U, rfl⟩ := g.surjective.image_surjective U
  obtain ⟨M, m, w, e, ι, _, W, Θ, a, b, r, l, k⟩ := h U (Set.countable_of_injective_of_countable_image g.injective.injOn c) ((Set.disjoint_image_iff g.injective).1 d) ψ ε p
  exact ⟨_, V.move_mem m g, w, (Set.disjoint_image_iff g.injective).2 e, ι, ‹_›, perm g W, perm g Θ, by simpa only [g.image_compl, Set.image_union] using! On.image a g,
    g.image_compl _ ▸ On.image b g, by simpa, by simpa using (perm g).mono l, fun x => by
      rw [Frame.move_K, Frame.move_K, ← Hom.map_relImage, ← (perm g).map_pow]; generalize h : Θ.relImage _ = A, i : Lin.Sub.pow ι (M.K x ψ) = B; simpa [h, i] using k x⟩

namespace End
variable (E : End Y H) (F : Framed Y V pt) {X : K.Sub (Fin (Y.dim D))}

abbrev emb (D : Filling.Divisor n) := E.pack.comp (Y.gauss.jet D H)

def push (X : K.Sub (Fin (Y.dim D))) : K.Sub Unit := perm E.π ((E.emb D).image X)

variable (pt) in
def packedFrameDiagonal (D : Filling.Divisor n) (T : Frame K G P) (ψ : Cell G) : K.Sub Unit := E.push (mixed Y pt D (T.move E.π⁻¹) ψ)

variable (pt) in
def val (T : Frame K G P) (ψ : Cell G) : K.Sub Unit := perm E.π (value Y fun y => (T.move E.π⁻¹).K (pt y) ψ)

@[gcongr] theorem push_mono {Z} (l : X ≤ Z) : E.push X ≤ E.push Z := by unfold push; gcongr

theorem push_frame : E.push (Y.frame D) = E.R D := by rw [push, Lin.Map.image_comp, Y.gauss.image_jet]; rfl

theorem on_emb (D) : (On (Y.sites ∪ E.spare)).HasMap (E.emb D) := .comp (On.inr E.on_pack) (On.inl (Y.gauss.on_jet D H))

theorem on_Q : On E.spare E.Q := on_range E.on_q

theorem emb_act (h : a ∈ E.ring) (f : Y.Acts D D' a) : (E.emb D').comp (Y.act D D' a) = (Bop.val (Y.gauss.value a)).comp (E.emb D) := by
  rw [emb, Lin.Map.comp_assoc, Y.gauss.jet_act H f.1 f.2, ← Lin.Map.comp_assoc, pack_comm h, Lin.Map.comp_assoc]

theorem op_push (h : a ∈ E.ring) (f : Y.Acts D D' a) : (E.op a).image (E.push X) = E.push ((Y.act D D' a).image X) := by
  rw [push, op, ← Hom.map_image, push, ← Lin.Map.image_comp, ← Lin.Map.image_comp, E.emb_act h f]

theorem emb_inf (o : On E.spareᶜ X) : (E.emb D).image (X ⊓ E.Q.pow _) = (E.emb D).image X := by
  have j := On.mono (Y.gauss.on_jet D H) E.sites_subset_compl_spare
  rw [Lin.Map.image_comp, Lin.Map.image_comp, Twigs.image_inf_pow (On.indep_compl E.on_Q j).symm (On.indep_compl E.on_Q o).symm]
  simpa using congr(span $((E.pack_spec (lies_lat.2 (Class.HasMap.image j o)) (lat_within_ball ..)).1))

theorem pack_inf {V} (v : On E.spareᶜ V) (b : On E.spareᶜ B) : E.pack.image V ⊓ B = E.pack.image (V ⊓ B.pow _) := by
  have k : E.pack.image (B.pow _) = B := by
    obtain ⟨f, e, -⟩ := E.exists_unpack
    have t : E.pack.image ⊤ = ⊤ := top_unique (by grw [← le_top (a := f.image ⊤), ← Lin.Map.image_comp, e]; simp)
    simpa [t] using Twigs.image_inf_pow (B := ⊤) (On.indep_compl E.on_pack b) .top_left
  have p := (On _).pow (κ := Fin (Y.dim H)) b
  refine (eq_of_le_of_rk_le (le_inf (by grw [inf_le_left]) (by grw [inf_le_right, k])) ?_).symm
  have s := (E.pack_lat ((On _).sup v p)).2
  have r := (E.pack_lat p).2
  rw [Lin.Map.image_sup] at s; rw [k] at s r
  linarith [rk_sup_add_inf (E.pack.image V) B, congr(rk E.Q * $(rk_sup_add_inf V (B.pow _))), (E.pack_lat v).2, (E.pack_lat ((On _).inf v p)).2]

theorem apart (d : Disjoint E.sites T.sites) : Disjoint (Y.sites ∪ E.spare) (T.move E.π⁻¹).sites :=
  (Set.disjoint_image_iff E.π.injective).1 (by rw [Set.image_union, E.image_eq E.disjoint]; simpa [Set.image_image] using d)

theorem reads (t : Algebraic Y pt T) (d : Disjoint E.sites T.sites) (ψ) : letI A y := (T.move E.π⁻¹).K (pt y) ψ; Reads Y A (value Y A) :=
  (algebraic_move t _).reads ((E.apart d).mono_left le_sup_left) ψ

theorem indep (h : a ∈ E.ring) (o : Off T.sites a) (y x) : Indep (Bop.val (a y)).graph ((T.move E.π⁻¹).K x ψ) :=
  On.indep (Off.union (Off.left h.2) o y) (Frame.on_K ..) (Set.disjoint_left.2 fun s m ⟨t, k, e⟩ => m (.inr (by rwa [← E.fix s (m <| .inl ·), ← e, Equiv.Perm.inv_def, Equiv.apply_symm_apply])))

theorem image_op_twigRelation_le (t : Algebraic Y pt T) (d : Disjoint E.sites T.sites) (h : a ∈ E.ring) (o : Off T.sites a) (f : a ∈ Y.forms (D' - D)) :
    (E.op a).image (E.packedFrameDiagonal pt D T ψ) ≤ E.packedFrameDiagonal pt D' T ψ :=
  (E.op_push h ⟨f, off h⟩).trans_le (E.push_mono ((E.reads t d ψ).act_sections ⟨f, off h⟩ fun _ => E.indep h o _ _))

theorem op_val (t : Algebraic Y pt T) (d : Disjoint E.sites T.sites) (h : a ∈ E.ring) (o : Off T.sites a) : (E.op a).image (E.val pt T ψ) ≤ E.val pt T ψ := by
  rw [op, val, ← Hom.map_image]
  exact (perm _).mono ((Sections.reads_form ⟨h.1, off h⟩ (E.reads t d ψ)).1.mono (E.reads t d ψ) fun y => by simpa only [Twigs.pow_unit] using image_pow_le (E.indep h o y _))

theorem off_value (t : Algebraic Y pt T) (d : Disjoint E.sites T.sites) (ψ) : On E.spareᶜ (value Y fun y => (T.move E.π⁻¹).K (pt y) ψ) :=
  On.mono ((E.reads t d ψ).on (Frame.countable _) fun _ => Frame.on_K ..) (Set.union_subset E.sites_subset_compl_spare ((E.apart d).mono_left le_sup_right).subset_compl_left)

theorem inf_val (t : Algebraic Y pt T) (d : Disjoint E.sites T.sites) :
    E.R D ⊓ E.val pt T ψ = E.push (Y.frame D ⊓ (Y.gauss.jet D H).preimage ((value Y fun y => (T.move E.π⁻¹).K (pt y) ψ).pow _)) := by
  rw [R, val, ← Hom.map_inf, E.pack_inf (On.mono on_sites_frameSections E.sites_subset_compl_spare) (E.off_value t d ψ), push, Lin.Map.image_comp, Lin.Map.image_inf_preimage, Y.gauss.image_jet]; rfl

theorem packedFrameDiagonal_le (t : Algebraic Y pt T) (d : Disjoint E.sites T.sites) : E.packedFrameDiagonal pt D T ψ ≤ E.R D ⊓ E.val pt T ψ :=
  (E.push_mono (inf_le_inf_left _ (iInf_le _ H))).trans (E.inf_val t d).ge

structure IsFrame (E : End Y H) (F : Framed Y V pt) (D : Filling.Divisor n) (N : Frame K G P) : Prop where
  mem : N ∈ V.full.frames
  width : N.width = F.width (deg D)
  unit : N.unit = F.degree * rk E.Q
  sites : N.sites = E.sites
  space : N.space = E.R D
  kernel (x : P) (ψ : Cell G) : N.K x ψ = E.push (F.Z D x ψ)
  algebraic : Algebraic Y pt N
  close : Close V N
  tie {T : Frame K G P} {ψ : Cell G} : Algebraic Y pt T → Disjoint E.sites T.sites → F.Fits D ψ → V.full.Fits T ψ → N.D T ψ = E.packedFrameDiagonal pt D T ψ

theorem emb_inj (l : deg D ≤ deg H) : Y.frame D ⊓ E.Q.pow _ ⊓ (E.emb D).ker = ⊥ := by
  have o := On.mono (Y.on_frame D) E.sites_subset_compl_spare
  have r : rk ((E.emb D).image (Y.frame D)) = rk (Y.frame D) * rk E.Q := by
    rw [← show ∀ X : K.Sub Unit, rk (perm E.π X) = rk X by simp, ← push, push_frame, E.rk_R l, Y.rk_frame, unit]; ring
  have := (E.emb D).rk_exact (Y.frame D ⊓ E.Q.pow _)
  rw [E.emb_inf o, r, rk_inf_pow (On.indep_compl E.on_Q o).symm] at this; simpa using this

theorem exists_frame (h : D.Ample) (l : deg D ≤ deg H) : ∃ N, E.IsFrame F D N := by
  have o := On.mono (Y.on_frame D) E.sites_subset_compl_spare; have inj := E.emb_inj l
  let p : MultipliedEmbedding Y.sites (Y.frame D) := ⟨E.spare, E.Q, E.emb D, E.countable.mono le_sup_right, E.disjoint.mono_left E.le, E.on_Q, E.on_emb D, E.rk_Q_pos, inj⟩
  obtain ⟨N, k⟩ := F.exists_isFrame h p
  refine ⟨N.move E.π, V.full.move_mem k.mem _, k.width, k.unit, by simp only [Frame.move_sites, k.sites, Set.image_union, p, E.image_eq E.disjoint],
    (congrArg _ (k.space.trans (E.emb_inf o))).trans E.push_frame, fun x ψ => congrArg _ ((k.K x ψ).trans (E.emb_inf (On.mono (F.on ..) E.sites_subset_compl_spare))),
    algebraic_move (k.algebraic h) _, Close.move (fun U c d ψ ε pos => ?_) _, fun {T ψ} t d f g => ?_⟩
  swap
  · conv_lhs => rw [← T.move_one, ← mul_inv_cancel E.π, ← Frame.move_move]
    rw [Frame.D_move, k.diagonal (algebraic_move t _) (k.sites ▸ E.apart d) f ⟨V.full.move_mem g.1 _, g.2, g.3⟩]
    exact congrArg _ (E.emb_inf (On.mono ((algebraic_move t _).on_mixed ((E.apart d).mono_left le_sup_left) ..)
      (Set.union_subset E.sites_subset_compl_spare ((E.apart d).mono_left le_sup_right).subset_compl_left)))
  rw [k.sites, Set.disjoint_union_left] at d
  obtain ⟨M, m, w, f, car, near⟩ := F.near h (c.union p.countable) (d.1.union_right p.disjoint) {ψ} ε pos
  obtain ⟨e, ι, _, W, Θ, a, b, iso, eq⟩ := id car
  have q : On (U ∪ M.sites)ᶜ E.Q := On.mono E.on_Q (d.2.union_right (e.mono_left le_sup_right)).subset_compl_right
  let Γ := Θ.relSymm.relComp ((E.emb D).graph ⊓ (Y.frame D ⊓ E.Q.pow _).comap .fst).relSymm
  have back {X} (l : X ≤ Y.frame D) : Γ.relImage (p.app X) = Θ.relPreimage (X ⊓ E.Q.pow _) := by
    simp only [Γ, relImage_relComp, relImage_relSymm]; congr 1; ext x
    simp only [mem_relPreimage, rel_inf, Lin.Map.rel_graph, rel_comap_fst, MultipliedEmbedding.app, Lin.Map.mem_image]
    refine ⟨fun ⟨_, ⟨y, m, e⟩, r, k⟩ => ?_, fun m => ⟨_, ⟨x, m, rfl⟩, rfl, inf_le_inf_right _ l m⟩⟩
    rwa [sub_eq_zero.1 (Lin.Sub.mem_bot.1 (inj.le (Lin.Sub.mem_inf.2 ⟨sub_mem k (inf_le_inf_right _ l m), by simpa [sub_eq_zero, p] using r.trans e.symm⟩)))]
  refine ⟨M, m, w.trans k.width.symm, e.mono_left le_sup_left, ι, ‹_›, W ⊓ E.Q.pow ι, Γ, (On _).inf (On.mono a (by grind)) ((On _).pow q),
    (On _).relComp ((On _).relSymm (On.mono b (by grind))) (On.mono (S := Y.sites ∪ E.spare) ((On _).relSymm ((On _).inf (E.on_emb D)
      ((On _).comap ((On _).inf (On.inl (Y.on_frame D)) ((On _).pow (On.inr E.on_Q)))))) (d.1.union_left d.2).subset_compl_right), ?_, ?_, fun x => ?_⟩
  · have := iso.rk_sub
    rw [k.space, p.rk_app le_rfl o, rk_inf_pow (On.indep a E.on_Q (by grind)), mul_right_comm, ← rk_inf_pow (On.indep a M.on_space (by grind))]
    simp_all [p]
  · rw [k.space, back le_rfl, inf_right_comm, ← iso.source, ← map_inf_pow (On.indep b E.on_Q (by grind)), ← iso.target]
    intro x m; obtain ⟨y, r, s⟩ := mem_map_fst.1 m
    exact mem_relPreimage.2 ⟨y, ⟨mem_map_snd.2 ⟨x, r⟩, mem_pow.2 fun i => mem_pow.1 s (.inr i)⟩, r⟩
  rw [k.K, back (F.le ..)]
  have : Θ.relPreimage (f (M.K x ψ)) ≤ (M.K x ψ).pow ι := fun u h => by
    subst eq; obtain ⟨y, h, r⟩ := mem_relPreimage.1 h; obtain ⟨v, h, s⟩ := mem_relImage.1 h
    exact sub_eq_zero.1 (Lin.Sub.mem_bot.1 (((relPreimage_bot ..).trans iso.kernel).le (mem_relPreimage.2 ⟨_, by simp, r.sub s⟩))) ▸ h.2
  grw [inf_le_left, ← this, excess_relPreimage_le, excess_self₃, zero_add, excess_le_dist₂, dist_comm, near ψ (by simp)]

theorem IsFrame.fits {E : End Y H} {F : Framed Y V pt} (h : E.IsFrame F D N) (f : F.Fits D ψ) : V.full.Fits N ψ := ⟨h.mem, f.small, h.width ▸ f.wide⟩

end End

variable (μ : Mapping G Y)

def Thick (D H : Filling.Divisor n) (v : ℝ) : Prop := ∀ T ∈ μ.var.frames, (∀ a, T.width a ∈ Set.Icc 1 v) → Disjoint Y.sites T.sites → ∀ ψ, Cyc.FitsUnitWidthFrames μ.V ψ → ∀ D' ≤ D,
  Y.frame D' ⊓ (Y.gauss.jet D' H).preimage ((value Y fun y => T.K (μ.φ.pt y) ψ).pow _) ≤ mixed Y μ.φ.pt D' T ψ

open Sections in
theorem eventually_thick [HasRationals K] (three : 2 < n) (v) : ∀ᶠ h in atTop, ∀ D, 0 ≤ deg D → Thick μ D (D + std n h) v := by
  obtain ⟨s, bundle⟩ : ∃ s, ∀ T ∈ μ.var.frames, (∀ a, T.width a ∈ Set.Icc 1 v) → ∀ ψ, Cyc.FitsUnitWidthFrames μ.V ψ → (sheaf T ψ ⊥).IsBundle μ.var.toGround s :=
    ⟨Cycle.reach G Unit (max (Cycle.reach G Unit v) μ.V.bound), fun T m w ψ slim => by
      let X : Cycle.Term K G μ.P Unit Unit := ⟨(sheaf T ψ ⊥).term.toStop, ⊤, ⊥⟩
      have s : X.IsSlim μ.var.toGround v := ⟨fun _ => m, fun _ => w, fun _ => slim.1, fun _ => slim.2⟩
      have valid : X.Valid μ.var.toGround X.sites := ⟨s.mem, s.fits s, ⟨Class.top _, Class.bot _⟩, le_rfl, Class.top _, Class.bot _, bot_le⟩
      obtain ⟨R, f, b, -, -, range, eq⟩ := (Cycle.Term.isGood_path (l := []) valid s rfl trivial).exists_sheaf valid
      have k : f.preimage ⊥ = ⊥ := f.injective_iff.1 ((f.injective_iff_surjective rfl).2 (f.surjective_iff.2 range))
      obtain rfl : R = ⊥ := (Twigs.pow_unit R).symm.trans <| eq.trans ((congrArg _ k).trans (inf_bot_eq _))
      simpa using! b⟩
  filter_upwards [eventually_ge_atTop (0 + (μ.orders s + 1)), eventually_ge_atTop (n ^ 3 • μ.orders s + (μ.orders s + 1))] with h a b D pos T m wide d ψ slim D' le
  obtain ⟨h, rfl⟩ := add_right_surjective (μ.orders s + 1) h
  have r := (μ.framed.algebraic (μ.var.subset m)).reads d ψ
  have split := (Late.of_isBundle_sheaf (l := atTop) (bundle T m wide ψ slim)).split_on (fun _ : ℕ => μ.covering) three μ.pos (fun _ => μ.stretch) tendsto_id fun _ => ⟨d.symm, Class.bot _⟩
  have e : μ.covering.parts T ψ ⊥ = fun o y => o.elim ⊥ fun _ => T.K (μ.φ.pt y) ψ := by funext o y; simp [Covering.parts]
  rw [e] at split
  have k := below_relations (D := D + std n h) split (by rw [map_add, Divisor.deg_std]; exact le_add_of_nonneg_of_le pos (le_of_add_le_add_right b)) (fun _ => Option.rec ((Reads.bot (Y := Y) (ι := Unit)).value_eq.symm ▸ Reads.bot : Reads Y (fun _ => (⊥ : K.Sub Unit)) (value Y fun _ => ⊥)) fun _ => r)
    (fun _ => bounded_const _) (B := fun _ => value Y fun y => T.K (μ.φ.pt y) ψ) fun _ => by convert r; simp [total, univ_option, insertNone]
  replace le : D' ≤ D + std n h := le_add_of_le_of_nonneg le (Divisor.std_nonneg (le_of_add_le_add_right a))
  rw [mixed, ← r.preimage_sections le]
  refine le_inf inf_le_left (image_le_iff.1 (le_trans (le_inf ((Frames.Acts.one le).image_le _) ?_) ((excess_eq_zero₂.1 (Asymptotics.isLittleO_const_const_iff.1 k)).trans
    (Finset.sup_le fun o _ => ?_))))
  · rw [image_le_iff, ← Lin.Map.preimage_comp, Y.gauss.jet_one le, add_assoc D, ← map_add]; exact inf_le_right
  cases o; swap; rfl
  simp only [Lengths.sections, Option.elim, Reads.bot.value_eq]; gcongr; exact bot_le

variable {μ} {v : ℝ} {N T : Frame K G μ.P} (h : Thick μ D H v) (E : End Y H) (le : D' ≤ D) (slim : Cyc.FitsUnitWidthFrames μ.V ψ)
include h le slim

theorem Thick.val_le (m : T ∈ μ.var.frames) (w : ∀ a, T.width a ∈ Set.Icc 1 v) (d : Disjoint E.sites T.sites) : E.R D' ⊓ E.val μ.φ.pt T ψ ≤ E.packedFrameDiagonal μ.φ.pt D' T ψ :=
  (E.inf_val (μ.framed.algebraic (μ.var.subset m)) d).trans_le (E.push_mono (h _ (μ.var.move_mem m _) w ((E.apart d).mono_left le_sup_left) ψ slim D' le))

theorem Thick.le_excess_translate (all : μ.V.frames ⊆ μ.var.frames) (one : E.π = 1) (c : Close μ.V N) (t : Algebraic Y μ.φ.pt N) (w : ∀ a, N.width a ∈ Set.Icc 1 v) (d : Disjoint E.sites N.sites)
    (f : μ.framed.Fits D' ψ) (l : deg D' ≤ deg H) (g : G) : rk E.Q * (μ.framed.degree * G.vol (μ.framed.width (deg D') + N.width - μ.V.bound • ψ.peak) * (N.unit * ψ.area)) ≤
      exc (E.R D' ⊓ N.space) (E.val μ.φ.pt (N.translate g) ψ) := le_of_forall_pos_le_add fun ε p => by
  have val (T : Frame K G μ.P) : E.val μ.φ.pt T ψ = value Y fun y => T.K (μ.φ.pt y) ψ := by simp [End.val, one]
  have sub : Y.sites ⊆ E.sites := by simp [End.sites, End.own, one]
  obtain ⟨A, k⟩ := E.exists_frame μ.framed f.ample l
  obtain ⟨M, m, e, off, ι, _, W, Θ, a, b, r, into, near⟩ := c E.sites (k.sites ▸ A.countable) d.symm (g • ψ) ε p
  have x := μ.framed.algebraic (μ.V.translate_mem m g)
  have fits : μ.V.full.Fits (M.translate g) ψ := ⟨μ.V.subset_full (μ.V.translate_mem m g), slim.1, fun i => by
    have := slim.2 i; have := (w i).1; simp [e]; linarith⟩
  have u := t.reads (d.mono_left sub) (g • ψ); have y := x.reads (off.mono_left sub) ψ
  have z := (((Reads.const (On.mono b (Set.compl_subset_compl.2 sub))).relImage u).excess_eq_gauss_mean y.pow).trans_le (Y.gauss.mean.le_const fun _ => near _)
  have o := On.mono (y.on M.countable fun _ => M.on_K ..) (Set.union_subset_union_left _ sub)
  have s := (On _).inf (On.inl (E.on_R D')) (On.inr M.on_space)
  have key : W ⊓ (E.R D' ⊓ M.space).pow ι ≤ Θ.relImage (E.R D' ⊓ N.space) := by
    grw [Lengths.pow_inf, inf_comm (Lin.Sub.pow ι _), ← inf_assoc, into, relImage, ← map_inf_pow (On.indep_compl (E.on_R D')
      ((On _).inf ((On _).comap (On.compl N.on_space d)) b)).symm]
    intro y m; obtain ⟨x, ⟨p, r⟩, q⟩ := mem_map_snd.1 m
    exact mem_relImage.2 ⟨x, ⟨mem_pow.1 q (.inl ()), rel_comap_fst.1 p⟩, r⟩
  have big : rk W * exc (E.R D' ⊓ M.space) (E.val μ.φ.pt (M.translate g) ψ) ≤ exc (E.R D' ⊓ N.space) (E.val μ.φ.pt (N.translate g) ψ) + ε := by
    rw [val, val, ← exc_inf_pow_eq_rk_mul (On.indep_compl s a).symm (On.indep_compl o a).symm, inf_comm W ((value _ _).pow ι), Twigs.excess_inf_eq_of_le₂ inf_le_left]
    grw [key, excess_triangle₄ _ (Θ.relImage (value Y fun y => N.K (μ.φ.pt y) (g • ψ))), z, exc_relImage_le₂]; simp
  have low := μ.V.full.le_excess_diagonal₂ (k.fits f) fits (k.sites ▸ off)
  rw [k.tie x off f fits] at low
  grw [← h.val_le E le slim (all (μ.V.translate_mem m g)) (e ▸ w) off, k.space, inf_comm _ (E.val ..), Twigs.excess_inf_eq_of_le₂ inf_le_left] at low
  rw [N.rk_space, M.rk_space, e, ← mul_assoc] at r
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left low (rk_nonneg W)).trans big)
  rw [mul_right_cancel₀ (G.vol_pos N.width_pos).ne' r, k.unit, k.width]; simp [e]; ring

end SteinbergForms.Crossing.Diagonal
