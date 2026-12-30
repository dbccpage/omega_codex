import Gln.GaussianModel.SteinbergForms.Crossing.Sections.ThinSplitting
import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.RightFractions
noncomputable section
namespace SteinbergForms.Twigs.Stage.Sections
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology
open GaussianFoundations.Laurent (Op unit_fun_eq)
open Lin.Map (mem_image mem_preimage image_le_iff)
variable {G : DimGroup} {ι a b J : Type} [Fintype ι] [DecidableEq ι] [Fintype a] [Fintype b] [Fintype J] {U V : Set Site} {X : Stage G ι} {R : X.Roots} {w : ℝ}

def HasStar (Y : ∀ i, Sheaf (X.E i) G (X.Z i) ι) (U : Set Site) (w : ℝ) : Prop :=
  ∃ t : X.Star ι, (∀ j k, t.width j k ≤ w) ∧ Disjoint U t.pad.sites ∧ ∀ x ∈ t.gen.ops, ∃ p : Option ι → Op X.Big,
    ∀ o, p o ∈ forms t.pad.ev t.pad.space ∧ (p o).range ≤ parts Y (Y · |>.cell) o ∧ parts Y (Y · |>.cell) o ≤ (x - ∑ o, p o).ker

theorem exists_hasStar (B : ∀ i, Sheaf (X.E i) G (X.Z i) ι) (rel : ℕ → X.Seq Unit) {Q : ℕ → Prop} (big : 0 < w) (u : U.Countable)
    (y : ∀ k i, { B i with rel := rel k i }.LiesOn U)
    (H : ∀ i {Z} {hi : ι → Cell G}, Z.Infinite → Disjoint U Z → (∀ j, ((B i).cell j).Inside (hi j)) → ∀ᶠ β in thins G ι, ∀ ε > 0, ∃ k, Q k ∧
      ∃ (M : Tuple (X.E i) G (X.Z i) ι) (p : Option ι → Op (X.E i)), letI Y := { B i with rel := rel k i }
      M.Within (X.vars i).toGround w ∧ M.sites ⊆ Z ∧ ∀ o, (X.vars i).const (p o).graph ∧
        (p o).range ≤ Y.space ⊓ M.space ⊓ (o.elim Y.rel fun j => (M.frame j).D (Y.frame j) (Y.cell j)) ∧
        exc ((asMap (1 - ∑ o, p o)).image (M.space ⊓ (Y.space ⊓ part Y ((X.vars i).var · |>.pt) hi o))) ((X.vars i).K M β) ≤ ε * M.unit) :
    ∃ k : ℕ → ℕ, (∀ i, Q (k i)) ∧ HasStar (fun i => { B i with rel := rel (k i) i }) U w := by
  have pos (i : ℕ) := Nat.one_div_pos_of_nat (α := ℝ) (n := i)
  obtain ⟨Z, z, dz⟩ := exists_spares (W := fun _ : ℕ => ∅) (by simp) (by simp [Pairwise]) u (by simp)
  choose δ d lo using fun i j => (((B i).frame j).eventually_K_lower ((B i).cell j) (pos i)).exists_gt
  choose ψ ins _ _ hi using fun i j => ((B i).cell j).exists_outside univ_mem (div_pos (pos i) ((B i).frame j).unit_pos)
  choose β h box area fine using fun i => ((H i ((z i).2.1.mono Set.sdiff_subset) (z i).2.2.2 (ins i)).and
    ((eventually_pi fun j => (Cell.inside_lower ((B i).cell j) (d i j)).inGraphs).and
      (thins_pos.and (eventually_pi fun j => X.thin_fine i (Width.pos_const.2 (inv_pos.2 big)) fun _ => w)))).exists
  choose k good M p within sub h using fun i => h i _ (mul_pos (pos i) (area i))
  refine ⟨k, good, ?_⟩
  let Y (i) := { B i with rel := rel (k i) i }
  replace y (i) : (Y i).LiesOn U := y (k i) i
  replace h (i o) : (X.vars i).const (p i o).graph ∧ (p i o).range ≤ (Y i).space ⊓ (M i).space ⊓
      (part (Y i) ((X.vars i).var · |>.pt) (fun j => ((Y i).cell j).lower (δ i j)) o ⊔ (X.vars i).K (M i) (β i)) ∧
      exc ((asMap (1 - ∑ o, p i o)).image ((M i).space ⊓ ((Y i).space ⊓ part (Y i) ((X.vars i).var · |>.pt) (ψ i) o))) ((X.vars i).K (M i) (β i)) ≤ _ :=
    (h i o).imp_right <| .imp_left fun le => le.trans (inf_le_inf_left _ (o.rec le_sup_left fun j => (Frame.D_le_box _ _ ((X.vars i).var j).pt (box i j)).trans
      ((sup_comm ..).trans_le (sup_le_sup inf_le_right (Finset.le_sup_of_le (Finset.mem_univ j) inf_le_left)))))
  change HasStar Y U w
  clear H
  have mem (j i) : ((M i).frame j).width ∈ Set.Icc (fun _ => w⁻¹) fun _ => w := forall_and.1 ((within i).width j)
  choose v le lim using fun j => (isCompact_Icc (a := fun _ => w⁻¹) (b := fun _ => w)).ultrafilter_le_nhds' (X.𝒰.map fun i => ((M i).frame j).width) 
    (Ultrafilter.mem_map.2 (univ_mem' (mem j)))
  obtain ⟨t, apart, ht⟩ := exists_leaves id (W := fun j => ⋃ i, ((M i).frame j).sites) (fun j i => (within i).mem j) (fun j i => fine i j _ (mem j i)) lim
    (fun _ i => Set.subset_iUnion_of_subset i le_rfl) (fun _ => Set.countable_iUnion fun _ => Frame.countable _)
    (fun _ _ n => Set.disjoint_iUnion_left.2 fun i => Set.disjoint_iUnion_right.2 fun k => (eq_or_ne i k).elim (· ▸ (M i).disjoint n)
      fun n => (dz n).mono ((Tuple.subset_sites ..).trans (sub i)) ((Tuple.subset_sites ..).trans (sub k))) u
    fun j => Set.disjoint_iUnion_right.2 fun i => (z i).2.2.2.mono_right ((Tuple.subset_sites ..).trans (sub i))
  let s : X.Star ι := ⟨t, apart⟩
  have off : Disjoint U s.pad.sites := by simp [s, ht]
  have space (i) : s.pad.space i = (M i).space := by simp only [s, Pad.prod_space, Leaf.space_eq, ht]; rfl
  have ker (i) : s.pad.ker i = (X.vars i).K (M i) (β i) := by simp only [s, Pad.prod_ker, Leaf.ker_eq, ht]; rfl
  have size (i) : s.pad.n i * ((M i).unit * areas (β i)) ≤ 1 := by simpa only [FrameWithGenericSections.size, Star.starSequenceFrame, s, ht, Finset.prod_mul_distrib] using! s.le_one .univ i
  refine ⟨s, fun j k => by simpa only [Star.width, s, ht, id, Finset.univ_sum_single] using (le j).2 k, off, fun x hx => ?_⟩
  clear_value s
  obtain ⟨x, m, rfl⟩ := Pad.exists_off (s.mem_forms hx) u off (On.compl (Star.on hx) off) s.pad.on_space
  choose e r _ using fun i => (s.pad.chart i).exists_index
  choose ξ hξ sum using fun i => exists_of_mem_sec (r i) (m i).1 u (off.mono_right (s.pad.subset i)) (m i).2 (On.compl (s.pad.on_space i) off)
  have kills (i c) := ker i ▸ (s.pad.chart i).kills _ ((r i).le ⟨c, rfl⟩)
  have oe (i c) := On.compl ((s.pad.ev i).on ((r i).le ⟨c, rfl⟩)) (off.mono_right (s.pad.subset i))
  have op (i x ψ) (o : Option ι) : On U (part (Y i) x ψ o) := o.rec (y i).rel fun j => On.mono (Frame.on_K ..) ((y i).frame j)
  refine ⟨fun o => limOp X.𝒰 fun i => ∑ c, e i c * (p i o * ξ i c), fun o => ⟨mem_forms.2 ⟨_, fun i => (mem_sec (r i)).2
    ⟨_, fun c => ⟨op_mul (h i o).1 (hξ i c).1, by grw [Op.range_mul_le, (h i o).2.1, space]; order⟩, rfl⟩, rfl⟩, ?_, ?_⟩⟩
  · rw [← parts_congr (Y := Y) fun i j x => (lo i j x).le, range_limOp]
    refine ultralimit_mono₄ (.of_forall fun i => Finset.sum_induction _ (Op.range · ≤ _) (fun _ _ a b => Op.range_add_le.trans (sup_le a b)) (by simp) fun c _ z n => ?_)
    obtain ⟨t, n⟩ := Op.mem_range.1 n
    obtain ⟨⟨a, -⟩, b⟩ := (h i o).2.1 (x := fun _ => p i o (ξ i c t)) (by simp)
    obtain ⟨f, b, g, k, l⟩ := Lin.Sub.mem_sup.1 b
    rw [show z = fun _ => e i c (p i o (ξ i c t)) from unit_fun_eq.2 n.symm]
    exact ⟨apply_mem (On.indep_compl (y i).space (oe i c)) a, by
      simpa [← congrFun l (), Op.mem_ker.1 (kills i c k)] using! Op.apply_mem (On.indep_compl (op ..) (oe i c)) b⟩
  rw [parts_congr (Y := Y) (φ := ψ) fun i j x => (Frame.dist_K_of_le _ x (ins i j).le).trans ((le_div_iff₀' (Frame.unit_pos _)).1 (sub_le_iff_le_add'.2 (hi i j))),
    ← map_sum, ← map_sub, ker_limOp]
  refine ultralimit_le_iff.2 (squeeze_zero (fun _ => exc_nonneg ..) (fun i => ?_) X.tendsto_inv)
  rw [← show ∀ f : Op (X.E i), (asMap f).ker = f.ker from fun _ => ker_mat_unit _, excess_preimage₃]
  have zero (c) : (asMap (e i c)).image ((X.vars i).K (M i) (β i)) ≤ ⊥ := image_le_iff.2 ((kills i c).trans (ker_mat_unit (row fun _ => e i c)).ge)
  refine (quotRank_image_sum_le (B := (asMap (1 - ∑ o, p i o)).image ((M i).space ⊓ ((Y i).space ⊓ part (Y i) ((X.vars i).var · |>.pt) (ψ i) o)))
    (fun z n => ⟨_, fun c => mem_image.2 ⟨fun _ => ξ i c (z ()), ?_, rfl⟩, ?_⟩) zero).trans ((mul_le_mul_of_nonneg_left (h i o).2.2 (Nat.cast_nonneg _)).trans ?_)
  · exact ⟨(space i).le ((hξ i c).2.1 (by simp)), apply_mem (On.indep_compl (Class.inf _ (y i).space (op ..)) (hξ i c).2.2) n⟩
  · simp [← sum, -Fintype.sum_option, Finset.sum_comm (s := .univ (α := Option ι))]
  rw [Fintype.card_fin]; nlinarith [size i, pos i]

theorem HasStar.splits {Y : ∀ i, Sheaf (X.E i) G (X.Z i) ι} (star : HasStar Y U w) (u : U.Countable) (y : ∀ i, (Y i).LiesOn U) (𝒜 : R.Forms) {L f}
    (l : ∀ s, w < 𝒜.width L s) (d : Disjoint U (𝒜.sites L)) (m : f ∈ 𝒜.Hom 1 L) (o : On Uᶜ f.graph) :
    ∃ p : Option ι → Op X.Big, ∀ o, p o ∈ 𝒜.Hom 1 L ∧ (p o).range ≤ parts Y (Y · |>.cell) o ∧ parts Y (Y · |>.cell) o ≤ (f - ∑ o, p o).ker := by
  obtain ⟨t, le, off, h⟩ := star
  by_cases zero : f = 0
  · exact ⟨0, by simp [zero, SetLike.le_def]⟩
  obtain ⟨_, x, k, sum⟩ := 𝒜.exists_sum t fun s => sub_pos.2 ((le s.1 s.2).trans_lt (l s))
  choose p h using fun q => h _ (k q)
  obtain ⟨V, v, ov⟩ := exists_on_family fun q : _ × _ => (p q.1 q.2).graph
  obtain ⟨E, e, we, de⟩ := exists_line 𝒜.toLines (fun s => 𝒜.width L s - t.width s.1 s.2) ((u.union v).union t.pad.countable)
  have te := 𝒜.isLine_mul.2 ⟨𝒜.isLine t, e, by rw [𝒜.sites_of]; sites⟩
  obtain ⟨a, i, i', oa⟩ := exists_iso _ te (𝒜.width_le m zero).2.1 (by ext; simp [𝒜.width_mul, 𝒜.width_of, we]) u (by rw [𝒜.sites_mul, 𝒜.sites_of]; sites)
  obtain ⟨z, hz, sum⟩ := (sum E te we.ge).2 _ (𝒜.comp_mem i' m)
  obtain ⟨g, fix, same, oz⟩ := exists_move (x := Option.elim' (a⁻¹.1 * f) x) u (𝒜.countable E) (by sites)
    (Option.rec (op_mul (op_inv oa) o) fun q => On.compl (Star.on (k q)) off) z
  replace sum : ∑ q, a * x q * g • z q = f := by
    simpa [Finset.smul_sum, Finset.mul_sum, mul_assoc, fun q => show g • x q = x q from same (some q)] using congr(a.1 * $((congrArg (g • ·) sum).trans (same none)))
  have op (o : Option ι) : On U (parts Y (Y · |>.cell) o) := on_ultralimit (.of_forall fun i =>
    Class.inf _ (y i).space (o.rec (y i).rel fun j => On.mono (Frame.on_K ..) ((y i).frame j)))
  refine ⟨fun o => ∑ q, a * p q o * g • z q, fun o => ⟨sum_mem fun q _ => 𝒜.comp_mem (𝒜.comp_mem i ((𝒜.twist_mem (L := 1) (by rwa [one_mul]) te
    (by sites [ov (q, o)])).2 (𝒜.forms_le t (h q o).1))) (by simpa [𝒜.smul_eq fix] using 𝒜.smul_mem g (hz q)),
    Finset.sum_induction _ (Op.range · ≤ _) (fun _ _ a b => Op.range_add_le.trans (sup_le a b)) (by simp) fun q _ => Op.range_mul_le.trans fun z n => ?_, fun z n => ?_⟩⟩
  · obtain ⟨s, n⟩ := Op.mem_range.1 n
    simpa only [← Op.mul_apply, n] using apply_mem (On.indep_compl (op o) oa) ((h q o).2.1 (x := fun _ => p q o s) (by simp))
  rw [Finset.sum_comm, ← sum, ← Finset.sum_sub_distrib, Op.mem_ker, Op.sum_apply]
  exact Finset.sum_eq_zero fun q _ => by
    rw [← Finset.sum_mul, ← sub_mul, ← Finset.mul_sum, ← mul_sub, Op.mul_apply, Op.mul_apply,
      Op.mem_ker.1 ((h q o).2.2 (apply_mem (On.indep_compl (op o) (oz q)) n)), map_zero]

def Picks (M : X.Root) (Q : (ℕ → ι → Cell G) → X.Star ι → Prop) : Prop := ∀ {p : _ → Prop} {U : Set Site}, (∀ᶠ β in X.thin, p β) → U.Countable → Disjoint U M.sites →
  ∃ β, p β ∧ ∃ t : X.Star ι, t.IsThinStemStar M β ∧ Disjoint U t.pad.sites ∧ Q β t

theorem exists_unit (M : X.Root) {Q} (pick : Picks M Q) {f : Matrix a b (Op X.Big)} (z : b) (m : ∀ p q, X.field (f p q).graph) (o : ∀ p q, On U (f p q).graph)
    (u : U.Countable) (d : Disjoint M.sites U) (onto : M.space ≤ (M.Γ (mat f).ker).map (.pull fun _ => z)) : ∃ (β : _) (t : X.Star ι), Q β t ∧ Disjoint U t.pad.sites ∧
      ∃ h : Matrix b Unit (Op X.Big), f * h = 0 ∧ (∀ p q, h p q ∈ forms t.pad.ev t.pad.space) ∧ 1 ≤ ‖h z ()‖ := by
  obtain ⟨V, v, dv, g, e, k⟩ := exists_reps (f := fun _ : Unit => f) (fun _ => m) (fun _ p q => On.compl (o p q) d) M.countable
  obtain rfl := congrFun e ()
  replace k (i p q) := (k () i p q).2
  clear m e o; generalize g () = f at k onto
  obtain ⟨β, ⟨j, see⟩, t, of, d, good⟩ := pick ((M.eventually_off v dv fun i => (hasMap_mat (k i)).preimage (Class.bot _)).and
    (X.eventually_thin.1 (.of_forall fun i => (X.vars i).rk_le_share (M.mem i) (Nat.one_div_pos_of_nat (n := i))))) (u.union v) (by sites)
  obtain ⟨B, j, e, -⟩ := j _ Set.countable_empty (by simp)
  choose Y cy le r gen using fun i => (X.vars i).rich.exists_general (N := (B i).left (Fin (t.pad.n i))) (fun _ : Unit =>
    (X.vars i).le_old (Class.left _ (Class.comap _ (f := .pull fun _ => z) (t.pad.field i)))) (Class.left _ (j.const i)) (le_min zero_le_one (rk_nonneg _)) (min_le_right ..)
  obtain ⟨ξ, x, g, h⟩ := Pad.exists_range (P := t.pad) (b := Unit) Set.countable_empty fun i => ⟨cy i, by simp, by grw [le, j.le, of.space, left_pow]⟩
  refine ⟨β, t, good, by sites, x, g.mul_eq_zero (fun i p q => by sites [k i p q]) (squeeze_zero (by simp) (fun i => by grw [(h i).1, le, excess_left₃, Nat.card_fin])
    (of.tendsto_excess₂ j)), g.mem g.le, ?_⟩
  have g' : t.pad.Gives ∅ (fun i => (ξ i).submatrix (z, ·.2) id) (row (x z)) := ⟨fun _ _ _ => g.const .., by simp,
    fun i => range_le_pow.2 fun _ _ => range_le_pow.1 (g.le i) .., Matrix.ext fun _ q => congr($g.eq z q)⟩
  have pos : 0 < widthVolume G M.width := Finset.prod_pos fun _ _ => G.vol_pos (M.width_pos _)
  have := M.unit_pos
  rw [ker_limMat, ← e, ← ultralimit_map₂] at onto
  refine le_trans ?_ ((le_of_tendsto_of_tendsto (of.tendsto.mul (((tendsto_rk_ultralimit _ fun i => (B i).map (.pull fun _ : Unit => z)).sub X.tendsto_inv).div_const
    (widthVolume G M.width))) g'.tendsto_quotRank_range_matrixRank (see.mono fun i see => ?_)).trans_eq (matrixRank_unit_eq_norm _))
  · grw [← onto, M.rk_space, sub_zero]; exact le_of_eq (by field_simp)
  have := of.pos i
  dsimp only
  grw [see _ (Class.map _ (j.const i)) (map_le_iff.2 fun _ m => by simpa using mem_pow.1 (j.le i m) z)]
  rw [show (mat ((ξ i).submatrix (z, ·.2) id)).range = (mat (ξ i)).range.map (.pull fun p : Unit × _ => (z, p.2)) by ext; simp, ← Jets.excess_comap_eq, (h i).2 (by simp [r]),
    show ((t.pad.ker i).pow _).comap _ = ((t.pad.ker i).comap (.pull fun _ => z)).left (Fin (t.pad.n i)) by ext; simp [-Pad.prod_ker], gen i (), min_assoc,
    min_eq_right (excess_le_rk₂ ..), excess_left₃, Jets.excess_comap_eq, Nat.card_fin, min_eq_right]
  · simp only [M.width_eq, ← widthVolume.eq_1, add_sub_cancel_right, Vars.share, bot_sup_eq, Twigs.pow_unit, of.ker]; exact le_of_eq (by field_simp)
  grw [show (B i).map _ ≤ (M.tuple i).space from map_le_iff.2 fun _ m => by simpa using mem_pow.1 (j.le i m) z, ← of.space, ← t.le_one .univ i, Pad.prod_space, Pad.prod_ker,
    excess_prod₂ t.disjoint (fun _ => Pad.on_space ..) fun _ => Pad.on_ker ..]
  simp only [Leaf.exc_space_ker_eq_size, le_rfl]

theorem exists_fraction (𝒜 : R.Forms) (t : X.Star Unit) {n Q} (pick : Picks (R n) Q) {s : J → Op X.Big} (hs : ∀ l, s l ∈ 𝒜.Hom 1 (𝒜.of t)) (cv : V.Countable)
    (os : ∀ l, On V (s l).graph) (dg : Disjoint (R n).sites (V ∪ t.pad.sites)) : ∃ β q, Q β q ∧ ∃ c ∈ forms q.pad.ev q.pad.space, 1 ≤ ‖c‖ ∧
      ∀ l, s l * c ∈ forms (t.pad.ev * q.pad.ev) fun i => t.pad.space i ⊓ q.pad.space i := by
  obtain ⟨κ, _, x, hx, len⟩ := t.exists_widthVolume_le_len_row (R n)
  have ox (q) := On.compl (On.inr (S := V) (Star.on (hx q))) dg
  have os' (l) := On.compl (On.inl (os l)) dg
  have tot := (R n).map_same ox os' (((R n).length.le_of_forall fun l => (𝒜.mem_hom (t := ⟨Empty.elim, nofun⟩)
    (𝒜.of_empty _ ▸ hs l) n (Sum.rec (.inr <| hx ·) (fun _ => .inl ⟨1, rfl, mul_one _⟩) ·)).trans (R.width n ▸ len)))
  generalize R n = M at dg ox os' tot pick
  classical
  let f : Matrix J (Option (J × κ)) (Op X.Big) := .of fun l => Option.elim' (-s l) fun q => if q.1 = l then x q.2 else 0
  have cl {P : Class X.Big} (a : ∀ l, P (s l).graph) (b : ∀ q, P (x q).graph) (l q) : P (f l q).graph :=
    q.rec (op_neg (a l)) fun q => by dsimp [f]; split; exacts [b _, op_zero]
  obtain ⟨β, q, oq, dq, h, z, m, unit⟩ := exists_unit M pick (f := f) none (cl (𝒜.field <| hs ·) fun q => Pad.field_of_mem (t.mem_forms (hx q)))
    (cl (On.inl <| os ·) fun q => On.inr (Star.on (hx q))) (cv.union t.pad.countable) dg fun z m => by
      have i (l) : Pi.single l (z ()) ∈ M.space.pow J := mem_pow.2 fun k => by by_cases e : k = l <;> simp [e, m]
      choose y r using fun l => mem_map_snd.1 (tot.ge (i l))
      have j (l q) := mem_pow.1 (M.Γ_le (Root.on_same ox os') (r l)) (.inl q)
      refine Lin.Sub.mem_map.2 ⟨Option.elim' (z ()) fun q => y q.1 q.2, (M.mem_Γ (Root.on_ker (cl os' ox)) (mem_pow.2 (Option.rec m (fun _ => j ..) ·))).2 ?_, by simp⟩
      filter_upwards [eventually_all.2 fun l => (M.rel_same ox os' (mem_pow.2 (j l)) (i l)).1 (r l), M.values_add (y := 0) (z := 0) (zero_mem _) (zero_mem _)] with φ e z
      replace z : φ 0 = 0 := by simpa using z
      simp only [Sum.elim_inl] at e
      simp [f, funext_iff, Fintype.sum_prod_type, DFunLike.ite_apply, e, Pi.single_apply, apply_ite φ, apply_ite (s _), z]
  refine ⟨β, q, oq, _, m none (), unit, fun l => ?_⟩
  rw [show s l * h none () = ∑ k, x k * h (some (l, k)) () by simpa [f, Matrix.mul_apply, Fintype.sum_prod_type, neg_add_eq_zero] using congr($z l ())]
  replace dq := (Set.disjoint_union_left.1 dq).2
  exact sum_mem fun k _ => Pad.mul_mem (t.mem_forms (hx k)) (m ..) dq (On.compl (Star.on (hx k)) dq.symm) t.pad.on_space fun i => (q.pad.chart i).on.1

end SteinbergForms.Twigs.Stage.Sections
