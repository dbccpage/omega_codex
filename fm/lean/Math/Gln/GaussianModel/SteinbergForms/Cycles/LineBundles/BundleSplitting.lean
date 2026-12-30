import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.LocalMaps

noncomputable section
namespace SteinbergForms.Twigs
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology
open GaussianFoundations.Laurent (Op unit_fun_eq)
open Lin.Map (mem_image mem_preimage image_le_iff)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι α : Type} [MulAction G P] [Fintype ι] [DecidableEq ι] [Fintype α] {S : Variety Ω G P} {F : S.Ground}
  {U Z : Set Site} {k : SubField Ω} {w ε : ℝ} {lo hi : ι → Cell G}

set_option linter.unusedSectionVars false

theorem range_limOp {E : ℕ → Lin} [∀ i, Tensor (E i)] {𝒰} (x : ∀ i, Op (E i)) : (limOp 𝒰 x).range = ulim 𝒰 fun i => (x i).range := by
  simp only [Op.range, graph_limOp, ultralimit_map₂]

theorem ker_limOp {E : ℕ → Lin} [∀ i, Tensor (E i)] {𝒰} (x : ∀ i, Op (E i)) : (limOp 𝒰 x).ker = ulim 𝒰 fun i => (x i).ker := by
  simp only [Op.ker, graph_limOp, ultralimit_comap]

abbrev asMap (f : Op Ω) : Ω.Map Unit Unit := mat (row fun _ => f)

theorem exists_sum_op {B : α → Ω.Sub Unit} {q : Op Ω} (r : k.Rich) (b : ∀ a, k (B a)) (c : k q.graph) (l : q.range ≤ ⨆ a, B a) :
    ∃ p : α → Op Ω, (∀ a, k (p a).graph ∧ (p a).range ≤ B a) ∧ ∑ a, p a = q := by
  choose f e m using fun a => exists_mat_range (b := Unit) r Set.countable_empty (b a) (by simp) (rk_le_card _)
  obtain ⟨g, h, n⟩ := exists_mul_eq (f := row (f · () ())) (g := row fun _ : Unit => q) r (fun _ a => (m a ..).1) (fun _ _ => c)
    ((range_mat_unit _).trans_le (l.trans (iSup_le fun a => (e a).ge.trans (range_submatrix_le (row (f · () ())) fun _ => a))))
  exact ⟨fun a => f a () () * g a (), fun a => ⟨op_mul (m ..).1 (n ..), by simpa [← e] using Op.range_mul_le⟩, congr($h () ())⟩

theorem exists_sum_one {C : Ω.Sub Unit} (r : k.Rich) (u : U.Countable) (c : k C) (o : On Uᶜ C) (p : 0 < rk C) : ∃ (m : ℕ) (a b : Fin m → Op Ω), m * rk C ≤ 2 ∧
    (∀ r, (k (a r).graph ∧ On Uᶜ (a r).graph) ∧ (k (b r).graph ∧ On Uᶜ (b r).graph) ∧ (b r).range ≤ C) ∧ ∀ z, ∑ r, a r (b r z) = z := by
  obtain ⟨B, cb, ob, l, e, -⟩ := exists_general_off (N := C.pow (Fin ⌈(rk C)⁻¹⌉₊)) r u (Class.bot _) (Class.pow _ c) (Class.bot _) (Class.pow _ o) zero_le_one
    (by grw [rk_pow, Nat.card_fin, ← Nat.le_ceil, inv_mul_cancel₀ p.ne'])
  obtain ⟨b, z, rfl, m⟩ := exists_mat_eq (b := Unit) r u (Class.bot _) cb (Class.bot _) ob (by simp [e, rk_bot])
  obtain ⟨g, n, h⟩ := exists_choice_off r u (hasMap_mat fun p q => (m p q).1) (hasMap_mat fun p q => (m p q).2)
  obtain ⟨a, rfl, i⟩ := exists_mat n
  refine ⟨_, a (), (b · ()), by grw [Nat.ceil_lt_add_one (by positivity), add_mul, inv_mul_cancel₀ p.ne', rk_le_one]; norm_num,
    fun r => ⟨i .., m .., range_le_pow.1 l ..⟩, fun y => ?_⟩
  have := Lin.Map.rel_graph.1 (h _ (mem_map_snd.2 ⟨fun _ => y, Lin.Map.rel_graph.2 rfl⟩))
  rw [← sub_eq_zero, ← map_sub] at this
  simpa using congrFun (sub_eq_zero.1 (mem_bot.1 (z.le (mem_preimage.2 (mem_bot.2 this))))) ()

theorem quotRank_image_sum_le {f : Op Ω} {a : α → Op Ω} {A B K K' : Ω.Sub Unit} (h : ∀ z ∈ A, ∃ y : α → Unit → Ω.M, (∀ r, y r ∈ B) ∧ f (z ()) = ∑ r, a r (y r ()))
    (l : ∀ r, (asMap (a r)).image K ≤ K') : exc ((asMap f).image A) K' ≤ Fintype.card α * exc B K := by
  grw [show (asMap f).image A ≤ Finset.univ.sup fun r => (asMap (a r)).image B from image_le_iff.2 fun z m => ?_, excess_finsetSup_le₂, ← nsmul_eq_mul]
  · exact Finset.sum_le_card_nsmul _ _ _ fun r _ => by grw [← l r, Lin.Map.excess_image_le₄]
  obtain ⟨y, n, e⟩ := h z m
  rw [mem_preimage, show asMap f z = ∑ r, asMap (a r) (y r) by simpa [unit_fun_eq]]
  exact sum_mem fun r m => Finset.le_sup (f := fun r => (asMap (a r)).image B) m (mem_image.2 ⟨_, n r, rfl⟩)

def part (Y : Sheaf Ω G P ι) (x : ι → P) (ψ : ι → Cell G) (o : Option ι) : Ω.Sub Unit := o.elim Y.rel fun j => (Y.frame j).K (x j) (ψ j)

theorem splitting_le {Y : Sheaf Ω G P ι} {β : ι → Cell G} {cells} (s : Y.Splitting F w ε cells) (p : 0 ≤ ε) (x o)
    (h : ∀ j, β j ∈ cells ∧ S.Fits (s.M.frame j) (β j) ∧ S.Fits (s.M'.frame j) (β j) ∧ S.Fits (Y.frame j) (Y.cell j) ∧ (Y.cell j).Margin (β j) (hi j)) :
    exc ((s.φ - s.p).image (s.C ⊓ s.M.space ⊓ (Y.space ⊓ part Y x hi o))) (Finset.univ.sup fun j => (s.M'.frame j).K (x j) (β j)) ≤
      ε * (2 * Y.unit + 1) * (rk s.C' * s.M'.unit) := by
  have := s.pos; have := Y.unit_pos; have := s.M'.unit_pos
  rcases o with _ | j
  · grw [excess_le_rk₂, show _ ⊓ (_ ⊓ part ..) ≤ s.C ⊓ Y.null s.M id 1 by grw [← Y.rel_le_null]; dsimp [part]; order, s.fixes, ← mul_assoc]; gcongr; linarith
  obtain ⟨m, f, f', y, mar⟩ := h j
  obtain ⟨A, oa, ea, -⟩ := s.M.exists_rest j
  obtain ⟨B, ob, eb, -⟩ := Y.exists_rest j
  have l := inf_le_of_le_D (Q := s.C ⊓ A ⊓ B) (S.le_D_sup (A := 0) (s.fits j).1 y (s.off.disjoint j j) f (x j) (by simpa using mar)) (Frame.on_K ..)
    (by sites [s.lies.1, s.lies.2.1, s.apart.sites, s.M.subset_sites j, Y.subset_sites j])
  replace l : s.C ⊓ s.M.space ⊓ (Y.space ⊓ part Y x hi j) ≤ s.C ⊓ Y.null s.M id 1 ⊔ s.C ⊓ s.M.space ⊓ Y.space ⊓ (s.M.frame j).K (x j) (β j) := by
    have := (s.M.frame j).D_le (Y.frame j) (Y.cell j); have := (s.M.frame j).K_le (x j) (β j)
    grw [← Y.D_le_null _ _ _ j, ea, eb]
    exact le_trans (by rw [Frame.K_zero]; dsimp [part]; order) (l.trans (sup_le_sup (by simp only [Pi.one_apply, inv_one, Frame.translate_one, id]; order) (by order)))
  grw [l, Lin.Map.image_sup, excess_sup_le₂, excess_le_rk₂ (Lin.Map.image _ (_ ⊓ Y.null ..)), s.fixes, s.image_q, excess_sup_le₂, ← Finset.le_sup (Finset.mem_univ j),
    s.local_p j _ _ m f f', inf_le_left (b := Y.space), s.local_φ j _ _ m f f']
  linarith

theorem thin_split (v : Vars ι S) {Y : Sheaf Ω G P ι} (b : Y.IsBundle v.toGround w) (u : U.Countable) (y : Y.LiesOn U) (z : Z.Infinite) (d : Disjoint U Z)
    (i : ∀ j, (lo j).Inside (Y.cell j) ∧ (Y.cell j).Inside (hi j)) : ∀ᶠ β in thins G ι, ∀ ε > 0, ∃ (M : Tuple Ω G P ι) (p : Option ι → Op Ω),
      M.Within v.toGround w ∧ M.sites ⊆ Z ∧ ∀ o, v.const (p o).graph ∧ (p o).range ≤ Y.space ⊓ M.space ⊓ (part Y (v.var · |>.pt) lo o ⊔ v.K M β) ∧
        exc ((asMap (1 - ∑ o, p o)).image (M.space ⊓ (Y.space ⊓ part Y (v.var · |>.pt) hi o))) (v.K M β) ≤ ε * M.unit := by
  classical
  have fit (j) : ∀ᶠ β in G.thin, ∀ M : Tuple Ω G P ι, M.Within v.toGround w → S.Fits (M.frame j) β :=
    have ⟨_, m, e⟩ := S.exists_frame (Width.pos_const.2 (inv_pos.2 (((Y.frame j).width_pos 0).trans_le (b.within.width j 0).2)))
    (S.thin_fits m).mono fun _ f _ h => f.of_width_le (v.subset (h.mem j)) (e ▸ (h.width j · |>.1))
  filter_upwards [eventually_pi fun j => (fit j).and ((i j).1.inGraphs.and (i j).2.margin_right)] with β h ε pos
  have := Y.unit_pos
  obtain ⟨s, sz⟩ : ∃ s : Y.Splitting v.toGround w (ε / (2 * (2 * Y.unit + 1))) (.image β .univ), s.M'.sites ⊆ Z := by
    obtain ⟨s⟩ := b.split (ε / (2 * (2 * Y.unit + 1))) (by positivity) (.image β .univ)
    obtain ⟨g, e, l⟩ := exists_perm_into (R := Z) (u.mono (Set.inter_subset_left (t := s.M'.sitesᶜ))) s.M'.countable (z.mono (by sites))
    rw [← (y.inter s.off').move_eq e]
    refine ⟨s.move g, (s.M'.move_sites g).trans_subset (Set.image_subset_iff.2 fun a m => (l ⟨a, m, rfl⟩).resolve_left fun k => k.2 ?_)⟩
    rwa [g.injective (e _ k)]
  replace y := y.inter s.apart
  replace u := u.mono (Set.inter_subset_left (t := s.sitesᶜ))
  obtain ⟨sub, oc, oc', oφ⟩ := s.lies
  obtain ⟨m, a, c, le, hm, one⟩ := exists_sum_one v.rich (u.union s.M'.countable) s.const.2.1 (by sites) s.pos
  obtain ⟨τ', mτ, lift⟩ := exists_choice_off (Θ := s.φ.graph ⊓ (s.C ⊓ s.M.space).comap .fst) v.rich u
    (Class.inf _ s.const.2.2.1 (Class.comap _ (Class.inf _ s.const.1 (s.M.const_space s.within.1.mem)))) (by sites [s.M.on_space])
  obtain ⟨τ, rfl, hτ⟩ := exists_mat mτ
  obtain ⟨p, ep, cp⟩ := exists_mat s.const.2.2.2
  have cs := v.const.inf (Y.const_space b.within.mem) (s.M'.const_space s.within.2.mem)
  obtain ⟨_, cz, k⟩ := v.rich.exists_isCompl (le_baseConstantPart cs)
  obtain ⟨π, eπ, cπ⟩ := exists_mat (hasMap_projAlong k cs cz)
  replace eπ (z) : (fun _ => π () () z) = projAlong k fun _ => z := by simp [← eπ]
  replace ep (z) : (fun _ => p () () z) = s.p fun _ => z := by simp [← ep]
  have up {A} (o : On (U ∩ s.sitesᶜ) A) {z} (n : (fun _ => z) ∈ s.M'.space ⊓ A) (r) :
      (fun _ => τ () () (c r z)) ∈ s.C ⊓ s.M.space ⊓ A ∧ s.φ (fun _ => τ () () (c r z)) = fun _ => c r z := by
    have := lift (fun _ => c r z) (mem_map_snd.2 ((mem_image.1 (s.onto.ge
      ⟨(hm r).2.2 (by simp), apply_mem (On.indep_compl (On.inr s.M'.on_space) (hm r).2.1.2) n.1⟩)).imp (by simp +contextual)))
    simp only [rel_inf, Lin.Map.rel_graph, rel_comap_fst, mat_apply, Fintype.sum_unique] at this
    exact ⟨⟨this.2, apply_mem (On.indep_compl o (hτ ..).2) (apply_mem (On.indep_compl (On.inl o) (hm r).2.1.2) n.2)⟩, this.1⟩
  obtain ⟨q, hq, sum⟩ := exists_sum_op (B := fun o : Option ι => Y.space ⊓ s.M'.space ⊓ o.elim Y.rel fun j => (s.M'.frame j).D (Y.frame j) (Y.cell j))
    (q := ∑ r, a r * p () () * τ () () * c r * π () ()) v.rich
    (fun o => Class.inf _ cs (o.rec b.const fun j => v.const_D (s.within.2.mem j) (b.within.mem j) (s.off'.disjoint j j) (s.fits j).2 (b.fits j)))
    (op_sum fun r => op_mul (op_mul (op_mul (op_mul (hm r).1.1 (cp ..)) (hτ ..).1) (hm r).2.1.1) (cπ ..)) fun t n => by
      obtain ⟨z, e⟩ := Op.mem_range.1 n
      have i := eπ z ▸ projAlong_mem k fun _ => z
      rw [iSup_option, ← Finset.sup_univ_eq_iSup, show t = ∑ r, fun _ => a r (p () () (τ () () (c r (π () () z)))) by simp [unit_fun_eq, ← e]]
      exact (Y.null_id s.M').le (sum_mem fun r _ => apply_mem (On.indep_compl (y.null ..) (hm r).1.2) (s.into (mem_image.2 ⟨_, (up y.space ⟨i.2, i.1⟩ r).1, (ep _).symm⟩)).2)
  refine ⟨s.M', q, s.within.2, sz, fun o => ⟨(hq o).1, (hq o).2.trans (inf_le_inf_left _ (o.rec le_sup_left fun j => (Frame.D_le_box _ _ (v.var j).pt (h j).2.1).trans
    ((sup_comm ..).trans_le (sup_le_sup inf_le_right (Finset.le_sup_of_le (Finset.mem_univ j) inf_le_left))))), ?_⟩⟩
  refine (quotRank_image_sum_le (a := a) (B := (s.φ - s.p).image (s.C ⊓ s.M.space ⊓ (Y.space ⊓ part Y (v.var · |>.pt) hi o))) (K := v.K s.M' β) (fun z n => ?_) fun r => ?_).trans
    ((mul_le_mul_of_nonneg_left (splitting_le s (by positivity) _ o fun j => ⟨by simp, (h j).1 _ s.within.1, (h j).1 _ s.within.2, b.fits j, (h j).2.2⟩)
      (Nat.cast_nonneg _)).trans ?_)
  · have t := up (z := z ()) (A := Y.space ⊓ part Y _ hi o) (Class.inf _ y.space (o.rec y.rel fun j => On.mono (Frame.on_K ..) (y.frame j))) n
    refine ⟨_, fun r => mem_image.2 ⟨_, (t r).1, rfl⟩, ?_⟩
    rw [sum]; simp [(t _).2, ← ep, one, show π () () (z ()) = z () from congrFun ((eπ _).trans ((projAlong_eq_self k).2 ⟨n.2.1, n.1⟩)) ()]
  · simpa only [pow_unit] using image_pow_le (f := asMap (a r)) (On.indep_compl (On.inr (v.on_K s.M' β)) (hasMap_mat fun _ _ => (hm r).1.2)).symm
  have := s.M'.unit_pos
  rw [Fintype.card_fin]; field_simp; linarith

namespace Stage
variable {X : Stage G ι} {R : X.Roots} {Y : ∀ i, Sheaf (X.E i) G (X.Z i) ι}

variable (Y) in
def parts (ψ : ℕ → ι → Cell G) (o : Option ι) : X.Big.Sub Unit := ulim X.𝒰 fun i => (Y i).space ⊓ part (Y i) ((X.vars i).var · |>.pt) (ψ i) o

theorem parts_congr {ψ φ : ℕ → ι → Cell G} (h : ∀ (i : ℕ) j x, dist (((Y i).frame j).K x (ψ i j)) (((Y i).frame j).K x (φ i j)) ≤ 1 / (i + 1)) : parts Y ψ = parts Y φ :=
  funext fun o => o.rec rfl fun j => by
    simp only [parts, ultralimit_inf]; exact congrArg _ (ultralimit_eq_iff.2 (squeeze_zero (fun _ => dist_nonneg) (fun _ => h ..) X.tendsto_inv))

variable (b : ∀ i, (Y i).IsBundle (X.vars i).toGround w) (u : U.Countable) (y : ∀ i, (Y i).LiesOn U)
include b u y

set_option maxHeartbeats 800000 in
theorem exists_split : ∃ t : X.Star ι, (∀ j k, t.width j k ≤ w) ∧ Disjoint U t.pad.sites ∧ ∀ x ∈ t.gen.ops, ∃ p : Option ι → Op X.Big,
    ∀ o, p o ∈ forms t.pad.ev t.pad.space ∧ (p o).range ≤ parts Y (Y · |>.cell) o ∧ parts Y (Y · |>.cell) o ≤ (x - ∑ o, p o).ker := by
  have pos (i : ℕ) := Nat.one_div_pos_of_nat (α := ℝ) (n := i)
  obtain ⟨Z, z, dz⟩ := exists_spares (W := fun _ : ℕ => ∅) (by simp) (by simp [Pairwise]) u (by simp)
  choose δ d lo using fun i j => (((Y i).frame j).eventually_K_lower ((Y i).cell j) (pos i)).exists_gt
  choose ψ ins _ _ hi using fun i j => ((Y i).cell j).exists_outside univ_mem (div_pos (pos i) ((Y i).frame j).unit_pos)
  choose β h area fine using fun i => ((thin_split _ (b i) u (y i) ((z i).2.1.mono Set.sdiff_subset) (z i).2.2.2 fun j => ⟨Cell.inside_lower _ (d i j), ins i j⟩).and
    (thins_pos.and (eventually_pi fun j => X.thin_fine i (Width.pos_const.2 (inv_pos.2 ((Frame.width_pos _ 0).trans_le ((b i).within.width j 0).2))) fun _ => w))).exists
  choose M p within sub h using fun i => h i _ (mul_pos (pos i) (area i))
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
  · rw [← parts_congr fun i j x => (lo i j x).le, range_limOp]
    refine ultralimit_mono₄ (.of_forall fun i => Finset.sum_induction _ (Op.range · ≤ _) (fun _ _ a b => Op.range_add_le.trans (sup_le a b)) (by simp) fun c _ z n => ?_)
    obtain ⟨t, n⟩ := Op.mem_range.1 n
    obtain ⟨⟨a, -⟩, b⟩ := (h i o).2.1 (x := fun _ => p i o (ξ i c t)) (by simp)
    obtain ⟨f, b, g, k, l⟩ := Lin.Sub.mem_sup.1 b
    rw [show z = fun _ => e i c (p i o (ξ i c t)) from unit_fun_eq.2 n.symm]
    exact ⟨apply_mem (On.indep_compl (y i).space (oe i c)) a, by
      simpa [← congrFun l (), Op.mem_ker.1 (kills i c k)] using! Op.apply_mem (On.indep_compl (op ..) (oe i c)) b⟩
  rw [parts_congr (φ := ψ) fun i j x => (Frame.dist_K_of_le _ x (ins i j).le).trans ((le_div_iff₀' (Frame.unit_pos _)).1 (sub_le_iff_le_add'.2 (hi i j))),
    ← map_sum, ← map_sub, ker_limOp]
  refine ultralimit_le_iff.2 (squeeze_zero (fun _ => exc_nonneg ..) (fun i => ?_) X.tendsto_inv)
  rw [← show ∀ f : Op (X.E i), (asMap f).ker = f.ker from fun _ => ker_mat_unit _, excess_preimage₃]
  have zero (c) : (asMap (e i c)).image ((X.vars i).K (M i) (β i)) ≤ ⊥ := image_le_iff.2 ((kills i c).trans (ker_mat_unit (row fun _ => e i c)).ge)
  refine (quotRank_image_sum_le (B := (asMap (1 - ∑ o, p i o)).image ((M i).space ⊓ ((Y i).space ⊓ part (Y i) ((X.vars i).var · |>.pt) (ψ i) o)))
    (fun z n => ⟨_, fun c => mem_image.2 ⟨fun _ => ξ i c (z ()), ?_, rfl⟩, ?_⟩) zero).trans ((mul_le_mul_of_nonneg_left (h i o).2.2 (Nat.cast_nonneg _)).trans ?_)
  · exact ⟨(space i).le ((hξ i c).2.1 (by simp)), apply_mem (On.indep_compl (Class.inf _ (y i).space (op ..)) (hξ i c).2.2) n⟩
  · simp [← sum, -Fintype.sum_option, Finset.sum_comm (s := .univ (α := Option ι))]
  rw [Fintype.card_fin]; nlinarith [size i, pos i]

theorem Roots.Forms.splits (𝒜 : R.Forms) {L f} (l : ∀ s, w < 𝒜.width L s) (d : Disjoint U (𝒜.sites L)) (m : f ∈ 𝒜.Hom 1 L) (o : On Uᶜ f.graph) :
    ∃ p : Option ι → Op X.Big, ∀ o, p o ∈ 𝒜.Hom 1 L ∧ (p o).range ≤ parts Y (Y · |>.cell) o ∧ parts Y (Y · |>.cell) o ≤ (f - ∑ o, p o).ker := by
  obtain ⟨t, le, off, h⟩ := exists_split b u y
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

end Stage
end SteinbergForms.Twigs
