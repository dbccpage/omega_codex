import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.BranchSequences

noncomputable section
namespace SteinbergForms.Twigs
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset
open GaussianFoundations.Laurent (Op)

variable {G : DimGroup} {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] {X : Stage G ι} {R : X.Root}

set_option linter.unusedSectionVars false

theorem prod_diff (φ : α → ι) (v : α → Width) (s : Finset α) (w : ι → Width) :
    ∏ j, diff G.vol (fun a : {a // φ a = j} => v a) (s.subtype _) (w j) = diff (widthVolume G) (fun a => Pi.single (φ a) (v a)) s w := by
  induction s using Finset.induction generalizing w with
  | empty => simp [widthVolume, show ∀ j, (∅ : Finset α).subtype (φ · = j) = ∅ from fun _ => rfl]
  | insert a s n h =>
    simp only [diff_insert _ _ n, ← h, Fintype.prod_eq_mul_prod_compl (φ a)]
    rw [show (insert a s).subtype (φ · = φ a) = insert ⟨a, rfl⟩ (s.subtype _) by ext; simp [Subtype.ext_iff], diff_insert _ _ (by simpa), sub_mul]
    congr! 4 with j m j m
    all_goals simp_all [Finset.ext_iff]
    all_goals grind

theorem sup_inf_inf {Ω : Lin} [Tensor Ω] {κ : Type} {Q : α → Ω.Sub Unit} {Z : κ → Ω.Sub Unit} (d : Pairwise fun a b => Indep (Q a) (Q b))
    (h : ∀ k a, Z k ≤ Q a ∨ Indep (Z k) (Q a)) (t : Finset κ) (s : Finset α) : t.sup Z ⊓ s.inf Q ≤ t.sup fun k => Z k ⊓ s.inf Q := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s n i =>
    have k (k) (m : k ∈ t.filter (¬Z · ≤ Q a)) : Indep (Z k ⊓ s.inf Q) (Q a) := ((h k a).resolve_left (mem_filter.1 m).2).inf_left
      (.of_apart (Class.finsetInf _ fun b m => d (ne_of_mem_of_not_mem m n)))
    simp only [inf_cons, inf_comm (Q a), ← inf_assoc]
    grw [i, ← t.filter_union_filter_not_eq (Z · ≤ Q a), sup_union, sup_union,
      sup_inf_assoc_of_le _ (Finset.sup_le fun k m => inf_le_of_left_le (mem_filter.1 m).2)]
    exact sup_le_sup (sup_mono_fun fun k m => le_inf le_rfl (inf_le_of_left_le (mem_filter.1 m).2)) (by simpa only [pow_unit] using (finsetSup_inf_pow k).le)

namespace Stage

variable (X α) in
structure Star where
  leaf : α → X.Leaf
  disjoint : Pairwise fun a b => Disjoint (leaf a).sites (leaf b).sites

namespace Star
variable (t : X.Star α)

abbrev pad : X.Pad := .prod (t.leaf · |>.toPad) t.disjoint univ

def gen : Gen X.Big := ∏ a, (t.leaf a).gen

def width : ι → Width := ∑ a, Pi.single (t.leaf a).factor (t.leaf a).width

@[simps] def sub (p : α → Prop) : X.Star {a // p a} := ⟨(t.leaf ·), t.disjoint.comp_of_injective Subtype.val_injective⟩

abbrev starSequenceFrame (i a) := (t.leaf a).twig i

abbrev fibre (i j) (a : {a // (t.leaf a).factor = j}) := t.starSequenceFrame i a

variable (R) in
def starSequenceRelations : X.Seq Unit := fun i => knots (R.tuple i) (t.starSequenceFrame i · |>.frame) (t.starSequenceFrame i · |>.cell) (t.leaf · |>.factor)

theorem subset (a) : (t.leaf a).sites ⊆ t.pad.sites := by simpa using Set.subset_iUnion (t.leaf · |>.sites) a

@[simp] theorem sites_gen : t.gen.sites = t.pad.sites := by simp [gen, Gen.sites_prod]

theorem on_starSequence_relations (i) : On (R.sites ∪ t.pad.sites) (t.starSequenceRelations R i) := Class.finsetSup _ fun j _ => On.mono (Frame.on_D ..)
  (Set.union_subset_union ((Tuple.subset_sites ..).trans (R.subset i)) ((Leaf.frame_subset ..).trans (t.subset j)))

theorem width_nonneg : 0 ≤ t.width := sum_nonneg fun _ _ => Pi.single_nonneg.2 (Leaf.width_nonneg _)

theorem mem_forms {x} (m : x ∈ t.gen.ops) : x ∈ forms t.pad.ev t.pad.space := by
  unfold gen at m; unfold pad
  generalize (univ : Finset α) = s at m ⊢
  induction s using Finset.cons_induction generalizing x with
  | empty => exact Stage.mem_forms.2 ⟨1, fun i => AddSubgroup.subset_closure ⟨1, rfl, 1, by simp, mul_one 1⟩, (_root_.map_one _).trans m.symm⟩
  | cons a s n h =>
    rw [prod_cons] at m
    obtain ⟨d, x, p, y, q, rfl⟩ := m
    replace d : Disjoint (t.leaf a).sites (Pad.prod _ t.disjoint s).sites := by simpa [Gen.sites_prod] using d
    simpa only [Pad.prod, prod_cons, inf_cons, Pi.mul_def] using Pad.mul_mem p.1 (h q) d (On.compl p.2 d.symm) (Pad.on_space _) fun i => (Pad.chart _ i).on.1

theorem exists_spans (r : ℕ) (s : Finset α) : ∃ (κ : Type) (_ : Fintype κ) (y : κ → ∀ i, Op (X.E i)), (∀ q, limOp X.𝒰 (y q) ∈ (∏ a ∈ s, (t.leaf a).gen).ops) ∧
    ∀ᶠ i in X.𝒰, Spans (X.vars i).const (∏ a ∈ s, (t.leaf a).ev i) (s.inf (t.starSequenceFrame i · |>.gen r)) (y · i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨Unit, inferInstance, 1, by simp, .of_forall fun i x m => by simpa [sec] using m⟩
  | cons a s n h =>
    obtain ⟨κ, _, z, m, h⟩ := h
    obtain ⟨x, g⟩ := (t.leaf a).exists_gens r
    have ⟨y, e, o, k⟩ := g
    have d {b} (m : b ∈ s) := t.disjoint (ne_of_mem_of_not_mem m n).symm
    simp only [prod_cons, inf_cons]
    exact ⟨Fin r × κ, inferInstance, fun q => y q.1 * z q.2, fun q => ⟨by simpa [Gen.sites_prod] using fun _ m => d m, _, g.mem q.1, _, m q.2, by simp [e]⟩,
      (k.and h).mono fun i h => Spans.mul (y := (y · i)) (z := (z · i)) h.1 h.2 (X.vars i).rich (fun q => (o q i).2) (Class.finsetInf _ fun b _ => Leaf.const_gen ..)
        (Class.finsetInf _ fun b m => On.compl (Leaf.on_gen ..) ((d m).mono_left (Pad.subset ..)))⟩

theorem tendsto_width (R : X.Root) (j) :
    Tendsto (fun i => ((R.tuple i).frame j).width + ∑ a, (t.fibre i j a).frame.width) X.𝒰 (𝓝 ((R.width + t.width) j)) := by
  convert (tendsto_finsetSum univ fun (a : {a // (t.leaf a).factor = j}) _ => (t.leaf a).tendsto_width).const_add (R.width j) using 2
  · rw [R.width_eq]
  rw [← sum_subtype {a | (t.leaf a).factor = j} (by simp) (t.leaf · |>.width), sum_filter]; simp [width, Pi.single_apply, eq_comm]

theorem tendsto_peak (j) : Tendsto (fun i => (X.V i).bound • ∑ a, (t.fibre i j a).cell.peak) X.𝒰 (𝓝 0) := by
  simpa [smul_sum] using tendsto_finsetSum univ fun (a : {a // (t.leaf a).factor = j}) _ => (t.leaf a).tendsto_peak

theorem peak_le (R : X.Root) (j) : ∀ᶠ i in X.𝒰, (X.V i).bound • ∑ a, (t.fibre i j a).cell.peak ≤ ((R.tuple i).frame j).width := by
  simpa only [R.width_eq, Pi.le_def] using eventually_all.2 fun a => (tendsto_pi_nhds.1 (t.tendsto_peak j) a).eventually_le_const (R.width_pos j a)

theorem le_one (s i) : (Pad.prod _ t.disjoint s).n i * ∏ a ∈ s, (t.starSequenceFrame i a).size ≤ 1 := by
  rw [Pad.prod_n, Nat.cast_prod, ← prod_mul_distrib, ← prod_const_one (s := s)]; gcongr
  exacts [fun _ _ => mul_nonneg (by simp) (Leaf.size_pos ..).le, Leaf.le_one ..]

theorem tendsto_size : Tendsto (fun i => t.pad.n i * ∏ a, (t.starSequenceFrame i a).size) X.𝒰 (𝓝 1) := by
  simpa [prod_mul_distrib] using tendsto_finsetProd univ fun a _ => (t.leaf a).tendsto_size

theorem tendsto_prod (R : X.Root) {f : ι → ℕ → ℝ} {c : ι → ℝ} (h : ∀ j, Tendsto (f j) X.𝒰 (𝓝 (c j))) :
    Tendsto (fun i => t.pad.n i * ∏ j, (f j i * FrameWithGenericSections.unit ((R.tuple i).frame j) (t.fibre i j) univ)) X.𝒰 (𝓝 ((∏ j, c j) * R.unit)) := by
  rw [← mul_one (_ * _)]
  refine (((tendsto_finsetProd _ fun j _ => h j).mul R.tendsto_unit).mul t.tendsto_size).congr fun i => ?_
  rw [← Fintype.prod_fiberwise (t.leaf · |>.factor)]; simp only [FrameWithGenericSections.unit, prod_mul_distrib, Tuple.unit]; ring

variable (d : Disjoint R.sites t.pad.sites)
include d

theorem off (i a) : Disjoint (R.tuple i).sites (t.starSequenceFrame i a).sites := d.mono (R.subset i) ((Leaf.subset_sites ..).trans (t.subset a))

omit d in
theorem pairwise (i) : Pairwise fun a b => Disjoint (t.starSequenceFrame i a).sites (t.starSequenceFrame i b).sites :=
  fun _ _ n => (t.disjoint n).mono (Leaf.subset_sites ..) (Leaf.subset_sites ..)

theorem isStar : ∀ᶠ i in X.𝒰, ∀ j, (X.V i).IsStar ((R.tuple i).frame j) (t.fibre i j · |>.frame) (t.fibre i j · |>.cell) :=
  eventually_all.2 fun j => (t.peak_le R j).mono fun i h => ⟨(X.vars i).subset (R.mem i j), h, fun _ => Leaf.fits ..,
    fun a => (t.off d i a).mono (Tuple.subset_sites ..) (FrameWithGenericSections.subset _), fun _ _ n => (t.pairwise i (Subtype.val_injective.ne n)).mono (FrameWithGenericSections.subset _) (FrameWithGenericSections.subset _)⟩

theorem obey_of_le (j) {v : ℕ} (h : ∀ a, (v : ℝ)⁻¹ ≤ R.width j a ∧ (R.width j + ∑ b, (t.leaf b).width) a < v) :
    ∀ᶠ i in X.𝒰, FrameWithGenericSections.Obey ((R.tuple i).frame j) (t.starSequenceFrame i) (X.rank v) (1 / (i + 1)) (X.narrow v) (v : ℝ)⁻¹ := by
  filter_upwards [X.eventually_le v, X.eventually_le (Fintype.card α), eventually_all.2 fun a =>
    (tendsto_pi_nhds.1 ((tendsto_finsetSum univ fun b _ => (t.leaf b).tendsto_width).const_add (R.width j)) a).eventually_le_const (h a).2] with i l k w
  simpa using (X.areGood i).obey (R.mem i j) (t.leaf · |>.good i) (fun a => (t.off d i a).mono_left (Tuple.subset_sites ..)) (t.pairwise i) k l
    fun a => R.width_eq i j ▸ ⟨(h a).1, w a⟩

theorem obey (j) : ∀ᶠ v : ℕ in atTop, ∀ᶠ i in X.𝒰, FrameWithGenericSections.Obey ((R.tuple i).frame j) (t.starSequenceFrame i) (X.rank v) (1 / (i + 1)) (X.narrow v) (v : ℝ)⁻¹ :=
  (eventually_all.2 fun a => (tendsto_inv_atTop_nhds_zero_nat.eventually_le_const (R.width_pos j a)).and
    (tendsto_natCast_atTop_atTop.eventually_gt_atTop _)).mono fun _ => t.obey_of_le d j

theorem sees : t.pad.Sees (widthVolume G (R.width + t.width)) (t.starSequenceRelations R) R := by
  have pos (j) : 0 < G.vol ((R.width + t.width) j) := G.vol_pos ((R.width_pos j).add (t.width_nonneg j))
  refine ⟨⟨d, (t.isStar d).mono fun i s => Class.finsetSup _ fun a _ =>
    (X.vars i).const_D (R.mem ..) (Leaf.mem ..) ((s _).root ⟨a, rfl⟩) (fits_root (s _) ⟨a, rfl⟩) (Leaf.fits ..), fun i ε p => ?_⟩,
    prod_nonneg fun j _ => (pos j).le, fun {ε} p => ?_⟩
  · simp only [Pad.prod_ker, Leaf.ker_eq]
    exact (X.vars i).thin_knots _ (fun a => (Leaf.frame_subset ..).trans ((t.subset a).trans d.subset_compl_left)) _ _ p
  obtain ⟨η, q, a, b⟩ := (((show Continuous fun η : ℝ => ∏ j, (1 + η) * G.vol ((R.width + t.width) j) by fun_prop).tendsto 0).eventually_le_const
    (u := widthVolume G (R.width + t.width) + ε) (by simpa [widthVolume]) |>.and
    (((show Continuous fun η : ℝ => Fintype.card ι * (4 * η) * R.unit * 1 by fun_prop).tendsto 0).eventually_lt_const (u := ε) (by simpa))).exists_gt
  filter_upwards [((R.tendsto_unit.const_mul _).mul t.tendsto_size).eventually_le_const b, t.pad.eventually_pos, eventually_all.2 fun j => (t.peak_le R j).and <|
    (((G.continuous_vol.tendsto _).comp ((t.tendsto_width R j).add ((t.tendsto_peak j).const_mul 2))).eventually_lt_const
      (u := (1 + η) * G.vol ((R.width + t.width) j)) (by rw [mul_zero, add_zero]; nlinarith [pos j])).and
    (((G.continuous_vol.tendsto _).comp ((t.tendsto_width R j).sub (t.tendsto_peak j))).eventually_const_lt
      (u := (1 + η) * G.vol ((R.width + t.width) j) - η * ((1 + η) * G.vol ((R.width + t.width) j)))
      (by rw [sub_zero]; linarith [mul_pos q (mul_pos q (pos j))]))] with i b n h
  filter_upwards [(X.vars i).sees_star (R.mem i) (L := (t.starSequenceFrame i · |>.frame)) (α := (t.starSequenceFrame i · |>.cell)) (t.leaf · |>.factor)
    (fun _ => ⟨Leaf.mem .., Leaf.fits .., Leaf.ne_zero _ _⟩) (fun a => (t.off d i a).mono_right (FrameWithGenericSections.subset _))
    (fun _ _ n => (t.pairwise i n).mono (FrameWithGenericSections.subset _) (FrameWithGenericSections.subset _)) q (fun _ => rfl) (fun _ => rfl) h] with β s Y y l
  simp only [Pad.prod_ker, Leaf.ker_eq, Pad.prod_space, Leaf.space_eq] at l ⊢
  refine (s Y y l).trans (mul_le_mul a (add_le_add le_rfl ((le_div_iff₀ n).2 (b.trans_eq' (by simp only [Stars.jets, FrameWithGenericSections.size]; ring))))
    (add_nonneg (Vars.share_nonneg ..) (mul_nonneg (by positivity) (mul_nonneg (Tuple.unit_pos _).le (Stars.jets_nonneg ..))))
    (add_nonneg (prod_nonneg fun j _ => (pos j).le) p.le))

theorem excess_fibres {i} {N K : α → (X.E i).Sub Unit} (n : ∀ a, On (t.starSequenceFrame i a).sites (N a)) (k : ∀ a, On (t.starSequenceFrame i a).sites (K a)) :
    exc (univ.inf N ⊓ (R.tuple i).space) (t.starSequenceRelations R i ⊔ univ.sup K) = ∏ j, exc (((R.tuple i).frame j).space ⊓ univ.inf fun a : {a // (t.leaf a).factor = j} => N a)
      (FrameWithGenericSections.frameDiagonalSum ((R.tuple i).frame j) (t.fibre i j) univ ⊔ univ.sup fun a : {a // (t.leaf a).factor = j} => K a) := by
  let U (j) := ⋃ a, (t.fibre i j a).sites
  have s {j} (a) : (t.fibre i j a).sites ⊆ U j := Set.subset_iUnion_of_subset a le_rfl
  have off (j l) : Disjoint ((R.tuple i).frame j).sites (U l) := Set.disjoint_iUnion_right.2 fun a => (t.off d i a).mono_left (Tuple.subset_sites ..)
  rw [← excess_prod₂ (U := fun j => ((R.tuple i).frame j).sites ∪ U j) (fun j l n => (((R.tuple i).disjoint n).union_right (off j l)).union_left
      ((off l j).symm.union_right (Set.disjoint_iUnion_left.2 fun a => Set.disjoint_iUnion_right.2 fun b => t.pairwise i (by grind))))
    (fun j => Class.inf _ (On.inl (Frame.on_space _)) (Class.finsetInf _ fun a _ => On.inr (On.mono (n _) (s a))))
    (fun j => Class.sup _ (Class.finsetSup _ fun a _ => On.mono (Frame.on_D ..) (Set.union_subset_union_right _ ((FrameWithGenericSections.subset _).trans (s a))))
      (Class.finsetSup _ fun a _ => On.inr (On.mono (k _) (s a)))) (K := fun j => FrameWithGenericSections.frameDiagonalSum ((R.tuple i).frame j) (t.fibre i j) univ ⊔ _),
    ← Pi.inf_def, inf_inf, ← Pi.sup_def, sup_sup, inf_fibres, sup_fibres _ fun _ => K, inf_comm]
  congr 2
  exact (sup_fibres _ fun j a => ((R.tuple i).frame j).D (t.starSequenceFrame i a).frame (t.starSequenceFrame i a).cell).symm

theorem excess_starSequence_le (s : Finset α) : ∃ f : ℕ → ℝ,
    Tendsto f X.𝒰 (𝓝 (diff (widthVolume G) (fun a => Pi.single (t.leaf a).factor (t.leaf a).width) s (R.width + t.width) * R.unit)) ∧
      ∀ᶠ i in X.𝒰, t.pad.n i * exc (t.pad.space i ⊓ (R.tuple i).space) (t.starSequenceRelations R i ⊔ s.sup (t.starSequenceFrame i · |>.gen 1)) ≤ f i := by
  rw [← prod_diff]
  refine ⟨_, t.tendsto_prod R (f := fun j i => diff G.vol (t.fibre i j · |>.frame.width) (s.subtype _)
    (((R.tuple i).frame j).width + ∑ a, (t.fibre i j a).frame.width) + 1 / (i + 1)) fun j => ?_, ?_⟩
  · rw [← add_zero (diff ..)]
    exact (tendsto_finsetSum _ fun e _ => ((G.continuous_vol.tendsto _).comp ((t.tendsto_width R j).sub
      (tendsto_finsetSum _ fun a _ => Leaf.tendsto_width _))).const_mul _).add X.tendsto_inv
  choose v h using fun j => ((t.sub fun a => (t.leaf a).factor = j).obey (R := R) (by simp_all) j).exists
  filter_upwards [eventually_all.2 h] with i h
  rw [show s.sup (t.starSequenceFrame i · |>.gen 1) = univ.sup fun a => if a ∈ s then (t.starSequenceFrame i a).gen 1 else ⊥ by simp [sup_ite]]
  simp only [Pad.prod_space, Leaf.space_eq]
  rw [t.excess_fibres d (fun a => On.mono (Frame.on_space _) (FrameWithGenericSections.subset _)) fun a => by split <;> simp [FrameWithGenericSections.on_gen]]
  gcongr with j
  · simp
  convert (h j).regular (s.subtype _) using 3
  · rfl
  · rfl
  · simp only [sup_ite, sup_bot, sup_bot_eq]; congr 1; ext; simp
  · exact sum_congr rfl fun e _ => by rw [← sum_compl_add_sum e, ← add_assoc, add_sub_cancel_right]; rfl
  rfl

theorem exists_rank : ∀ᶠ v in atTop, ∀ B : X.Seq Unit, (∀ i, univ.inf (t.starSequenceFrame i · |>.gen (X.rank v)) ≤ B i) → (∀ i, B i ≤ t.pad.space i) →
    Tendsto (fun i => t.pad.n i * exc (B i ⊓ (R.tuple i).space) (t.starSequenceRelations R i)) X.𝒰 (𝓝 (widthVolume G (R.width + t.width) * R.unit)) := by
  filter_upwards [eventually_all.2 fun j => (t.sub fun a => (t.leaf a).factor = j).obey (R := R) (by simp_all) j] with v h B lo hi
  obtain ⟨f, l, k⟩ := t.excess_starSequence_le d ∅
  have lim (j) := ((G.continuous_vol.tendsto _).comp ((t.tendsto_width R j).sub (t.tendsto_peak j))).sub (X.tendsto_inv.const_mul 2)
  simp only [mul_zero, sub_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (h := f) (t.tendsto_prod R lim) (by simpa using l) ?_ (k.mono fun i k => by grw [hi, ← k]; simp)
  filter_upwards [eventually_all.2 h, t.isStar d, eventually_all.2 fun j => (lim j).eventually_const_le (G.vol_pos ((R.width_pos j).add (t.width_nonneg j)))]
    with i h s p
  have e := t.excess_fibres d (i := i) (K := fun _ => ⊥) (fun _ => FrameWithGenericSections.on_gen _ (X.rank v)) (by simp)
  simp only [sup_bot, sup_bot_eq] at e
  grw [← lo, e]
  gcongr with j
  · exact fun j _ => mul_nonneg (p j) (mul_nonneg (Frame.unit_pos _).le (prod_nonneg fun _ _ => (Leaf.size_pos ..).le))
  obtain ⟨n, x, β, -, -, b⟩ := (X.V i).exists_list (s j) (Nat.one_div_pos_of_nat (n := i))
  replace b := b.trans ((excess_mono₃ le_rfl (Finset.le_inf fun _ _ => le_sup_left)).trans ((excess_triangle₄ ..).trans (add_le_add ((h j).onto univ) le_rfl)))
  rw [sum_sub_distrib, ← smul_sum, ← add_sub_assoc, mul_right_comm, sup_comm] at b
  replace b : FrameWithGenericSections.unit ((R.tuple i).frame j) (t.fibre i j) univ * _ ≤ _ * FrameWithGenericSections.unit ((R.tuple i).frame j) (t.fibre i j) univ +
      exc (((R.tuple i).frame j).space ⊓ univ.inf (t.fibre i j · |>.gen (X.rank v))) (FrameWithGenericSections.frameDiagonalSum ((R.tuple i).frame j) (t.fibre i j) univ) :=
    b.trans (add_le_add le_rfl ((Jets.excess_sup_self₈ ..).trans_le (excess_mono₃ (inf_le_inf_right _ inf_le_left) le_rfl)))
  dsimp only [Function.comp]; linarith

end Star
end Stage
end SteinbergForms.Twigs
