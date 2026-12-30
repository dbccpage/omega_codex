import Gln.GaussianModel.SteinbergForms.Cycles.SmallGap.SplitQuotientInequalities

noncomputable section
namespace SteinbergForms.Cycle.Small
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter
open GaussianFoundations.Laurent (Op)
open SteinbergForms.Twigs (mat mat_mul mat_apply op_mul op_sum op_one op_zero op_sub op_add op_neg)
open Lin.Map (mem_image mem_preimage image_le_iff)
variable {K Ω : Lin} [Tensor K] [Complete K] [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι α β : Type} [MulAction G P] [Fintype ι] [Fintype α] [Fintype β]
  {S : Variety Ω G P} {F : S.Ground} {𝒜 : FormsOn K ι F} {A U V : Set Site} {E E' : 𝒜.Line}
set_option linter.unusedSectionVars false
variable {R : Real 𝒜} {L : 𝒜.Line} {X N N' : K.Sub Unit} {Z Z' : Tuple Ω G P ι → Ω.Sub Unit} {Q : Ω.Sub Unit} {c : Ω.Map Unit Unit} {w w' : ℝ} {q : Op K}
open Matrix (diagonal)

def toOp {L : Lin} (f : L.Map Unit Unit) : Op L := ((Op.exists_graph (Γ := f.graph)).2 (by simp)).choose
@[simp] theorem graph_toOp {L : Lin} (f : L.Map Unit Unit) : (toOp f).graph = f.graph := ((Op.exists_graph (Γ := f.graph)).2 (by simp)).choose_spec
theorem toOp_apply {L : Lin} (f : L.Map Unit Unit) (a) : toOp f a = f (fun _ => a) () := (Op.rel_graph (v := fun _ => a)).1 (by simp)

variable (𝒜) in
def up (c : Ω.Map Unit Unit) : Op K := toOp (𝒜.emb.onMap c)

theorem graph_up (h : F.const c.graph) : (up 𝒜 c).graph = 𝒜.emb c.graph := by rw [up, graph_toOp, 𝒜.emb.graph_onMap h]
theorem on_up (h : F.const c.graph) (o : On U c.graph) : On U (up 𝒜 c).graph := graph_up (𝒜 := 𝒜) h ▸ on_emb _ h o

theorem up_mem (h : F.const c.graph) (l : 𝒜.IsLine L) (o : On (𝒜.sites L)ᶜ c.graph) : up 𝒜 c ∈ 𝒜.Hom L L :=
  𝒜.const_mem l (by rw [𝒜.const_eq, graph_up h]; exact ⟨_, h, rfl⟩) (on_up h o)

theorem up_apply {Q'} (h : F.const c.graph) (a : F.const Q) (b : F.const Q') (l : c.image Q ≤ Q') {x} (m : (fun _ => x) ∈ 𝒜.emb Q) : (fun _ => up 𝒜 c x) ∈ 𝒜.emb Q' := by
  rw [up, toOp_apply]; exact 𝒜.emb.mono (Class.HasMap.image h a) b l (by rw [𝒜.emb.map_image h a]; exact mem_image.2 ⟨_, m, rfl⟩)

theorem up_apply_top (h : F.const c.graph) (a : F.const Q) (l : ∀ x, c x ∈ Q) (x) : (fun _ => up 𝒜 c x) ∈ 𝒜.emb Q :=
  up_apply h F.const.top a (image_le_iff.2 fun x _ => mem_preimage.2 (l x)) (by simp)

theorem up_comp {d : Ω.Map Unit Unit} (h : F.const.HasMap c) (k : F.const.HasMap d) (x) : up 𝒜 (c.comp d) x = up 𝒜 c (up 𝒜 d x) := by simp [up, toOp_apply, h, k]

theorem up_eq_self (h : F.const.HasMap c) (a : F.const Q) (l : ∀ x ∈ Q, c x = x) {x} (m : (fun _ => x) ∈ 𝒜.emb Q) : up 𝒜 c x = x := by
  have := up_apply (h.sub .one) a F.const.bot (image_le_iff.2 fun x m => by simp [l x m]) m
  simpa [up, toOp_apply, h, Class.HasMap.one, funext_iff, sub_eq_zero] using this

theorem exists_proj (h : F.const Q) (a : A.Countable) (o : On Aᶜ Q) : ∃ c : Ω.Map Unit Unit, F.const c.graph ∧ On Aᶜ c.graph ∧ (∀ x, c x ∈ Q) ∧ ∀ x ∈ Q, c x = x :=
  ((Split.roomy_zone F.rich (Split.not_countable_compl a)).exists_proj ⟨h, o⟩).imp fun _ h => ⟨h.1.1, h.1.2, h.2⟩

namespace Real

def Γ (R : Real 𝒜) (L : 𝒜.Line) : Ω.Sub Unit := (R.op L L 1).range

theorem space_unit : (R.space fun _ : Unit => L) = R.Γ L := by ext; simp [space, Γ, Unique.forall_iff]
theorem off (h : L ∈ R.lines) : Disjoint R.U (R.M L).sites := Set.disjoint_iUnion_right.2 (R.frame L h · |>.2.1)

theorem exists_coeff (h : L ∈ R.lines) : ∃ C, F.const C ∧ On (R.U ∪ (R.M L).sites)ᶜ C ∧ rk C * (R.M L).unit = R.sec.scale ∧ R.Γ L = C ⊓ (R.M L).space :=
  ⟨_, (R.sec.const_coeff ⟨L, h⟩).1, (R.sec.const_coeff ⟨L, h⟩).2, R.sec.rk_coeff ⟨L, h⟩, by rw [Γ, (form_one h).eq]; exact R.sec.range_one _⟩

theorem op_up (h : R.Form L L (up 𝒜 c)) (k : F.const c.graph) (o : On (R.U \ 𝒜.sites L) c.graph) {x} (m : x ∈ R.Γ L) : R.op L L (up 𝒜 c) (x ()) = c x () := by
  rw [h.eq, R.sec.map_const (c := toOp c) (by simpa) (by simpa) (by simp [graph_up k]), ← (form_one h.1).eq, Op.mul_apply,
    (mem_space (L := fun _ : Unit => L) fun _ => h.1).1 (space_unit (R := R) ▸ m) (), toOp_apply]

theorem Form.mem_Γ (h : R.Form E L q) (x) : (fun _ => R.op E L q x) ∈ R.Γ L := Op.mem_range.2 ⟨R.op E L q x, by rw [← Op.mul_apply, ← (form_one h.2).op_mul h, one_mul]⟩

theorem Form.excess_sections_ker_eq (h : R.Form L E q) : exc (R.Γ L) (R.op L E q).ker = R.sec.scale * 𝒜.len (fun _ => L) (diagonal fun _ : Unit => q) := by
  rw [← (mat_diagonal fun _ : Unit => h).exc_ker_eq_scale_mul_len, space_unit]; congr 1; ext; simp [map_diagonal, funext_iff, Unique.forall_iff]

end Real

theorem large_up (l : Ample A L) (k : F.const c.graph) (o : On (A ∪ 𝒜.sites L)ᶜ c.graph) :
    ∀ᶠ R in large 𝒜 A, R.Form L L (up 𝒜 c) ∧ ∀ x ∈ R.Γ L, R.op L L (up 𝒜 c) (x ()) = c x () := by
  obtain ⟨V, s, v, z⟩ := On.exists_countable o
  filter_upwards [large_form l l (up_mem k l.isLine (by sites)) (on_up k (by sites)), large_subset v (by sites)] with R f i using ⟨f, fun _ => Real.op_up f k (by sites)⟩

structure Matches (𝒜 : FormsOn K ι F) (U : Set Site) (X : K.Sub Unit) (Z : Tuple Ω G P ι → Ω.Sub Unit) : Prop where
  on : ∀ M, On (U ∪ M.sites) (Z M)
  le : ∀ M, Z M ≤ M.space
  into : ∀ {A L}, A.Countable → Disjoint A U → Ample (A ∪ U) L → 1 ≤ 𝒜.width L → ∀ᶠ R in large 𝒜 A, ∀ E p, R.Form E L p → p.range ≤ X → (R.op E L p).range ≤ Z (R.M L)
  kills : ∀ {M : Tuple Ω G P ι} {L}, Disjoint M.sites U → Ample (M.sites ∪ U) L → 1 ≤ 𝒜.width L → (∀ i, M.frame i ∈ F.frames ∧ ∀ s, (M.frame i).width s = 𝒜.width L (i, s)) →
    ∀ ε > 0, ∀ᶠ R in large 𝒜 M.sites, R.M L = M → ∀ E q, R.Form L E q → X ≤ q.ker → exc (R.Γ L ⊓ Z M) (R.op L E q).ker ≤ R.sec.scale * ε

theorem Ample.anti (h : Ample A L) (l : V ⊆ A) : Ample V L := { h with off := h.off.mono_left l }

theorem Matches.mono (h : Matches 𝒜 U X Z) (l : U ⊆ V) : Matches 𝒜 V X Z :=
  ⟨fun M => On.mono (h.on M) (by gcongr), h.le, fun c d a => h.into c (d.mono_right l) (a.anti (by gcongr)), fun d a => h.kills (d.mono_right l) (a.anti (by gcongr))⟩

theorem matches_top : Matches 𝒜 U ⊤ (·.space) := by
  refine ⟨(On.inr ·.on_space), fun _ => le_rfl, fun _ _ _ _ => .of_forall fun R E p f _ v m => ?_, fun _ _ _ _ ε p => .of_forall fun R _ E q _ l => ?_⟩
  · obtain ⟨x, e⟩ := Op.mem_range.1 m; obtain ⟨C, -, -, -, g⟩ := Real.exists_coeff f.2
    have := f.mem_Γ x; rw [g, e] at this; exact this.2
  · obtain rfl : q = 0 := DFunLike.ext _ _ fun x => Op.mem_ker.1 (l (x := fun _ => x) trivial)
    exact (excess_eq_zero₂.2 fun _ _ => by simp).trans_le (mul_pos R.sec.scale_pos p).le

theorem exists_row_off {E : α → 𝒜.Line} {p : α → Op K} {X : α → K.Sub Unit} (a : A.Countable) (u : U.Countable) (d : Disjoint A (U ∪ 𝒜.sites L))
    (h : ∀ k, Ample ∅ (E k) ∧ p k ∈ 𝒜.Hom (E k) L ∧ (p k).range ≤ X k ∧ On U (X k)) (l : Ample A L) : ∃ E' p', (∀ k, (p' k).range ≤ X k) ∧
      𝒜.len E' (Twigs.row p') = 𝒜.len E (Twigs.row p) ∧ ∀ᶠ R in large 𝒜 A, R.Mat E' (fun _ => L) (Twigs.row p') := by
  obtain ⟨V, v, o⟩ := exists_on_family (p · |>.graph)
  obtain ⟨g, f, k⟩ := exists_perm_disjoint (u.union (𝒜.countable L)) (v.union (Set.countable_iUnion fun k => 𝒜.countable (E k))) a d
  refine ⟨g • E, (g • p ·), fun k => ?_, 𝒜.len_smul (L' := fun _ => L) (f := Twigs.row p) g fun _ k => (h k).2.1, large_mat (fun j => ⟨𝒜.isLine_smul g (h j).1.isLine,
    fun s => ((h j).1.pos s).trans_eq (congrFun (𝒜.width_smul g _) s).symm, k.mono_right ((𝒜.sites_smul g _).trans_subset (Set.image_mono fun _ m => .inr (Set.mem_iUnion_of_mem j m)))⟩) (fun _ => l)
    (fun _ j => by simpa [𝒜.smul_eq (L := L) fun s m => f s (.inr m)] using 𝒜.smul_mem g (h j).2.1) fun _ j => ?_⟩
  · rw [Op.range_smul, ← On.fixed (On.inl (h k).2.2.2) f]; exact (perm g : Emb K K).mono (h k).2.2.1
  · rw [Twigs.row, Matrix.of_apply, Op.graph_smul]; exact On.mono (On.image (On.inl (o j)) g) k.subset_compl_left

variable [Fact 𝒜.Tied]

theorem matches_kernel {T : Stop Ω G P ι} {v} (s : T.IsSlim F v) (i) : Matches 𝒜 (T.frame i).sites (𝒜.kernel i (T.frame i) (T.cell i))
    fun M => M.space ⊓ (M.frame i).D (T.frame i) (T.cell i) := by
  have on (M : Tuple Ω G P ι) : On ((T.frame i).sites ∪ M.sites) (M.space ⊓ (M.frame i).D (T.frame i) (T.cell i)) := by
    sites [M.on_space, (M.frame i).on_D (T.frame i) (T.cell i), M.subset_sites i]
  have into {A L} (c : Set.Countable A) (d : Disjoint A (T.frame i).sites) (a : Ample (A ∪ (T.frame i).sites) L) (w : 1 ≤ 𝒜.width L) : ∀ᶠ R in large 𝒜 A, ∀ E p, R.Form E L p →
      p.range ≤ 𝒜.kernel i (T.frame i) (T.cell i) → (R.op E L p).range ≤ (R.M L).space ⊓ ((R.M L).frame i).D (T.frame i) (T.cell i) := by
    filter_upwards [large_subset (T.frame i).countable d, large_test (T.frame i, T.cell i), matches_top.into c d a w] with R u t top E p f l
    have m := R.frame L f.2 i
    exact le_inf (top E p f le_top) (f.eq ▸ (R.sec.le_D (p := ⟨E, f.1⟩) (q := ⟨L, f.2⟩) p ⟨f.3, f.4⟩ i _ _ (s.mem i) t
      (Set.subset_sdiff.2 ⟨u, a.off.mono_left Set.subset_union_right⟩) (s.fits s i) (s.fits_of i m.1 fun j => m.2.2 j ▸ w _)).1 l)
  refine ⟨on, fun _ => inf_le_left, into, fun {M L} d a w m ε p => ?_⟩
  have := a.off; have a' := a.anti Set.subset_union_left
  obtain ⟨n, E, h, l, mem, span⟩ := (Fact.out : 𝒜.Tied).spans i a.isLine (s.mem i) (by sites) m (s.fits s i) (s.fits_of i (m i).1 fun j => (m i).2 j ▸ w _) ε p
  have rank : ∀ᶠ R in large 𝒜 M.sites, R.M L = M →
      rk (R.Γ L ⊓ (M.space ⊓ (M.frame i).D (T.frame i) (T.cell i))) ≤ R.sec.scale * (𝒜.len (fun _ => E) (Twigs.row h) + ε) := by
    filter_upwards [large_subset (T.frame i).countable d, a'.large] with R u k e
    obtain ⟨C, -, o, r, g⟩ := e ▸ Real.exists_coeff k
    rw [g, inf_assoc, inf_left_idem, Indep.rk_inf (by sites [on M]), ← r, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀' M.unit_pos).1 (sub_le_iff_le_add.1 span)) (rk_nonneg _)
  by_cases e : Ample ∅ E; swap
  · exact rank.mono fun R r k _ _ _ _ => (excess_le_rk₂ ..).trans ((r k).trans (mul_le_mul_of_nonneg_left
      (by linarith [len_le_zero (L := fun _ => L) (h := Twigs.row h) (fun _ k => (mem k).1) l e]) R.sec.scale_pos.le))
  obtain ⟨E', h', le, eq, ev⟩ := exists_row_off M.countable (T.frame i).countable (by sites) (fun k => ⟨e, (mem k).1, (mem k).2, (Fact.out : 𝒜.Tied).on_kernel i _ (s.mem i)⟩) a'
  filter_upwards [rank, ev, into M.countable d a w] with R r f t e E q k z
  have : (R.map E' (fun _ => L) (Twigs.row h')).range ≤ R.Γ L ⊓ (M.space ⊓ (M.frame i).D (T.frame i) (T.cell i)) ⊓ (R.op L E q).ker := by
    rw [Real.map, range_row]; refine Finset.sup_le fun j _ v m => ?_
    obtain ⟨x, y⟩ := Op.mem_range.1 m; obtain rfl : (fun _ => R.op (E' j) L (h' j) x) = v := funext fun _ => y
    have f : R.Form (E' j) L (h' j) := f.2.2 () j
    refine ⟨⟨f.mem_Γ x, e ▸ t _ _ f (le j) m⟩, Op.mem_ker.2 ?_⟩
    rw [← Op.mul_apply, ← k.op_mul f, show q * h' j = 0 from DFunLike.ext _ _ fun x => Op.mem_ker.1 (z (le j (x := fun _ => h' j x) (Op.mem_range.2 ⟨x, rfl⟩)))]; simp
  replace := rk_mono this; rw [f.rk_range, eq] at this; rw [excess_eq_rank_sub_rank_inf₂]; linarith [r e]

theorem Matches.inf (h : Matches 𝒜 U X Z) (k : F.const Q) (o : On U Q) (v : V.Countable) (x : On V X) (i : On Vᶜ Q) : Matches 𝒜 U (𝒜.emb Q ⊓ X) (Q ⊓ Z ·) := by
  refine ⟨fun M => Class.inf _ (On.inl o) (h.on M), fun M => inf_le_of_right_le (h.le M), fun {A L} c d a w => ?_, fun {M L} d a w m ε p => ?_⟩ <;> have := a.off
  · obtain ⟨e, ce, oe, mem, fix⟩ := exists_proj k (c.union (𝒜.countable L)) (by sites)
    filter_upwards [h.into c d a w, large_up (a.anti Set.subset_union_left) ce oe] with R t u E p f l
    refine le_inf (fun v m => ?_) (t E p f (l.trans inf_le_right))
    obtain ⟨x, y⟩ := Op.mem_range.1 m
    rw [← show up 𝒜 e * p = p from DFunLike.ext _ _ fun x => up_eq_self ce k fix (l (Op.mem_range.2 ⟨x, rfl⟩)).1, u.1.op_mul f, Op.mul_apply, u.2 _ (f.mem_Γ x)] at y
    convert mem fun _ => R.op E L p x; exact funext fun _ => y.symm
  obtain ⟨e, ce, oe, mem, fix⟩ := exists_proj k ((M.countable.union (𝒜.countable L)).union v) (by sites)
  filter_upwards [h.kills d a w m ε p, large_up (a.anti Set.subset_union_left) ce (by sites)] with R t u r E q f l
  refine le_trans ?_ (t r E _ (f.mul u.1) fun y m => Op.mem_ker.2 (Op.mem_ker.1 (l (x := fun _ => up 𝒜 e (y ()))
    ⟨up_apply_top ce k mem _, Twigs.apply_mem (On.indep_compl x (on_up ce (by sites))) m⟩) :))
  refine le_trans (excess_mono₃ (le_inf (inf_le_inf_left _ inf_le_right) (inf_le_inf_left _ inf_le_left)) fun y m => ?_) (excess_inf_right_le _ _ (R.Γ L ⊓ Q))
  have := Op.mem_ker.1 m.1; rw [f.op_mul u.1, Op.mul_apply, u.2 y m.2.1, fix y m.2.2] at this; exact Op.mem_ker.2 this

def Presents (𝒜 : FormsOn K ι F) (N : K.Sub Unit) (Z : Tuple Ω G P ι → Ω.Sub Unit) (U : Set Site) (w : ℝ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (X : α → _) (Y : α → _), Splits 𝒜 N X U w ∧ (∀ i, Matches 𝒜 U (X i) (Y i)) ∧ ∀ M, Finset.univ.sup (Y · M) = Z M

theorem Presents.mono (c : V.Countable) (l : U ⊆ V) : Presents 𝒜 N Z U w → Presents 𝒜 N Z V w
  | ⟨α, i, X, Y, s, m, e⟩ => ⟨α, i, X, Y, s.mono c l le_rfl, (m · |>.mono l), e⟩

theorem Presents.splits : Presents 𝒜 N Z U w → Splits 𝒜 N (fun _ : Unit => N) U w | ⟨_, _, _, _, s, _⟩ => s.coarse

theorem Presents.mul (d : Disjoint U V) (p : 0 ≤ w) (p' : 0 < w') : Presents 𝒜 N Z U w → Presents 𝒜 N' Z' V w' → Presents 𝒜 (N ⊔ N') (fun M => Z M ⊔ Z' M) (U ∪ V) (w + w')
  | ⟨_, _, _, Y, s, m, e⟩, ⟨_, _, _, Y', s', m', e'⟩ => ⟨_, inferInstance, _, Sum.elim Y Y', s.mul s' d p p',
    Sum.forall.2 ⟨(m · |>.mono Set.subset_union_left), (m' · |>.mono Set.subset_union_right)⟩, fun M => by beta_reduce; rw [← Finset.univ_disjSum_univ, Finset.sup_disjSum, ← e, ← e']; rfl⟩

theorem Presents.ker_eq [IsRich Ω] (h : Presents 𝒜 q.ker Z U w) (k : Cuts q E' U) (pw : 0 ≤ w) (c : A.Countable) (d : Disjoint A U) (a : Ample (A ∪ U) L) (one : 1 ≤ 𝒜.width L)
    (b : ∀ s, (dim G ι + 1) * w < 𝒜.width L s) : ∀ᶠ R in large 𝒜 A, ∀ E, R.Form L E q → R.Γ L ⊓ (R.op L E q).ker = R.Γ L ⊓ Z (R.M L) := by
  obtain ⟨α, _, X, Y, s, m, e⟩ := h
  have off := a.off.mono_left Set.subset_union_right
  obtain ⟨γ, _, B, p, h, span⟩ := s.exists_span k.mem k.isLine k.nef k.sites k.on pw a.isLine off b
  choose am mem i le using h
  have low {A} (c : Set.Countable A) (d : Disjoint A U) (a : Ample (A ∪ U) L) : ∀ᶠ R in large 𝒜 A, ∀ E, R.Form L E q → R.Γ L ⊓ (R.op L E q).ker ≤ Z (R.M L) := by
    obtain ⟨B', p', le, eq, ev⟩ := exists_row_off c k.countable (by sites [a.off]) (fun j => ⟨am j, mem j, le j, s.on _⟩) (a.anti Set.subset_union_left)
    filter_upwards [ev, eventually_all.2 fun j => (m j).into c d a one] with R f t E g
    have r := g.excess_sections_ker_eq; rw [excess_eq_rank_sub_rank_inf₂, ← Real.space_unit, R.rk_space fun _ => g.1, Fintype.sum_unique, Real.space_unit] at r
    rw [← eq_of_le_of_rk_le (a := (R.map B' (fun _ => L) (Twigs.row p')).range) (b := R.Γ L ⊓ _) ?_
      (by rw [f.rk_range, eq]; linarith [mul_le_mul_of_nonneg_left span R.sec.scale_pos.le])] <;> rw [Real.map, range_row] <;> refine Finset.sup_le fun j _ => ?_
    · exact (t _ _ _ (f.2.2 () j) (le j)).trans (e _ ▸ Finset.le_sup (f := (Y · _)) (Finset.mem_univ _))
    intro v m; obtain ⟨x, y⟩ := Op.mem_range.1 m; obtain rfl : (fun _ => R.op (B' j) L (p' j) x) = v := funext fun _ => y
    have f : R.Form (B' j) L (p' j) := f.2.2 () j
    refine ⟨f.mem_Γ x, Op.mem_ker.2 ?_⟩
    rw [← Op.mul_apply, ← g.op_mul f, show q * p' j = 0 from DFunLike.ext _ _ fun x => Op.mem_ker.1 (s.le _ (le j (x := fun _ => p' j x) (Op.mem_range.2 ⟨x, rfl⟩)))]; simp
  have rank {R : Real 𝒜} (l : L ∈ R.lines) (u : U ⊆ R.U) : exc (R.Γ L) (Z (R.M L)) = R.sec.scale * (exc (R.M L).space (Z (R.M L)) / (R.M L).unit) ∧
      R.Γ L ⊓ Z (R.M L) = Finset.univ.sup (R.Γ L ⊓ Y · (R.M L)) := by
    obtain ⟨C, -, o, r, g⟩ := Real.exists_coeff l
    replace o : On (U ∪ (R.M L).sites)ᶜ C := by sites
    rw [g, ← r, ← e]; constructor
    · rw [inf_comm, Cycle.excess_inf_eq_mul_rank (On.inr (R.M L).on_space) (Class.finsetSup _ fun j _ => (m j).on _) o]; have := (R.M L).unit_pos; field_simp
    simp only [inf_assoc, inf_eq_right.2 ((m _).le _), inf_eq_right.2 (Finset.sup_le fun j (_ : j ∈ Finset.univ) => (m j).le (R.M L))]; simp only [inf_comm C]
    exact finsetSup_inf fun j => On.indep_compl ((m j).on _) o
  filter_upwards [low c d a, large_subset (k.countable.union (𝒜.countable L)) (by sites [a.off])] with R l u E f
  have o := (Real.off f.1).mono_left u; have fr (i) := (R.frame L f.1 i).imp_right And.right
  refine eq_of_le_of_rk_le (le_inf inf_le_left (l E f)) ((sub_le_sub_iff_left (rk (R.Γ L))).1 ?_)
  rw [← excess_eq_rank_sub_rank_inf₂, ← excess_eq_rank_sub_rank_inf₂, f.excess_sections_ker_eq, (rank f.1 (by sites)).1]
  refine mul_le_mul_of_nonneg_left (le_of_forall_pos_le_add fun ε pε => ?_) R.sec.scale_pos.le
  clear l; generalize R.M L = M at o fr
  obtain ⟨δ, pδ, small⟩ := exists_pos_mul_lt pε (Fintype.card α)
  have a' : Ample (M.sites ∪ U) L := { a with off := by sites }
  obtain ⟨R, ⟨t, f, u⟩, e⟩ := exists_real ((eventually_all.2 fun j => (m j).kills (by sites) a' one fr δ pδ).and ((large_form (x := q) (E' := E' * L) (a'.anti Set.subset_union_left)
    ⟨𝒜.isLine_mul.2 ⟨k.isLine, a.isLine, off.mono_left k.sites⟩, fun s => 𝒜.width_mul .. ▸ add_pos_of_nonneg_of_pos (k.nef s) (a.pos s), by rw [𝒜.sites_mul]; sites [k.sites]⟩
    (by simpa using twist_mem k.mem a.isLine (by rw [𝒜.sites_one]; sites [k.sites]) (by sites [k.on])) (by sites [k.on])).and (large_subset k.countable (by sites)))) L M
    (by rintro _ ⟨⟩; exact ⟨le_rfl, fr⟩)
  obtain rfl := e M rfl
  refine le_of_mul_le_mul_left ?_ R.sec.scale_pos
  rw [← f.excess_sections_ker_eq, mul_add, ← (rank f.1 u).1]
  refine (excess_triangle₄ _ (R.Γ L ⊓ Z (R.M L)) _).trans (add_le_add (by simp [excess_eq_rank_sub_rank_inf₂]) ?_)
  rw [(rank f.1 u).2]
  refine le_trans (Minors.Modules.excess_finsetSup_le₄ ..) ((Finset.sum_le_card_nsmul _ _ _ fun j _ => t j rfl _ q f (s.le j)).trans ?_)
  rw [nsmul_eq_mul, mul_left_comm]; exact mul_le_mul_of_nonneg_left small.le R.sec.scale_pos.le

end SteinbergForms.Cycle.Small
