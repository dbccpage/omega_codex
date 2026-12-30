import Gln.GaussianModel.SteinbergForms.Cycles.SmallGap.RelationSections
import Gln.GaussianModel.SteinbergForms.Cycles.BundleApproximation.PathSumLimits
import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles
import Gln.GaussianModel.SteinbergForms.Cycles.TermBundle
import Gln.GaussianModel.SteinbergForms.Cycles.RelationLimits.ApproximateRelation

noncomputable section
namespace SteinbergForms.Cycle.Small
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter
open GaussianFoundations.Laurent (Op)
open SteinbergForms.Twigs (mat mat_mul mat_apply op_mul op_sum op_one op_zero op_sub op_add op_neg)
open Lin.Map (mem_image mem_preimage image_le_iff)
variable {K Ω : Lin} [Tensor K] [Complete K] [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι α β : Type} [MulAction G P] [Fintype ι] [Fintype α] [Fintype β]
  {S : Variety Ω G P} {F : S.Ground} {𝒜 : FormsOn K ι F} {A U V : Set Site} {E E' : 𝒜.Line}
set_option linter.unusedSectionVars false
variable {X : α → K.Sub Unit} {N : K.Sub Unit} {w v : ℝ} {k : ℕ} {Y : Term Ω G P ι Unit} {T : Stop Ω G P ι} {l p : List (Stop Ω G P ι)} {e : Ω.Map Unit Unit}

theorem Splits.shrink (h : Splits 𝒜 N X U w) (c : V.Countable) (o : ∀ i, On V (X i)) : Splits 𝒜 N X V w := ⟨c, o, h.sup, fun {L y} a b m z => by
  obtain ⟨W, s, v, z⟩ := On.exists_countable z
  obtain ⟨g, f, d⟩ := GaussianFoundations.exists_copy c (v.union (𝒜.countable L)) h.countable (by sites); rw [Set.image_union] at d
  have f' (s) (m : s ∈ V) : g⁻¹ s = s := Equiv.Perm.inv_eq_iff_eq.2 (f s m).symm
  obtain ⟨p, i, k⟩ := h.out (L := g • L) (y := g • y) (by rwa [𝒜.width_smul]) (by rw [𝒜.sites_smul]; sites) (by simpa using 𝒜.smul_mem g m)
    (by rw [Op.graph_smul]; sites [On.image z g])
  refine ⟨(g⁻¹ • p ·), fun j => ⟨by simpa using 𝒜.smul_mem g⁻¹ (i j).1, ?_⟩, ?_⟩
  · rw [Op.range_smul, ← On.fixed (o j) f']; exact (perm g⁻¹ : Emb K K).mono (i j).2
  · rw [← Finset.smul_sum, ← inv_smul_smul g y, ← smul_sub, Op.ker_smul, ← On.fixed (X := N) (h.sup ▸ Class.finsetSup _ fun i _ => o i) f']; exact (perm g⁻¹ : Emb K K).mono k⟩

theorem Splits.conj (h : Splits 𝒜 N X U w) {X' : α → K.Sub Unit} {a b : Ω.Map Unit Unit} (ca : F.const a.graph) (cb : F.const b.graph) (c : V.Countable) (o : ∀ i, On V (X' i))
    (l : ∀ i x, (fun _ => x) ∈ X i → (fun _ => up 𝒜 a x) ∈ X' i) (r : ∀ i x, (fun _ => x) ∈ X' i → (fun _ => up 𝒜 b x) ∈ X i ∧ up 𝒜 a (up 𝒜 b x) = x) :
    Splits 𝒜 (Finset.univ.sup X') X' V w := by
  obtain ⟨A, u, z⟩ := exists_on_family (cond · a.graph b.graph)
  have oa : On A a.graph := z true; have ob : On A b.graph := z false
  refine .shrink (U := U ∪ V ∪ A) ⟨(h.countable.union c).union u, fun i => by sites [o i], rfl, fun {L y} s d m z => ?_⟩ c o
  obtain rfl | n := eq_or_ne y 0; exact ⟨0, by simp, fun _ _ => by simp⟩
  obtain ⟨p, i, k⟩ := h.out s (by sites) m (by sites)
  refine ⟨fun i => up 𝒜 a * (p i * up 𝒜 b), fun j => ⟨𝒜.comp_mem (up_mem ca (isLine_of_mem m n).2 (by sites))
    (𝒜.comp_mem (i j).1 (up_mem cb 𝒜.isLine_one (𝒜.sites_one ▸ on_all _))), fun v m => ?_⟩, Finset.sup_le fun j _ v m => Op.mem_ker.2 ?_⟩
  · obtain ⟨x, e⟩ := Op.mem_range.1 m; convert l j (p j (up 𝒜 b x)) ((i j).2 (Op.mem_range.2 ⟨_, rfl⟩)); exact e.symm
  have e := Op.mem_ker.1 (k (h.le j (r j (v ()) m).1)); rw [Op.sub_apply, sub_eq_zero] at e ⊢
  rw [← Finset.mul_sum, ← Finset.sum_mul, Op.mul_apply, Op.mul_apply, ← e, ← Op.mul_apply (x := up 𝒜 a), (Twigs.commute (on_up ca oa) (by sites)).eq, Op.mul_apply, (r j (v ()) m).2]

variable (𝒜) in
def atoms (Y : Term Ω G P ι Unit) : Option ι → K.Sub Unit := Option.elim' (𝒜.emb Y.rel) fun i => 𝒜.emb Y.top ⊓ 𝒜.kernel i (Y.frame i) (Y.cell i)

def SplitsPaths (𝒜 : FormsOn K ι F) (v : ℝ) (k : ℕ) (w : ℝ) : Prop := ∀ T l, IsPath F v ∅ (T :: l) → l.length < k →
  letI X := atoms 𝒜 ((Term.mk T ⊤ ⊥).along l); Splits 𝒜 (Finset.univ.sup X) X (sitesOf (T :: l)) w

theorem valid_term_top_bot_of_isSlim (s : T.IsSlim F v) : (Term.mk T (⊤ : Ω.Sub Unit) ⊥).Valid F T.sites :=
  ⟨s.mem, s.fits s, ⟨Class.top _, Class.bot _⟩, le_rfl, Class.top _, Class.bot _, bot_le⟩

theorem along_inf (y : Y.Valid F U) (s : Y.IsSlim F v) (p : IsPath F v U l) {Q} (o : On (U ∪ sitesOf l)ᶜ Q) :
    (Term.mk Y.toStop (Q ⊓ Y.source) (Q ⊓ Y.rel)).along l = ⟨(Y.along l).toStop, Q ⊓ (Y.along l).source, Q ⊓ (Y.along l).rel⟩ := by
  induction l generalizing Y U with
  | nil => rfl
  | cons T l i =>
    rw [sitesOf_cons, ← Set.union_assoc] at o
    rw [Term.along_cons, Term.along_cons, ← i (y.hang s p.1 p.2.1) p.1 p.2.2 o]; congr 1
    refine Term.ext rfl rfl (inf_assoc ..) ?_
    simp only [Term.hang_rel, Term.null]
    rw [Indep.inf_sup (by sites [y.on_rel, T.on_space]) (by sites [y.on_top, y.sites, Y.on_path_relations T.toTuple id 1])]; simp only [Term.top, inf_assoc]

def reverse (ψ : ι → Cell G) (T : Stop Ω G P ι) : List (Stop Ω G P ι) → Term Ω G P ι Unit
  | [] => ⟨⟨T.toTuple, (ψ · |>.star)⟩, ⊤, ⊥⟩
  | T' :: l => (reverse T.cell T' l).hang ⟨T.toTuple, (ψ · |>.star)⟩

theorem reverse_top {ψ} : (reverse ψ T l).top = spaces (T :: l) := by induction l generalizing ψ T; simp [reverse, Term.top]; simp [reverse, *, inf_comm]

theorem reverse_onPath {M : Stop Ω G P ι} {u} (s : M.IsSlim F u) (q : IsPath F v U (T :: l)) (t : Turns S (M :: T :: l)) : (reverse M.cell T l).Valid F (sitesOf (T :: l)) ∧
    ∃ p, IsPath F v ∅ p ∧ p.length = l.length + 1 ∧ sitesOf p = sitesOf (T :: l) ∧ (reverse M.cell T l).OnPath F (sitesOf p) p := by
  have star {M T : Stop Ω G P ι} {u} (s : M.IsSlim F u) (t : T.IsSlim F v) {l} (h : Turns S (M :: l)) : Stop.IsSlim ⟨T.toTuple, (M.cell · |>.star)⟩ F v :=
    ⟨t.mem, t.width, h M (.head _), by simpa using s.peak⟩
  induction l generalizing M T U u with
  | nil => exact ⟨by simpa [reverse] using valid_term_top_bot_of_isSlim (star s q.1 t), [_], ⟨star s q.1 t, by simp, trivial⟩, rfl, rfl, _, [], List.suffix_refl _, ⊤, Class.top _, Class.top _, rfl⟩
  | cons T' l i =>
    obtain ⟨y, p, a, b, c, d⟩ := i q.1 q.2.2 (List.forall_mem_cons.1 t).2
    have o := (q.2.2.disjoint.mono_left Set.subset_union_right).symm
    refine ⟨by rw [sitesOf_cons, Set.union_comm]; exact y.hang (d.isSlim a) (star s q.1 t) o, p ++ [_],
      isPath_append.2 ⟨a, star s q.1 t, by rwa [Set.empty_union, c], trivial⟩, by simpa, by simp [c, Set.union_comm], ?_⟩
    simpa [reverse] using d.hang (T := ⟨T.toTuple, (M.cell · |>.star)⟩) (c ▸ o)

theorem along_rel (t : Turns S (T :: l)) (y : On (U \ Y.sites) Y.source ∧ On U Y.rel) (s : Y.sites ⊆ U) (q : IsPath F v U (T :: l)) :
    (Y.along (T :: l)).rel = Y.rel ⊓ spaces (T :: l) ⊔ Y.top ⊓ (reverse Y.cell T l).null Y.toTuple id 1 := by
  have tie (M T : Stop Ω G P ι) : Stop.edgeDiagonal ⟨T.toTuple, (M.cell · |>.star)⟩ M.toTuple id 1 = M.edgeDiagonal T.toTuple id 1 := by simp [Stop.edgeDiagonal, inf_comm T.space]
  induction l generalizing Y T U with
  | nil => simp [Term.hang_rel, Term.null, reverse, tie, Term.top, inf_eq_right.2 ((Y.diagonalSum_le_inf T.toTuple id 1).trans inf_le_right)]
  | cons T' l i =>
    obtain ⟨src, b⟩ := y; have a : On U Y.top := by rw [Term.top]; sites [Y.on_space]
    have := T.on_space; have := Y.on_path_relations T.toTuple id 1; have := q.2.1; have := q.2.2.disjoint; have := on_spaces (T' :: l)
    have z := (reverse_onPath q.1 q.2.2 t).1; have o := z.on_null T.toTuple id 1
    have le := Term.null_le (M := T.toTuple) (π := id) (g := 1) z.rel_le
    rw [Term.along_cons, i (Y := Y.hang T) (List.forall_mem_cons.1 t).2
      ⟨by rw [Term.hang_source, Term.hang_toStop]; sites,
        Class.sup _ (Class.inf _ (On.inl b) (Class.pow _ (On.inr T.on_space))) (Class.inf _ (On.inl a) (Class.pow _ (by sites)))⟩ Set.subset_union_right q.2.2]
    conv_rhs => rw [Term.null, reverse_top, reverse, Term.hang_rel, Term.hang_toStop, tie, spaces_cons]
    rw [Term.hang_toStop]; dsimp only; generalize (reverse T.cell T' l).null T.toTuple id 1 = J at o le
    rw [Term.hang_rel, Term.null, Term.hang_top]; simp only [pow_unit] at le ⊢; generalize spaces (T' :: l) = Z at *
    have t := Y.diagonalSum_le_inf T.toTuple id 1
    rw [Indep.sup_inf (by sites) (by sites), inf_assoc Y.rel, sup_assoc, inf_assoc _ T.space J, inf_eq_right.2 (le.trans inf_le_right)]; congr 1
    rw [Term.top, pow_unit, inf_assoc Y.source _ (_ ⊔ _), inf_eq_right.2 (sup_le inf_le_right (inf_le_of_right_le (t.trans inf_le_left))),
      Indep.inf_sup (by sites [Y.on_space]) (by sites), sup_comm]; congr 1; ac_rfl
    rw [← inf_eq_right.2 t]; ac_rfl

variable [Fact 𝒜.Tied]

theorem on_kernel (y : Y.Valid F U) (i) : On Y.sites (𝒜.kernel i (Y.frame i) (Y.cell i)) := On.mono ((Fact.out : 𝒜.Tied).on_kernel i _ (y.mem i)) (Y.subset_sites i)

theorem on_atoms (y : Y.Valid F U) : ∀ i, On U (atoms 𝒜 Y i) :=
  Option.rec (on_emb _ y.const.2 y.on_rel) fun i => Class.inf _ (on_emb _ y.const_top y.on_top) (On.mono (on_kernel y i) y.sites)

theorem atoms_le (y : Y.Valid F U) : ∀ i, atoms 𝒜 Y i ≤ 𝒜.emb Y.top := Option.rec (𝒜.emb.mono y.const.2 y.const_top y.rel_le) fun _ => inf_le_left

theorem up_atoms {Y' : Term Ω G P ι Unit} (y : Y.Valid F U) (z : Y'.Valid F V) (s : Y'.toStop = Y.toStop) (c : F.const e.graph) (o : On Y.sitesᶜ e.graph)
    (t : e.image Y.top ≤ Y'.top) (r : e.image Y.rel ≤ Y'.rel) (i x) (m : (fun _ => x) ∈ atoms 𝒜 Y i) : (fun _ => up 𝒜 e x) ∈ atoms 𝒜 Y' i := by
  obtain _ | i := i
  exacts [up_apply c y.const.2 z.const.2 r m, ⟨up_apply c y.const_top z.const_top t m.1, s ▸ Twigs.apply_mem (On.indep_compl (on_kernel y i) (on_up c o)) m.2⟩]

theorem Splits.retract {Y' : Term Ω G P ι Unit} (h : Splits 𝒜 N (atoms 𝒜 Y) A w) (y : Y.Valid F U) (z : Y'.Valid F V) (c : V.Countable) (s : Y'.toStop = Y.toStop)
    {a b : Ω.Map Unit Unit} (ca : F.const a.graph) (cb : F.const b.graph) (oa : On Y.sitesᶜ a.graph) (ob : On Y.sitesᶜ b.graph) (p : a.image Y.top ≤ Y'.top)
    (q : a.image Y.rel ≤ Y'.rel) (p' : b.image Y'.top ≤ Y.top) (q' : b.image Y'.rel ≤ Y.rel) (e : ∀ x ∈ Y'.top, a (b x) = x) :
    Splits 𝒜 (Finset.univ.sup (atoms 𝒜 Y')) (atoms 𝒜 Y') V w := h.conj ca cb c (on_atoms z) (up_atoms y z s ca oa p q) fun i x m =>
  ⟨up_atoms z y s.symm cb (s ▸ ob) p' q' i x m, (up_comp ca cb x).symm.trans (up_eq_self (Class.HasMap.comp ca cb) z.const_top e (atoms_le z i m))⟩

theorem SplitsPaths.splits (h : SplitsPaths 𝒜 v k w) (o : Y.OnPath F V p) (q : IsPath F v ∅ p) (n : p.length ≤ k) (y : Y.Valid F U) (u : U.Countable) :
    Splits 𝒜 (Finset.univ.sup (atoms 𝒜 Y)) (atoms 𝒜 Y) U w := by
  obtain ⟨T, l, ⟨_, rfl⟩, Q, c, o, rfl⟩ := o
  replace q := (isPath_append.1 q).2; replace o : On (T.sites ∪ sitesOf l)ᶜ Q := On.mono o fun _ => And.right
  have q' := q.2.2.anti Set.subset_union_right; have z := ((valid_term_top_bot_of_isSlim q.1).along q.1 q').1
  have i := along_inf (valid_term_top_bot_of_isSlim q.1) q.1 q' o; simp only [inf_top_eq, inf_bot_eq] at i; rw [i] at y ⊢
  have s := h T l (q.anti (by simp)) (by simp at n; omega)
  generalize (Term.mk T (⊤ : Ω.Sub Unit) ⊥).along l = Z at *
  obtain ⟨e, ce, oe, mem, fix⟩ := exists_proj c (countable_sitesOf (T :: l)) o
  have a {X} (x : On (T.sites ∪ sitesOf l) X) : e.image X ≤ Q ⊓ X := image_le_iff.2 fun v m => mem_preimage.2 ⟨mem v, Split.apply_mem (On.indep_compl x oe).symm m⟩
  exact s.retract (b := 1) z y u rfl ce Class.HasMap.one (On.mono oe (Set.compl_subset_compl.2 z.sites)) Class.HasMap.one ((a z.on_top).trans (inf_assoc ..).ge) (a z.on_rel)
    (by rw [Lin.Map.image_one]; exact inf_le_inf_right _ inf_le_right) (by simp) fun x m => fix x m.1.1

theorem splitsPaths [IsRich Ω] [S.Smooth] {𝒰} (W : F.Power 𝒰) {ℬ : FormsOn K ι W.ground} [Fact ℬ.Tied]
    (h : ∀ (Y : Sheaf Ω G P ι) Y' v, Y.IsBundle F v → Sheaf.IsLim (fun _ => Y) Y' → (∀ a, Y'.frame a ∈ W.ground.frames) → ℬ.Splits Y' v) (v k) :
    SplitsPaths ℬ v k (reach G ι (max (pathSize G ι v k) S.bound) + 1) := fun T' l' q n => by
  have low {T' : Stop _ G _ ι} (m : ∀ i, T'.frame i ∈ W.ground.frames) : ∃ T, Stop.IsLim (fun _ => F) (fun _ => T) T' ∧ T'.sites = T.sites := by
    choose T a e using m; have h (i) := e i ▸ W.frame (a i)
    exact ⟨⟨⟨T, fun i j n => (h i).disjoint (h j) (T'.disjoint n) 0⟩, T'.cell⟩, ⟨⟨fun _ => a, h⟩, fun _ => rfl⟩,
      Set.iUnion_congr fun i => e i ▸ W.ext.sites_eq (F.subset (a i))⟩
  have path {l' : List (Stop _ G _ ι)} {U} (q : IsPath W.ground v U l') : ∃ l, LimPath (fun _ => F) (fun _ => l) l' ∧
      ∀ (T : Stop Ω G P ι) (T' : Stop _ G _ ι), T'.sites = T.sites → (l'.getLastD T').sites = (l.getLastD T).sites := by
    induction l' generalizing U with
    | nil => exact ⟨_, .nil, fun _ _ => id⟩
    | cons _ _ i =>
      obtain ⟨T, t, e⟩ := low q.1.mem; obtain ⟨l, h, k⟩ := i q.2.2
      exact ⟨_, h.cons t, fun _ _ _ => by simpa only [List.getLastD_cons] using k _ _ e⟩
  obtain ⟨T, t, same⟩ := low q.1.mem; obtain ⟨l, i, last⟩ := path q.2.2
  have sites : (Term.along (n := Unit) ⟨T', ⊤, ⊥⟩ l').sites = (Term.along (n := Unit) ⟨T, ⊤, ⊥⟩ l).sites := by simpa only [Term.along_toStop] using last _ _ same
  have p := (i.cons t).isPath W.isLim q 0; have q' := q.2.2.anti Set.subset_union_right
  have lim := (Term.IsLim.mk (Y := fun _ => ⟨T, (⊤ : Ω.Sub Unit), ⊥⟩) (Y' := ⟨T', ⊤, ⊥⟩) t .top .bot).along W.isLim i q.1 q'
  have z := ((valid_term_top_bot_of_isSlim q.1).along q.1 q').1
  obtain ⟨R, f, b, c, o, s, e⟩ := (Term.OnPath.isGood (k := k) (U := ∅) ⟨T, l, List.suffix_refl _, ⊤, Class.top _, Class.top _, rfl⟩ p (by simpa [i.length 0])).exists_sheaf
    ((valid_term_top_bot_of_isSlim p.1).along p.1 (p.2.2.anti Set.subset_union_right)).1
  generalize (Term.mk T (⊤ : Ω.Sub Unit) ⊥).along l = Y at *; generalize Term.along (n := Unit) ⟨T', ⊤, ⊥⟩ l' = Z at *
  let B : Sheaf _ G _ ι := ⟨Z.toTuple, Z.cell, udiag 𝒰 Ω R⟩
  have split : ℬ.Splits B _ := h _ B _ b ⟨lim.stop.tuple.frame, lim.stop.cell, inferInstance, (ulim_const_eq_ultrapowerDiagonal ..).symm⟩ z.mem
  have cR : W.ground.const (udiag 𝒰 Ω R) := SubField.subfieldUltrapower_udiag_iff.2 b.const
  obtain ⟨U, u, lies⟩ := B.exists_liesOn; have y := Sheaf.IsOver.valid (B := B) ⟨z.mem, z.fits, cR⟩ lies
  have eq : atoms ℬ B.term = fun i => ℬ.emb B.space ⊓ i.elim (ℬ.emb B.rel) fun i => ℬ.kernel i (B.frame i) (B.cell i) :=
    funext (Option.rec (ℬ.emb.map_inf (Z.const_space z.mem) cR) fun i => by simp only [atoms, Sheaf.term_top]; rfl)
  replace s := congr(udiag 𝒰 Ω $s); replace e := congr(udiag 𝒰 Ω $e); replace o := (udiag 𝒰 Ω).on o
  replace c : W.ground.const (udiag 𝒰 Ω f.graph) := SubField.subfieldUltrapower_udiag_iff.2 c
  simp only [pow_unit, Lin.Map.range, Hom.map_image, Hom.map_inf, Hom.map_preimage, Hom.map_graph, show udiag 𝒰 Ω (⊤ : Ω.Sub Unit) = ⊤ by simp,
    (ulim_const_eq_ultrapowerDiagonal ..).symm.trans lim.source.eq, (ulim_const_eq_ultrapowerDiagonal ..).symm.trans lim.rel.eq, (ulim_const_eq_ultrapowerDiagonal ..).symm.trans lim.stop.tuple.space.eq, ← sites] at s e o c
  generalize (udiag 𝒰 Ω).onMap f = f at s e o c
  obtain ⟨g, ⟨cg, og⟩, -, -, inv⟩ := (Split.roomy_zone W.ground.rich (Split.not_countable_compl Z.countable)).exists_section (f := f) ⟨c, o⟩ (Class.top _) (Class.bot _)
  replace inv (x) (m : x ∈ Z.top) : f (g x) = x := (sub_eq_zero.1 (Lin.Sub.mem_bot.1 (inv x (inr (s ▸ m.1))))).symm
  have keep {g : Lin.Map _ Unit Unit} (o : On Z.sitesᶜ g.graph) {x} := Split.apply_mem (x := x) (On.indep_compl Z.on_space o).symm
  have top : Z.top = Z.source ⊓ Z.space := by simp [Term.top]
  exact Splits.retract (N := ℬ.relations B) ⟨u, on_atoms y, eq_of_forall_ge_iff fun _ => by simp [eq, FormsOn.relations, Option.forall],
    fun a d m o => eq ▸ (split lies (fun s => by linarith [a s]) d m o).imp fun _ => And.imp_right fun h z m =>
      Op.mem_ker.2 (sub_eq_zero.2 (congrFun (h z m) ()).symm)⟩ y z (countable_sitesOf (T' :: l')) rfl c cg o og
    (by rw [Sheaf.term_top, top]; exact image_le_iff.2 fun x m => mem_preimage.2 ⟨s ▸ apply_mem le_rfl trivial, keep o m⟩)
    (image_le_iff.2 (inf_le_of_right_le (e.trans_le inf_le_right))) (by rw [Sheaf.term_top]; exact image_le_iff.2 fun x m => mem_preimage.2 (keep og (top.le m).2))
    (image_le_iff.2 fun x m => have k := keep og (top.le (z.rel_le m)).2; mem_preimage.2 ⟨k, e.ge ⟨k, mem_preimage.2 (by rwa [inv x (z.rel_le m)])⟩⟩) inv

def nulls (Y : Term Ω G P ι Unit) (M : Tuple Ω G P ι) : Ω.Sub Unit := Y.rel ⊓ M.space ⊔ Finset.univ.sup fun i => Y.top ⊓ (M.space ⊓ (M.frame i).D (Y.frame i) (Y.cell i))

theorem nulls_eq {M : Tuple Ω G P ι} (y : Y.Valid F U) (d : Disjoint U M.sites) : nulls Y M = Y.null M id 1 := by
  simp only [nulls, Term.null, Term.top, pow_unit]; congr 1
  rw [inf_assoc, inf_eq_right.2 ((Y.diagonalSum_le_inf ..).trans inf_le_left), inf_comm _ (Y.edgeDiagonal ..), Stop.edgeDiagonal]; simp only [Pi.one_apply, inv_one, Frame.translate_one, id]
  rw [finsetSup_inf fun i => by sites [y.on_source, Y.on_space, M.on_space, (M.frame i).on_D (Y.frame i) (Y.cell i), M.subset_sites i, Y.subset_sites i]]
  exact Finset.sup_congr rfl fun _ _ => by ac_rfl

structure Projects (e : Ω.Map Unit Unit) (Q : Ω.Sub Unit) (F : S.Ground) (U : Set Site) : Prop where
  const : F.const e.graph
  on : On U e.graph
  mem : ∀ x, e x ∈ Q
  fix : ∀ x ∈ Q, e x = x

theorem Splits.presents (h : Splits 𝒜 N (atoms 𝒜 Y) U w) (y : Y.Valid F U) (s : Y.IsSlim F v) (p : Projects e Y.top F U) :
    Presents 𝒜 (𝒜.emb e.ker ⊔ N) (fun M => e.ker ⊓ M.space ⊔ nulls Y M) U w := by
  have ck : F.const e.ker := Class.HasMap.preimage p.const F.const.bot
  have ok : On U e.ker := Class.HasMap.preimage p.on (Class.bot _)
  have const {Q} (c : F.const Q) (o : On U Q) : Matches 𝒜 U (𝒜.emb Q) (Q ⊓ ·.space) := by simpa using (matches_top (𝒜 := 𝒜)).inf c o Set.countable_empty (Class.top _) (on_all _)
  refine ⟨_, inferInstance, Option.elim' (𝒜.emb e.ker) (atoms 𝒜 Y), Option.elim' (e.ker ⊓ ·.space) (Option.elim' (Y.rel ⊓ ·.space)
    fun i M => Y.top ⊓ (M.space ⊓ (M.frame i).D (Y.frame i) (Y.cell i))), ⟨h.countable, Option.rec (on_emb _ ck ok) h.on,
      eq_of_forall_ge_iff fun _ => by simp [← h.sup, Option.forall], fun {L x} a d m o => ?_⟩,
    Option.forall.2 ⟨const ck ok, Option.forall.2 ⟨const y.const.2 y.on_rel, fun i => ?_⟩⟩, fun M => ?_⟩
  · obtain ⟨q, i, k⟩ := h.out a d m o
    have one := up_mem p.const 𝒜.isLine_one (𝒜.sites_one ▸ on_all _); have c : F.const.HasMap e := p.const
    refine ⟨Option.elim' (x * (1 - up 𝒜 e)) (q · * up 𝒜 e), Option.forall.2 <| .intro ⟨𝒜.comp_mem m (sub_mem (𝒜.one_mem_iff.2 𝒜.isLine_one) one),
      range_mul_le (on_emb _ ck ok) o fun v n => ?_⟩ fun j => ⟨𝒜.comp_mem (i j).1 one, Op.range_mul_le.trans (i j).2⟩, ?_⟩
    · obtain ⟨z, j⟩ := Op.mem_range.1 n
      rw [show v = fun _ => up 𝒜 (1 - e) z from funext fun _ => j.symm.trans (by simp [up, toOp_apply, c, Class.HasMap.one])]
      exact up_apply_top (Class.HasMap.sub .one c) ck (fun x => by simp [p.fix _ (p.mem x)]) z
    rw [show x - _ = (x - ∑ i, q i) * up 𝒜 e by simp only [Fintype.sum_option, Option.elim'_some, Option.elim'_none, ← Finset.sum_mul]; noncomm_ring]
    refine sup_le (fun v m => ?_) fun v m => ?_ <;> rw [Op.mem_ker, Op.mul_apply]
    · rw [show up 𝒜 e (v ()) = 0 by simpa [funext_iff] using up_apply (x := v ()) p.const ck F.const.bot (image_le_iff.2 le_rfl) m, map_zero]
    · rw [up_eq_self (x := v ()) c y.const_top p.fix (Finset.sup_le (fun i _ => atoms_le y i) (h.sup.ge m))]; exact Op.mem_ker.1 (k m)
  · obtain ⟨Q, o, t, c⟩ := Y.exists_rest i
    have c := F.const.inf y.const.1 (c _ fun j => F.const_space (y.mem j)); have top : Y.top = Y.source ⊓ Q ⊓ (Y.frame i).space := by simp [Term.top, t, inf_assoc]
    have := y.on_source; have := y.sites; have := Y.subset_sites i
    convert ((matches_kernel (𝒜 := 𝒜) s i).mono (V := U) (by sites)).inf c (by sites) (Y.frame i).countable ((Fact.out : 𝒜.Tied).on_kernel i _ (y.mem i)) (by sites) using 1
    · change 𝒜.emb _ ⊓ _ = _; rw [top, 𝒜.emb.map_inf c (F.const_space (y.mem i)), inf_assoc, inf_eq_right.2 ((Fact.out : 𝒜.Tied).kernel_le i _ (y.mem i))]
    · ext1 M; change Y.top ⊓ _ = _; rw [top, inf_assoc, inf_eq_right.2 (inf_le_of_right_le (Frame.D_le_right ..))]
  exact eq_of_forall_ge_iff fun _ => by simp [nulls, Option.forall]

theorem exists_cuts {N : ℕ → K.Sub Unit} (h : ∀ a, Splits 𝒜 (N a) (fun _ : Unit => N a) U w) (p : 0 ≤ w) (c : A.Countable) (d : Disjoint U A) :
    ∃ (q : ℕ → _) (E : 𝒜.Line), ∃ V ⊇ U, Disjoint V A ∧ ∀ a, Cuts (q a) E V ∧ (q a).ker = N a := by
  have u := (h 0).countable
  obtain ⟨C⟩ := nonempty_colours (𝒜 := 𝒜) (n := 1) (u := fun _ _ => w) (u.union c) fun _ _ => p
  have := C.off 0; have o := C.on 0; have := C.sites 0
  choose f i k using fun a => (h a).off (by simp [C.width]) (C.mem 0) c d (by sites) (by sites)
  obtain ⟨V, s, v, z⟩ := On.exists_countable_family (i · () |>.2.2)
  refine ⟨fun a => C.x 0 - f a (), C.L 0, U ∪ C.zone 0 ∪ V, by sites, by sites, fun a => ⟨⟨(u.union (C.countable 0)).union v, C.isLine 0, (C.nef 0).trans (C.width 0).ge, by sites,
    sub_mem (C.mem 0) (i a ()).1, op_sub (by sites) (On.inr (z a))⟩, le_antisymm (fun x m => ?_) (by simpa using k a)⟩⟩
  obtain ⟨y, e⟩ := C.unit 0; rw [Op.mem_ker, Op.sub_apply, sub_eq_zero, ← e] at m; rw [← e] at o
  exact range_mul_le (x := y⁻¹.1) (h a).on_sup (Twigs.op_inv (by sites)) (i a ()).2.1 (Op.mem_range.2 ⟨x (), by rw [Op.mul_apply, ← m, ← Op.mul_apply]; simp⟩)

end SteinbergForms.Cycle.Small
