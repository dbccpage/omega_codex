import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.StarSequenceMerging

noncomputable section
namespace SteinbergForms.Twigs
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Stage
open GaussianFoundations.Laurent (Op unit_fun_eq)

variable {G : DimGroup} {ι a b J : Type} [Fintype ι] [DecidableEq ι] [Fintype a] [Fintype b] [Fintype J] {U : Set Site}

theorem Stage.Root.exists_unit {X : Stage G ι} (M : X.Root) {f : Matrix a b (Op X.Big)} (z : b) (m : ∀ p q, X.field (f p q).graph) (o : ∀ p q, On U (f p q).graph)
    (u : U.Countable) (d : Disjoint M.sites U) (onto : M.space ≤ (M.Γ (mat f).ker).map (.pull fun _ => z)) : ∃ (β : _) (t : X.Star ι), t.IsThinStemStar M β ∧ Disjoint U t.pad.sites ∧
      ∃ h : Matrix b Unit (Op X.Big), f * h = 0 ∧ (∀ p q, h p q ∈ forms t.pad.ev t.pad.space) ∧ 1 ≤ ‖h z ()‖ := by
  obtain ⟨V, v, dv, g, e, k⟩ := exists_reps (f := fun _ : Unit => f) (fun _ => m) (fun _ p q => On.compl (o p q) d) M.countable
  obtain rfl := congrFun e ()
  replace k (i p q) := (k () i p q).2
  clear m e o; generalize g () = f at k onto
  obtain ⟨β, ⟨j, see⟩, t, of, d⟩ := Star.exists_of M ((M.eventually_off v dv fun i => (hasMap_mat (k i)).preimage (Class.bot _)).and
    (X.eventually_thin.1 (.of_forall fun i => (X.vars i).rk_le_share (M.mem i) (Nat.one_div_pos_of_nat (n := i))))) (u.union v) (by sites)
  obtain ⟨B, j, e, -⟩ := j _ Set.countable_empty (by simp)
  choose Y cy le r gen using fun i => (X.vars i).rich.exists_general (N := (B i).left (Fin (t.pad.n i))) (fun _ : Unit =>
    (X.vars i).le_old (Class.left _ (Class.comap _ (f := .pull fun _ => z) (t.pad.field i)))) (Class.left _ (j.const i)) (le_min zero_le_one (rk_nonneg _)) (min_le_right ..)
  obtain ⟨ξ, x, g, h⟩ := Pad.exists_range (P := t.pad) (b := Unit) Set.countable_empty fun i => ⟨cy i, by simp, by grw [le, j.le, of.space, left_pow]⟩
  refine ⟨β, t, of, by sites, x, g.mul_eq_zero (fun i p q => by sites [k i p q]) (squeeze_zero (by simp) (fun i => by grw [(h i).1, le, excess_left₃, Nat.card_fin])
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
  · simp only [M.width_eq, ← widthVolume.eq_1, add_sub_cancel_right, Vars.share, bot_sup_eq, pow_unit, of.ker]; exact le_of_eq (by field_simp)
  grw [show (B i).map _ ≤ (M.tuple i).space from map_le_iff.2 fun _ m => by simpa using mem_pow.1 (j.le i m) z, ← of.space, ← t.le_one .univ i, Pad.prod_space, Pad.prod_ker,
    excess_prod₂ t.disjoint (fun _ => Pad.on_space ..) fun _ => Pad.on_ker ..]
  simp only [Leaf.exc_space_ker_eq_size, le_rfl]

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction G P] {S : Variety Ω G P} [S.Smooth] {v : S.Var} {𝒰 : Ultrafilter ℕ}
  {free : (𝒰 : Filter ℕ) ≤ atTop} {w : ℝ}

omit [Fintype J] in
theorem formulas {t t' : ((Vars.single v).stage free).Leaf} {z} {y : J → Op (FieldUltrapower 𝒰 Ω)} (d : Disjoint t.sites t'.sites)
    (l : ∀ i k, (t.twig i).frame.width k ≤ w ∧ (t'.twig i).frame.width k ≤ w) (f : v.field.upow 𝒰 (Op.graph z))
    (m : ∀ l, y l ∈ forms (t.mul _ d).ev (t.mul _ d).space) : v.Formulas 𝒰 w (z * y ·) := by
  obtain ⟨z, rfl, fz⟩ := exists_limOp (fun _ => (Vars.single v).rich_field) f Set.countable_empty (by simp)
  choose x m e using fun l => mem_forms.1 (m l)
  refine ⟨fun i l => (z i * x l i).graph, fun l => (congrArg Op.graph (by rw [map_mul]; exact congrArg _ (e l).symm)).trans (graph_limOp (z * x l)), fun ε p => .of_forall fun i => ?_⟩
  obtain ⟨e, r, -⟩ := ((t.mul _ d).chart i).exists_index
  choose ξ h s using fun l => (mem_sec r).1 (m l i)
  refine ⟨_, t.mem i, _, t'.mem i, _, _, Fin ((t.mul _ d).n i), inferInstance, d.mono (t.frame_subset i) (t'.frame_subset i), t.fits i, t'.fits i, t.ne_zero i, t'.ne_zero i,
    l i, ?_, mat (row (z i * e ·)), fun l => mat (.of fun c _ => ξ l c), hasMap_mat fun _ c => op_mul (fz i).1 (((t.mul _ d).chart i).field _ (r.le ⟨c, rfl⟩)), fun a m => ?_,
    fun l => ⟨hasMap_mat fun c _ => (h l c).1, range_le_pow.2 fun c _ => t.space_eq i ▸ t'.space_eq i ▸ (h l c).2, (dist_eq_zero.2 (rel_ext ?_)).trans_le p.le⟩⟩
  · rw [Fintype.card_fin, Pad.mul_n, Nat.cast_mul, mul_mul_mul_comm]
    exact (mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg _) (t'.size_pos i).le) (t.le_one i)).trans ((t'.le_one i).trans (by linarith))
  · have (c : _) := Op.mem_ker.1 (((t.mul _ d).chart i).kills _ (r.le ⟨c, rfl⟩)
      (sup_le_sup (inf_le_left.trans (t.ker_eq i).ge) (inf_le_right.trans (t'.ker_eq i).ge) (mem_pow.1 m c)))
    simp [unit_fun_eq, this]
  simp [← s, unit_fun_eq]

theorem Stage.Roots.Forms.twigs {R : ((Vars.single v).stage free).Roots} (𝒜 : R.Forms) (p : 0 < w) : ∃ L, 𝒜.IsLine L ∧ 𝒜.width L = (fun _ => w) ∧
    ∀ {J : Type} [Fintype J] (s : J → Op (FieldUltrapower 𝒰 Ω)), (∀ l, s l ∈ 𝒜.Hom 1 L) →
      ∀ w' ∈ Set.Ioc 0 w, ∃ u, v.field.upow 𝒰 (Op.graph u) ∧ IsUnit u ∧ v.Formulas 𝒰 w (s · * u) ∧ v.Formulas 𝒰 w' ![1, u] := by
  have pad (t : ((Vars.single v).stage free).Star Unit) : t.pad = (t.leaf ()).toPad := (t.leaf ()).pad_star
  obtain ⟨N, wn⟩ := Rooted.out (X := (Vars.single v).stage free) fun _ => Width.pos_const.2 p
  obtain ⟨_, -, t, ot, -⟩ := Star.exists_of N (eventually_true _) Set.countable_empty (by simp)
  refine ⟨_, 𝒜.isLine t, by rw [𝒜.width_of, ot.width, wn], fun {J} _ s hs w' l => ?_⟩
  obtain ⟨n, small⟩ := exists_nat_one_div_lt l.1
  obtain ⟨V, cv, os⟩ := exists_on_family (s · |>.graph)
  obtain ⟨g, dg⟩ := (R n).exists_move (cv.union t.pad.countable)
  obtain ⟨κ, _, x, hx, len⟩ := t.exists_widthVolume_le_len_row (R n)
  have ox (q) := On.compl (On.inr (S := V) (Star.on (hx q))) dg
  have os' (l) := On.compl (On.inl (os l)) dg
  have one (l) : (R n).len (row (Sum.elim x fun _ : Unit => s l)) ≤ (R n).len (row x) := by
    refine (𝒜.mem_hom (t := ⟨Empty.elim, nofun⟩) (s := t) (f := s l) (by rw [𝒜.of_empty]; exact hs l) n ?_).trans (by rwa [← R.width])
    rintro (q | _); exacts [.inr (hx q), .inl (by simp [Star.gen])]
  have tot := ((R n).move g).map_same ox os' (by simpa only [Root.len_move] using! (R n).length.le_of_forall one)
  have wm : ((R n).move g).width = _ := R.width n
  generalize (R n).move g = M at dg ox os' tot wm
  classical
  let f : Matrix J (Option (J × κ)) (Op (FieldUltrapower 𝒰 Ω)) := .of fun l => Option.elim' (-s l) fun q => if q.1 = l then x q.2 else 0
  have cl {P : Class (FieldUltrapower 𝒰 Ω)} (a : ∀ l, P (s l).graph) (b : ∀ q, P (x q).graph) (l q) : P (f l q).graph :=
    q.rec (op_neg (a l)) fun q => by dsimp [f]; split; exacts [b _, op_zero]
  obtain ⟨β, q, oq, dq, h, z, m, unit⟩ := M.exists_unit (f := f) none (cl (𝒜.field <| hs ·) fun q => Pad.field_of_mem (t.mem_forms (hx q)))
    (cl (On.inl <| os ·) fun q => On.inr (Star.on (hx q))) (cv.union t.pad.countable) dg fun z m => by
      have i (l) : Pi.single l (z ()) ∈ M.space.pow J := mem_pow.2 fun k => by by_cases e : k = l <;> simp [e, m]
      choose y r using fun l => mem_map_snd.1 (tot.ge (i l))
      have j (l q) := mem_pow.1 (M.Γ_le (Root.on_same ox os') (r l)) (.inl q)
      refine Lin.Sub.mem_map.2 ⟨Option.elim' (z ()) fun q => y q.1 q.2, (M.mem_Γ (Root.on_ker (cl os' ox)) (mem_pow.2 (Option.rec m (fun _ => j ..) ·))).2 ?_, by simp⟩
      filter_upwards [eventually_all.2 fun l => (M.rel_same ox os' (mem_pow.2 (j l)) (i l)).1 (r l), M.values_add (y := 0) (z := 0) (zero_mem _) (zero_mem _)] with φ e z
      replace z : φ 0 = 0 := by simpa using z
      simp only [Sum.elim_inl] at e
      simp [f, funext_iff, Fintype.sum_prod_type, DFunLike.ite_apply, e, Pi.single_apply, apply_ite φ, apply_ite (s _), z]
  obtain ⟨g, dg⟩ := M.exists_move ((q.pad.countable.union (exists_on (h none ()).graph).choose_spec.1))
  obtain ⟨_, -, r, or, dr⟩ := Star.exists_of (M.move g) (eventually_true _) (q.pad.countable.union (exists_on (h none ()).graph).choose_spec.1) dg.symm
  have gen (t : ((Vars.single v).stage free).Leaf) : ∃ y : (Op (FieldUltrapower 𝒰 Ω))ˣ, y.1 ∈ t.gen.ops :=
    have ⟨y, g⟩ := t.exists_gens 1
    ⟨(isUnit_of_norm (Leaf.Gens.norm_eq (t := t) (x := y 0) (by convert g)).ge).unit, g.mem 0⟩
  obtain ⟨⟨y, my, oy⟩, y', my', oy'⟩ := And.intro (gen (q.leaf ())) (gen (r.leaf ()))
  replace hx (k) := And.intro (t.mem_forms (hx k)) (Star.on (hx k))
  simp only [pad] at dq dr m hx
  have mul {t : ((Vars.single v).stage free).Leaf} {a b} (d : Disjoint t.sites (q.leaf ()).sites) (h : a ∈ t.gen.ops) (k : b ∈ Stage.forms (q.leaf ()).ev (q.leaf ()).space) :=
    Pad.mul_mem h.1 k d (On.compl h.2 d.symm) t.on_space fun i => ((q.leaf ()).chart i).on.1
  have fy := op_inv (Pad.field_of_mem my)
  have wq (i k) : ((q.leaf ()).twig i).frame.width k ≤ w' := by rw [oq.frame, M.width_eq, wm]; exact small.le
  refine ⟨y⁻¹.1 * h none (), op_mul fy (Pad.field_of_mem (m ..)), y⁻¹.isUnit.mul (isUnit_of_norm unit), ?_, ?_⟩
  · convert formulas (t := t.leaf ()) (t' := q.leaf ()) (y := fun l => ∑ k, x k * h (some (l, k)) ()) (by sites)
      (fun i k => ⟨by rw [ot.frame, N.width_eq, wn], (wq i k).trans l.2⟩) fy fun l => sum_mem fun k _ => mul (by sites) (hx k) (m ..) using 2 with l
    rw [(commute (os l) (op_inv (u := y) (by sites))).left_comm]
    exact congrArg _ (by simpa [f, Matrix.mul_apply, Fintype.sum_prod_type, neg_add_eq_zero] using congr($z l ()))
  convert formulas (t := r.leaf ()) (t' := q.leaf ()) (y := ![y' * y, y' * h none ()]) (by sites)
    (fun i k => ⟨by rw [or.frame, Root.width_eq]; exact (congr($wm () k)).trans_le small.le, wq i k⟩) (op_mul fy (op_inv (Pad.field_of_mem my')))
    (Fin.forall_fin_two.2 ⟨mul (by sites) ⟨my', oy'⟩ my, mul (by sites) ⟨my', oy'⟩ (m ..)⟩) using 1
  exact funext (by simp [mul_assoc])

end SteinbergForms.Twigs
