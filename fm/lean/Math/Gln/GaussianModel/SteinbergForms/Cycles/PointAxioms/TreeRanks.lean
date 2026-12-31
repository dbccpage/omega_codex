import Gln.GaussianModel.SteinbergForms.Minors.Modules.Flat.FrameDiagonals

noncomputable section
namespace SteinbergForms.Cycle.Listed
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset SteinbergForms.Stars SteinbergForms.Minors.Modules
variable {Ω N : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [Tensor N] [Complete N] {G : DimGroup} {P Q V J : Type} [MulAction G P] [MulAction G Q] [Fintype V] [Fintype J]
  {S : Variety Ω G P} {S₀ : Variety N G Q} {T M Z : Frame Ω G P} {L : J → Frame Ω G P} {ψ χ : Cell G} {ε : ℝ} {j : Option J} {pt : Q → P}
set_option linter.unusedSectionVars false

theorem mirror_at {I} {U : V → Frame Ω G P} (M : S.Mirror (fun _ : I => S₀) U) (i) : S₀.At (M.scale i) (U · |>.width) (M.frame i) := ⟨M.isFamily i, M.pos i, M.width i⟩

theorem small (l : S.Like S₀) : S.Small ψ ↔ S₀.Small ψ := by simp only [Frames.Small, l.nhd_eq]

theorem joint_tree : Frame.joint (Option.elim' Z (Option.elim' T L)) = Z.space ⊓ (T.space ⊓ Stars.spaces L) :=
  eq_of_forall_le_iff fun _ => by simp [Frame.joint, Stars.spaces, Option.forall]

theorem eventually_isStar (f : S.IsFamily (Option.elim' T L)) : ∀ᶠ α in Filter.pi fun _ : J => G.thin, S.IsStar T L α := by
  have t := (tendsto_finsetSum univ fun i _ => Cell.tendsto_peak_thin.comp (tendsto_eval_pi (fun _ : J => G.thin) i)).const_smul S.bound
  filter_upwards [eventually_all.2 fun a => (t.apply_nhds a).eventually_le_const (u := T.width a) (by simpa using T.width_pos a),
    eventually_pi fun i => S.thin_fits (f.mem (some i))] with α a b
  exact ⟨f.mem none, a, b, fun i => f.sites (i := none) (j := some i) (by simp), fun i j n => f.sites (i := some i) (j := some j) (by simpa)⟩

variable (h₀ : S₀.Listed) (lim : S.LimitOf S₀ pt True) (z : Z ∈ S.frames) (s : S.Small ψ) (wz : S.bound • ψ.peak ≤ Z.width)
include h₀ lim z s wz

theorem upper (m : T ∈ S.frames) (d : Disjoint T.sites Z.sites) (w : S.bound • ψ.peak ≤ T.width) (e : 0 < ε) : ∃ χ, ψ.Inside χ ∧ exc (T.D Z ψ) (T.D Z χ) ≤ ε := by
  obtain ⟨I, M, p⟩ := lim.exists_mirror (.pair m z d)
  have u := prod_pos (s := univ) fun v _ => (![T, Z] v).unit_pos
  refine (h₀.upper (w := (![T, Z] · |>.width)) ((small lim.like).1 s) (by simp [Frame.width_pos, ← lim.like.bound_eq, w, wz]) _ (div_pos (half_pos e) u)).imp
    fun χ => .imp_right fun h => ?_
  obtain ⟨b, near⟩ := exists_small_boxes d χ univ_mem (half_pos e)
  refine (excess_triangle₄ ..).trans ((add_le_add ?_ near).trans_eq (add_halves ε))
  choose x k using p.exists_net trivial
  refine M.excess_le_of_parallel (fun i => (excess_mono₃ le_rfl ?_).trans (h _ _ (mirror_at M i))) (by simp [Frame.joint]) (fun i => by rw [mul_right_comm, div_mul_cancel₀ _ u.ne']) (M.D (i := 0) (k := 1) (by simp) w wz)
    (M.inf (M.inf (M.space 0) (M.space 1)) (M.finsetInf (s := b) fun q _ => M.sup (M.inf (k q.1.1 0 q.1.2.1) (M.space 1)) (M.inf (M.space 0) (k q.1.1 1 q.1.2.2))))
  exact le_inf (Frame.D_le ..) (Finset.le_inf fun q _ => Frame.D_le_box _ _ _ (q.2.1.scale _))

theorem mul (m : T ∈ S.frames) (d : Disjoint T.sites Z.sites) (w : S.bound • ψ.peak ≤ T.width) (i : ψ.Inside χ) :
    ∀ᶠ A in G.thin, ∀ x, T.space ⊓ Z.K x χ ≤ T.D Z ψ ⊔ T.K x A := by
  obtain ⟨I, M, p⟩ := lim.exists_mirror (.pair m z d)
  refine (h₀.mul (w := (![T, Z] · |>.width)) ((small lim.like).1 s) (by simp [Frame.width_pos, ← lim.like.bound_eq, w, wz]) i).mono fun A h y => ?_
  obtain ⟨x, k⟩ := p.exists_net trivial y
  exact M.le (fun i => h _ _ (mirror_at M i) (x i)) (by simp [Frame.joint, inf_le_of_right_le]) (M.inf (M.space 0) (k 1 χ)) (M.sup (M.D (i := 0) (k := 1) (by simp) w wz) (k 0 A))

variable (f : S.IsFamily (Option.elim' T L)) (off : ∀ j, Disjoint Z.sites (Option.elim' T L j).sites) (m : Disjoint Z.sites M.sites)
  (fit : S.bound • ψ.peak ≤ (Option.elim' T L j).width) (p : 0 < ε) (mem : M ∈ S.frames)
include f off m fit p mem

theorem onto (big : S.bound • ψ.peak ≤ M.width) : ∃ (cells : Finset (Cell G)) (n : ℝ), ∀ᶠ α in Filter.pi fun _ : J => G.thin,
    ∀ U δ, M.IsCopy U → Disjoint Z.sites U.sites → Inside S T L α U cells δ → exc (U.D Z ψ) ((Option.elim' T L j).D Z ψ ⊔ starRelations T L α) ≤ (ε + n * δ) * U.unit := by
  obtain ⟨χ, i, near⟩ := upper h₀ lim z s wz mem m.symm big (mul_pos (half_pos p) M.unit_pos)
  obtain ⟨η, q, i⟩ := i.exists_between
  obtain ⟨A, n, a, b, mul, graphs⟩ := (Cell.thin_ne_zero.and ((S.thin_fits (f.mem none)).and ((S.thin_fits (f.mem j)).and
    ((mul h₀ lim z s wz (f.mem j) (off j).symm fit i).and (χ.thin_inGraphs q))))).exists
  obtain ⟨I, R, r⟩ := lim.exists_mirror (f.cons z off)
  obtain ⟨s, x₀, list⟩ := h₀.list (w := (Option.elim' Z (Option.elim' T L) · |>.width)) j ((small lim.like).1 s) (fun _ => Frame.width_pos _)
    (lim.like.bound_eq ▸ le_inf fit wz) n
  choose x k using fun i => r.exists_lim fun _ => x₀ i
  refine ⟨{A}, 2 * s, ?_⟩
  filter_upwards [list, eventually_pi fun i => (S.thin_fits (f.mem none)).and (S.thin_fits (f.mem (some i)))] with α list w U δ c d h
  have par := R.sup (R.D (i := some j) (k := none) (by simp) fit wz) (R.finsetSup (s := univ) fun i _ => R.D (i := some none) (k := some (some i)) (by simp) (w i).1.wide (w i).2.wide)
  replace list := R.le (fun i => list _ _ (mirror_at R i)) (by rw [pow_unit]; exact inf_le_left)
    (R.inf (R.finsetInf fun i _ => R.space i) (R.finsetInf (s := univ) fun i _ => R.sup par (k i (some none) A))) par
  rw [← Frame.joint, joint_tree] at list
  replace list : exc (Z.space ⊓ (T.space ⊓ Stars.spaces L) ⊓ univ.inf fun k => (Option.elim' T L j).D Z ψ ⊔ starRelations T L α ⊔ T.K (x k) A)
    ((Option.elim' T L j).D Z ψ ⊔ starRelations T L α) ≤ ε / 2 * U.unit := (excess_eq_zero₂.2 list).trans_le (mul_pos (half_pos p) U.unit_pos).le
  clear par k
  let F : Tuple Ω G P _ := ⟨_, f.sites⟩
  have cuts : Cuts (factors F) (T.space ⊓ Stars.spaces L) := .inf (.frame (factors F) none) (.finsetInf fun j _ => .frame (factors F) (some j))
  refine (excess_triangle₄ _ (U.D Z χ) _).trans <| (add_le_add (excess_le_of_copy c m d (same_D le_rfl () ψ) (same_D le_rfl () χ) (by simp) (by simp) near) <|
    (excess_triangle₄ ..).trans (add_le_add (excess_finsetInf_le₁₁ (ε := δ * U.unit + δ * U.unit) (le_inf (by simp) ((U.D_le_left ..).trans h.le)) fun k _ => ?_)
      list)).trans_eq (by simp; ring)
  generalize x k = y
  have le := mul y
  have cut := (cuts (.D (A := F.frame j) (.inl ⟨j, rfl⟩) (.inr (Set.disjoint_iUnion_right.2 off)) ψ)).2 (Plain.inner (T := factors F) ((F.frame j).on_K y A))
  have sub : T.space ⊓ Stars.spaces L ≤ (F.frame j).space := by cases j; exacts [inf_le_left, inf_le_of_right_le (inf_le (mem_univ _))]
  have box := U.D_le_box Z y graphs
  have k := ((inf_le_inf_right _ h.le).trans (le_inf inf_le_left (((inf_le_inf_right _ sub).trans le).trans
    (sup_le_sup_left (le_inf (Frame.K_le ..) le_rfl) _)))).trans cut.le
  have p := (h.near j y A (by simp) b).2; have q := (h.near none y A (by simp) a).1
  dsimp only [F, factors, Frame.box, Option.elim'_none] at k box q
  exact (excess_triangle₄ _ (U.K y A ⊔ ((Option.elim' T L j).D Z ψ ⊔ starRelations T L α)) _).trans (add_le_add
    (le_trans (excess_mono₃ (by order) (by order)) ((excess_sup_right_le _ _ (U.K y A ⊔ (Option.elim' T L j).D Z ψ)).trans p))
    (le_trans (excess_mono₃ le_rfl (by order)) ((excess_sup_right_le ..).trans q)))

theorem tree [S.Smooth] (w : M.width = T.width + ∑ j, (L j).width) : ∀ᶠ α in Filter.pi fun _ : J => G.thin,
    exc (Z.space ⊓ (T.space ⊓ Stars.spaces L)) ((Option.elim' T L j).D Z ψ ⊔ starRelations T L α) ≤ (exc (Z.space ⊓ M.space) (M.D Z ψ) / M.unit + ε) * (T.unit * jets L α) := by
  have nonneg (j) (_ : j ∈ univ) := (L j).width_pos.le
  have big : ∀ j, (Option.elim' T L j).width ≤ M.width := w ▸ Option.rec (le_add_of_nonneg_right (sum_nonneg nonneg)) fun j =>
    le_add_of_nonneg_of_le T.width_pos.le (single_le_sum nonneg (mem_univ j))
  have e : 0 < ε / 3 := by positivity
  obtain ⟨cells, n, onto⟩ := onto h₀ lim z s wz f off m fit e mem (fit.trans (big j))
  obtain ⟨δ, q, small⟩ := exists_pos_mul_lt e (n + 1)
  obtain ⟨H, -, room⟩ := exists_rooms (Q := fun _ : Unit => ⋃ j, (Option.elim' T L j).sites) Z.countable (fun _ => Set.countable_iUnion fun _ => Frame.countable _)
    Subsingleton.pairwise fun _ => Set.disjoint_iUnion_right.2 off
  have vol := ((Continuous.tendsto' (f := fun x : J → Width => G.vol (T.width + ∑ i, ((L i).width + S.bound • x i))) (by fun_prop) 0 (G.vol M.width) (by simp [w])).comp
    (tendsto_pi_nhds.2 fun i => Cell.tendsto_peak_thin.comp (tendsto_eval_pi (fun _ => G.thin) i))).eventually_le_const (lt_add_of_pos_right _ e)
  filter_upwards [thin_inside f mem w cells q, onto, vol, eventually_isStar f] with α ⟨U, copy, h⟩ onto vol star
  obtain ⟨g, sub, h⟩ := h.exists_move (room ()) (Set.subset_iUnion (Option.elim' T L · |>.sites))
  replace copy := copy.trans (.move U g); generalize U.move g = U at *
  have d := (room ()).off.mono_right sub; have u := U.unit_pos
  have size : exc (T.space ⊓ Stars.spaces L) (starRelations T L α) ≤ U.unit * (G.vol M.width + ε / 3) := (S.star_le star).trans <| by
    rw [mul_right_comm]; exact (congrArg (· * _) h.unit).ge.trans (mul_le_mul_of_nonneg_left vol u.le)
  have a : exc (Z.space ⊓ (T.space ⊓ Stars.spaces L)) (Z.space ⊓ U.space ⊔ starRelations T L α) ≤ exc (T.space ⊓ Stars.spaces L) (U.space ⊔ starRelations T L α) := by
    refine (excess_mono₃ le_rfl (sup_le_sup_left (inf_le_right (a := Z.space)) _)).trans ?_
    rw [← Indep.inf_sup (On.indep Z.on_space U.on_space d) (On.indep_compl Z.on_space (on_star (off · |>.subset_compl_left) α).2.1)]
    simpa only [inf_comm Z.space] using excess_inf_right_le _ _ Z.space
  grw [excess_triangle₄ _ (Z.space ⊓ U.space ⊔ starRelations T L α), excess_sup_le₂, excess_eq_zero₂.2 (le_sup_right (b := starRelations T L α)), excess_triangle₄ (Z.space ⊓ U.space) (U.D Z ψ)]
  rw [← h.unit, add_mul, ← corank_copy mem ⟨M, mem, copy⟩ copy.width m d, div_mul_cancel₀ _ u.ne']
  linarith [sup_eq_left.2 h.le ▸ excess_add_excess₂ (T.space ⊓ Stars.spaces L) U.space (starRelations T L α), excess_eq_rank_sub_rank_inf₂ U.space (starRelations T L α), h.rk_le, copy.width ▸ U.rk_space,
    onto U δ copy d h, mul_lt_mul_of_pos_right small u]

end SteinbergForms.Cycle.Listed
