import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.Main

noncomputable section
namespace SteinbergForms.Cycle.Split
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset
open Minors.Modules (hang on_hang)
seal Finset.inf Finset.sup

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {ι n : Type} [Fintype ι] [Finite n] {k : SubField Ω} {U V : Set Site}

theorem exists_copies [Nonempty n] (h : k.Rich) (c : U.Countable) : ∃ (u : Ω.Map Unit n) (g : Ω.Map n Unit) (e : Ω.Map Unit Unit),
    (zone k Uᶜ).HasMap u ∧ (zone k Uᶜ).HasMap g ∧ On Uᶜ e.graph ∧ (∀ y, g (u y) = y) ∧ ∀ x, u (g x) = fun a => e (fun _ => x a) () := by
  have big := not_countable_compl c
  obtain ⟨Q, z, r⟩ := exists_rk_zone h big (t := (Nat.card n)⁻¹) (by positivity) (Nat.cast_inv_le_one _)
  have rank : rk (Q.pow n) = 1 := by simp [r, Nat.card_pos.ne']
  obtain ⟨u, zu, range, onto⟩ := exists_map_onto h big (X := (⊤ : Ω.Sub Unit)) (Class.top _) (Class.pow _ z) (by simp [-rk_pow, rank] : rk (Q.pow n) ≤ _)
  obtain ⟨s, zs, -, -, sect⟩ := (roomy_zone h big).exists_section zu (Class.top _) (Class.bot _)
  obtain ⟨e, ze, into, fix⟩ := (roomy_zone h big).exists_proj z
  let g : Ω.Map n Unit := s.comp (.comp (.ofMat (.pull (·, ()))) ((e.right n).comp (.ofMat (.pull Prod.fst))))
  have eq (x) : u (g x) = fun a => e (fun _ => x a) () := by
    simpa [g] using (sub_eq_zero.1 (mem_bot.1 (sect (fun a => e (fun _ => x a) ()) (inr (onto.ge (mem_pow.2 fun _ => into _)))))).symm
  have inj : u.ker = ⊥ := rk_eq_zero.1 (by have := u.rk_exact ⊤; rw [onto, rank] at this; simpa using this)
  exact ⟨u, g, e, zu, zs.comp (.comp (.ofMat _) (ze.right.comp (.ofMat _))), ze.2, fun y => sub_eq_zero.1 <| mem_bot.1 <| inj.le <| by
    simp [eq, fun a => fix _ (mem_pow.1 (apply_mem_of_range range y) a)], eq⟩

theorem exists_pack {X N : Ω.Sub n} {T : Ω.Sub Unit} (h : k.Rich) (v : V.Countable) (x : zone k Vᶜ X) (t : zone k V T) (c : k N) (l : N ≤ X) :
    ∃ (R : Ω.Sub Unit) (f : Ω.Map n n) (u : Ω.Map Unit n) (g : Ω.Map n Unit), k R ∧ (zone k Vᶜ).HasMap f ∧ f.range = X ∧ (T ⊓ R).pow n = T.pow n ⊓ f.preimage N ∧
      On Vᶜ u.graph ∧ On Vᶜ g.graph ∧ (∀ y, u y ∈ X ∧ y - g (u y) ∈ R) ∧ (∀ y ∈ R, u y ∈ N) ∧ ∀ y ∈ N, g y ∈ R := by
  cases isEmpty_or_nonempty n
  · have all (A : Ω.Sub n) (y) : y ∈ A := mem_of_eq (zero_mem A) (Subsingleton.elim ..)
    exact ⟨⊤, 0, 0, 0, Class.top _, .zero, by ext; simp only [all], by ext; simp only [all], Class.HasMap.zero, Class.HasMap.zero, by simp⟩
  obtain ⟨π, zπ, into, fix⟩ := (roomy_zone h (not_countable_compl v)).exists_proj x
  obtain ⟨U, cu, sub, oπ, on⟩ := Site.exists_large ((Site.eventually_subset v).and ((eventually_on π.graph).and (eventually_on N)))
  obtain ⟨u, g, e, zu, zg, oe, left, right⟩ := exists_copies (n := n) h cu
  have out := zone_mono (k := k) (Set.compl_subset_compl.2 sub)
  let θ : Ω.Map n n := .comp (.ofMat (.pull (·, ()))) ((g.right n).comp (.comp (.ofMat (.pull Prod.swap)) ((u.right n).comp (.ofMat (.pull Prod.fst)))))
  have eq (y) : θ y = fun a => g (fun b => u (fun _ => y b) a) () := by simp [θ]
  have same (y a) : e (fun _ => u y a) () = u y a := by rw [← congrFun (right _) a, left]
  have swap (y a) : u (fun _ => θ y a) = fun b => u (fun _ => y b) a := by rw [eq]; exact (right _).trans (funext fun _ => same ..)
  have twice (y) : θ (θ y) = y := by rw [eq]; simp only [swap]; exact funext fun _ => congrFun (left _) ()
  have pre : On U (π.preimage N) := by sites
  refine ⟨u.preimage (π.preimage N), π.comp θ, π.comp u, g, Class.HasMap.preimage zu.1 (Class.HasMap.preimage zπ.1 c),
    zπ.comp (.mono (.comp (.ofMat _) (zg.right.comp (.comp (.ofMat _) (zu.right.comp (.ofMat _))))) out), le_antisymm (Lin.Map.image_le_iff.2 fun _ _ =>
      Lin.Map.mem_preimage.2 (into _)) fun y m => Lin.Map.mem_image.2 ⟨θ y, trivial, by simp [twice, fix y m]⟩, ?_, (zπ.comp (zu.mono out)).2, (zg.mono out).2,
        fun y => ⟨into _, ?_⟩, by simp, fun y m => ?_⟩
  · rw [pow_inf']; refine congrArg _ (SetLike.ext fun y => ?_)
    rw [Lin.Sub.mem_pow, Lin.Map.mem_preimage, Lin.Map.comp_apply, ← Lin.Map.mem_preimage]
    exact ⟨fun m => eq y ▸ left_mem (On.indep_compl pre zg.2).symm (fun b => Lin.Map.mem_preimage.1 (m b)) (),
      fun m b => Lin.Map.mem_preimage.2 (by simpa only [swap] using left_mem (On.indep_compl pre zu.2).symm (fun _ => m) b)⟩
  · have := left_mem (On.indep_compl oπ oe).symm (fun _ => show Sum.elim (u y) (π (u y)) ∈ π.graph by simp [Lin.Map.mem_graph]) ()
    replace : π (u y) = fun a => e (fun _ => π (u y) a) () := by simpa [Lin.Map.mem_graph, Function.comp_def, same, eq_comm] using this
    simp [right, ← this, fix _ (into _)]
  have := left_mem (On.indep_compl on oe).symm (fun _ => m) ()
  simpa [right, fix _ (l this)]

variable (G ι) in
theorem exists_reach (v : ℝ) : ∃ r ≥ v, ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P n : Type} [MulAction G P] [Finite n] {S : Variety Ω G P} [S.Smooth] {F : S.Ground}
    {U} {Y : Term Ω G P ι n}, S.bound ≤ v → Y.IsGood F v → Y.Valid F U → ∃ (R : Ω.Sub Unit) (f : Ω.Map n n), (Sheaf.mk Y.toTuple Y.cell R).IsBundle F r ∧
      F.const f.graph ∧ On Y.sitesᶜ f.graph ∧ f.range = Y.source ∧ R.pow n = Y.space.pow n ⊓ f.preimage Y.rel := by
  obtain ⟨w, le, one⟩ := exists_ge_ge v 1
  obtain ⟨q, big⟩ := exists_nat_ge (w + 1)
  obtain ⟨c, far, pc⟩ := ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (G.far v (⌈w⌉₊ + 1 + 2 * G.m))).and (eventually_gt_atTop 0)).exists
  obtain ⟨t, wide, unit⟩ := exists_ge_ge (q + (2 * G.m + 1) * (c * q : ℕ) + 2 : ℝ) 1
  obtain ⟨r, size⟩ := exists_size G ι t
  refine ⟨max w r, le_max_of_le_left le, fun {Ω _ _ _ P n _ _ S _ F U Y} bound good y => ?_⟩
  obtain ⟨slim, deep⟩ := good.mono le
  have pb := S.bound_pos
  replace deep := deep.slight (c := c) (w := q) one (by linarith) (le_trans (by unfold DimGroup.far; gcongr) far) le_rfl
  obtain ⟨R, f, u, g, const, zf, range, eq, ou, og, retract, there, back⟩ := exists_pack F.rich Y.countable ⟨y.const.1, On.mono y.on_source (Set.sdiff_subset_compl ..)⟩
    ⟨Y.const_space y.mem, Y.on_space⟩ y.const.2 (y.rel_le.trans inf_le_left)
  replace const := Class.inf _ (Y.const_space y.mem) const
  let B : Sheaf Ω G P ι := ⟨Y.toTuple, Y.cell, Y.space ⊓ R⟩
  obtain ⟨V, cv, lies⟩ := B.exists_liesOn
  obtain ⟨W, cw, sub, wu, wg⟩ := Site.exists_large ((Site.eventually_subset Y.countable).and ((eventually_on u.graph).and (eventually_on g.graph)))
  obtain ⟨M, mm, wm, dm⟩ := F.exists_tuple cv (w := fun _ : ι => 1) (by simp)
  obtain ⟨N, mn, wn, dn⟩ := F.exists_tuple (cv.union M.countable) (w := fun (_ : ι) _ => t) fun _ _ => by positivity
  obtain ⟨A, ma, wa, da⟩ := F.exists_tuple ((cv.union M.countable).union N.countable) fun i => (N.frame i).width_pos.add (M.frame i).width_pos.le
  have lifts := lifts_of_slight (Y := B) (N := N) slim const cv lies dm dn (Nat.cast_le (α := ℝ) |>.1 (by push_cast; linarith)) big pc (by simp [mm, wm])
    (fun i => ⟨mn i, fun _ => by rwa [wn]⟩) <| deep.mono one cw fun M σ d off _ _ => by
    have o := on_hang (T := M) (Z := Y.toTuple) (ψ := Y.cell) Set.subset_union_left Set.subset_union_right
    have a {x} (m : x ∈ Y.space) := apply_mem_pow (x := x) (On.indep_compl Y.on_space ou).symm (by rwa [pow_unit])
    have b {x} (m) := (pow_unit _).le (apply_mem_pow (x := x) (On.indep_compl Y.on_space og).symm m)
    refine (Stage.coh_le (I := Unit) (X := Y.space) (R := Y.space ⊓ (Y.space ⊓ R)) (X' := Y.top) (R' := Y.rel)
      (fun _ => .of off wu (show Indep _ (hang M Y.toTuple Y.cell) by sites) (fun x m => ⟨(retract x).1, a m⟩) fun x m => there x m.2.2)
      (fun _ => .of off wg (show Indep _ (hang M Y.toTuple Y.cell) by sites) (fun x m => b m.2) fun x m => ⟨b (y.rel_le m).2, b (y.rel_le m).2, back x m⟩) fun x m => ?_).trans_eq (by simp [B])
    rw [Fintype.sum_unique]; have := sub_mem m (b (a m)); exact ⟨this, this, (retract x).2⟩
  have spare (i a) : S.bound * (Y.cell i).peak a < 1 := by linarith [slim.peak i a]
  replace size := size (M' := A) unit ⟨cv, fun i => ⟨mm i, mn i, ma i⟩, ⟨dm, dn, da⟩, by simp [wm, wn, unit, inv_le_one_of_one_le₀, (inv_le_one_of_one_le₀ unit).trans unit], wa⟩
    ⟨le_rfl, le_rfl⟩ ⟨y.mem, y.fits, const⟩ lies (fun i a => (spare i a).trans_le (by simp [wm, wn, unit, B, (slim.width i a).1])) lifts
  exact ⟨_, f, ⟨⟨y.mem, fun i a => Set.Icc_subset_Icc (inv_le_one_of_one_le₀ (le_max_of_le_left one)) (le_max_left ..) (slim.width i a)⟩, y.fits, const,
    fun ε p cells => ⟨(size ε p cells).choose.mono ⟨le_rfl, le_rfl⟩ (le_max_right ..)⟩, fun i a => (spare i a).trans_le (slim.width i a).1⟩, zf.1, zf.2, range, eq⟩

end SteinbergForms.Cycle.Split
