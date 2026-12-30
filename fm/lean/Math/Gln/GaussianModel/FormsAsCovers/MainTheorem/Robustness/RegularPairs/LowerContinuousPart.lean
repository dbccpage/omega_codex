import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.DeepModules

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.RegularPairs
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt)
open scoped ENNReal NNReal
open Transport.Frame (rowsOf)

theorem countable_jumps {f : ℝ → ℝ} (left : ∀ x, Tendsto f (𝓝[<] x) (𝓝 (f x))) : {x | ¬ContinuousAt f x}.Countable := by
  let S (n : ℕ) := {x | ¬∀ᶠ y in 𝓝 x, dist (f y) (f x) < 1 / (n + 1)}
  refine (Set.countable_iUnion fun n => countable_setOfPred_isolated_left_within (s := S n)).mono fun x bad => ?_
  obtain ⟨n, m⟩ := not_forall.1 fun h => bad (Metric.nhds_basis_ball_inv_nat_succ.tendsto_right_iff.2 fun n _ => h n)
  have near := Metric.tendsto_nhds.1 (left x) (1 / (n + 1) / 2) (by positivity)
  refine Set.mem_iUnion.2 ⟨n, m, ?_⟩
  rw [Set.inter_comm, nhdsWithin_inter', inf_principal_eq_bot]
  filter_upwards [near, eventually_eventually_nhdsWithin.2 near, self_mem_nhdsWithin] with y a b lt k
  exact k ((isOpen_Iio.nhdsWithin_eq lt ▸ b).mono fun z c => by linarith [dist_triangle_right (f z) (f y) (f x)])

theorem isLat_of_injective {K V W : Type} [OpField K] [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup W] [Module Kᵐᵒᵖ W] {f : V →ₗ[Kᵐᵒᵖ] W} (inj : Function.Injective f)
    (sat : Saturated (⊥ : Submodule Kᵐᵒᵖ W)) (fg : f.range.FG) : IsLat K V :=
  have := sat.isLat_of_fg fg
  { toFinite := .equiv (LinearEquiv.ofInjective f inj).symm, toProjective := .of_equiv (LinearEquiv.ofInjective f inj).symm }

open Transport.Frame (point toPoints small) in
open GenericFibreTheory.Rational in
theorem saturated_points {K : Type} [OpField K] (X) : Saturated (⊥ : Submodule Kᵐᵒᵖ ((Transport.Frame.points Kᵐᵒᵖ).obj X)) := by
  suffices ∀ v : (Transport.Frame.points Kᵐᵒᵖ).obj X, Rk (Kᵐᵒᵖ ∙ v) ⊥ = 0 → v = 0 from fun U z v m => this v (Rk.span_eq_zero.1 (U.span_eq.symm ▸ z) v m)
  intro v null
  have zero : (toQuot _).map (point v) = 0 := (ObjectProperty.SerreClassLocalization.map_eq_zero_iff (toQuot _) (BigLength.null _) _).2 <|
    (imageLength_of_epi (Abelian.factorThruImage (point v))).symm.trans ((imageLength_comp_mono _ (Abelian.image.ι _)).symm.trans (by
      rw [Abelian.image.fac]; exact (Rk.top_bot_subtype _).trans (by rwa [ModuleCat.hom_ofHom, LinearMap.range_toSpanSingleton])))
  obtain ⟨φ, rfl⟩ := (small X).surjective v
  obtain ⟨Z, f, s, _, e⟩ := exists_fraction φ
  have k : f ≫ (toPoints _).app Z = point (M := (Transport.Frame.points _).obj X) (small X φ) ≫ (Transport.Frame.points _).map ((toQuot _).map s) := by
    refine ModuleCat.hom_ext (LinearMap.ext_ring (congrArg (small _) ?_))
    change (toQuot _).map (point (f 1)) = (small X).symm ((1 : Kᵐᵒᵖ) • small X φ) ≫ (toQuot _).map s
    rw [one_smul, LinearEquiv.symm_apply_apply, e]; congr 1; ext; simp
  replace k := congrArg (toQuot _).map k
  rw [Functor.map_comp, Functor.map_comp, zero, Limits.zero_comp] at k
  exact (small X).map_eq_zero_iff.2 (Limits.zero_of_comp_mono ((toQuot _).map s) (e.trans (Limits.zero_of_comp_mono _ k)))

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M N : Y.Mod H} {E : Y.Cx H} {a b c p v : Deg H} {K ε δ : ℝ} {s : Y.Ring}
local notation "𝐡" => Tests.Space.polar H

theorem exists_part {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring R] (N : GrMod 𝒜 (ModuleCat.{0} R))
    (U : ∀ a, Submodule R (N.obj a)) (h : ∀ ⦃a b x⦄, x ∈ 𝒜 (b - a) → ∀ v ∈ U a, N.act a b x v ∈ U b) :
    ∃ (M : _) (i : M ⟶ N), (∀ a, Function.Injective (i.app a).hom) ∧ ∀ a, (i.app a).hom.range = U a :=
  ⟨.mk' (fun a => .of R (U a)) (fun a b x m => ModuleCat.ofHom ((N.act a b x).hom.restrict (h m))) (fun _ _ _ _ _ _ => by ext; simp)
    (fun _ _ => by ext; simp) fun a b c x y m _ _ => by ext v; first | exact congr($(N.act_comp m c y) v.1).symm | exact congr($(N.act_comp m c y) v.1),
    GrMod.homMk (fun _ => ModuleCat.ofHom (Submodule.subtype _)) fun _ _ _ m => by rw [GrMod.mk'_act m]; rfl, fun _ => Subtype.val_injective, fun _ => Submodule.range_subtype _⟩

theorem one_mem (big : X.IsBig H) (pos : 0 ≤ δ) (e : b - a = δ • 𝐡 := by module) : 1 ∈ Y.all.sec ↑(b - a) := e ▸ Y.all.one (smul_nonneg pos big.nonneg)

theorem mul_comp (m : s ∈ Y.all.sec ↑(b - a)) {t} (n : t ∈ Y.all.sec ↑(c - b)) : (mul M b c t).hom ∘ₗ (mul M a b s).hom = (mul M a c (t * s)).hom := LinearMap.ext (mul_mul m n)

variable (M) in
def early (a : Deg H) := Rk.closure (⨆ δ : Set.Ioi (0 : ℝ), (mul M (a - δ.1 • 𝐡) a 1).hom.range)

theorem le_early (pos : 0 < δ) (e : b = a - δ • 𝐡 := by module) : (mul M b a 1).hom.range ≤ early M a := 
  e ▸ (le_iSup (fun δ : Set.Ioi (0 : ℝ) => (mul M (a - δ.1 • 𝐡) a 1).hom.range) ⟨δ, pos⟩).trans (Rk.le_closure _)

theorem early_keeps (big : X.IsBig H) (m : s ∈ Y.all.sec ↑(b - a)) : early M a ≤ (early M b).comap (mul M a b s).hom := by
  rw [early, early, ← Rk.closure_comap]
  refine Rk.closure_mono (iSup_le fun δ _ ⟨v, e⟩ => Submodule.mem_iSup_of_mem δ ⟨mul M _ _ s v, ?_⟩)
  have n : s ∈ Y.all.sec ↑(b - δ.1 • 𝐡 - (a - δ.1 • 𝐡)) := by rwa [sub_sub_sub_cancel_right]
  exact e ▸ (mul_mul n (one_mem big δ.2.le) v).trans (.trans (by rw [one_mul, mul_one]) (mul_mul (one_mem big δ.2.le) m v).symm)

theorem early_le (big : X.IsBig H) {r} (l : r < Rk (early M a) ⊥) : ∀ᶠ θ : ℝ in 𝓝[>] 0, r < Rk (early M (a - θ • 𝐡)) ⊥ := by
  have via {θ δ : ℝ} (p : 0 ≤ θ) (l : θ ≤ δ) : (mul M (a - δ • 𝐡) a 1).hom.range = (mul M (a - δ • 𝐡) (a - θ • 𝐡) 1).hom.range.map (mul M _ a 1).hom := by
    rw [← LinearMap.range_comp, mul_comp (one_mem big (sub_nonneg.2 l)) (one_mem big p), mul_one]
  rw [early, Rk.closure_left, Rk.iSup_left (Antitone.directed_le fun (θ δ : Set.Ioi (0 : ℝ)) l => (via θ.2.le l).trans_le LinearMap.map_le_range), lt_iSup_iff] at l
  obtain ⟨δ, l⟩ := l
  filter_upwards [Ioo_mem_nhdsGT δ.2] with θ m
  grw [via m.1.le m.2.le, Rk.map_bot, Rk.anti_right bot_le, Rk.mono_left (le_early (sub_pos.2 m.2))] at l; exact l

theorem dim_rowsOf (a) : dim (rowsOf E) a = RamanujanBound.len ((Language.Thick.coh 0 E).obj a) := by rw [dim, Transport.Frame.length_gradedPoints_obj, ENNReal.toReal_ofReal (RamanujanBound.len_nonneg _)]

theorem loss_rowsOf (nef : p ∈ (Y.all.rich H).nef) (dom : Dom (Y.all.rich H) (K • p) a) (m : s ∈ Y.all.sec v) (u : IsUnit s) (e : a + v = b := by module) :
    loss (rowsOf E) a b s ≤ cost d K * Transport.thin (Transport.injective Y H) p v E := by
  have := Transport.cost_twist_constant_pos d K
  grw [← Transport.loss_le_thin (U := Transport.injective Y H) ⟨v, s, m, u, rfl⟩ (of_mem ..), ← Transport.cost_lossAt_le_const_mul_loss nef dom,
    ← le_hasSum (Transport.hasSum_lossAt ..) 0 fun _ _ => isoError_nonneg _, ← e, loss_eq (Transport.Frame.finite_rowsOf E _) (Transport.Frame.finite_rowsOf E _), isoError_eq]
  have rank a b s : Rk ((rowsOf E).act a b s).hom.range ⊥ = .ofReal (RamanujanBound.rank ((Language.Thick.coh 0 E).act a b s)) :=
    (Rk.top_bot_subtype _).symm.trans (Transport.Frame.erank_gradedPoints_act (Language.Thick.coh 0 E) a b s)
  rw [dim_rowsOf, dim_rowsOf, reach, rank, ENNReal.toReal_ofReal (RamanujanBound.rank_nonneg _), add_sub_cancel_left]

theorem eventually_loss (thick : Transport.IsThick E) (a : Deg H) (pos : 0 < ε) : ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ s ∈ Y.all.sec ↑(θ • 𝐡), IsUnit s →
    loss (rowsOf E) a (a + θ • 𝐡) s ≤ ε ∧ loss (rowsOf E) (a - θ • 𝐡) a s ≤ ε := by
  obtain ⟨n, x, y⟩ := ((Tests.Space.eventually_convex a).and (Tests.Space.eventually_convex (-a))).exists
  have dom : Covers.In n 𝐡 a := ⟨(Covers.Cvx.of x).congr, (Covers.Cvx.of y).congr⟩
  filter_upwards [(Tendsto.const_mul (cost d (n + 1)) thick).eventually_le_const (u := ε) (by simpa), Icc_mem_nhdsGT one_pos] with θ l k s m u
  exact ⟨(loss_rowsOf H.2 (dom.mono .polar (by simp)) m u).trans l,
    (loss_rowsOf H.2 ((dom.add (Covers.In.of (K := 1) (Covers.Cvx.polar.smul k.1) (Covers.Cvx.polar.smul (sub_nonneg.2 k.2)).congr).neg).congr (b := a - θ • 𝐡)) m u).trans l⟩

theorem finite_of_injective {i : M ⟶ N} (inj : Function.Injective (i.app a).hom) : elen (M.obj a) ≤ elen (N.obj a) :=
  (Rk.map_eq inj ⊤ ⊥).ge.trans (Rk.mono le_top bot_le)

theorem kernels_of_loss {i : M ⟶ rowsOf E} (inj : Function.Injective (i.app a).hom) (h : ∀ s ∈ Y.all.sec v, IsUnit s → loss (rowsOf E) a b s ≤ ε) (e : a + v = b := by module) :
    Kernels M a v ε := fun s m u => by
  have fin := Transport.Frame.finite_rowsOf E a
  rw [← sub_le_iff_le_add', ← ker_eq (ne_top_of_le_ne_top fin (finite_of_injective inj)), e]
  refine (ENNReal.toReal_mono (Rk_row_ne_top fin _ _) ?_).trans ((le_add_of_nonneg_right ENNReal.toReal_nonneg).trans (h s m u))
  exact (Rk.map_eq inj ..).ge.trans (Rk.mono (Submodule.map_le_iff_le_comap.2 fun x k => (map_mul_apply i ..).symm.trans ((congrArg _ k).trans (map_zero _))) bot_le)

structure IsThickPlainSubmodule (i : M ⟶ rowsOf E) : Prop where
  injective (a : Deg H) : Function.Injective (i.app a).hom
  plain : IsPlain M
  thick : AreUniformlyThick tripleUltrafilter.1 fun _ => M

theorem exists_isThickPlainSubmodule (big : X.IsBig H) (thick : Transport.IsThick E) (u : M ⟶ rowsOf E) (plain : IsPlain M) : ∃ (N : _) (i : N ⟶ rowsOf E), IsThickPlainSubmodule i ∧
    ∀ a r, (∀ᶠ δ : ℝ in 𝓝[>] 0, Rk ⊤ (u.app (a - δ • 𝐡)).hom.range ≤ r) → Rk ⊤ (i.app a).hom.range ≤ r := by
  obtain ⟨I, e, j, rfl, onto, inj⟩ : ∃ (I : _) (e : M ⟶ I) (j : _), e ≫ j = u ∧ (∀ a, (e.app a).hom.range = ⊤) ∧ ∀ a, Function.Injective (j.app a).hom :=
    ⟨_, _, _, Abelian.image.fac u, fun a => ModuleCat.range_eq_top_of_epi ((GrMod.eval _ _ a).map (Abelian.factorThruImage u)),
      fun a => (ModuleCat.mono_iff_injective ((GrMod.eval _ _ a).map (Abelian.image.ι u))).1 inferInstance⟩
  obtain ⟨N, i, into, range⟩ := exists_part I (early I) fun _ _ _ m => let ⟨_, k, e⟩ := exists_of m; e ▸ early_keeps big k
  have injective a : Function.Injective ((i ≫ j).app a).hom := (inj a).comp (into a)
  have new : IsPlain N := ⟨fun a => by
      refine isLat_of_injective (into a) (LinearMap.ker_eq_bot.2 (inj a) ▸ (saturated_points _).comap (j.app a).hom) ?_
      rw [range, ← top_inf_eq (early I a), ← onto, LinearMap.range_eq_map]; exact Saturated.fg_inf (Rk.closed_closure _) ((plain.space a).fg_top.map _),
    fun a => ((plain.isOver a).quot e (by simp [onto])).sub i (by simp [LinearMap.ker_eq_bot.2 (into a)])⟩
  have fin a : elen (N.obj a) ≠ ∞ := (new.isOver a).finite
  refine ⟨N, i ≫ j, ⟨injective, new, fun a ε pos => ?_⟩, fun a r small => ENNReal.le_of_forall_pos_le_add fun ε pos _ => ?_⟩
  · have size a : Rk (early I a) ⊥ = .ofReal (dim N a) := by
      rw [← range, LinearMap.range_eq_map, ← Submodule.map_bot (i.app a).hom, Rk.map_eq (into a)]; exact (ENNReal.ofReal_toReal (fin a)).symm
    obtain ⟨η, p, small⟩ := exists_pos_mul_lt pos (5 + 2 * dim N a)
    have left : ∀ᶠ θ : ℝ in 𝓝[>] 0, dim N a - η ≤ dim N (a - θ • 𝐡) := (le_or_gt (dim N a) η).elim (fun l => .of_forall fun _ => (sub_nonpos.2 l).trans dim_nonneg) fun l =>
      (early_le (r := .ofReal (dim N a - η)) big (size a ▸ (ENNReal.ofReal_lt_ofReal_iff (p.trans l)).2 (by linarith))).mono fun _ k =>
        (ENNReal.ofReal_le_ofReal_iff dim_nonneg).1 (k.le.trans (size _).le)
    obtain ⟨δ, q, k⟩ := (nhdsGT_basis_Ioc (0 : ℝ)).eventually_iff.1 ((left.and (eventually_loss thick a p)).and (Ioc_mem_nhdsGT (lt_min p one_pos)))
    refine ⟨δ, q, .of_forall fun _ θ m s mem large => ?_⟩
    obtain ⟨⟨⟨left, thin⟩, -⟩, x, y⟩ := And.intro (k m) (le_min_iff.1 (k ⟨q, le_rfl⟩).2.2)
    have ker : Kernels N (a - θ • 𝐡) (θ • 𝐡) η := kernels_of_loss (injective _) fun s m u => (thin s m u).2
    obtain ⟨one, rank⟩ := And.intro (ker 1 (Y.all.one (smul_nonneg m.1.le big.nonneg)) isUnit_one) (ker.le (new.isOver _) (big.smul m.1).1 mem)
    rw [sub_add_cancel] at one rank
    grw [reach_le_right (fin a)] at one
    rw [loss_eq (fin _) (fin _)]
    have := dim_nonneg (M := N) (a := a); have z := dim_nonneg (M := N) (a := a - θ • 𝐡)
    nlinarith [mul_le_mul_of_nonneg_left large z, mul_le_mul_of_nonneg_left one q.le]
  obtain ⟨δ, ⟨l, thin⟩, q⟩ := ((small.and (eventually_loss thick a (NNReal.coe_pos.2 pos))).and self_mem_nhdsWithin).exists
  have top := (le_add_of_nonneg_left ENNReal.toReal_nonneg).trans (thin 1 (Y.all.one (smul_nonneg (le_of_lt q) big.nonneg)) isUnit_one).2
  replace top := (ENNReal.toReal_le_toReal (Rk_row_ne_top (Transport.Frame.finite_rowsOf E _) _ _) (ENNReal.coe_ne_top (r := ε))).1 top
  refine (Rk.anti_right ?_).trans (((Rk.top_map_le _ _).trans (add_le_add top l)).trans (add_comm ..).le)
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  obtain ⟨w, k⟩ := (range a).ge (le_early (b := a - δ • 𝐡) q rfl ⟨e.app _ v, rfl⟩)
  exact ⟨w, (congrArg (j.app a) k).trans (map_mul_apply j ..)⟩

theorem IsThickPlainSubmodule.countable {i : M ⟶ rowsOf E} (h : IsThickPlainSubmodule i) (big : X.IsBig H) (thick : Transport.IsThick E) (a) : {x : ℝ | ¬IsSteady M (a + x • 𝐡)}.Countable := by
  have fin a : elen (M.obj a) ≠ ∞ := (h.plain.isOver a).finite
  refine (countable_jumps (f := fun x => dim M (a + x • 𝐡)) fun x => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε pos => ?_).mono fun x => mt fun c =>
    ⟨h.plain, fun a ε pos => (eventually_loss thick a pos).mono fun _ k => kernels_of_loss (h.injective a) fun s m u => (k s m u).1, ?_⟩
  · obtain ⟨δ, p, k⟩ := h.thick (a + x • 𝐡) ε pos
    filter_upwards [Ioo_mem_nhdsLT (sub_lt_self x p)] with y m
    have l := k.exists.choose_spec (x - y) ⟨by linarith [m.2], by linarith [m.1]⟩ 1 (Y.all.one (smul_nonneg (sub_nonneg.2 m.2.le) big.nonneg)) (by simpa using p.le)
    rw [show a + x • 𝐡 - (x - y) • 𝐡 = a + y • 𝐡 by module, loss_eq (fin _) (fin _)] at l
    refine Metric.mem_closedBall.2 ((Real.dist_eq ..).trans_le ?_)
    exact abs_le.2 ⟨by linarith [reach_le_left (b := a + x • 𝐡) (s := 1) (fin (a + y • 𝐡))], by linarith [reach_le_right (a := a + y • 𝐡) (s := 1) (fin (a + x • 𝐡))]⟩
  simpa only [Function.comp_def, add_smul, add_assoc] using (c.tendsto.comp ((continuous_const_add x).tendsto' 0 x (add_zero x))).mono_left nhdsWithin_le_nhds

end FormsAsCovers.Summit.Robustness.RegularPairs
