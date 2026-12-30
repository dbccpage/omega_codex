import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Axioms
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Holder.LipschitzBumps
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Holder.Generation
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Holder.IdealVolume
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Comparison.Main
import Gln.GaussianModel.RankTwo.Multipliers.Balls.Centre
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.Limits

noncomputable section
namespace SteinbergRankThree.Descent.Tower.Holder
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Filter Topology Hodge Hodge.Variety
open RankTwoForms (Fun SubsystemClass subsystemClassMk)

variable {G : HaarGroup} {B : Base G} (R : B.Ruling) {T L : Frame B.Ω G B.P} {α γ ψ ζ : Profile G} {X Y D : B.Ω.Sub Unit} {β : ℝ}

abbrev moving : RankTwoForms.Ground := R.ground.upow (hyperfilter ℕ)

def lift : PartialFieldEmb B.v.field (Fun (moving R).k) := (Fun.map (Fun.const B.k)).compPartialFieldEmb R.emb

def value : PartialFieldEmb B.v.field (Fun (moving R).k) := (Fun.const (Fun B.k)).compPartialFieldEmb R.emb

theorem const_value (X : B.Ω.Sub Unit) : (moving R).S.V.const (value R X) := (moving R).S.const_eq.ge (SitedFieldEmbedding.range_self _ _)

theorem value_const (c : B.v.const X) : value R X = lift R X := by
  obtain ⟨X, -, rfl⟩ := B.const_eq.le c
  change Fun.const _ (R.emb (B.const X)) = Fun.map _ (R.emb (B.const X))
  rw [R.emb_const]; simp

theorem const_emb {ι : Type} [Finite ι] {X : B.Ω.Sub ι} (c : B.v.const X) : R.surf.V.const (R.emb X) := by
  obtain ⟨X, -, rfl⟩ := B.const_eq.le c
  exact R.surf.const_eq.ge ⟨X, trivial, (R.emb_const X).symm⟩

theorem field_of_completes (m : T ∈ B.v.frames) : B.v.Completes T ψ Y → B.v.field Y
  | ⟨_, q, _, e⟩ => e ▸ Class.sup _ (B.v.field_K m ψ) (B.v.const_le q)

theorem finite_pad (m : T ∈ B.v.frames) (f : B.S.Fits T ψ) (z : ψ ≠ 0) : B.V.Finite (B.v.pad T ψ) :=
  Surface.Var.Stage.Fits.finite ⟨m, f, Level.bot_fixes, z⟩

theorem subsheaf (m : T ∈ B.v.frames) (f : B.S.Fits T ψ) (z : ψ ≠ 0) (h : B.v.Completes T ψ Y) : R.surf.V.Subsheaf (R.emb Y) := by
  obtain ⟨Q, q, -, rfl⟩ := h
  rw [R.emb.map_sup (B.v.field_K m ψ) (B.v.const_le q)]
  exact Class.sup _ ⟨R.field_iff.2 ⟨_, B.v.field_K m ψ, rfl⟩, fun i => inf_eq_right.2 (T.K_le B.v.pt ψ) ▸ R.bdl i (finite_pad m f z)⟩
    (RankTwoForms.Surf.subsheaf_const (const_emb R q))

def ideal (L : Frame B.Ω G B.P) (γ α : Profile G) : SubsystemClass (Fun (moving R).k) := subsystemClassMk (value R (L.K B.v.pt γ)) (lift R L.space) (lift R (L.K B.v.pt α))

variable (l : L ∈ B.v.frames)
include l

theorem Shrinks.thin_inside (h : Shrinks B.v L γ β Y X D) (y : B.v.field Y) :
    ∀ᶠ α in Maass.thin G, Inside (moving R) β (R.ground.centre.vanishing (sys ⊤ (R.emb Y))) (ideal R L γ α) := by
  obtain ⟨T, m, ψ, f, z, c⟩ := h.kernel
  have x := field_of_completes m c
  have k := B.v.field_K l
  have n := B.v.const_le (B.v.const_space l)
  have d := B.v.const_le h.const
  refine h.thin.mono fun α le => ⟨L.sitesᶜ, value R Y, ⊤, lift R Y, lift R X, _, _, _, value R D, ⟨?_, rfl⟩, ?_,
    ⟨(R.ground.diag _).change.subsheaf (subsheaf R m f z c), (lift R).mono y x h.le, ?_⟩, const_value R _, ?_, ?_⟩
  · rw [R.ground.centre.vanishing_sys (Class.top _) (R.field_iff.2 ⟨_, y, rfl⟩)]
    simp only [top_inf_eq, (Fun.map _).map_top]; rfl
  · rw [compl_compl]
    exact ⟨(value R).toPPoint.on y h.on_left, Class.top _, (lift R).toPPoint.on y h.on_left, (lift R).toPPoint.on x h.on_right,
      (value R).toPPoint.on (k _) (L.on_K ..), (lift R).toPPoint.on n L.on_space, (lift R).toPPoint.on (k _) (L.on_K ..)⟩
  · rw [← (lift R).map_top, (lift R).exc_apply_apply (Class.top _) x, (lift R).exc_apply_apply (Class.top _) y]; exact h.share
  · rw [value_const R h.const, ← (lift R).map_sup x (k _)]; exact (lift R).mono d (Class.sup _ x (k _)) le
  · rw [top_inf_eq, ← value_const R (B.v.const_space l), ← (value R).map_inf y n, ← (value R).map_sup (k _) d]
    exact (value R).mono (Class.inf _ y n) (Class.sup _ (k _) d) h.inside

theorem area_le_excess_ideal (g : B.S.Fits L γ) (a : B.S.Fits L α) {x y} (h : L.space ≤ L.K x γ ⊔ L.K y α) :
    L.unit * α.area ≤ exc (value R (L.K B.v.pt γ)) (lift R (L.K B.v.pt α)) := le_of_forall_sub_le fun ε e => by
  have ex (ψ n) : ∃ Y, B.const Y = L.K (R.point n) ψ := (B.const_eq.le ((R.fixes n).rational L l ψ)).imp fun _ h => h.2
  choose Y eq using ex
  change _ ≤ exc (Fun.const _ (R.emb _)) (Fun.map _ (R.emb _))
  rw [R.emb_K l (eq γ), R.emb_K l (eq α), show Fun.map (Fun.const B.k) (ulim _ (Y α)) = ulim _ fun n => Fun.const B.k (Y α n) by simp, ← ulim_const_eq_ultrapowerDiagonal]
  have t := R.tendsto.mono_left Nat.hyperfilter_le_atTop
  refine ge_of_tendsto (tendsto_exc_ultralimit ..) ((t.eventually (generic_two_cells g a h e)).mono fun m h => ?_)
  rw [← ulim_const_eq_ultrapowerDiagonal]
  exact ge_of_tendsto (tendsto_exc_ultralimit ..) ((t.eventually h).mono fun n h => by simpa only [← eq, Emb.excess_hom_eq] using h)

theorem thin_ideal (fit : B.S.Fits L ζ) (p : 0 < ζ 1) {x y} (two : L.space ≤ L.K x ζ ⊔ L.K y ζ) : ∃ C : ℕ, ∀ γ ≤ ζ, γ ≠ 0 → ∀ᶠ α in thin G,
    letI I := ideal R L γ α; letI S := (moving R).S
    S.Ideal I ∧ ‖S.cls I.whole‖ ≤ C ∧ RankTwoForms.Surf.dot (S.cls I.sub) (S.cls I.sub) + γ.area / 6400 ≤ RankTwoForms.Surf.dot (S.cls I.whole) (S.cls I.whole) := by
  let E := B.self.upow (hyperfilter ℕ)
  let f : B.self.Hom E := B.self.diag _
  obtain ⟨σ, σc, σf⟩ : ∃ σ : Same E.V (moving R), (∀ X : B.Ω.Sub Unit, σ.emb (E.const (R.emb X)) = value R X) ∧
      ∀ X : B.Ω.Sub Unit, B.v.field X → σ.emb (f.fn.emb X) = lift R X :=
    (R.exists_same (B := B.self) f (R.ground.diag _).change).imp fun _ h => ⟨fun _ => h.1 .., h.2 _⟩
  obtain ⟨C, lt⟩ := exists_nat_gt ‖σ.cl (f.cl (L.width • B.H))‖
  have t : Tendsto (fun α => B.V.cls (B.v.pad L α)) (thin G) (𝓝 (L.width • B.H)) := Level.thin_bot (G := G) ▸ B.v.tower.tendsto_pad l
  refine ⟨C, fun γ le g0 => ?_⟩
  have k := B.v.field_K l
  have n := B.v.const_space l
  let z : PartialFieldEmb B.v.field E.Ω := E.const.compPartialFieldEmb R.emb
  have zc (X : B.Ω.Sub Unit) : E.v.const (z X) := E.const_eq.ge (SitedFieldEmbedding.range_self _ _)
  have agree (X : B.Ω.Sub Unit) (c : B.v.const X) : z X = f.fn.emb X := by
    obtain ⟨X, -, rfl⟩ := B.const_eq.le c
    exact (congrArg (E.const ·) (R.emb_const X)).trans (f.fn_const X).symm
  have under : ∀ᶠ α in thin G, α ≤ ζ := eventually_thin.2 ⟨_, (ζ.continuous.tendsto 1).eventually_const_le (half_lt_self p), _, half_pos p,
    fun α _ s h => le_def.2 fun g => (eq_or_ne (α g) 0).elim (fun e => e ▸ ζ.nonneg g) fun e => (h g).trans (s e)⟩
  filter_upwards [under, thin_ne_zero, volume_cell_le f.fn z agree l (fit.mono le) g0,
    (((σ.cl.continuous.comp f.cl.continuous).norm.tendsto _).comp t).eventually_le_const lt,
    (((continuous_id.hodgeDot continuous_id).tendsto _).comp t).eventually_const_le (u := L.width ^ 2 - γ.area / 6400) (by simp [sq, area_pos.2 g0])]
    with α under a0 vol norm big
  have a := fit.mono under
  have fin := finite_pad l a a0
  have pad : f.sys (B.v.pad L α) = sys (f.fn.emb L.space) (f.fn.emb (L.K B.v.pt α)) := Sys.map_sys _ (B.v.const_le n) (k _)
  have sub : value R (L.K B.v.pt γ) ≤ lift R L.space := value_const R n ▸ (value R).mono (k _) (B.v.const_le n) (L.K_le ..)
  have all : exc (lift R L.space) (lift R (L.K B.v.pt α)) = L.unit * α.area := ((lift R).exc_apply_apply (B.v.const_le n) (k _)).trans (B.S.exc_K a _)
  have part := ((excess_mono₃ sub le_rfl).trans all.le).antisymm (area_le_excess_ideal R l (fit.mono le) a (two.trans (sup_le_sup (L.K_anti x le) (L.K_anti y under))))
  have pos := mul_pos L.unit_pos (area_pos.2 a0)
  have rank : (cell f.fn z L γ α).rank = L.unit * α.area := by
    rw [← part, ← σc, ← σf _ (k _), cell, Sys.rank_sys]; exact (σ.emb.exc_apply_apply (E.v.const_le (zc _)) (f.fn.field (k _))).symm
  have fin' : E.V.Finite (cell f.fn z L γ α) := (pad ▸ f.finite fin).sub (zc _) (agree _ n ▸ z.mono (k _) (B.v.const_le n) (L.K_le ..))
    (pos.trans_eq (rank.symm.trans (Sys.rank_sys ..)))
  have whole : (ideal R L γ α).whole = (f.sys (B.v.pad L α)).map σ.emb.toPPoint := by
    rw [ideal, SubsystemClass.whole_subsystemClassMk, pad, ← σf _ (k _), ← σf _ (B.v.const_le n)]
    exact (Sys.map_sys σ.emb.toPPoint (f.fn.field (B.v.const_le n)) (f.fn.field (k _))).symm
  have piece : (ideal R L γ α).sub = (cell f.fn z L γ α).map σ.emb.toPPoint := by
    rw [ideal, SubsystemClass.sub_subsystemClassMk, ← σf _ (k _), ← σc]
    exact (Sys.map_sys σ.emb.toPPoint (E.v.const_le (zc _)) (f.fn.field (k _))).symm
  have fixed : (moving R).S.Fixed (ideal R L γ α).whole := whole ▸ (σ.fixed (f.finite fin).over).2 (f.finite fin)
  refine ⟨⟨⟨RankTwoForms.SubsystemClass.over_subsystemClassMk.2 ⟨const_value R _, sub, Sys.over_sys.1 (by simpa only [ideal, SubsystemClass.whole_subsystemClassMk] using fixed.isOver)⟩, fixed⟩,
    by rw [ideal, SubsystemClass.share_subsys, all, part, div_self pos.ne']⟩, ?_⟩
  rw [whole, piece, ← σ.cl_cls fin', ← σ.cl_cls (f.finite fin), ← f.cl_cls fin, σ.dot_cl, σ.dot_cl, f.dot_cl]
  exact ⟨norm, le_trans (by linarith [show E.V.cls _ ⬝ E.V.cls _ ≤ _ from vol fin' rank]) big⟩

omit l

theorem holder (M : Members R.ground) (h : ∀ m, ∃ Y, B.v.Member Y ∧ M.member m = R.emb Y) : M.Holder := fun s => by
  choose Y y eq using h
  obtain ⟨ζ, one, small, -⟩ := exists_profile_nhds B.S.nhd_mem
  replace small := closure_minimal small B.S.compact_nhd.isClosed
  have p : 0 < ζ 1 := one_pos.trans_eq one.self_of_nhds.symm
  obtain ⟨L, l, fit, ⟨_, _, two⟩, C, h⟩ := (B.v.fresh_mem.and ((B.v.fresh_fits small).and ((fresh_two_cells B.v small).and
    (fresh_shrinks B.v (fun m : s => y m) small p)))).exists
  obtain ⟨C', k⟩ := thin_ideal R l fit p two
  refine ⟨C + 1 + C', ?_⟩
  filter_upwards [h, Ioo_mem_nhdsGT (show (0 : ℝ) < 6400⁻¹ by simp)] with β ⟨γ, le, big, h⟩ ⟨b, lt⟩
  choose _ _ h using h
  obtain ⟨α, ⟨i, norm, vol⟩, inside⟩ := ((k γ le (area_pos.1 ((pow_pos b C).trans_le big))).and (eventually_all.2 fun m =>
    (h m).thin_inside R l (let ⟨_, t, _, c⟩ := y m; field_of_completes t c.2.2.2))).exists
  refine ⟨_, i, norm.trans (Nat.cast_le.2 le_add_self), le_trans (add_le_add le_rfl ?_) vol, fun m n => eq m ▸ inside ⟨m, n⟩⟩
  grw [pow_le_pow_of_le_one b.le (by linarith) (le_self_add : C + 1 ≤ C + 1 + C'), pow_succ]
  exact mul_le_mul big lt.le b.le γ.area_nonneg

end Holder

open Holder GaussianFoundations.Galois in
theorem exists_members {G : Maass.HaarGroup} [HasBumps G] {B : Base G} (R : B.Ruling) {t : Set (B.Ω.Sub Unit)} (c : t.Countable) (h : ∀ Y ∈ t, B.v.Member Y) :
    ∃ M : Members R.ground, M.Holder ∧ B.v.Ample {Y | ∃ m, M.member m = R.emb Y} ∧ ∀ Y ∈ t, ∃ m, M.member m = R.emb Y := by
  obtain ⟨s, k, mem, ample, gen⟩ := exists_ample B.v
  obtain ⟨Y, range⟩ := (k.union c).exists_eq_range <| by
    obtain ⟨_, -, -, -, h⟩ := ample _ Filter.univ_mem
    obtain ⟨w, lt⟩ := exists_rat_gt B.S.bound
    obtain ⟨_, -, -, Y, y, -⟩ := h 1 w one_pos (by simpa using lt.le)
    exact ⟨Y, .inl y⟩
  have y (m) : B.v.Member (Y m) := (range.ge ⟨m, rfl⟩).elim (mem _) (h _)
  have has {X} (x : X ∈ s ∪ t) : ∃ m, R.emb (Y m) = R.emb X := (range.le x).imp fun _ e => congrArg (R.emb ·) e
  refine ⟨⟨fun m => R.emb (Y m), fun m => let ⟨_, m, _, f, z, _, c⟩ := y m; subsheaf R m f z c, fun m top => ?_, fun {F} c all => ?_⟩,
    holder R _ fun m => ⟨_, y m, rfl⟩, fun V v => ?_, fun _ x => has (.inr x)⟩
  · obtain ⟨T, t, ψ, f, z, -, c⟩ := y m
    have le : ⊤ ≤ Y m := GaussianFoundations.excess_eq_zero₂.1 (by rw [← R.emb.exc_apply_apply B.v.field.top (field_of_completes t c), top]; simp)
    obtain ⟨Q, -, compl, e⟩ := c
    have : (T.K B.v.pt ψ ⊔ Q) ⊓ T.space = T.K B.v.pt ψ := by rw [sup_inf_assoc_of_le _ (T.K_le ..), compl.symm.inf_eq_bot, sup_bot_eq]
    exact (mul_pos T.unit_pos (Maass.Divisor.area_pos.2 z)).ne' (by rw [← B.S.exc_K f B.v.pt, ← this, e, top_unique le]; simp)
  · intro _ _ _ f
    obtain ⟨X, x, rfl⟩ := R.field_iff.1 f
    refine (R.emb.preimage_apply.1 (gen (R.emb.preimage F) (fun _ _ _ k => R.emb.preimage_apply.2 ⟨B.v.const_le k, c (const_emb R k)⟩) (fun X x => ?_) x)).2
    obtain ⟨m, e⟩ := has (.inl x)
    obtain ⟨_, t, _, c⟩ := mem X x
    exact R.emb.preimage_apply.2 ⟨field_of_completes t c.2.2.2, e ▸ all m⟩
  · obtain ⟨ψ, a, b, c, h⟩ := ample V v
    exact ⟨ψ, a, b, c, fun t w p l => let ⟨T, m, w, X, x, c⟩ := h t w p l; ⟨T, m, w, X, has (.inl x), c⟩⟩

end SteinbergRankThree.Descent.Tower
