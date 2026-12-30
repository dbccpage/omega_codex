import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.RankFunction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.PolynomialScalars
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.TestFunctionals.PreparedCopies

noncomputable section

namespace FormsAsCovers.Summit.Products.Lat

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Products.Union
open Tests.Filtration hiding gap
open Summit.Model (dim)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {e g w : Point} {E E' : Stage F}
  {I J : E.Part} {I' J' : E'.Part} {𝒟 : Family E} {𝒟' : Family E'} {π : E'.Endo 0} {η : ℝ} {c : Copy E E'} {τ : ι → Transport.Test H}

open Stage

theorem Stage.Part.IsTame.eventually_jump (h : I.IsTame g) (p : 0 < η) : ∀ᶠ N in large I, jump g N ≤ η ∧ gap g I (.principal N) ≤ η := by
  filter_upwards [eventually_mem I, eventually_excess_lt₂ g I p] with N m l
  obtain ⟨Z, n, le, tame⟩ := Union.frequently_iff.1 h N m
  rw [← Order.Ideal.principal_le_iff] at m
  refine ⟨jump_le ((eventually_lt_of_limsup_lt ?_ (isBounded_above g Z)).mono fun _ k => (Sub.size_mono _ le).trans k.le), by rw [gap, excess_eq_zero_of_le m]; linarith⟩
  linarith [tame.jump, jump.eq_1 g Z, excess_eq_size_sub_size_of_le m g, N.size_principal g, show Z.size g ≤ I.size g from le_value (Sub.size_mono g) n]

namespace Copy.IsCorner

variable (h : c.IsCorner π)
include h

theorem sits_map (g) (I' : E'.Part) : Sits g (π.map I') (π.map (π.map I')) :=
  le_of_tendsto' (tendsto_excess_large (tendsto_image ..) ((tendsto_image ..).comp (tendsto_image ..)) g) fun N => le_of_tendsto' (tendsto_excess₂ ..) fun n => by
    have p := F.convex_deg g n
    simp only [term_eq, Function.comp_apply, h.push p, ← Submodule.map_comp, ← c.comp p p, LinearMap.id_comp, relLength_eq_zero_of_le le_rfl, zero_div, le_refl]

theorem fault_le (x : F.Axis) (t g) (N : E'.Sub) : fault (E'.vertex x t) g (π.push N) ⊤ ≤ fault (E'.vertex x t) g (π.push N ⊔ N) ⊤ := by
  refine le_of_tendsto_of_tendsto' (tendsto_fault ..) (tendsto_fault ..) fun n => (le_add_of_nonneg_right (exactnessDefectAt_nonneg x t g ((π.push N ⊔ N) ⊓ π.pull ⊥) n)).trans ?_
  simp only [exactnessDefectAt_eq, Pi.bot_apply, GradedSubmodules.bot_apply, Submodule.pi_univ_bot, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (E'.pos n).le
  let S (N : E'.Sub) := Submodule.pi .univ fun T : Finset (Fin (x.r + 1)) => (N n).1 (F.deg (g + T.card • x.i.by t) n)
  have p g := F.convex_deg g n
  have idem g v := congr($(c.comp (n := n) (p g) (p g) .id .id) v)
  have ker g : (π.pull ⊥ n).1 (F.deg g n) = (c.lim n _ _ .id).ker := h.app (p g) ▸ Shifted.comap_apply _ (by simp [h.shift]) _
  have inf : S (π.push N) ⊓ S ((π.push N ⊔ N) ⊓ π.pull ⊥) = ⊥ := bot_unique fun v m => funext fun T => by
    obtain ⟨w, -, e⟩ := (h.push (p _) N).le (m.1 T trivial)
    exact e.symm.trans ((idem _ w).trans ((congrArg _ e).trans ((ker _).le (m.2 T trivial).2)))
  have sup : S (π.push N ⊔ N) = S (π.push N) ⊔ S ((π.push N ⊔ N) ⊓ π.pull ⊥) := le_antisymm (fun v m => by
    choose a q b r e using fun T => Submodule.mem_sup.1 (m T trivial)
    have k T := (h.push (p _) N).ge ⟨_, r T, rfl⟩
    exact Submodule.mem_sup.2 ⟨_, fun T _ => add_mem (q T) (k T), _, fun T _ => ⟨sub_mem (Submodule.mem_sup_right (r T)) (Submodule.mem_sup_left (k T)),
      (ker _).ge ((map_sub ..).trans (sub_eq_zero.2 (idem ..)))⟩, funext fun T => (add_add_sub_cancel ..).trans (e T)⟩)
    (sup_le (Submodule.pi_mono fun _ _ => le_sup_left) (Submodule.pi_mono fun _ _ => inf_le_left))
  have a := (excess_eq_sup_bot_sub_bot ..).symm.trans (relLength_eq_sub_inf (S (π.push N)) (S ((π.push N ⊔ N) ⊓ π.pull ⊥)))
  have b := relLength_sup_le₂ ((S (π.push N)).map (E'.koszul x t n _)) ((S ((π.push N ⊔ N) ⊓ π.pull ⊥)).map (E'.koszul x t n _)) ⊥
  rw [inf, ← sup, relLength_eq_zero_of_le le_rfl] at a
  rw [← Submodule.map_sup, ← sup] at b; linarith

theorem koszulLength_push_le [NeZero d] {N : E'.Sub} (p : g.Pos) (tame : ∀ o, N.IsTame (g + o)) : quotientIrregularity w g (π.push N) ≤ quotientIrregularity w g N + F.irregularityLipschitzConstantCost w * apart w g N (π.push N ⊔ N) := by
  have t o : (π.push N).IsTame (g + o) := add_zero (g + o) ▸ (tame o).push π (p.add o)
  refine le_trans ?_ ((Stage.irregularity_le_add_apart w g N (π.push N ⊔ N)).trans_eq (by simp only [fun o => ((t o).sup (tame o) (p.add o)).jump, Finset.sum_const_zero, add_zero]))
  exact add_le_add (Finset.sum_le_sum fun o _ => (t o).jump.trans_le (jump_nonneg ..)) (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => h.fault_le ..)

end Copy.IsCorner

theorem Stage.Approx.push {N} (a : Approx g I' N) (h : E'.plain.Def g I') (π : E'.Endo 0) (o) :
    (∀ k, (π.push (N k)).IsTame (g + o)) ∧ Tends (g + o) (π.push <| N ·) (π.map (span o I')) :=
  add_zero (g + o) ▸ ⟨fun k => (a.tame k o).push π (h.has.pos.add o), (a.tends o).map (a.tame · o) (h.tame.span h.has o) (h.has.pos.add o) π⟩

namespace Copy.Maps

variable [NeZero d] (m : c.Maps π 𝒟 𝒟') (prep : c.IsPrepared)
include m prep

section

variable {S : Setup F} [S.Fits 𝒟] [fits : S.Fits 𝒟'] (bounds : F.Bounds S.w τ S.A) (h : 𝒟.Def g I) (k : 𝒟'.Def g I') (t : c.Tracks g I I')
include bounds h k t

omit fits in
theorem under_test (one : 1 ≤ g .slow) :
    Under (fun k => |test τ S.w g (π.push (approx g I' k)) - test τ S.w g (approx g I k)|) (F.ruleNearThresholdCost S.w * S.A * (S.flawCostConstant * 𝒟.lack g I)) := fun ε p => by
  have z := mul_nonneg (F.ruleNearThresholdCost S.w).cast_nonneg bounds.nonneg
  obtain ⟨η, p, small⟩ := exists_pos_mul_lt p (7 * (F.ruleNearThresholdCost S.w * S.A))
  have a := approx_spec (m.fine.plain h)
  have b := (approx_spec (m.fine'.plain k)).push (m.fine'.plain k) π
  filter_upwards [S.under_koszulLength_of_definable h one a η p, (F.wideBox S.w).eventually_all.2 fun o _ => ((a.tends o).eventually_le_const p).and ((b o).2.eventually_le_const p)] with j f near
  refine (bounds.copy m.corner (δ := 6 * η) (fun o i => ⟨(b o).1 j, ?_⟩) prep (by positivity)).trans (by nlinarith)
  have zero {l} (z : S.w l = 0) : o l = 0 := let ⟨_, _, e⟩ := Frame.mem_grid.1 i l; by rw [← e, z, mul_zero]
  have tame {E : Stage F} {I} (h : E.plain.Def g I) : Part.IsTame (⨆ φ, (E.monomial (e := o) φ).endo.map I) (g + o) :=
    frequently_iSup (·.sup · (h.has.pos.add o)) fun _ => h.tame.map h.has _
  obtain ⟨⟨N, N'⟩, ⟨x, y⟩, holds⟩ := ((((tame (m.fine.plain h)).eventually_jump p).prod_mk ((tendsto_image ..).eventually
    (((tame (m.fine'.plain k)).map (h.has.pos.add o) π).eventually_jump p))).and_frequently (t.span o)).exists
  have u := (m.fine.plain h).gap_monomial (zero bounds.plain.1) (zero bounds.plain.2)
  have map {I J} (s : Sits (g + o) I J) : Sits (g + o + 0) (π.map I) (π.map J) := (Endo.endo_excess_map_eq_comap m.corner.shift ..).trans_le (s.mono le_rfl (π.gc.le_u_l J))
  have v := gap_eq_zero.2 ((gap_eq_zero.1 ((m.fine'.plain k).gap_monomial (zero bounds.plain.1) (zero bounds.plain.2))).imp map map)
  rw [add_zero] at y v
  refine ⟨N, N', holds, ?_⟩
  linarith [x.1, y.1, (gap_le_add ..).trans (add_le_add (near o i).1 ((gap_le_add ..).trans (add_le_add u.le x.2))),
    (gap_le_add ..).trans (add_le_add (near o i).2 ((gap_le_add ..).trans (add_le_add v.le y.2)))]

theorem test_sub (inside : Sits g I' (π.map I' ⊔ 𝒟'.bot)) :
    |S.test τ g I' - S.test τ g 𝒟'.bot - (S.test τ g I - S.test τ g 𝒟.bot)| ≤ (2 * F.cost S.w + F.ruleNearThresholdCost S.w) * S.A * S.flawCostConstant * 𝒟.lack g I := by
  have := bounds.nonneg; have := S.flawCostConstant_nonneg; have := 𝒟.kernel_nonneg g (Dir.one.by 1) I ⊤
  by_cases one : 1 ≤ g .slow; swap
  · simp only [Setup.test, one, ite_false, sub_self, abs_zero]; positivity
  have b := Family.Def.bot h.has
  have b' := Family.Def.bot k.has
  have x {I} (h : 𝒟'.Def g I) := approx_spec (m.fine'.plain h)
  have y {I} (h : 𝒟'.Def g I) := (x h).push (m.fine'.plain h) π
  have r {g} {I : E'.Part} : Sits g I I := .of_le le_rfl
  have low o : π.map (span o 𝒟'.bot) ≤ span o 𝒟'.bot := (π.map_span ..).trans_le (span_mono o (m.fine'.map_bot m.op_corner))
  have flaws {I} (h : 𝒟'.Def g I) (s : Sits g (π.map I) I) : Under (fun k => quotientIrregularity S.w g (π.push (approx g I k))) (S.flawCostConstant * 𝒟'.lack g I) :=
    ((S.under_koszulLength_of_definable h one (x h)).add ((Under.sum fun o _ => ((x h).tends o).under ((y h o).2.sup ((x h).tends o))).mul (F.irregularityLipschitzConstantCost S.w).cast_nonneg)).mono
      (fun k => m.corner.koszulLength_push_le h.has.pos ((x h).tame k)) (by
        rw [Finset.sum_eq_zero fun o _ => gap_eq_zero.2 ⟨.of_le le_sup_right, .sup_le (π.map_span o I ▸ s.span o) r⟩]; simp)
  have first := Under.sum (s := F.wideBox S.w) fun o _ => (y b' o).2.under ((y k o).2.inf ((x b').tends o))
  have second := Under.sum (s := F.wideBox S.w) fun o _ => ((x k).tends o).under ((y k o).2.sup ((x b').tends o))
  rw [Finset.sum_eq_zero fun o _ => gap_eq_zero.2 ⟨.of_le (le_inf (π.gc.monotone_l (span_mono o (k.bot_le m.fine'))) (low o)), by
    have a := excess_inf_right₂ (g + o) (π.map (span o I')) (span o 𝒟'.bot) (π.map (span o 𝒟'.bot))
    have c := (Endo.endo_excess_map_eq_comap m.corner.shift (g + o) (π.map (span o I')) _).trans_le (excess_mono₂ le_rfl (π.gc.le_u_l (span o 𝒟'.bot)) _)
    rw [inf_of_le_right (low o)] at a; rw [add_zero] at c
    exact show _ ≤ _ by linarith [((m.corner.sits_map ..).excess_le_excess₂ r).trans c]⟩] at first
  rw [Finset.sum_eq_zero fun o _ => by
    rw [π.map_span, ← span_sup]; exact gap_eq_zero.2 ⟨inside.span o, ((t.sits m.corner).sup_le (.of_le (k.bot_le m.fine'))).span o⟩] at second
  have base : c.Tracks g 𝒟.bot 𝒟'.bot := .principal (m.base h.has)
  have main := (((((((flaws b' (base.sits m.corner)).add (flaws k (t.sits m.corner))).add (S.under_koszulLength_of_definable b' one (x b'))).add (S.under_koszulLength_of_definable k one (x k))).add first).add
    second).mul (mul_nonneg (F.cost S.w).cast_nonneg bounds.nonneg)).add ((m.under_test prep bounds h k t one).add (m.under_test prep bounds b b' base one))
  refine (main.mono (fun j => ?_) ?_).le
    (((S.tendsto_test bounds k one).sub (S.tendsto_test bounds b' one)).sub ((S.tendsto_test bounds h one).sub (S.tendsto_test bounds b one))).abs
  · have := bounds.map (Scalar.one E').endo h.has.pos fun o _ => ⟨(y b' o).1 j, (y k o).1 j, (add_zero g).symm ▸ (x b').tame j o, (add_zero g).symm ▸ (x k).tame j o⟩
    have pull N : (Scalar.one E').endo.pull N = N := eq_of_forall_le_iff fun _ => by rw [← Endo.gc_push, Scalar.push_one]
    simp only [add_zero, Scalar.push_one, pull] at this
    exact le_trans (le_of_eq (by congr 1; ring)) ((abs_add_le ..).trans (add_le_add this (abs_sub ..)))
  · have z {E : Stage F} {𝒟 : Family E} [f : S.Fits 𝒟] (h : 𝒟.Def g 𝒟.bot) : 𝒟.lack g 𝒟.bot = 0 := (f.reg.slopes.noLowSlopeAbove_bot.lack_le f.fine h).antisymm (𝒟.kernel_nonneg ..)
    rw [z b, z b']; linarith [mul_le_mul_of_nonneg_left (m.lack_le fits.reg.slopes h k t inside) (a := F.cost S.w * S.A * S.flawCostConstant) (by positivity)]

end

variable (Δ : Deform F) [Δ.Fits 𝒟] [fits : Δ.Fits 𝒟']

omit [NeZero d] prep in
theorem len_map (h : 𝒟.Def g I) : exc g (m.map g I) 𝒟'.bot = exc g I 𝒟.bot :=
  (excess_congr_of_gap_eq_zero (by simp [gap, transfer]) (m.transfer.bot h.has)).symm.trans (m.transfer.exc h (.bot h.has))

omit [NeZero d] prep in
theorem grow_map (h : 𝒟.Def g I) {i : Dir} (n : i = .one ∨ i = .two := by simp) : 𝒟'.grow i g (m.map g I) = 𝒟.grow i g I := by
  have z : i.by 1 .slow = 0 ∧ i.by 1 .round = 0 ∧ i.by 1 .rest = 0 := by obtain rfl | rfl := n <;> simp
  exact (excess_congr_of_gap_eq_zero (m.transfer.span z.1 z.2.1 z.2.2 h) (by simp [gap])).symm.trans (m.len_map (h.span m.fine z.1))

theorem rank_le (h : 𝒟.Def g I) : Δ.rank 𝒟' g (m.map g I) ≤ Δ.rank 𝒟 g I :=
  Family.le_of_forall_mul ((2 * F.cost Δ.w + F.ruleNearThresholdCost Δ.w) * Δ.A * Δ.flawCostConstant + 3 * Δ.C₀ + 1) fun η p => by
    obtain ⟨J, j, l, lack, best⟩ := Δ.isTest.exists_hull h p
    obtain ⟨J', k, t, inside⟩ := m.exists_inside j
    have e := gap_eq_zero.1 (m.gap_map j t)
    have a := e.1.trans ((t.sits m.corner).sup_le (.of_le (k.bot_le m.fine')))
    have b := inside.trans e.2
    have s {I J} (h : Sits g I J) : Sits _ (𝒟'.span (Dir.one.by 1) I) (𝒟'.span _ J) := (h.span _).sup (.of_le le_rfl)
    have first := Δ.rank_sub_le k (m.transfer.isDef h)
    rw [(s (a.mono (m.transfer.mono g l) le_rfl)).eq] at first
    have len := (excess_congr_of_gap_eq_zero (gap_eq_zero.2 ⟨b, a⟩) (by simp [gap] : gap _ 𝒟'.bot 𝒟'.bot = 0)).trans (m.len_map j)
    have grow : 𝒟'.grow .one g J' = _ := (excess_congr_of_gap_eq_zero (gap_eq_zero.2 ⟨s b, s a⟩) (by simp [gap])).trans (m.grow_map (i := .one) j)
    have second := Δ.isTest.hull_le k le_rfl
    have := Δ.bounds.nonneg; have := Δ.flawCostConstant_nonneg
    simp only [Deform.rank, Family.saturatedValue, len, grow, transfer] at first second best ⊢
    linarith [(abs_le.1 ((m.test_sub prep Δ.bounds j k t inside).trans (mul_le_mul_of_nonneg_left lack (by positivity)))).2,
      mul_le_mul_of_nonneg_left ((m.lack_le fits.reg.slopes j k t inside).trans lack) Δ.C₀_pos.le]

theorem φ_le (h : 𝒟.Def g I) : Δ.φ 𝒟' g (m.map g I) ≤ Δ.φ 𝒟 g I := by
  rw [Deform.φ, m.grow_map (i := .one) h]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (m.rank_le prep Δ h) Δ.pos)

end Copy.Maps

end FormsAsCovers.Summit.Products.Lat
