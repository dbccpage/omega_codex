import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.SheafQuotientRounding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RegularPairs.ThickComplexApproximation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RegularPairs.LowerContinuousPart
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.FineSheafDeepModule

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Robustness.Exact
open CategoryTheory Limits QuaternionForms RamanujanBound Ram Finset Filter Topology Transport Tests.Filtration
open Grand.Limit (Divisors IsConvex)
open Transport.Frame (rowsOf irreg rowModuleFunctor)
open Language.Thick (coh)
open Summit.Model.Over (IsOver IsPlain mul)
open Products.Rough (HasLengths ex dm ex_of_le ex_mono ex_triangle)
open GenericFibreTheory.Rational (isFinite toQuot)
open Values (spaces onSpaces rank_onSpaces)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} [NeZero d] {M : Y.Mod H} {E : Y.Cx H} {k : Deg H} {ε : ℝ}

theorem exists_lat (u : M ⟶ rowsOf E) : ∃ (N : Y.Mod H) (v : N ⟶ rowsOf E), (∀ a, IsLat Y.C (N.obj a)) ∧
    ∀ a, (IsOver M a → IsOver N a) ∧ ex ⊤ (v.app a).hom.range ≤ ex ⊤ (u.app a).hom.range := by
  have fin a : elen ((image u).obj a) ≠ ⊤ := ne_top_of_le_ne_top (Frame.finite_rowsOf E a)
    (RegularPairs.finite_of_injective (i := image.ι u) ((ModuleCat.mono_iff_injective ((GrMod.eval _ _ a).map (image.ι u))).1 inferInstance))
  obtain ⟨N, f, -, lat, field, null⟩ := Summit.Model.Over.exists_hull fin
  have : HasLengths (image u) := (⟨fin ·⟩); have : HasLengths N := fun a => ⟨Rk_ne_top Module.Finite.fg_top _⟩
  have : IsIso (onSpaces f) := (GrMod.isIso_iff _).2 fun a =>
    have : IsIso ((isFinite _).ι.map ((onSpaces f).app a)) := (ObjectProperty.SerreClassLocalization.isIso_map_iff (toQuot _) (BigLength.null _) (f.app a)).2
      (add_eq_zero.1 ((off_eq _).symm.trans (add_eq_zero.2 (null a))))
    isIso_of_reflects_iso _ (isFinite _).ι
  refine ⟨N, toPointRowsMap (inv (onSpaces f) ≫ onSpaces (image.ι u) ≫ (RegularPairs.pointRowsModuleIso _).inv), lat, fun a => ⟨fun h => field a (h.quot (factorThruImage u)
    (Rk.eq_zero (ModuleCat.range_eq_top_of_epi ((GrMod.eval _ _ a).map (factorThruImage u))).ge)), ?_⟩⟩
  rw [ex_of_le le_top, ex_of_le (le_top (a := (u.app a).hom.range)), length_range_toPointRowsMap, sub_le_sub_iff_left]
  refine le_of_le_of_eq (Products.Rough.dim_submodule_mono ?_) ((rank_epi_comp ((GrMod.eval _ _ a).map (inv (onSpaces f))) _).trans
    ((rank_comp_mono _ ((GrMod.eval _ _ a).map (RegularPairs.pointRowsModuleIso _).inv)).trans (rank_onSpaces ..))).symm
  exact fun _ ⟨v, e⟩ => ⟨_, congr($(image.fac u).app a v).trans e⟩

theorem exists_plain (big : X.IsBig H) (am : IsAmple (Y.all.rich H) k) (thick : IsThick E) (pos : 0 < ε) (u : M ⟶ rowsOf E)
    (h : ∀ g, Dom (Y.all.rich H) ((7 * d + 11 : ℝ) • k) g → IsOver M g ∧ ex ⊤ (u.app g).hom.range ≤ ε ∧ irreg E g ≤ ε) :
    ∃ (N : Y.Mod H) (v : N ⟶ rowsOf E), IsPlain N ∧ ∀ g, Dom (Y.all.rich H) k g → off Rk (v.app g).hom ≤ .ofReal ((2 ^ (d + 1) + 1) * (d + 2) * ε) := by
  obtain ⟨N, v, lat, good⟩ := exists_lat u
  replace h g i := (h g i).imp (good g).1 (And.imp_left (good g).2.trans)
  have nef : k ∈ (Y.all.rich H).nef := am.nef; have d0 := d.cast_nonneg (α := ℝ)
  have first : Dom (Y.all.rich H) ((4 : ℝ) • k) ((-4 : ℝ) • k) := .of_abs nef (by simp)
  obtain ⟨_, i, neat, le⟩ := RegularPairs.exists_isThickPlainSubmodule big thick (Covers.fromGrown N ((-4 : ℝ) • k) big ≫ v) (Covers.isPlain_grown big fun a => by
    obtain ⟨K, dom⟩ := (am.eventually a).exists
    refine (((continuous_abs.mul_const K).tendsto 0).eventually_le_const (u := 1) (by simp)).mono fun x l => (h _ ?_).1
    have : Dom (Y.all.rich H) ((|x| * K) • k) (x • a) := by
      obtain ⟨e, z⟩ | ⟨e, z⟩ := abs_cases x <;> rw [e]
      exacts [(dom.smul z).congr, (dom.neg.smul (neg_nonneg.2 z.le)).congr]
    exact ((first.add this).congr (add_smul ..).symm rfl).of_le nef (by linarith))
  refine ⟨_, i, neat.plain, fun g dom => add_le_of_nonpos_of_le (Rk.eq_zero (LinearMap.ker_eq_bot.2 (neat.injective g)).le).le (le g _ ?_)⟩
  have narrow : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ Dom (Y.all.rich H) ((1 : ℝ) • k) (δ • (convex P).polar H) :=
    (Covers.eventually_narrow am one_pos).mono fun _ l => ⟨l.1, .of_nef (Covers.Cvx.polar.smul l.1.le) l.2⟩
  filter_upwards [narrow] with δ l
  replace dom := dom.sub l.2
  generalize g - δ • (convex P).polar H = a at dom ⊢
  obtain ⟨θ, ⟨θ0, l⟩, lost⟩ := (narrow.and (RegularPairs.eventually_loss thick a pos)).exists
  replace dom : Dom (Y.all.rich H) ((3 : ℝ) • k) (a - θ • (convex P).polar H) := (dom.sub l).congr
  obtain ⟨𝔸, _, e⟩ : ∃ 𝔸, Same (Y.all.axes H) 𝔸 ∧ 𝔸.h = a - θ • (convex P).polar H - (-4 : ℝ) • k :=
    have x : IsAmple (Y.all.rich H) (a - θ • (convex P).polar H - (-4 : ℝ) • k) := am.imp fun _ l => ⟨l.1, by convert add_mem l.2 dom.1 using 1; module⟩
    ⟨x.axes, inferInstance, rfl⟩
  replace lost := (lost 1 (Y.all.one (big.smul θ0).nonneg) isUnit_one).2
  set W := ((Covers.fromGrown N ((-4 : ℝ) • k) big ≫ v).app a).hom.range
  have key : ∀ b c, (-4 : ℝ) • k - d • 𝔸.h + (d + 1 - 1) • 𝔸.h = b → (-4 : ℝ) • k - d • 𝔸.h + (d + 1) • 𝔸.h = c → ∀ W : Submodule _ ((rowsOf E).obj c),
      ex ⊤ W ≤ 2 ^ (d + 1) * (d + 2) * ε + ∑ j, ex ⊤ (W.comap ((rowsOf E).act b c (𝔸.x j)).hom) := by
    rintro _ _ rfl rfl W
    refine (Products.Rough.top_le (z := 𝔸.cen) 𝔸.mem ⊤ _ W).trans (add_le_add (Products.Rough.koszulDefect_top_rowModule.trans_le (Ranks.defect_coh_le_of_irreg_le fun n l => (h _ ?_).2.2)) le_rfl)
    have step : Dom (Y.all.rich H) ((7 : ℝ) • k) 𝔸.h := e ▸ (dom.sub first).congr
    obtain rfl | l := (Nat.le_of_lt_succ l).eq_or_lt
    · exact ((first.add step).congr (add_smul ..).symm (by module)).of_le nef (by linarith)
    exact ((first.sub (step.smul (x := d - n) (sub_nonneg.2 (by norm_cast; omega)))).congr (show _ = (4 + (d - n) * 7 : ℝ) • k by module)).of_le nef (by linarith [n.cast_nonneg (α := ℝ)])
  specialize key ((-4 : ℝ) • k) (a - θ • (convex P).polar H) (sub_add_cancel ..) (by rw [e]; module) (W.comap (mul (rowsOf E) _ a 1).hom)
  grw [sum_le_card_nsmul _ _ ε fun j _ => (h _ (first.of_le nef (by linarith))).2.1.trans' (ex_mono le_rfl ?_), ← Products.Rough.ex_map, Submodule.map_top, card_fin, nsmul_eq_mul] at key
  · refine (ENNReal.ofReal_toReal (Rk.ne_top ⊤ W)).ge.trans (ENNReal.ofReal_le_ofReal ((ex_triangle ⊤ (mul (rowsOf E) (a - θ • (convex P).polar H) a 1).hom.range W).trans
      ((add_le_add ((le_add_of_nonneg_left ENNReal.toReal_nonneg).trans lost) key).trans_eq (by push_cast; ring))))
  rintro _ ⟨x, rfl⟩
  obtain ⟨s, m, eq⟩ := exists_of (e ▸ 𝔸.mem j)
  refine ⟨⟨_, Covers.mem_grown θ0 m x⟩, congr($(v.comm _ a _) x).trans (.trans ?_ (congrArg (mul (rowsOf E) _ a 1 <| (rowsOf E).act _ _ · _) eq))⟩
  exact (congrArg (mul (rowsOf E) _ a · _) (one_mul s).symm).trans congr($(RegularPairs.mul_comp (M := rowsOf E) m (RegularPairs.one_mem (b := a) big θ0.le)) (v.app _ x)).symm

end FormsAsCovers.Summit.Robustness.Exact
